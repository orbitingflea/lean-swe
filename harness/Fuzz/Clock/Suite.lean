import Fuzz.Common.Rng
import Fuzz.Common.Suite
import LeanSwe.Io.Clock.Interface
import LeanSweProofs.Io.Clock.Model
import Std.Time

/-! Real-execution fuzz suite for `LeanSwe.Io.Clock` against `LeanSweProofs.Io.Clock.Model`. -/

namespace Fuzz.Clock

open Fuzz.Common LeanSwe.Io.Clock LeanSweProofs.Io.Clock

@[extern "leanswe_fuzz_clock_alrm_start"] private opaque alrmStart : IO Unit
@[extern "leanswe_fuzz_clock_alrm_stop"] private opaque alrmStop : IO UInt32

-- Linux `asm-generic/errno-base.h` value (`x86_64` and `aarch64`).
private def einvalCode : UInt32 := 22

private def isEinval : IO.Error → Bool
  | .invalidArgument none code _ => code == einvalCode
  | _ => false

private def invalidSleeps : Array UInt64 :=
  #[maxSleepNanos.toUInt64, (maxSleepNanos + 1).toUInt64, (UInt64.size - 1).toUInt64]

private structure RunState where
  model : State := {}
  wallChecked : Nat := 0
  wallSkipped : Nat := 0

private def wallRefNs : IO Int :=
  return (← Std.Time.Timestamp.now).toNanosecondsSinceUnixEpoch.val

private def pickOp (r : Rng) : Op × Rng :=
  match r.nextNat 3 with
  | (0, r) => (.nowWall, r)
  | (1, r) => (.nowMono, r)
  | (_, r) =>
    let (b, r) := r.nextNat 20
    let (n, r) :=
      if b <= 1 then (b, r)
      else if b < 8 then r.nextRange 2 999
      else if b < 19 then r.nextRange 1_000 100_000
      else r.nextRange 100_000 1_000_000
    (.sleep n.toUInt64, r)

private def runOp (op : Op) : IO Outcome :=
  match op with
  | .nowWall => .wall <$> nowWall
  | .nowMono => .mono <$> nowMono
  | .sleep ns =>
    try
      sleep ns
      pure .slept
    catch e =>
      if isEinval e then pure .invalidInput
      else throw <| IO.userError s!"unexpected error for sleep {ns}: {e}"

private def execStep (rs : RunState) (seed : UInt64) (label : String) (op : Op) :
    IO (RunState × Outcome) := do
  let wLo? ← if op == .nowWall then some <$> wallRefNs else pure none
  let ref0 ← if op matches .sleep _ then IO.monoNanosNow else pure 0
  let out ← runOp op
  let ref1 ← if op matches .sleep _ then IO.monoNanosNow else pure 0
  let wHi? ← if wLo?.isSome then some <$> wallRefNs else pure none
  let some st' := step rs.model op out | do
    let hdr := s!"seed={seed} {label}: model mismatch minMono={rs.model.minMono}"
    throw <| IO.userError s!"{hdr} op={reprStr op} out={reprStr out}"
  let mut rs' := { rs with model := st' }
  match op, out, wLo?, wHi? with
  | .nowWall, .wall w, some wLo, some wHi =>
    if wLo <= wHi && wHi - wLo <= 100_000_000 then
      if w < wLo - 1_000_000 || w > wHi + 1_000_000 then
        throw <| IO.userError s!"seed={seed} {label}: wall mismatch w={w} ref=[{wLo}, {wHi}]"
      rs' := { rs' with wallChecked := rs'.wallChecked + 1 }
    else
      rs' := { rs' with wallSkipped := rs'.wallSkipped + 1 }
  | .sleep ns, .slept, _, _ =>
    if ref1 < ref0 + ns.toNat then
      throw <| IO.userError s!"seed={seed} {label}: sleep mismatch ns={ns} ref=[{ref0}, {ref1}]"
  | _, _, _, _ => pure ()
  return (rs', out)

private def runClock (seed : UInt64) (steps : Nat) : IO Unit := do
  let mut rs : RunState := {}
  (rs, _) ← execStep rs seed "edge_wall" .nowWall
  for ns in invalidSleeps do
    (rs, _) ← execStep rs seed s!"invalid_{ns}" (.sleep ns)
  -- Coarse `nowMono` unit cross-check wrapped around a 1 s (`tv_sec = 1`) sleep.
  let r0a ← IO.monoNanosNow
  let (rs1, o0) ← execStep rs seed "edge_mono0" .nowMono
  let r0b ← IO.monoNanosNow
  let (rs2, _) ← execStep rs1 seed "edge_sleep_1s" (.sleep 1_000_000_000)
  let r1a ← IO.monoNanosNow
  let (rs3, o1) ← execStep rs2 seed "edge_mono1" .nowMono
  let r1b ← IO.monoNanosNow
  rs := rs3
  match o0, o1 with
  | .mono m0, .mono m1 =>
    let dm := m1 - m0
    let lo := r1a - r0b
    let hi := r1b - r0a
    if dm * 2 < lo || dm > hi * 2 then
      throw <| IO.userError s!"seed={seed}: mono delta mismatch dm={dm} ref=[{lo}, {hi}]"
  | _, _ => throw <| IO.userError s!"seed={seed}: unexpected mono outcome"
  -- Verify `TIMER_ABSTIME` sleep finishes promptly under rapid `SIGALRM` (`50` us) interruption.
  let eintrReq : UInt64 := 20_000_000
  alrmStart
  let (eintrRes, hits) ←
    try
      let t0 ← IO.monoNanosNow
      let (rsE, _) ← execStep rs seed "edge_eintr" (.sleep eintrReq)
      let t1 ← IO.monoNanosNow
      let h ← alrmStop
      pure ((rsE, t1 - t0), h)
    catch e =>
      let _ ← alrmStop
      throw e
  rs := eintrRes.1
  if hits == 0 then
    throw <| IO.userError s!"seed={seed}: edge_eintr recorded 0 SIGALRM deliveries"
  if eintrRes.2 > 1_000_000_000 then
    throw <| IO.userError s!"seed={seed}: edge_eintr livelock elapsed={eintrRes.2}ns hits={hits}"
  let mut r := Rng.seed seed
  for idx in [:steps] do
    let (op, r') := pickOp r
    r := r'
    (rs, _) ← execStep rs seed s!"step={idx}" op
  (rs, _) ← execStep rs seed "final_mono" .nowMono
  if rs.wallChecked == 0 then
    throw <| IO.userError s!"seed={seed}: all {rs.wallSkipped} wall-clock checks were skipped"

/-- Fuzz suite entry for `LeanSwe.Io.Clock`. -/
def suite : FuzzSuite := { name := "clock", run := runClock }

end Fuzz.Clock
