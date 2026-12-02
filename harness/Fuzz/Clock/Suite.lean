import Fuzz.Common.Rng
import Fuzz.Common.Suite
import LeanSwe.Io.Clock.Interface
import LeanSweProofs.Io.Clock.Model
import Std.Time

/-! Real-execution fuzz suite for `LeanSwe.Io.Clock` against `LeanSweProofs.Io.Clock.Model`. -/

namespace Fuzz.Clock

open Fuzz.Common LeanSwe.Io.Clock LeanSweProofs.Io.Clock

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

private def runOp (op : Op) : IO (Outcome × Option String) :=
  try
    match op with
    | .nowWall => pure (.wall (← nowWall), none)
    | .nowMono => pure (.mono (← nowMono), none)
    | .sleep ns =>
      sleep ns
      pure (.slept, none)
  catch e => pure (.osError, some e.toString)

private def execStep (st : State) (seed : UInt64) (idx : Nat) (op : Op) : IO State := do
  let wLo? ← if op == .nowWall then some <$> wallRefNs else pure none
  let ref0 ← if op matches .sleep _ then IO.monoNanosNow else pure 0
  let (out, err?) ← runOp op
  let ref1 ← if op matches .sleep _ then IO.monoNanosNow else pure 0
  let wHi? ← if wLo?.isSome then some <$> wallRefNs else pure none
  let some st' := step st false op out | do
    let extra := err?.map (s!" err={·}") |>.getD ""
    let hdr := s!"seed={seed} step={idx}: model mismatch minMono={st.minMono}"
    throw <| IO.userError s!"{hdr} op={reprStr op} out={reprStr out}{extra}"
  match op, out, wLo?, wHi? with
  | .nowWall, .wall w, some wLo, some wHi =>
    if wLo <= wHi && wHi - wLo <= 100_000_000 && (w < wLo - 1_000_000 || w > wHi + 1_000_000) then
      throw <| IO.userError s!"seed={seed} step={idx}: wall mismatch w={w} ref=[{wLo}, {wHi}]"
  | .sleep ns, .slept, _, _ =>
    if ref1 < ref0 + ns.toNat then
      throw <| IO.userError s!"seed={seed} step={idx}: sleep mismatch ns={ns} ref=[{ref0}, {ref1}]"
  | _, _, _, _ => pure ()
  return st'

private def runClock (seed : UInt64) (steps : Nat) : IO Unit := do
  let mut r := Rng.seed seed
  let mut st : State := {}
  for idx in [:steps] do
    let (op, r') := pickOp r
    r := r'
    st ← execStep st seed idx op
  discard <| execStep st seed steps .nowMono

/-- Fuzz suite entry for `LeanSwe.Io.Clock`. -/
def suite : FuzzSuite := { name := "clock", run := runClock }

end Fuzz.Clock
