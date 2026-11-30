import LeanSwe.LinuxSyscall.TimeRand.Interface
import LeanSweProofs.LinuxSyscall.TimeRand.Model
import Fuzz.Common.Coverage
import Fuzz.Common.Rng
import Fuzz.Common.Shrink
import Fuzz.Common.Suite

namespace Fuzz.LinuxSyscall.TimeRand

open Fuzz.Common
open LeanSwe.LinuxSyscall
open LeanSwe.LinuxSyscall.TimeRand

@[extern "leanswe_fuzz_arm_sigalrm"]
private opaque armSigalrmRaw (usec : UInt32) (saRestart : UInt8) : BaseIO Unit

@[extern "leanswe_fuzz_disarm_sigalrm"]
private opaque disarmSigalrmRaw (unused : UInt32) : BaseIO Unit

private def minTimespecSecInt : Int := -9223372036854775808
private def ktimeMaxTs : Timespec := { sec := 9223372036, nsec := 854775807 }
private def ktimeMaxPlusOneTs : Timespec := { sec := 9223372036, nsec := 854775808 }
private def episodeLen : Nat := 200

private def ofEpochNanos? (ns : Int) : Option Timespec :=
  let sInt := ns.ediv (Int.ofNat NSEC_PER_SEC)
  let nsRem := (ns.emod (Int.ofNat NSEC_PER_SEC)).toNat
  if decide (minTimespecSecInt ≤ sInt ∧ sInt ≤ Int.ofNat MAX_TIMESPEC_SEC) then
    some { sec := Int64.ofInt sInt, nsec := UInt32.ofNat nsRem }
  else
    none

private inductive FuzzAction where
  | clock_gettime (clk : ClockId)
  | clock_nanosleep (clk : ClockId) (abstime : Bool) (req : Timespec)
      (armSigUs : UInt32 := 0) (saRestart : Bool := false)
  | getrandom (len : UInt32) (flags : GrndFlags)
      (armSigUs : UInt32 := 0) (saRestart : Bool := false)
  deriving Repr, DecidableEq, BEq, Inhabited

private def FuzzAction.toReq : FuzzAction → TimeRandReq
  | .clock_gettime clk => .clock_gettime clk
  | .clock_nanosleep clk abstime req _ _ => .clock_nanosleep clk abstime req
  | .getrandom len flags _ _ => .getrandom len flags

private structure ReplayAction where
  act : FuzzAction
  abstimeOffsetNs? : Option Int := none
  deriving Repr, BEq, Inhabited

private def flagsMask (f : GrndFlags) : Nat :=
  (if f.nonblock then 1 else 0) +
  (if f.random then 2 else 0) +
  (if f.insecure then 4 else 0)

private def genClockId (rng : Rng) : ClockId × Rng :=
  let (b, r1) := rng.nextBool
  (if b then .realtime else .monotonic, r1)

private def genGrndFlags (rng : Rng) : GrndFlags × Rng :=
  let (bits, r1) := rng.nextNat 8
  ({ nonblock := (bits &&& 1) != 0
     random := (bits &&& 2) != 0
     insecure := (bits &&& 4) != 0 }, r1)

private def genValidNsec (rng : Rng) : UInt32 × Rng :=
  let (pick, r1) := rng.nextNat 10
  match pick with
  | 0 => (0, r1)
  | 1 => (999999999, r1)
  | _ =>
    let (ns, r2) := r1.nextRange 0 999999999
    (UInt32.ofNat ns, r2)

private def genNegInt64 (rng : Rng) : Int64 × Rng :=
  let (pick, r1) := rng.nextNat 4
  match pick with
  | 0 => (Int64.minValue, r1)
  | 1 => (-1, r1)
  | _ =>
    let (u, r2) := r1.nextU64
    (Int64.ofInt (-(Int.ofNat (u.toNat % 9223372036854775808 + 1))), r2)

private def genNonnegInt64 (rng : Rng) : Int64 × Rng :=
  let (pick, r1) := rng.nextNat 4
  match pick with
  | 0 => (0, r1)
  | 1 => (Int64.maxValue, r1)
  | _ =>
    let (u, r2) := r1.nextU64
    (Int64.ofInt (Int.ofNat (u.toNat % 9223372036854775808)), r2)

private def genInvalidNsec (rng : Rng) : UInt32 × Rng :=
  let (pick, r1) := rng.nextNat 8
  match pick with
  | 0 => (UInt32.ofNat NSEC_PER_SEC, r1)
  | 1 => (2000000000, r1)
  | 2 => (UInt32.ofNat (UInt32.size - 1), r1)
  | _ =>
    let (ns, r2) := r1.nextRange NSEC_PER_SEC (UInt32.size - 1)
    (UInt32.ofNat ns, r2)

private def genInvalidTimespec (rng : Rng) : Timespec × Rng :=
  let (kind, r1) := rng.nextNat 4
  match kind with
  | 0 =>
    let (s, r2) := genNegInt64 r1
    let (ns, r3) := genValidNsec r2
    ({ sec := s, nsec := ns }, r3)
  | 1 =>
    let (s, r2) := genNegInt64 r1
    let (ns, r3) := genInvalidNsec r2
    ({ sec := s, nsec := ns }, r3)
  | 2 =>
    let (zero, r2) := r1.nextBool
    let (ns, r3) := genInvalidNsec r2
    ({ sec := if zero then 0 else 1, nsec := ns }, r3)
  | _ =>
    let (s, r2) := genNonnegInt64 r1
    let (ns, r3) := genInvalidNsec r2
    ({ sec := s, nsec := ns }, r3)

private def mkAbstimeAction (clk : ClockId) (base? : Option Timespec) (deltaNs : Int)
    (armUs : UInt32) (saRestart : Bool) (fallback : Timespec) : ReplayAction :=
  let baseInt? := match clk with
    | .monotonic => base?.map fun ts => Int.ofNat (Timespec.toNanosNat ts)
    | .realtime => base?.map Timespec.toEpochNanos
  match baseInt?.bind fun b => ofEpochNanos? (b + deltaNs) with
  | some ts => { act := .clock_nanosleep clk true ts armUs saRestart, abstimeOffsetNs? := some deltaNs }
  | none => { act := .clock_nanosleep clk true fallback armUs saRestart }

private def genInterruptedSleep (rng : Rng) (clk : ClockId)
    (lastMono? lastReal? : Option Timespec) : ReplayAction × Rng :=
  let (abstime, r1) := rng.nextBool
  let (saRestart, r2) := r1.nextBool
  let (armUsNat, r3) := r2.nextRange 80 200
  let armUs := UInt32.ofNat armUsNat
  let (shape, r4) := r3.nextNat 8
  let base? := if clk == .monotonic then lastMono? else lastReal?
  if shape == 0 then
    let (kPick, r5) := r4.nextNat 3
    let (ts, r6) := match kPick with
      | 0 => (ktimeMaxTs, r5)
      | 1 => (ktimeMaxPlusOneTs, r5)
      | _ =>
        let (ns, r5') := genValidNsec r5
        ({ sec := Int64.maxValue, nsec := ns }, r5')
    ({ act := .clock_nanosleep clk abstime ts armUs saRestart }, r6)
  else if shape == 1 then
    ({ act := .clock_nanosleep clk false { sec := 0, nsec := 0 } armUs saRestart }, r4)
  else
    let (nsDur, r5) := r4.nextRange 20000000 50000000
    if abstime then
      (mkAbstimeAction clk base? (Int.ofNat nsDur) armUs saRestart ktimeMaxTs, r5)
    else
      ({ act := .clock_nanosleep clk false { sec := 0, nsec := UInt32.ofNat nsDur } armUs saRestart }, r5)

private def genPastAbstime (rng : Rng) (clk : ClockId)
    (lastMono? lastReal? : Option Timespec) : ReplayAction × Rng :=
  let (nsVal, r1) := genValidNsec rng
  let base? := if clk == .monotonic then lastMono? else lastReal?
  match base? with
  | none => ({ act := .clock_nanosleep clk true { sec := 0, nsec := 0 } }, r1)
  | some ts =>
    if ts.sec.toInt ≥ 2 then
      let maxPast := (ts.sec.toInt - 1).toNat
      let (pick, r2) := r1.nextNat 3
      let (sec, r3) := match pick with
        | 0 => (0, r2)
        | 1 => (1, r2)
        | _ => r2.nextRange 0 maxPast
      ({ act := .clock_nanosleep clk true { sec := Int64.ofInt (Int.ofNat sec), nsec := nsVal } }, r3)
    else if ts.sec.toInt == 1 then
      ({ act := .clock_nanosleep clk true { sec := 0, nsec := nsVal } }, r1)
    else
      ({ act := .clock_nanosleep clk false { sec := 0, nsec := 0 } }, r1)

private def genNanosleepAction (rng : Rng) (lastMono? lastReal? : Option Timespec) :
    ReplayAction × Rng :=
  let (clk, r1) := genClockId rng
  let (pick, r2) := r1.nextNat 100
  if pick < 28 then
    let (abstime, r3) := r2.nextBool
    let (ts, r4) := genInvalidTimespec r3
    let (doSig, r5) := r4.chance 1 8
    let (armUs, r6) := if doSig then r5.nextRange 60 160 else (0, r5)
    let (saRestart, r7) := r6.nextBool
    ({ act := .clock_nanosleep clk abstime ts (UInt32.ofNat armUs) saRestart }, r7)
  else if pick < 48 then
    genPastAbstime r2 clk lastMono? lastReal?
  else if pick < 90 then
    let (abstime, r3) := r2.nextBool
    let (nsDelta, r4) := r3.nextRange 0 50000
    if abstime then
      let base? := if clk == .monotonic then lastMono? else lastReal?
      let fallback : Timespec := { sec := 0, nsec := UInt32.ofNat nsDelta }
      (mkAbstimeAction clk base? (Int.ofNat nsDelta) 0 false fallback, r4)
    else
      ({ act := .clock_nanosleep clk false { sec := 0, nsec := UInt32.ofNat nsDelta } }, r4)
  else
    genInterruptedSleep r2 clk lastMono? lastReal?

private def genOptionalSig (rng : Rng) (num den lo hi : Nat) : UInt32 × Bool × Rng :=
  let (doSig, r1) := rng.chance num den
  let (armUs, r2) := if doSig then r1.nextRange lo hi else (0, r1)
  let (saRestart, r3) := r2.nextBool
  (UInt32.ofNat armUs, saRestart, r3)

private def genGetrandomAction (rng : Rng) : ReplayAction × Rng :=
  let (flags, r1) := genGrndFlags rng
  let (pick, r2) := r1.nextNat 1000
  if pick < 120 then
    let (armUs, sa, r3) := genOptionalSig r2 1 8 60 160
    ({ act := .getrandom 0 flags armUs sa }, r3)
  else if pick < 670 then
    let (bPick, r3) := r2.nextNat 50
    let (len, r4) := match bPick with
      | 0 => (1, r3)
      | 1 => (16, r3)
      | 2 => (256, r3)
      | _ => r3.nextRange 1 256
    let (armUs, sa, r5) := if flags.isInvalid then genOptionalSig r4 1 8 80 200
      else genOptionalSig r4 1 100 80 200
    ({ act := .getrandom (UInt32.ofNat len) flags armUs sa }, r5)
  else if pick < 960 then
    let (bPick, r3) := r2.nextNat 50
    let (len, r4) := match bPick with
      | 0 => (257, r3)
      | 1 => (4096, r3)
      | 2 => (4097, r3)
      | _ => r3.nextRange 257 65536
    let (armUs, sa, r5) := if flags.isInvalid then genOptionalSig r4 1 8 80 200
      else genOptionalSig r4 1 100 80 200
    ({ act := .getrandom (UInt32.ofNat len) flags armUs sa }, r5)
  else if pick < 980 then
    let (len, r3) := r2.nextRange 4194304 MAX_READ_BYTES.toNat
    let (armUsNat, r4) := r3.nextRange 80 240
    let (sa, r5) := r4.nextBool
    ({ act := .getrandom (UInt32.ofNat len) flags (UInt32.ofNat armUsNat) sa }, r5)
  else
    let (sub, r3) := r2.nextNat 6
    let (lenU32, r4) := match sub with
      | 0 => (MAX_READ_BYTES + 1, r3)
      | 1 => ((0x02000000 : UInt32), r3)
      | 2 => ((0x7FFFFFFF : UInt32), r3)
      | 3 => ((0x80000000 : UInt32), r3)
      | 4 => ((0xFFFFFFFF : UInt32), r3)
      | _ =>
        let (extra, r4') := r3.nextRange 1 (UInt32.size - 1 - MAX_READ_BYTES.toNat)
        (MAX_READ_BYTES + UInt32.ofNat extra, r4')
    let (armUs, sa, r5) := genOptionalSig r4 1 3 80 240
    ({ act := .getrandom lenU32 flags armUs sa }, r5)

private def genAction (rng : Rng) (lastMono? lastReal? : Option Timespec) : ReplayAction × Rng :=
  let (kind, r1) := rng.nextNat 100
  if kind < 34 then
    let (clk, r2) := genClockId r1
    ({ act := .clock_gettime clk }, r2)
  else if kind < 67 then
    genNanosleepAction r1 lastMono? lastReal?
  else
    genGetrandomAction r1

private def withArmSigalrm {α : Type} (armSigUs : UInt32) (saRestart : Bool) (act : IO α) : IO α := do
  if armSigUs == 0 then
    act
  else
    armSigalrmRaw armSigUs (if saRestart then 1 else 0)
    try
      act
    finally
      disarmSigalrmRaw 0

private def execAction (act : FuzzAction) : IO TimeRandOutcome :=
  match act with
  | .clock_gettime clk => do
    return outcomeOfTimespec (← clock_gettime clk)
  | .clock_nanosleep clk abstime req armSigUs saRestart =>
    withArmSigalrm armSigUs saRestart do
      return outcomeOfUnit (← clock_nanosleep clk abstime req)
  | .getrandom len flags armSigUs saRestart =>
    withArmSigalrm armSigUs saRestart do
      return outcomeOfBytes (← getrandom len flags)

private def resolveReplayAction (entry : ReplayAction) : IO FuzzAction := do
  match entry.act, entry.abstimeOffsetNs? with
  | .clock_nanosleep clk true _ armSigUs saRestart, some deltaNs =>
    match ← clock_gettime clk with
    | .ok nowTs =>
      let baseNs := if clk == .monotonic then Int.ofNat nowTs.toNanosNat else nowTs.toEpochNanos
      match ofEpochNanos? (baseNs + deltaNs) with
      | some freshTs => return .clock_nanosleep clk true freshTs armSigUs saRestart
      | none => return entry.act
    | .error _ => return entry.act
  | _, _ => return entry.act

private def requiredBuckets : Array CoverageBucket := #[
  bucket "clock_gettime" "ok.realtime",
  bucket "clock_gettime" "ok.monotonic",
  bucket "clock_nanosleep" "ok.rel_mono",
  bucket "clock_nanosleep" "ok.rel_real",
  bucket "clock_nanosleep" "ok.abs_mono",
  bucket "clock_nanosleep" "ok.abs_real",
  bucket "clock_nanosleep" "err.EINVAL",
  bucket "clock_nanosleep" "err.EINTR.rel",
  bucket "clock_nanosleep" "err.EINTR.abs",
  bucket "getrandom" "ok.zero",
  bucket "getrandom" "ok.small",
  bucket "getrandom" "ok.large",
  bucket "getrandom" "ok.over_max",
  bucket "getrandom" "err.EINVAL",
  bucket "getrandom.flags" "mask_0",
  bucket "getrandom.flags" "mask_1",
  bucket "getrandom.flags" "mask_2",
  bucket "getrandom.flags" "mask_3",
  bucket "getrandom.flags" "mask_4",
  bucket "getrandom.flags" "mask_5"
]

private def recordOutcome (cov : CoverageTracker) (act : FuzzAction) (out : TimeRandOutcome) :
    IO CoverageTracker := do
  match act, out with
  | .clock_gettime .realtime, .timespec _ => return cov.record "clock_gettime" "ok.realtime"
  | .clock_gettime .monotonic, .timespec _ => return cov.record "clock_gettime" "ok.monotonic"
  | .clock_gettime _, .err e => return cov.record "clock_gettime" s!"err.{Errno.name e}"
  | .clock_nanosleep clk abstime _ _ _, .unit =>
    let tag := match clk, abstime with
      | .monotonic, false => "ok.rel_mono"
      | .realtime, false => "ok.rel_real"
      | .monotonic, true => "ok.abs_mono"
      | .realtime, true => "ok.abs_real"
    return cov.record "clock_nanosleep" tag
  | .clock_nanosleep _ abstime _ _ _, .err e =>
    logErrHit "LeanSwe.LinuxSyscall.TimeRand.clock_nanosleep" (Errno.name e) "real"
    if e == Errno.EINTR then
      return cov.record "clock_nanosleep" (if abstime then "err.EINTR.abs" else "err.EINTR.rel")
    else
      return cov.record "clock_nanosleep" s!"err.{Errno.name e}"
  | .getrandom len flags _ _, .bytes bs =>
    let cap := min len.toNat MAX_READ_BYTES.toNat
    let sizeTag :=
      if len == 0 then "ok.zero"
      else if bs.size ≤ GETRANDOM_EXACT_MAX then "ok.small"
      else "ok.large"
    let mut c := cov.record "getrandom" sizeTag
    c := c.record "getrandom.flags" s!"mask_{flagsMask flags}"
    if len > MAX_READ_BYTES then
      c := c.record "getrandom" "ok.over_max"
    if bs.size > 0 && bs.size < cap then
      c := c.record "getrandom" "ok.partial"
    return c
  | .getrandom _ _ _ _, .err e =>
    logErrHit "LeanSwe.LinuxSyscall.TimeRand.getrandom" (Errno.name e) "real"
    return cov.record "getrandom" s!"err.{Errno.name e}"
  | _, _ => return cov

private def isSafeReplayCandidate (entry : ReplayAction) : Bool :=
  match entry.act with
  | .clock_nanosleep _ abstime req armUs _ =>
    !req.isValid || armUs > 0 ||
    if abstime then
      match entry.abstimeOffsetNs? with
      | some d => d ≤ 50000
      | none => req.sec == 0 && req.nsec ≤ 50000
    else
      req.sec == 0 && req.nsec ≤ 50000
  | _ => true

private def actionPayloadCandidates (entry : ReplayAction) : List ReplayAction := Id.run do
  let mut cands : Array ReplayAction := #[]
  let pushAct (a : FuzzAction) (off? : Option Int := entry.abstimeOffsetNs?)
      (arr : Array ReplayAction) : Array ReplayAction :=
    let cand : ReplayAction := { act := a, abstimeOffsetNs? := off? }
    if cand == entry || !isSafeReplayCandidate cand then arr
    else arr.push cand
  match entry.act with
  | .clock_gettime _ => pure ()
  | .clock_nanosleep clk abstime req armUs saRestart =>
    if saRestart then
      cands := pushAct (.clock_nanosleep clk abstime req armUs false) entry.abstimeOffsetNs? cands
    if armUs > 0 then
      cands := pushAct (.clock_nanosleep clk abstime req 0 false) entry.abstimeOffsetNs? cands
      if armUs > 1 then
        cands := pushAct (.clock_nanosleep clk abstime req (armUs / 2) saRestart) entry.abstimeOffsetNs? cands
    for secCand in #[0, -1, 1, Int64.ofInt (req.sec.toInt / 2)] do
      if secCand != req.sec then
        cands := pushAct (.clock_nanosleep clk abstime { req with sec := secCand } armUs saRestart) entry.abstimeOffsetNs? cands
    for nsecCand in #[0, 1, UInt32.ofNat NSEC_PER_SEC, req.nsec / 2] do
      if nsecCand != req.nsec then
        cands := pushAct (.clock_nanosleep clk abstime { req with nsec := nsecCand } armUs saRestart) entry.abstimeOffsetNs? cands
    if let some delta := entry.abstimeOffsetNs? then
      if delta != 0 then
        cands := pushAct entry.act (some 0) cands
        if delta > 1 || delta < -1 then
          cands := pushAct entry.act (some (delta / 2)) cands
  | .getrandom len flags armUs saRestart =>
    if saRestart then
      cands := pushAct (.getrandom len flags armUs false) none cands
    if armUs > 0 then
      cands := pushAct (.getrandom len flags 0 false) none cands
      if armUs > 1 then
        cands := pushAct (.getrandom len flags (armUs / 2) saRestart) none cands
    for lenCand in #[0, 1, 16, 256, 4096, len / 2] do
      if lenCand < len then
        cands := pushAct (.getrandom lenCand flags armUs saRestart) none cands
    if flags.nonblock then
      cands := pushAct (.getrandom len { flags with nonblock := false } armUs saRestart) none cands
    if flags.random then
      cands := pushAct (.getrandom len { flags with random := false } armUs saRestart) none cands
    if flags.insecure then
      cands := pushAct (.getrandom len { flags with insecure := false } armUs saRestart) none cands
  return cands.toList

private def shrinkReplayTrace (fails : Array ReplayAction → IO Bool)
    (trace : Array ReplayAction) : IO (Array ReplayAction) := do
  unless ← fails trace do
    return trace
  let sub ← shrinkTrace fails trace
  shrinkElements actionPayloadCandidates fails sub

private inductive MismatchTag where
  | gettime (err? : Option Errno)
  | nanosleep (err? : Option Errno)
  | getrandom (err? : Option Errno)
  deriving BEq, Repr

private def mkMismatchTag (req : TimeRandReq) (out : TimeRandOutcome) : MismatchTag :=
  let err? := match out with | .err e => some e | _ => none
  match req with
  | .clock_gettime _ => .gettime err?
  | .clock_nanosleep _ _ _ => .nanosleep err?
  | .getrandom _ _ => .getrandom err?

private def checkReplayTrace (initSt : TimeRandState) (trace : Array ReplayAction) :
    IO (Option MismatchTag) := do
  let mut st := initSt
  for entry in trace do
    let act ← resolveReplayAction entry
    let out ← execAction act
    match allowedStep st act.toReq out with
    | some st' => st := st'
    | none => return some (mkMismatchTag act.toReq out)
  return none

private def smokeCorpus : Array ReplayAction := #[
  { act := .clock_gettime .realtime },
  { act := .clock_gettime .monotonic },
  { act := .clock_nanosleep .monotonic false { sec := 0, nsec := 50000 } },
  { act := .clock_gettime .monotonic },
  { act := .clock_nanosleep .realtime false { sec := 0, nsec := 10000 } },
  { act := .clock_nanosleep .monotonic true { sec := 0, nsec := 0 } },
  { act := .clock_nanosleep .monotonic true { sec := 0, nsec := 50000 }, abstimeOffsetNs? := some 50000 },
  { act := .clock_gettime .monotonic },
  { act := .clock_nanosleep .realtime true { sec := 0, nsec := 0 } },
  { act := .clock_nanosleep .realtime true { sec := 0, nsec := 10000 }, abstimeOffsetNs? := some 10000 },
  { act := .clock_nanosleep .monotonic false { sec := -1, nsec := 0 } 100 false },
  { act := .clock_nanosleep .realtime true { sec := Int64.minValue, nsec := 0 } },
  { act := .clock_nanosleep .monotonic false { sec := 0, nsec := UInt32.ofNat NSEC_PER_SEC } },
  { act := .clock_nanosleep .realtime true { sec := 1, nsec := UInt32.ofNat (UInt32.size - 1) } 100 true },
  { act := .clock_nanosleep .monotonic false ktimeMaxTs 100 false },
  { act := .clock_nanosleep .monotonic false ktimeMaxPlusOneTs 100 true },
  { act := .clock_nanosleep .monotonic true ktimeMaxTs 100 false },
  { act := .clock_nanosleep .realtime true { sec := Int64.maxValue, nsec := 0 } 100 true },
  { act := .getrandom 0 {} },
  { act := .getrandom 1 { nonblock := true } },
  { act := .getrandom 16 { random := true } },
  { act := .getrandom 256 { nonblock := true, random := true } },
  { act := .getrandom 257 { insecure := true } },
  { act := .getrandom 4096 { nonblock := true, insecure := true } },
  { act := .getrandom (MAX_READ_BYTES + 1) {} },
  { act := .getrandom 0xFFFFFFFF {} 120 true },
  { act := .getrandom 16 { random := true, insecure := true } 100 false },
  { act := .getrandom 0 { nonblock := true, random := true, insecure := true } }
]

private def checkTimespecHelpers : IO Unit := do
  unless Timespec.ofNanosNat? 0 == some { sec := 0, nsec := 0 } do
    throw (IO.userError "Timespec.ofNanosNat? 0 failed")
  unless Timespec.ofNanosNat? MAX_TIMESPEC_NANOS ==
      some { sec := Int64.maxValue, nsec := UInt32.ofNat (NSEC_PER_SEC - 1) } do
    throw (IO.userError "Timespec.ofNanosNat? MAX_TIMESPEC_NANOS failed")
  unless (Timespec.ofNanosNat? (MAX_TIMESPEC_NANOS + 1)).isNone do
    throw (IO.userError "Timespec.ofNanosNat? overflow did not return none")
  let negTs : Timespec := { sec := -1, nsec := 250 }
  unless negTs.toEpochNanos == -999999750 do
    throw (IO.userError s!"Timespec.toEpochNanos mismatch: {negTs.toEpochNanos}")

private def runSteps (seedVal : UInt64) (randSteps : Nat) (includeCorpus : Bool)
    (requireFullCov : Bool) : IO Unit := do
  let t0 ← IO.monoMsNow
  let mut rng := Rng.seed seedVal
  let mut cov := CoverageTracker.empty
  let mut globalSt : TimeRandState := {}
  let mut executed : Nat := 0
  let mut episodes : Nat := 0

  let runEpisode (initSt : TimeRandState) (entries : Array ReplayAction) (covIn : CoverageTracker) :
      IO (TimeRandState × CoverageTracker × Nat) := do
    let mut st := initSt
    let mut c := covIn
    let mut trace : Array ReplayAction := #[]
    for entry in entries do
      let act ← resolveReplayAction entry
      trace := trace.push entry
      let out ← execAction act
      c ← recordOutcome c act out
      match allowedStep st act.toReq out with
      | some st' => st := st'
      | none =>
        let tag := mkMismatchTag act.toReq out
        let shrunk ← shrinkReplayTrace
          (fun cand => return (← checkReplayTrace initSt cand) == some tag) trace
        throw (IO.userError
          s!"TIMERAND_MODEL_VIOLATION seed={seedVal} req={repr act.toReq} out={repr out} state={repr st} shrunk={repr shrunk}")
    return (st, c, entries.size)

  if includeCorpus then
    checkTimespecHelpers
    let (st', c', n) ← runEpisode globalSt smokeCorpus cov
    globalSt := st'
    cov := c'
    executed := executed + n
    episodes := episodes + 1

  let mut rem := randSteps
  while rem > 0 do
    let batch := min rem episodeLen
    let epInit := globalSt
    let mut st := epInit
    let mut lastMono? : Option Timespec := none
    let mut lastReal? : Option Timespec := none
    let mut epTrace : Array ReplayAction := Array.mkEmpty batch
    for _ in [:batch] do
      let (entry, r') := genAction rng lastMono? lastReal?
      rng := r'
      epTrace := epTrace.push entry
      let out ← execAction entry.act
      cov ← recordOutcome cov entry.act out
      match entry.act, out with
      | .clock_gettime .monotonic, .timespec ts => lastMono? := some ts
      | .clock_gettime .realtime, .timespec ts => lastReal? := some ts
      | _, _ => pure ()
      match allowedStep st entry.act.toReq out with
      | some st' => st := st'
      | none =>
        let tag := mkMismatchTag entry.act.toReq out
        let shrunk ← shrinkReplayTrace
          (fun cand => return (← checkReplayTrace epInit cand) == some tag) epTrace
        throw (IO.userError
          s!"TIMERAND_MODEL_VIOLATION seed={seedVal} step={executed} req={repr entry.act.toReq} out={repr out} state={repr st} shrunk={repr shrunk}")
      executed := executed + 1
    globalSt := st
    rem := rem - batch
    episodes := episodes + 1

  recordSuiteSteps executed
  if requireFullCov then
    assertCoverage "timerand" cov requiredBuckets
  else
    let missing := checkCoverage cov requiredBuckets
    recordSuiteBuckets (requiredBuckets.size - missing.size) requiredBuckets.size
  let elapsedMs := max 1 ((← IO.monoMsNow) - t0)
  IO.println (cov.formatReport "timerand")
  IO.println s!"FUZZ_SUMMARY suite=timerand steps={executed} episodes={episodes} elapsed_ms={elapsedMs}"

private def runSelfTestShrink (seedVal : UInt64) : IO Unit := do
  let mut rng := Rng.seed (seedVal ^^^ 0x517cc1b727220a95)
  let mut trace1 : Array FuzzAction := Array.mkEmpty 12
  for _ in [:12] do
    let (entry, r') := genAction rng none none
    rng := r'
    trace1 := trace1.push entry.act
  let (badIdx, r1) := rng.nextNat trace1.size
  let (badTs, r2) := genInvalidTimespec r1
  trace1 := trace1.set! badIdx (.clock_nanosleep .monotonic true badTs)
  let isSingleFault (xs : Array FuzzAction) : IO Bool :=
    return xs.any fun
      | .clock_nanosleep _ true req _ _ => !req.isValid
      | _ => false
  let shrunk1 ← match ← verifyShrinker isSingleFault trace1 1 with
    | .ok s => pure s
    | .error msg => throw (IO.userError s!"TIMERAND_SHRINK_SINGLE_FAILED: {msg}")

  let markA : FuzzAction := .getrandom 0 { nonblock := true, insecure := true }
  let markB : FuzzAction := .getrandom 1 { random := true }
  let mut rng2 := r2
  let mut trace2 : Array FuzzAction := Array.mkEmpty 12
  for _ in [:12] do
    let (entry, r') := genAction rng2 none none
    rng2 := r'
    let cleaned := if entry.act == markA || entry.act == markB then .clock_gettime .monotonic else entry.act
    trace2 := trace2.push cleaned
  let (idxA, rA) := rng2.nextNat 6
  let (idxBOff, _) := rA.nextNat 6
  trace2 := (trace2.set! idxA markA).set! (6 + idxBOff) markB
  let isPairFault (xs : Array FuzzAction) : IO Bool := do
    let mut sawA := false
    for x in xs do
      if x == markA then sawA := true
      else if x == markB && sawA then return true
    return false
  let shrunk2 ← match ← verifyShrinker isPairFault trace2 2 with
    | .ok s => pure s
    | .error msg => throw (IO.userError s!"TIMERAND_SHRINK_PAIR_FAILED: {msg}")

  let realTrace : Array ReplayAction := #[
    { act := .clock_gettime .monotonic },
    { act := .clock_nanosleep .monotonic true { sec := 0, nsec := 1000 }, abstimeOffsetNs? := some 1000 },
    { act := .clock_gettime .realtime },
    { act := .clock_nanosleep .monotonic false { sec := -1, nsec := 0 } },
    { act := .getrandom 16 { nonblock := true } },
    { act := .getrandom 1024 { random := true } 100 true },
    { act := .clock_gettime .monotonic }
  ]
  if let some bad ← checkReplayTrace {} realTrace then
    throw (IO.userError s!"TIMERAND_SHRINK_REAL_MODEL_FAILED: {repr bad}")
  let target : MismatchTag := .getrandom none
  let evalInjected (cand : Array ReplayAction) : IO Bool := do
    if let some tag ← checkReplayTrace {} cand then
      return tag == target
    for entry in cand do
      let act ← resolveReplayAction entry
      let out ← execAction act
      match act, out with
      | .getrandom len _ _ _, .bytes _ =>
        if len > 200 then return true
      | _, _ => pure ()
    return false
  let shrunkReal ← shrinkReplayTrace evalInjected realTrace
  let payloadOk := match shrunkReal.toList with
    | [{ act := .getrandom 256 flags 0 false, abstimeOffsetNs? := none }] =>
      !flags.nonblock && !flags.random && !flags.insecure
    | _ => false
  unless payloadOk do
    throw (IO.userError s!"TIMERAND_SHRINK_PAYLOAD_FAILED: got {repr shrunkReal}")
  let sleepGuardTrace : Array ReplayAction := #[
    { act := .clock_nanosleep .monotonic false ktimeMaxTs 100 false },
    { act := .clock_nanosleep .monotonic false { sec := Int64.maxValue, nsec := 1500000000 } }
  ]
  let shrunkGuard ← shrinkReplayTrace (fun cand => do
    if let some bad ← checkReplayTrace {} cand then
      throw (IO.userError s!"TIMERAND_SHRINK_SLEEP_GUARD_MODEL_FAILED: {repr bad}")
    return cand == sleepGuardTrace) sleepGuardTrace
  unless shrunkGuard == sleepGuardTrace do
    throw (IO.userError s!"TIMERAND_SHRINK_SLEEP_GUARD_FAILED: got {repr shrunkGuard}")
  IO.println s!"SELF_TEST_SHRINK suite=timerand shrunk1={shrunk1.size} shrunk2={shrunk2.size} real_payload={shrunkReal.size}"

/-- Differential fuzz suite for `LeanSwe.LinuxSyscall.TimeRand`. -/
def suite : FuzzSuite := {
  name := "timerand"
  description := "Real-OS differential fuzzer for LinuxSyscall.TimeRand (clock_gettime, clock_nanosleep, getrandom)"
  runSmoke := fun cfg => runSteps cfg.seed (min cfg.steps 400) true true
  runFuzz := fun cfg => runSteps cfg.seed cfg.steps false (cfg.steps ≥ 1000)
  selfTestShrink := runSelfTestShrink
}

end Fuzz.LinuxSyscall.TimeRand
