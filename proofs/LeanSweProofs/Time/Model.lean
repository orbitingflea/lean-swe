import LeanSwe.Time.Types

/-!
# Stateful Behavior Model for `LeanSwe.Time`

## Plain-English Summary
- **Abstract state (`TimeModelState`):** tracks `wallNanos : Int` (UTC wall-clock
  nanoseconds since the Unix epoch) and `monoNanos : Nat` (monotonic clock reading in
  nanoseconds). `pkgWf` requires both readings to stay within signed 64-bit nanosecond
  bounds (`minTimestampNanos ≤ wallNanos ≤ maxTimestampNanos` and
  `monoNanos ≤ maxMonoNanos`).
- **`TimeOpsM` transition rules (`allowedTimeOpsStep`):** `nowTimestamp` and
  `monoNanosNow` advance both clocks non-decreasingly within valid 64-bit bounds and
  return the post-step reading. `sleep ms` advances `monoNanos` by at least
  `ms * 1_000_000` nanoseconds (clamped at `maxMonoNanos`) while keeping `wallNanos`
  non-decreasing and bounded.
- **`TimeApiM` transition rules (`StepAction`, `allowedStepAction`, `allowedPkgStep`):**
  `nowTimestamp`, `monoNanosNow`, `sleepMs`, and `sleepDuration` enforce the same clock
  monotonicity and lower-bound guarantees (`sleepNanosLowerBound d` is `0` when `d ≤ 0`
  and `d.toNanoseconds.val.toNat` otherwise). `measure act` brackets `act` with
  monotonic clock reads `sBefore` and `s'` and returns `elapsed` satisfying
  `elapsed.toNanoseconds.val = Int.ofNat (s'.monoNanos - sBefore.monoNanos)`
  (monotonic progression ensures `sBefore.monoNanos ≤ s'.monoNanos`).
- **Pure operations:** `elapsedDuration`, `deadlineNanos`, `isMonoExpired`,
  `formatUtcIso8601`, `parseUtcIso8601`, `formatUtcCompact`, `formatUtcDate`,
  `parseUtcDate`, `utcDateOfTimestamp`, and `timestampOfUtcDate` are specified directly
  in `LeanSweProofs.Time.Properties`, `LeanSweProofs.Time.Proofs`, and
  `harness/UnitTests/Time.lean` rather than duplicated here.
-/

namespace LeanSwe.Time.Model

/-- Non-negative nanosecond lower bound required for sleeping duration `d` (`0` when `d ≤ 0`). -/
def sleepNanosLowerBound (d : Std.Time.Duration) : Nat :=
  if d.toNanoseconds.val ≤ 0 then 0 else d.toNanoseconds.val.toNat

/-- Minimum representable signed 64-bit UTC epoch timestamp in nanoseconds (`-2^63 * 10^9`). -/
def minTimestampNanos : Int := -9223372036854775808000000000

/-- Maximum representable signed 64-bit UTC epoch timestamp in nanoseconds (`(2^63 - 1) * 10^9 + 999_999_999`). -/
def maxTimestampNanos : Int := 9223372036854775807999999999

/-- Return `true` iff `ns` lies within valid signed 64-bit UTC nanosecond timestamp bounds. -/
def isValidTimestampNanos (ns : Int) : Bool :=
  decide (minTimestampNanos ≤ ns ∧ ns ≤ maxTimestampNanos)

/-- Maximum representable signed 64-bit monotonic clock reading in nanoseconds (`(2^63 - 1) * 10^9 + 999_999_999`). -/
def maxMonoNanos : Nat := 9223372036854775807999999999

/-- Return `true` iff `ns` lies within valid signed 64-bit monotonic nanosecond bounds. -/
def isValidMonoNanos (ns : Nat) : Bool :=
  decide (ns ≤ maxMonoNanos)

/-- Caller-facing abstract clock state for `LeanSwe.Time`. -/
structure TimeModelState where
  /-- Abstract UTC wall-clock reading in nanoseconds since the Unix epoch. -/
  wallNanos : Int := 0
  /-- Abstract monotonic clock reading in nanoseconds. -/
  monoNanos : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Well-formedness guard on `TimeModelState`: `wallNanos` and `monoNanos` lie within valid 64-bit bounds. -/
def pkgWf (s : TimeModelState) : Bool :=
  isValidTimestampNanos s.wallNanos && isValidMonoNanos s.monoNanos

/-- Single-step request sum covering all `TimeOpsM` operations. -/
inductive TimeOpsStepReq where
  /-- Read UTC wall-clock timestamp (`TimeOpsM.nowTimestamp`). -/
  | nowTimestamp
  /-- Read monotonic clock in nanoseconds (`TimeOpsM.monoNanosNow`). -/
  | monoNanosNow
  /-- Sleep `ms` milliseconds (`TimeOpsM.sleep`). -/
  | sleep (ms : UInt32)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Single-step output sum for `TimeOpsStepReq`. -/
inductive TimeOpsStepOut where
  /-- Timestamp returned by `TimeOpsM.nowTimestamp`. -/
  | nowTimestamp (ts : Std.Time.Timestamp)
  /-- Nanoseconds returned by `TimeOpsM.monoNanosNow`. -/
  | monoNanosNow (ns : Nat)
  /-- Unit outcome of `TimeOpsM.sleep`. -/
  | sleep
  deriving Repr, DecidableEq, Inhabited

/-- Execute one `TimeOpsStepReq` against an arbitrary `TimeOpsM (StateM W)`. -/
def execTimeOpsStep {W : Type} (ops : TimeOpsM (StateM W)) :
    TimeOpsStepReq → StateM W TimeOpsStepOut
  | .nowTimestamp => .nowTimestamp <$> ops.nowTimestamp
  | .monoNanosNow => .monoNanosNow <$> ops.monoNanosNow
  | .sleep ms => do ops.sleep ms; pure .sleep

/-- Allowed single-step relation for `TimeOpsM` over `TimeModelState`.
    Clock reads are non-decreasing (`t' ≥ t`) within valid 64-bit bounds,
    and `sleep ms` advances monotonic time by at least `ms` milliseconds,
    clamped at `maxMonoNanos`. -/
def allowedTimeOpsStep (s : TimeModelState) (req : TimeOpsStepReq) (out : TimeOpsStepOut)
    (s' : TimeModelState) : Prop :=
  match req, out with
  | .nowTimestamp, .nowTimestamp ts =>
    s.wallNanos ≤ s'.wallNanos ∧
    isValidTimestampNanos s'.wallNanos = true ∧
    ts.toNanosecondsSinceUnixEpoch.val = s'.wallNanos ∧
    s.monoNanos ≤ s'.monoNanos ∧
    isValidMonoNanos s'.monoNanos = true
  | .monoNanosNow, .monoNanosNow ns =>
    s.monoNanos ≤ s'.monoNanos ∧
    isValidMonoNanos s'.monoNanos = true ∧
    ns = s'.monoNanos ∧
    s.wallNanos ≤ s'.wallNanos ∧
    isValidTimestampNanos s'.wallNanos = true
  | .sleep ms, .sleep =>
    min maxMonoNanos (s.monoNanos + ms.toNat * 1000000) ≤ s'.monoNanos ∧
    isValidMonoNanos s'.monoNanos = true ∧
    s.wallNanos ≤ s'.wallNanos ∧
    isValidTimestampNanos s'.wallNanos = true
  | _, _ => False

/-- Stateful action executed inside `TimeApiM.measure`, supporting pure returns,
    sleeps, clock reads, and sequential composition. -/
inductive StepAction where
  /-- Return `val` immediately without invoking any `Time` operation. -/
  | pureNat (val : Nat)
  /-- Sleep `ms` milliseconds via `api.sleepMs`, then return `val`. -/
  | sleepMsNat (ms val : Nat)
  /-- Sleep for duration `d` via `api.sleepDuration`, then return `val`. -/
  | sleepDurationNat (d : Std.Time.Duration) (val : Nat)
  /-- Read the monotonic clock via `api.monoNanosNow` and return the reading. -/
  | readMono
  /-- Read the UTC wall clock via `api.nowTimestamp`, then return `val`. -/
  | readWallNat (val : Nat)
  /-- Execute `first`, discard its result, and execute `second`. -/
  | seq (first second : StepAction)
  deriving Repr, DecidableEq, Inhabited

/-- Execute a stateful `StepAction` against an arbitrary `TimeApiM (StateM W)`. -/
def execStepAction {W : Type} (api : TimeApiM (StateM W)) : StepAction → StateM W Nat
  | .pureNat val => pure val
  | .sleepMsNat ms val => do api.sleepMs ms; pure val
  | .sleepDurationNat d val => do api.sleepDuration d; pure val
  | .readMono => api.monoNanosNow
  | .readWallNat val => do let _ ← api.nowTimestamp; pure val
  | .seq first second => do let _ ← execStepAction api first; execStepAction api second

/-- Allowed state-and-value relation for executing `act : StepAction` from `s` to `s'` returning `val`. -/
def allowedStepAction (s : TimeModelState) : StepAction → Nat → TimeModelState → Prop
  | .pureNat v, val, s' =>
    val = v ∧ s' = s
  | .sleepMsNat ms v, val, s' =>
    val = v ∧
    min maxMonoNanos (s.monoNanos + ms * 1000000) ≤ s'.monoNanos ∧
    isValidMonoNanos s'.monoNanos = true ∧
    s.wallNanos ≤ s'.wallNanos ∧
    isValidTimestampNanos s'.wallNanos = true
  | .sleepDurationNat d v, val, s' =>
    val = v ∧
    min maxMonoNanos (s.monoNanos + sleepNanosLowerBound d) ≤ s'.monoNanos ∧
    isValidMonoNanos s'.monoNanos = true ∧
    s.wallNanos ≤ s'.wallNanos ∧
    isValidTimestampNanos s'.wallNanos = true
  | .readMono, val, s' =>
    s.monoNanos ≤ s'.monoNanos ∧
    isValidMonoNanos s'.monoNanos = true ∧
    val = s'.monoNanos ∧
    s.wallNanos ≤ s'.wallNanos ∧
    isValidTimestampNanos s'.wallNanos = true
  | .readWallNat v, val, s' =>
    val = v ∧
    s.wallNanos ≤ s'.wallNanos ∧
    isValidTimestampNanos s'.wallNanos = true ∧
    s.monoNanos ≤ s'.monoNanos ∧
    isValidMonoNanos s'.monoNanos = true
  | .seq first second, val, s' =>
    ∃ (v1 : Nat) (sMid : TimeModelState),
      allowedStepAction s first v1 sMid ∧
      allowedStepAction sMid second val s'

/-- Public effectful request sum covering all 5 effectful `TimeApiM` operations. -/
inductive PkgStepReq where
  /-- Read UTC wall-clock timestamp (`TimeApiM.nowTimestamp`). -/
  | nowTimestamp
  /-- Read monotonic clock in nanoseconds (`TimeApiM.monoNanosNow`). -/
  | monoNanosNow
  /-- Sleep `ms` milliseconds (`TimeApiM.sleepMs`). -/
  | sleepMs (ms : Nat)
  /-- Sleep for duration `d` (`TimeApiM.sleepDuration`). -/
  | sleepDuration (d : Std.Time.Duration)
  /-- Measure elapsed monotonic duration while running `act` (`TimeApiM.measure`). -/
  | measure (act : StepAction)
  deriving Repr, DecidableEq, Inhabited

/-- Public effectful output sum for `PkgStepReq`. -/
inductive PkgStepOut where
  /-- Result of `TimeApiM.nowTimestamp`. -/
  | nowTimestamp (ts : Std.Time.Timestamp)
  /-- Result of `TimeApiM.monoNanosNow`. -/
  | monoNanosNow (ns : Nat)
  /-- Result of `TimeApiM.sleepMs` or `TimeApiM.sleepDuration`. -/
  | unit
  /-- Result of `TimeApiM.measure`. -/
  | measured (res : Nat × Std.Time.Duration)
  deriving Repr, DecidableEq, Inhabited

/-- Execute one `PkgStepReq` against an arbitrary `TimeApiM (StateM W)`. -/
def execPkgStep {W : Type} (api : TimeApiM (StateM W)) : PkgStepReq → StateM W PkgStepOut
  | .nowTimestamp => .nowTimestamp <$> api.nowTimestamp
  | .monoNanosNow => .monoNanosNow <$> api.monoNanosNow
  | .sleepMs ms => do api.sleepMs ms; pure .unit
  | .sleepDuration d => do api.sleepDuration d; pure .unit
  | .measure act => .measured <$> api.measure (execStepAction api act)

/-- Allowed single-step relation for `TimeApiM` over `TimeModelState`.
    Clock reads advance nondeterministically by `≥ 0` within valid 64-bit bounds;
    positive sleeps advance monotonic time by at least the requested duration,
    clamped at `maxMonoNanos`; `measure act` brackets `act` with monotonic clock
    reads and returns `elapsed` with exact nanosecond difference
    `s'.monoNanos - sBefore.monoNanos`. -/
def allowedPkgStep (s : TimeModelState) (req : PkgStepReq) (out : PkgStepOut)
    (s' : TimeModelState) : Prop :=
  match req, out with
  | .nowTimestamp, .nowTimestamp ts =>
    s.wallNanos ≤ s'.wallNanos ∧
    isValidTimestampNanos s'.wallNanos = true ∧
    ts.toNanosecondsSinceUnixEpoch.val = s'.wallNanos ∧
    s.monoNanos ≤ s'.monoNanos ∧
    isValidMonoNanos s'.monoNanos = true
  | .monoNanosNow, .monoNanosNow ns =>
    s.monoNanos ≤ s'.monoNanos ∧
    isValidMonoNanos s'.monoNanos = true ∧
    ns = s'.monoNanos ∧
    s.wallNanos ≤ s'.wallNanos ∧
    isValidTimestampNanos s'.wallNanos = true
  | .sleepMs ms, .unit =>
    min maxMonoNanos (s.monoNanos + ms * 1000000) ≤ s'.monoNanos ∧
    isValidMonoNanos s'.monoNanos = true ∧
    s.wallNanos ≤ s'.wallNanos ∧
    isValidTimestampNanos s'.wallNanos = true
  | .sleepDuration d, .unit =>
    min maxMonoNanos (s.monoNanos + sleepNanosLowerBound d) ≤ s'.monoNanos ∧
    isValidMonoNanos s'.monoNanos = true ∧
    s.wallNanos ≤ s'.wallNanos ∧
    isValidTimestampNanos s'.wallNanos = true
  | .measure act, .measured (val, elapsed) =>
    ∃ (sBefore sMid : TimeModelState),
      s.monoNanos ≤ sBefore.monoNanos ∧
      isValidMonoNanos sBefore.monoNanos = true ∧
      s.wallNanos ≤ sBefore.wallNanos ∧
      isValidTimestampNanos sBefore.wallNanos = true ∧
      allowedStepAction sBefore act val sMid ∧
      sMid.monoNanos ≤ s'.monoNanos ∧
      isValidMonoNanos s'.monoNanos = true ∧
      sMid.wallNanos ≤ s'.wallNanos ∧
      isValidTimestampNanos s'.wallNanos = true ∧
      elapsed.toNanoseconds.val = Int.ofNat (s'.monoNanos - sBefore.monoNanos)
  | _, _ => False

end LeanSwe.Time.Model
