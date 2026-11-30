namespace LeanSwe.LinuxSyscall.TimeRand

/-- Nanoseconds per whole second (`1_000_000_000`, `NSEC_PER_SEC`). -/
def NSEC_PER_SEC : Nat := 1000000000

/-- Maximum signed 64-bit seconds value (`Int64.max = 2^63 - 1`). -/
def MAX_TIMESPEC_SEC : Nat := 9223372036854775807

/-- Maximum non-negative nanosecond total representable in a normalized `Timespec`. -/
def MAX_TIMESPEC_NANOS : Nat := MAX_TIMESPEC_SEC * NSEC_PER_SEC + (NSEC_PER_SEC - 1)

/-- Portable Linux clock identifier translated via `<time.h>` (`CLOCK_REALTIME`, `CLOCK_MONOTONIC`). -/
inductive ClockId where
  /-- System-wide UTC wall-clock time (`CLOCK_REALTIME`). -/
  | realtime
  /-- Monotonic non-decreasing clock since an unspecified boot epoch (`CLOCK_MONOTONIC`). -/
  | monotonic
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Portable Linux `struct timespec` representation (`tv_sec` in seconds, `tv_nsec` in nanoseconds). -/
structure Timespec where
  /-- Whole seconds (`tv_sec`). Non-negative for `clock_nanosleep` requests and `CLOCK_MONOTONIC` readings. -/
  sec : Int64 := 0
  /-- Nanosecond offset (`tv_nsec`). Normalized readings and valid requests satisfy `nsec < 1_000_000_000`. -/
  nsec : UInt32 := 0
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Convert a non-negative `Timespec` (`0 ≤ sec`) to total nanoseconds as `Nat`. -/
def Timespec.toNanosNat (ts : Timespec) : Nat :=
  ts.sec.toInt.toNat * NSEC_PER_SEC + ts.nsec.toNat

/-- Convert any `Timespec` (including negative `sec` before the Unix epoch) to signed nanoseconds `sec * 10^9 + nsec`. -/
def Timespec.toEpochNanos (ts : Timespec) : Int :=
  ts.sec.toInt * Int.ofNat NSEC_PER_SEC + Int.ofNat ts.nsec.toNat

/-- Construct a normalized non-negative `Timespec` from total nanoseconds `ns`, returning `none` if `ns > MAX_TIMESPEC_NANOS`. -/
def Timespec.ofNanosNat? (ns : Nat) : Option Timespec :=
  if Nat.ble ns MAX_TIMESPEC_NANOS then
    let sNat := ns / NSEC_PER_SEC
    let nsRem := ns % NSEC_PER_SEC
    some { sec := Int64.ofInt (Int.ofNat sNat), nsec := UInt32.ofNat nsRem }
  else
    none

/-- Portable symbolic flags for Linux `getrandom(2)` translated via `<sys/random.h>`. -/
structure GrndFlags where
  /-- Return `EAGAIN` instead of blocking before kernel CRNG initialization (`GRND_NONBLOCK`). -/
  nonblock : Bool := false
  /-- Legacy `/dev/random` flag (`GRND_RANDOM`; rejected with `EINVAL` when combined with `insecure`). -/
  random : Bool := false
  /-- Return best-effort bytes even before CRNG initialization (`GRND_INSECURE`; ignores `nonblock`, mutually exclusive with `random`). -/
  insecure : Bool := false
  deriving Repr, DecidableEq, BEq, Inhabited

end LeanSwe.LinuxSyscall.TimeRand
