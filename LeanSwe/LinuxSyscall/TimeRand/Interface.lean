import LeanSwe.LinuxSyscall.Common.Types
import LeanSwe.LinuxSyscall.TimeRand.Types

namespace LeanSwe.LinuxSyscall.TimeRand

open LeanSwe.LinuxSyscall

@[extern "leanswe_sys_clock_gettime"]
private opaque rawClockGettime : UInt32 → BaseIO (Except Errno (Int64 × UInt32))

@[extern "leanswe_sys_clock_nanosleep"]
private opaque rawClockNanosleep : UInt32 → UInt8 → Int64 → UInt32 → BaseIO (Except Errno Unit)

@[extern "leanswe_sys_getrandom"]
private opaque rawGetrandom : UInt32 → UInt32 → BaseIO (Except Errno ByteArray)

private def clockIdToRaw : ClockId → UInt32
  | .realtime => 0
  | .monotonic => 1

private def grndFlagsToBits (f : GrndFlags) : UInt32 :=
  let bit (b : Bool) (shift : UInt32) : UInt32 := if b then (1 <<< shift) else 0
  bit f.nonblock 0 ||| bit f.random 1 ||| bit f.insecure 2

/-- Read `clk` (`CLOCK_REALTIME` or `CLOCK_MONOTONIC`) via Linux `clock_gettime(2)`. -/
def clock_gettime (clk : ClockId) : IO (Except Errno Timespec) := do
  match ← rawClockGettime (clockIdToRaw clk) with
  | .ok (sec, nsec) => return .ok { sec, nsec }
  | .error e => return .error e

/-- Sleep on `clk` for relative duration `req` (`abstime = false`) or until `TIMER_ABSTIME` deadline `req` (`abstime = true`) via Linux `clock_nanosleep(2)` without retrying `EINTR`. -/
def clock_nanosleep (clk : ClockId) (abstime : Bool) (req : Timespec) :
    IO (Except Errno Unit) :=
  rawClockNanosleep (clockIdToRaw clk) (if abstime then 1 else 0) req.sec req.nsec

/-- Read up to `len` random bytes via Linux `getrandom(2)` (exact `len` bytes when `len ≤ 256` and `0` bytes when `len = 0`). -/
def getrandom (len : UInt32) (flags : GrndFlags := {}) : IO (Except Errno ByteArray) :=
  rawGetrandom len (grndFlagsToBits flags)

end LeanSwe.LinuxSyscall.TimeRand
