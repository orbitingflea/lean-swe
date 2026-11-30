import LeanSwe.LinuxSyscall.Common.Types
import LeanSwe.LinuxSyscall.TimeRand.Types

namespace LeanSwe.LinuxSyscall.TimeRand

open LeanSwe.LinuxSyscall

local instance : Repr ByteArray where
  reprPrec b _ := s!"ByteArray(len={b.size})"

/-- Maximum `getrandom(2)` length (`256` bytes) guaranteed to return exact `len` without signal interruption after CRNG initialization. -/
def GETRANDOM_EXACT_MAX : Nat := 256

/-- Return `true` iff `ts` satisfies Linux `timespec64_valid` (`0 ≤ tv_sec` and `tv_nsec < 1_000_000_000`). -/
def Timespec.isValid (ts : Timespec) : Bool :=
  decide (0 ≤ ts.sec.toInt) && ts.nsec.toNat < NSEC_PER_SEC

/-- Return `true` iff `ts.nsec < 1_000_000_000` (normalized `CLOCK_REALTIME` reading, including pre-1970 negative `sec`). -/
def Timespec.hasValidNsec (ts : Timespec) : Bool :=
  ts.nsec.toNat < NSEC_PER_SEC

/-- Return `true` iff Linux `getrandom(2)` rejects `f` with `EINVAL` (`GRND_RANDOM | GRND_INSECURE`). -/
def GrndFlags.isInvalid (f : GrndFlags) : Bool :=
  f.random && f.insecure

/-- One callable operation in `LeanSwe.LinuxSyscall.TimeRand`. -/
inductive TimeRandReq where
  /-- `clock_gettime clk`. -/
  | clock_gettime (clk : ClockId)
  /-- `clock_nanosleep clk abstime req`. -/
  | clock_nanosleep (clk : ClockId) (abstime : Bool) (req : Timespec)
  /-- `getrandom len flags`. -/
  | getrandom (len : UInt32) (flags : GrndFlags)
  deriving Repr, BEq

/-- Decoded return value observed from a `LeanSwe.LinuxSyscall.TimeRand` call. -/
inductive TimeRandOutcome where
  /-- Succeeded returning `Unit` (`clock_nanosleep`). -/
  | unit
  /-- Succeeded returning a `Timespec` (`clock_gettime`). -/
  | timespec (ts : Timespec)
  /-- Succeeded returning a `ByteArray` (`getrandom`). -/
  | bytes (data : ByteArray)
  /-- Failed with Linux `Errno`. -/
  | err (errno : Errno)
  deriving Repr, BEq

/-- Logical world state for `LeanSwe.LinuxSyscall.TimeRand`. -/
structure TimeRandState where
  /-- Lower bound on `CLOCK_MONOTONIC` in nanoseconds; non-decreasing across reads, completed monotonic `TIMER_ABSTIME` sleeps, and completed relative sleeps. -/
  monoLowerBoundNs : Nat := 0
  /-- Latches permanently to `true` after any non-`insecure` `getrandom` succeeds, forbidding later `EAGAIN`. -/
  crngReady : Bool := false
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Return `true` iff `gotLen` is a legal Linux `getrandom(2)` byte count for requested `len`. -/
def validGetrandomResultLen (len : UInt32) (gotLen : Nat) : Bool :=
  let n := len.toNat
  if n == 0 then
    gotLen == 0
  else if n ≤ GETRANDOM_EXACT_MAX then
    gotLen == n
  else
    1 ≤ gotLen && gotLen ≤ n

/-- Logical step relation for all three exposed `TimeRand` syscalls (`some s'` iff `out` is allowed from `s`).
Leaves wall-clock jumps, scheduling latency, and exact entropy bytes unconstrained. -/
def allowedStep (s : TimeRandState) (req : TimeRandReq) (out : TimeRandOutcome) :
    Option TimeRandState :=
  match req with
  | .clock_gettime .realtime =>
    match out with
    | .timespec ts => if ts.hasValidNsec then some s else none
    | _ => none
  | .clock_gettime .monotonic =>
    match out with
    | .timespec ts =>
      if ts.isValid && min s.monoLowerBoundNs MAX_TIMESPEC_NANOS ≤ ts.toNanosNat then
        some { s with monoLowerBoundNs := max s.monoLowerBoundNs ts.toNanosNat }
      else
        none
    | _ => none
  | .clock_nanosleep clk abstime reqTs =>
    if !reqTs.isValid then
      match out with
      | .err e => if e == Errno.EINVAL then some s else none
      | _ => none
    else
      match out with
      | .unit =>
        let reqNs := reqTs.toNanosNat
        match clk, abstime with
        | .realtime, true => some s
        | .monotonic, true =>
          some { s with monoLowerBoundNs := max s.monoLowerBoundNs reqNs }
        | _, false =>
          let nextMono := max s.monoLowerBoundNs (min MAX_TIMESPEC_NANOS (s.monoLowerBoundNs + reqNs))
          some { s with monoLowerBoundNs := nextMono }
      | .err e => if e == Errno.EINTR then some s else none
      | _ => none
  | .getrandom len flags =>
    if flags.isInvalid then
      match out with
      | .err e => if e == Errno.EINVAL then some s else none
      | _ => none
    else
      match out with
      | .bytes got =>
        if validGetrandomResultLen len got.size then
          some { s with crngReady := s.crngReady || !flags.insecure }
        else
          none
      | .err e =>
        let allowEagain := !s.crngReady && flags.nonblock && !flags.insecure && e == Errno.EAGAIN
        let allowEintr :=
          ((!s.crngReady && !flags.nonblock && !flags.insecure) ||
            len.toNat > GETRANDOM_EXACT_MAX) &&
          e == Errno.EINTR
        if allowEagain || allowEintr then some s else none
      | _ => none

/-- Encode a `clock_gettime` return value as a `TimeRandOutcome`. -/
def outcomeOfTimespec : Except Errno Timespec → TimeRandOutcome
  | .ok ts => .timespec ts
  | .error e => .err e

/-- Encode a `clock_nanosleep` return value as a `TimeRandOutcome`. -/
def outcomeOfUnit : Except Errno Unit → TimeRandOutcome
  | .ok () => .unit
  | .error e => .err e

/-- Encode a `getrandom` return value as a `TimeRandOutcome`. -/
def outcomeOfBytes : Except Errno ByteArray → TimeRandOutcome
  | .ok bs => .bytes bs
  | .error e => .err e

end LeanSwe.LinuxSyscall.TimeRand
