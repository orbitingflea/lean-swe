/-!
Linux wall-clock, monotonic-clock, and sleep bindings (`CLOCK_REALTIME`, `CLOCK_MONOTONIC`).
Assumes a healthy kernel with monotonic uptime below `2^62` ns (~146 years); `nowWall` and
`nowMono` abort via `lean_internal_panic` only on impossible fatal `clock_gettime` failures.
-/

namespace LeanSwe.Io.Clock

@[extern "leanswe_clock_now"]
private opaque rawNow (mono : Bool) : BaseIO Int

@[extern "leanswe_clock_sleep"]
private opaque rawSleep (nanos : UInt64) : IO Unit

/-- Read current Unix wall-clock time as signed nanoseconds since `1970-01-01T00:00:00Z`. -/
def nowWall : BaseIO Int := rawNow false

/-- Read monotonic time as non-negative nanoseconds since an unspecified epoch. -/
def nowMono : BaseIO Nat := Int.toNat <$> rawNow true

/--
Suspend the calling thread for at least `nanos` nanoseconds using an absolute `CLOCK_MONOTONIC`
deadline (retrying on `EINTR`). Rejects `nanos >= 2^62` with `EINVAL`.
-/
def sleep (nanos : UInt64) : IO Unit := rawSleep nanos

end LeanSwe.Io.Clock
