import LeanSwe.Io.SlotPool.Impl
import LeanSwe.Io.SlotPool.Types

/-!
Exclusive cross-process slot leasing backed by non-blocking BSD `flock(2)` locks under a canonical
absolute Linux byte path.

`PoolConfig.poolDir` must be a canonical absolute byte path: non-empty, starting with `'/'`, shorter
than `4096` bytes, free of NUL bytes, and either `"/"` or free of trailing `'/'`, `"//"`, `"."`,
`".."`, and segments longer than `255` bytes. Configuration also requires
`1 <= totalSlots < UInt64.size` and `1 <= pollIntervalMs`. `withSlot` validates configuration before
invoking any syscall (and the C boundary enforces the same invariants), returning
`.error .invalidInput` with the filesystem unchanged when invalid. Both `pollIntervalMs` and
`WaitPolicy.waitUpTo` `timeoutMs` saturate to `UInt64.size - 1` milliseconds at the C boundary;
computed monotonic wake targets and deadlines saturate at `INT64_MAX` seconds plus `999_999_999`
nanoseconds and remain subject to Linux `ktime_t` nanosecond saturation in `clock_nanosleep(2)` with
`TIMER_ABSTIME`.

Acquisition opens `poolDir` with `O_PATH | O_DIRECTORY | O_CLOEXEC`. A symbolic link to an existing
directory is followed, a symbolic link to a non-directory fails with `.error .notDir`, a symbolic
link loop fails with `.error .symlinkLoop`, and a dangling symbolic link fails with
`.error .notFound` after `mkdir(2)` ignores `EEXIST` on the link entry and reopening still yields
`ENOENT`. Only when the initial open fails with `ENOENT` are missing path components created
top-down via `mkdir(2)` (retrying `EINTR`) with mode `0777`, yielding `0777 & ~umask` plus any
parent setgid bit (`0o2000`) inherited by Linux directory creation, ignoring `EEXIST`. Partial
intermediate directories created before a `mkdir(2)` failure remain on disk.

Each scan visits slot indices `0 .. totalSlots - 1` in ascending order and first calls `openat(2)`
on `slot-<i>.lock` with `O_RDWR | O_CREAT | O_EXCL | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC | O_NOCTTY`
and mode `0666` (masked by `umask`). On `EEXIST`, it probes the entry via
`O_PATH | O_NOFOLLOW | O_CLOEXEC` and `fstat(2)`, returning `.error .invalidInput` uniformly for any
non-regular entry (directories, symbolic links, FIFOs, Unix domain sockets, and device nodes)
without calling `open(2)` on device nodes. Regular probed entries are reopened via
`/proc/self/fd/<fd>` (assuming mounted `/proc`) with `O_RDWR | O_NONBLOCK | O_CLOEXEC | O_NOCTTY` and
checked with `fstat(2)` to remain regular with matching `(st_dev, st_ino)` (`ELOOP`, `EISDIR`,
`ENXIO`, or `ENODEV` during reopen also yields `.error .invalidInput`). Acquisition then invokes
`flock(fd, LOCK_EX | LOCK_NB)` and re-checks `(st_dev, st_ino)` via `fstatat(2)` with
`AT_SYMLINK_NOFOLLOW`. Transient `ENOENT` or `(st_dev, st_ino)` mismatches are retried up to `4`
times per slot within a scan pass; exhausting those `4` race retries marks only that slot busy for
the current scan pass, so `withSlot` returns `.ok .noSlot` only when every slot is busy or
retry-exhausted across the pass (and, for `waitUpTo`, the deadline has elapsed). Read-only or
unwritable foreign-owned slot files (as well as parent-directory creation or sticky-directory
restrictions producing `EACCES` or `EPERM`) fail with `.error .permissionDenied`.

Because each acquisition creates a distinct open file description, mutual exclusion applies both
across processes and across nested `withSlot` calls in the same process. Waiting blocks the calling
OS thread synchronously, and a nested blocking acquisition self-deadlocks (for `waitForever`, or
until expiry for `waitUpTo`) when the caller already holds all `totalSlots`. Uncoordinated callers
sharing `poolDir` with differing `totalSlots` compete on the overlapping prefix
`0 .. min(n1, n2) - 1` while callers with a larger count may concurrently lease higher indices.

Lock files `slot-<i>.lock` are intentionally retained after release so inode identity stays stable
across leases. `withSlot` closes the acquired file descriptor once in its `finally` block (ignoring
`close(2)` errors and without retrying `EINTR`) and rethrows any `IO.Error` raised by `action`.
`O_CLOEXEC` closes the descriptor on `execve(2)` only; a forked child that does not `execve(2)`
retains the open file description and holds the lock until every descriptor referring to it closes
(including automatic release by the kernel on process exit or `SIGKILL`). Files outside `poolDir`
(other than newly created missing ancestor directories along `poolDir`) are never touched.

`WaitPolicy.noWait` runs a single scan pass and returns `.ok .noSlot` if every slot is busy.
`WaitPolicy.waitUpTo timeoutMs` reads `CLOCK_MONOTONIC` after opening `poolDir`, executes at least
one full scan pass (including when `timeoutMs = 0`), checks the deadline only between full scan
passes, and sleeps via `clock_nanosleep(CLOCK_MONOTONIC, TIMER_ABSTIME, ...)` (retrying `EINTR`)
until the earlier of `now + pollIntervalMs` and `deadline`. `WaitPolicy.waitForever` repeats full
scans separated by monotonic `TIMER_ABSTIME` sleeps of `pollIntervalMs` until a slot is leased.

Error mapping converts `ENOENT` to `.notFound`, `ENOTDIR` to `.notDir`, `EACCES` and `EPERM` to
`.permissionDenied`, `ELOOP` to `.symlinkLoop`, `EOPNOTSUPP`, `ENOLCK`, and `ENOSYS` to
`.unsupported`, and `EINVAL`, `ENAMETOOLONG`, and non-regular slot entries to `.invalidInput`. All
other kernel and host errors (including `EMFILE`, `ENFILE`, `ENOMEM`, `EROFS`, `EIO`, unmounted
`/proc`, and clock or sleep failures) throw `IO.Error`.

Out of scope: concurrent removal or replacement of `poolDir` itself, external actors unlinking or
replacing `slot-<i>.lock` files (beyond the bounded per-pass inode retry), filesystems lacking local
BSD `flock(2)` semantics, POSIX ACLs, SELinux or LSM policies, and non-Linux hosts.
-/

namespace LeanSwe.Io.SlotPool

private structure SlotLease where
  fd : UInt32

@[extern "leanswe_slotpool_acquire"]
private opaque rawAcquire
    (poolDir : @& ByteArray)
    (totalSlots : UInt64)
    (pollMs : UInt64)
    (modeTag : UInt8)
    (timeoutMs : UInt64) : IO (Except SlotPoolError (Option (Nat × SlotLease)))

@[extern "leanswe_slotpool_release"]
private opaque rawRelease (lease : SlotLease) : IO Unit

/-- Validate `cfg`, acquire an exclusive slot lease according to `policy`, invoke `action` with the
leased slot index, close the acquired descriptor once in `finally`, and rethrow any `IO.Error` from
`action`. -/
def withSlot {α : Type} (cfg : PoolConfig) (policy : WaitPolicy) (action : Nat → IO α) :
    IO (Except SlotPoolError (LeaseOutcome α)) := do
  if !Impl.validPoolConfig cfg then
    return .error .invalidInput
  match ← rawAcquire cfg.poolDir (Impl.toU64 cfg.totalSlots) (Impl.toU64 cfg.pollIntervalMs)
      (Impl.policyTag policy) (Impl.policyTimeoutU64 policy) with
  | .error e => pure (.error e)
  | .ok none => pure (.ok .noSlot)
  | .ok (some (slotIdx, lease)) =>
    try
      pure (.ok (.leased slotIdx (← action slotIdx)))
    finally
      rawRelease lease

end LeanSwe.Io.SlotPool
