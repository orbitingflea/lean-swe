import LeanSwe.Io.Process.Types

/-!
Core one-shot Linux direct child process execution via `fork(2)` and `execve(2)`.

Path arguments (`program` and `cwd = some p`) must be canonical absolute raw byte paths: non-empty,
starting with `'/'`, shorter than `4096` bytes, free of NUL bytes, and either `"/"` or with no
trailing `'/'`, no `"//"`, no `"."` or `".."` segment, and every segment between `1` and `255`
bytes. When `cwd = none`, the child inherits the parent working directory without calling
`chdir(2)`. When `cwd = some p`, the child calls `chdir(p)` before `execve(2)`.

`argv[0]` is `program` and `args` populates `argv[1..]`; no argument element may contain a NUL byte
(empty elements are allowed). When `env = some pairs`, each `(k, v)` requires `!k.isEmpty`, no NUL
or `'='` (`0x3d`) byte in `k`, and no NUL byte in `v` (duplicate keys are preserved in order). When
`env = none`, the child inherits parent `environ` entries containing `'='` at index `>= 1`,
skipping malformed entries. Precondition: no concurrent in-process `environ` mutation or mutation of
the caller's own process group (`setpgid(2)` or `setsid(2)` in-process, or pre-exec parent
`setpgid(2)`) during `run`.

`fork(2)` and `execve(2)` preserve the calling thread's signal mask and `SIG_IGN` dispositions
(including the Lean runtime's startup `SIGPIPE = SIG_IGN`); caught handlers reset to `SIG_DFL`. When
`stdin` is non-empty, `run` blocks `SIGPIPE` in the parent while writing, restores the caller's
signal mask on return, and leaves signal dispositions unchanged. On `EPIPE`, `run` drains any
generated `SIGPIPE` via `sigtimedwait(2)` unless `SIGPIPE` was already blocked and reported pending
by `sigpending(2)`. Because `sigpending(2)` returns the union of thread-directed and
process-directed pending signals on Linux, a caller that clears `SIG_IGN`, blocks `SIGPIPE`, and
already has a process-directed `SIGPIPE` pending skips draining and can retain an extra
thread-directed `SIGPIPE` queued on `EPIPE`. A pre-existing thread-directed `SIGPIPE` coalesces.

Invalid specification fields return `.error .invalidInput` before any allocation or syscall,
leaving world state unchanged. Post-validation errors map as follows: `E2BIG` and post-symlink
`ENAMETOOLONG` to `.invalidInput`; `ENOENT` to `.notFound`; `EACCES` (and `EISDIR` on `execve(2)`)
to `.permissionDenied`; `ENOTDIR` to `.notDir`; `ENOEXEC`, corrupt-ELF `EINVAL`, and `ELIBBAD` on
`execve(2)` to `.notExecutable`; `ELOOP` to `.symlinkLoop`. On Linux `4.13+` with downward-growing
stacks (`x86_64` and `aarch64`, 4-byte or 8-byte pointers, excluding `CONFIG_STACK_GROWSUP`) and
`PAGE_SIZE` in `{4096, 16384, 65536}`, pre-exec argument and environment copying does not fail
with `E2BIG` for any valid `execve(2)` or `execveat(2)` path encoding when all three conditions
hold, where `effEnv` is the effective environment (`env = some pairs`, or filtered inherited
`environ` when `env = none`):
(1) every string including its NUL terminator (`program.size + 1`, each `a.size + 1`, and each
`k.size + v.size + 2`) is at most `32 * PAGE_SIZE` (`MAX_ARG_STRLEN`);
(2) `stackBytes + count * 8 + PAGE_SIZE <= argLimit`, where
`stackBytes = (program.size + 1) + sum(a.size + 1) + sum(k.size + v.size + 2) + 4128 + 64`
(`4128` bytes bounds any kernel filename string up to
`/proc/thread-self/fd/<INT_MAX>/<4095-byte-path>\0`, and `64` bytes covers initial stack slot and
alignment slack), `count = 1 + args.size + effEnv.size`, `PAGE_SIZE` absorbs page-rounded VMA
accounting on Linux `4.13` through `4.20`, and `argLimit` is `6291456` when the soft
`RLIMIT_STACK` limit `rlim_cur` is unlimited and `max(min(floor(rlim_cur / 4), 6291456), 131072)`
otherwise (integer floor division); and
(3) when `rlim_cur` is finite,
`stackBytes <= max(PAGE_SIZE, rlim_cur - (rlim_cur mod PAGE_SIZE))`, so the copy fits either in
the initial single stack page without expansion or in whole pages within `rlim_cur` (on
`4096`-byte pages with `rlim_cur < 8192`, fixed headroom exceeds one page, so this condition is
false). Pre-`4.13` kernels and `CONFIG_STACK_GROWSUP` are out of scope. Calls violating any
condition may either execute normally or return `.error .invalidInput`, leaving world state
unchanged. Below this bound, `run` can still return `.error .invalidInput` from loader-phase
`E2BIG` during interpreter rewriting for `#!` scripts or `binfmt_misc`.

When `timeoutMs = none`, `run` calls neither `clock_gettime(2)` nor `pidfd_open(2)` and waits
without a deadline. Invalid specifications return `.error .invalidInput` before any compile-time
`SYS_pidfd_open` check, clock read, allocation, or `fork(2)`, and never return `.timedOut`. When
`SYS_pidfd_open` is undefined at compile time, `timeoutMs = some _` throws `IO.Error` (`ENOSYS`)
immediately after validation without allocating or forking (`timeoutMs = none` remains supported on
Linux `4.13+`). When `timeoutMs = some ms` (including `some 0`) on Linux `5.3+`, `run` reads
`CLOCK_MONOTONIC` immediately before `fork(2)` (after pipe setup), computes `deadline = start + ms`
milliseconds (sums exceeding `INT64_MAX` seconds plus `999_999_999` nanoseconds never expire), and
opens a thread-group `pidfd` via `SYS_pidfd_open` immediately after `fork(2)`. When a pre-wait
check observes `now >= deadline`, `run` aborts without entering `ppoll(2)`. Completions whose
descriptors finish draining in a `ppoll(2)` iteration after crossing `deadline` return that
completed outcome.

Post-`fork` outcome precedence is:
(1) parent fatal host error (`IO.Error`: `pidfd_open(2)` including runtime `ENOSYS`,
`clock_gettime(2)`, `pthread_sigmask(3)`, `ppoll(2)`, pipe I/O, OOM, oversized error-pipe read, or
non-`POLLIN` `pidfd` revents);
(2) `waitpid(2)` error (`IO.Error`);
(3) non-empty pre-exec error-pipe payload already received before abort (mapped `ProcessError`, or
`IO.Error` on a truncated `1` to `7` byte read, child setup error, unknown stage, or unmapped
errno; any unread payload is discarded if the pre-wait deadline check triggers before `ppoll(2)`);
(4) `.error .outputTooLarge`;
(5) `.error .timedOut`;
(6) `.ok` exit or signal status (or `IO.Error` on an unexpected wait status).

When `maxOutputBytes = none`, captured `stdout` and `stderr` are unbounded. When
`maxOutputBytes = some cap` (including `some 0`), combined `stdout.size + stderr.size` is bounded
by `cap`. Pre-validation and pre-exec failures are unaffected and never return `.outputTooLarge`. If
reading from the child would exceed `cap`, `run` stops reading without buffering the excess bytes
and returns `.error .outputTooLarge` after abort cleanup (subject to the precedence above), and
external world state may have changed. Each child calls `setpgid(0, 0)` after `fork(2)` and before
`execve(2)` so it starts in its own process group (`PGID = pid`). When `run` aborts on
`.outputTooLarge`, `.timedOut`, or a post-`fork` parent fatal host error (`pidfd_open(2)` including
runtime `ENOSYS`, `clock_gettime(2)`, `pthread_sigmask(3)`, `ppoll(2)`, pipe reads or writes,
buffer allocation, oversized error-pipe reads, or non-`POLLIN` `pidfd` revents), `run` closes all
pipe descriptors and any open `pidfd`, sends `SIGKILL` to `pid` and then to `-pid` (when
`pid > 1`), waits for `pid` with `waitpid(2)`, and restores `SIGPIPE` state. Normal completion does
not call `kill(2)` even under `timeoutMs = some _`, nor do errors reached without such an abort
(pre-`fork` failures, `waitpid(2)` errors, and unexpected wait statuses). Pre-exec child error-pipe
reports (including truncated `1` to `7` byte reads) skip `kill(2)` only when no abort fired; if
error-pipe bytes were already read before `.outputTooLarge` or `.timedOut` (with no parent fatal
error or `waitpid(2)` error), `kill(2)` runs and the received payload wins over `.outputTooLarge`
and `.timedOut` (parent fatal errors and `waitpid(2)` errors still win over any received error-pipe
payload). `kill(pid, SIGKILL)` still
signals the direct child even if it changed process groups or sessions. Descendants outside
`PGID = pid` when `kill(-pid, SIGKILL)` runs (for example after leaving via `setpgid(2)` or
`setsid(2)`, or being spawned while an ancestor is outside `PGID = pid`) escape group cleanup, and
children or descendants whose credentials (such as setuid-root, peer non-root setuid executables,
file capabilities, or saved-set-UID switches) reject the caller's `SIGKILL` are not killed. Once
`setpgid(0, 0)` detaches the child from the parent's foreground process group,
terminal job-control signals (`SIGINT`, `SIGQUIT`, `SIGTSTP`) are not delivered directly and
background `/dev/tty` access can raise `SIGTTIN`/`SIGTTOU`.

Fatal host errors (`ENOMEM`, `EAGAIN`, `EMFILE`, `ENFILE`, `EIO`, `ETXTBSY`, `EFAULT`, `ECHILD`,
`pidfd_open(2)` including `ENOSYS`, `clock_gettime(2)`, `ppoll(2)`, or `pthread_sigmask(3)`
failures, unexpected non-`POLLIN` `pidfd` revents, child descriptor and process-group setup errors,
truncated or oversized error-pipe reads, and all unmapped errnos) throw `IO.Error`.

Using `timeoutMs = some _` requires a Linux `5.3+` kernel and `SYS_pidfd_open` headers. Out of
scope in this unit: streaming or PTYs, shells, `PATH` search, custom `argv[0]`, `SIGCHLD = SIG_IGN`,
`SA_NOCLDWAIT`, or external `waitpid(-1, ...)` threads, and non-Linux hosts. Unmodeled host and
filesystem policies are also out of scope:
`noexec` and `nosymfollow` mount flags, non-POSIX, case-folded, or synthetic virtual filesystems,
`RLIMIT_AS`, `MCL_FUTURE` with `RLIMIT_MEMLOCK` or VM overcommit, split Linux capabilities,
`fsuid != euid` or `fsgid != egid`, POSIX ACLs, SELinux or LSM policies, unmapped user-namespace
IDs, and custom `binfmt_misc` rules on zero-byte files, including both extension and magic rules.
-/

namespace LeanSwe.Io.Process

@[extern "leanswe_process_run"]
private opaque rawRun
    (program : @& ByteArray)
    (args : @& Array ByteArray)
    (cwd : @& Option ByteArray)
    (env : @& Option (Array (ByteArray × ByteArray)))
    (stdin : @& ByteArray)
    (maxOutputBytes : @& Option UInt64)
    (timeoutMs : @& Option UInt64) : IO (Except ProcessError RunResult)

/-- Execute `spec.program` directly with `spec.args`, optional `spec.cwd`, `spec.env`,
`spec.maxOutputBytes`, and `spec.timeoutMs`, piping `spec.stdin` and capturing exit status,
`stdout`, and `stderr`. -/
def run (spec : RunSpec) : IO (Except ProcessError RunResult) :=
  rawRun spec.program spec.args spec.cwd spec.env spec.stdin spec.maxOutputBytes spec.timeoutMs

end LeanSwe.Io.Process
