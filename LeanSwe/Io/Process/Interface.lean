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
skipping malformed entries. Precondition: no concurrent in-process `environ` mutation during `run`.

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
leaving world state unchanged. Post-validation errors map as follows: `E2BIG` (bounded by host
`PAGE_SIZE`, `MAX_ARG_STRLEN = 32 * PAGE_SIZE`, and `RLIMIT_STACK`) and post-symlink `ENAMETOOLONG`
to `.invalidInput`; `ENOENT` to `.notFound`; `EACCES` (and `EISDIR` on `execve(2)`) to
`.permissionDenied`; `ENOTDIR` to `.notDir`; `ENOEXEC`, corrupt-ELF `EINVAL`, and `ELIBBAD` on
`execve(2)` to `.notExecutable`; `ELOOP` to `.symlinkLoop`.

Fatal host errors (`ENOMEM`, `EAGAIN`, `EMFILE`, `ENFILE`, `EIO`, `ETXTBSY`, `EFAULT`, `ECHILD`,
`poll(2)` or `pthread_sigmask(3)` failures, child descriptor setup errors, truncated or oversized
error-pipe reads, and all unmapped errnos) throw `IO.Error`.

Out of scope in this unit: timeouts, process-group killing, output size limits, streaming or PTYs,
shells, `PATH` search, custom `argv[0]`, `SIGCHLD = SIG_IGN` or external `waitpid(-1, ...)`
threads, and non-Linux hosts. Unmodeled host and filesystem policies are also out of scope:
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
    (stdin : @& ByteArray) : IO (Except ProcessError RunResult)

/-- Execute `spec.program` directly with `spec.args`, optional `spec.cwd` and `spec.env`, piping
`spec.stdin` and capturing exit status, `stdout`, and `stderr`. -/
def run (spec : RunSpec) : IO (Except ProcessError RunResult) :=
  rawRun spec.program spec.args spec.cwd spec.env spec.stdin

end LeanSwe.Io.Process
