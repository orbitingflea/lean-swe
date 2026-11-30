import LeanSwe.LinuxSyscall.Common.Types

namespace LeanSwe.PostFork

open LeanSwe.LinuxSyscall

/-- Positive Linux process ID (`1 ≤ pid ≤ 2147483647`). -/
abbrev Pid := UInt32

/-- Descriptor reference passed across `fork(2)`: either a managed `RawFd` handle
    or a raw non-negative OS file descriptor number (e.g. inherited `0..2`). -/
inductive FdRef where
  /-- Managed ABA-safe `RawFd` handle pinned across `fork(2)`. -/
  | handle (h : RawFd)
  /-- Raw non-negative OS file descriptor number. -/
  | raw (num : Int32)

/-- Reaped `waitpid(2)` termination status of a forked child process. -/
inductive ChildWaitStatus where
  /-- Child terminated normally with exit status `code` (`0..255`). -/
  | exited (code : UInt32)
  /-- Child was terminated by uncaught signal `sig` (`1..64`). -/
  | signaled (sig : UInt32)
  deriving Repr, BEq, Inhabited

/-- Stage at which post-`fork` child setup failed prior to replacing the process image. -/
inductive FailureStage where
  /-- `setpgid(0, 0)` failed. -/
  | processGroup
  /-- Resetting or unblocking `SIGPIPE` failed. -/
  | signalReset
  /-- Stdio redirection or `FD_CLOEXEC` clearing failed. -/
  | fdSetup
  /-- Closing inherited descriptors `>= 3` failed. -/
  | closeUnkept
  /-- `chdir(cwd)` failed. -/
  | chdir
  /-- `execve(path, argv, envp)` failed. -/
  | execve
  /-- Parent observed a truncated, overlong, or malformed child failure report. -/
  | wireTruncated
  deriving Repr, BEq, Inhabited

/-- Decoded post-`fork` child failure report recorded before the child exits. -/
structure ChildFailure where
  /-- Post-`fork` phase that failed. -/
  stage : FailureStage
  /-- Positive Linux `errno` (`1..4095`; `EIO` on malformed failure report). -/
  errno : Errno
  /-- Optional reaped child termination status. -/
  waitStatus : Option ChildWaitStatus := none
  deriving Repr, BEq, Inhabited

/-- Coarse error classification returned by `LeanSwe.PostFork.spawn`. -/
inductive PostForkErrorKind where
  /-- Pre-`fork` caller input error (empty `path`, empty `argv`, embedded NUL, invalid `env` key, or negative raw stdio FD). -/
  | invalidInput
  /-- Host OS error during descriptor pinning/probing, pipe creation, `fork(2)`, error-pipe read, or `waitpid(2)`. -/
  | sysError
  /-- Child forked successfully but failed post-`fork` setup or `execve(2)` and was already reaped. -/
  | childFailed
  deriving Repr, BEq, Inhabited

/-- Structured error returned by `LeanSwe.PostFork.spawn`. -/
structure PostForkError where
  /-- Coarse error classification. -/
  kind : PostForkErrorKind
  /-- Optional positive Linux `errno` associated with this error. -/
  errno : Option Errno := none
  /-- Populated iff `kind == .childFailed`. -/
  childFailure : Option ChildFailure := none
  /-- Non-empty diagnostic description. -/
  message : String
  deriving Repr, BEq, Inhabited

/-- How standard descriptors `0`, `1`, and `2` are configured in the child.
    All descriptors `>= 3` are closed unconditionally before `execve(2)`. -/
inductive StdioPlan where
  /-- Leave inherited `0`, `1`, `2` untouched (respecting any existing `FD_CLOEXEC` flags). -/
  | inherit
  /-- Atomically route `(stdin, stdout, stderr)` onto `(0, 1, 2)` without clobbering swaps,
      3-cycles, or duplicates, clearing `FD_CLOEXEC` on `0..2`. -/
  | redirect (stdin stdout stderr : FdRef)

/-- Process-group policy for the spawned child. -/
inductive ProcessGroupPolicy where
  /-- Inherit the parent's process group. -/
  | inherit
  /-- Place the child in its own process group (`pgid = pid`). -/
  | newGroup
  deriving Repr, BEq, Inhabited

/-- `SIGPIPE` disposition and mask policy in the child prior to `execve(2)`. -/
inductive SigpipePolicy where
  /-- Preserve inherited `SIGPIPE` disposition and mask. -/
  | inherit
  /-- Reset `SIGPIPE` to `SIG_DFL` and unblock `SIGPIPE` without altering other signals. -/
  | resetDefault
  deriving Repr, BEq, Inhabited

/-- Specification for spawning a Linux child process with `LeanSwe.PostFork.spawn`. -/
structure ChildSpec where
  /-- Executable path passed to `execve(2)` (non-empty, NUL-free). -/
  path : String
  /-- Argument vector passed to `execve(2)` (non-empty; all entries NUL-free). -/
  argv : Array String
  /-- Optional working directory passed to `chdir(2)` before `execve(2)` (NUL-free). -/
  cwd : Option String := none
  /-- Explicit `(key, value)` environment bindings formatted as `KEY=VALUE` (non-empty key, no `'='`, NUL-free), appended after retained `rawEnv` entries in order. -/
  env : Array (String × String) := #[]
  /-- Optional raw NUL-free byte-level `environ(7)` entries prepended verbatim to `envp`.
      Any entry whose prefix before `'='` matches a key in `env` is omitted so explicit `env`
      bindings take precedence under first-match `getenv(3)`. -/
  rawEnv : Array ByteArray := #[]
  /-- Standard descriptor (`0`, `1`, `2`) setup policy; all descriptors `>= 3` close before `execve(2)`. -/
  stdio : StdioPlan := .inherit
  /-- Process-group policy. -/
  processGroup : ProcessGroupPolicy := .inherit
  /-- `SIGPIPE` disposition and mask policy prior to `execve(2)`. -/
  sigpipe : SigpipePolicy := .resetDefault

/-- Spawned child handle returned once post-`fork` synchronization completes without a child error report. -/
structure SpawnedChild where
  /-- Positive child PID (caller owns reaping via `waitpid(2)`). -/
  pid : Pid
  /-- `some pid` when `processGroup == .newGroup`, else `none`. -/
  pgid : Option Pid := none
  deriving Repr, BEq, Inhabited

end LeanSwe.PostFork
