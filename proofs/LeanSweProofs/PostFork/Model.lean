import LeanSwe.LinuxSyscall.Common.Types
import LeanSwe.PostFork.Types

namespace LeanSwe.PostFork.Model

open LeanSwe.LinuxSyscall
open LeanSwe.PostFork

local instance : Repr ByteArray where
  reprPrec b _ := s!"ByteArray({repr b.toList})"

/-- Maximum positive signed 32-bit Linux process ID (`INT32_MAX`). -/
def MAX_LINUX_PID : Nat := 2147483647

/-- Maximum positive Linux `errno` code (`MAX_ERRNO`). -/
def MAX_LINUX_ERRNO : Nat := 4095

/-- Maximum Linux signal number (`_NSIG = 64`). -/
def MAX_LINUX_SIGNAL : Nat := 64

/-- Bitmask for `SIGPIPE` (signal `13`, bit index `12`) in Linux 64-bit signal masks. -/
def SIGPIPE_BIT : UInt64 := (1 : UInt64) <<< 12

/-- Bitmask for `SIGCHLD` (signal `17`, bit index `16`) in Linux 64-bit signal masks (`x86_64`/`aarch64`). -/
def SIGCHLD_BIT : UInt64 := (1 : UInt64) <<< 16

/-- Opaque identity of a Linux open file description (`struct file`), distinct across pipe
    read vs write ends and across separate `open(2)` calls to the same inode. -/
abbrev OpenFileId := Nat

/-- One open descriptor slot in a process descriptor table. -/
structure FdEntry where
  fd : Nat
  openFile : OpenFileId
  cloexec : Bool := false
  deriving Repr, BEq, Inhabited

/-- Entry in the abstract managed `RawFd` handle table (`none` when closed). -/
structure HandleEntry where
  id : Nat
  openFile? : Option OpenFileId
  deriving Repr, BEq, Inhabited

/-- Logical counterpart of `FdRef` using abstract handle IDs instead of opaque `RawFd` objects. -/
inductive SpecFdRef where
  | handle (id : Nat)
  | raw (num : Int32)
  deriving Repr, BEq, Inhabited

/-- Logical counterpart of `StdioPlan`. -/
inductive SpecStdioPlan where
  | inherit
  | redirect (stdin stdout stderr : SpecFdRef)
  deriving Repr, BEq, Inhabited

/-- Logical caller-visible view of `ChildSpec`. -/
structure SpecView where
  path : String
  argv : Array String
  cwd : Option String := none
  env : Array (String × String) := #[]
  rawEnv : Array ByteArray := #[]
  stdio : SpecStdioPlan := .inherit
  processGroup : ProcessGroupPolicy := .inherit
  sigpipe : SigpipePolicy := .resetDefault
  deriving Repr, BEq, Inhabited

/-- Signal disposition (`SigIgn`) and blocked mask (`SigBlk`) observable across `execve(2)`.
    Caught signal handlers reset to `SIG_DFL` on `execve(2)`. -/
structure SignalState where
  sigpipeIgnored : Bool := false
  sigpipeBlocked : Bool := false
  /-- Ignored-signal bitmask for all signals other than `SIGPIPE` (`SIGPIPE_BIT` cleared). -/
  otherIgnoredMask : UInt64 := 0
  /-- Blocked-signal bitmask for all signals other than `SIGPIPE` (`SIGPIPE_BIT` cleared). -/
  otherBlockedMask : UInt64 := 0
  deriving Repr, BEq, Inhabited

/-- Build `SignalState` from raw Linux 64-bit `SigIgn` and `SigBlk` masks. -/
def SignalState.ofMasks (sigIgn sigBlk : UInt64) : SignalState :=
  let keepOther := ~~~SIGPIPE_BIT
  { sigpipeIgnored := (sigIgn &&& SIGPIPE_BIT) != 0
    sigpipeBlocked := (sigBlk &&& SIGPIPE_BIT) != 0
    otherIgnoredMask := sigIgn &&& keepOther
    otherBlockedMask := sigBlk &&& keepOther }

/-- Clear `SIGPIPE_BIT` from `otherIgnoredMask` and `otherBlockedMask` for canonical comparison. -/
def SignalState.normalized (s : SignalState) : SignalState :=
  let keepOther := ~~~SIGPIPE_BIT
  { s with
    otherIgnoredMask := s.otherIgnoredMask &&& keepOther
    otherBlockedMask := s.otherBlockedMask &&& keepOther }

/-- Host OS resource fault mode, separate from external fatal signals. -/
inductive EnvFault where
  /-- Healthy host with adequate memory, descriptors, and process slots. -/
  | healthy
  /-- Host experiencing transient OS resource faults (`ENOMEM`, `EMFILE`, `ENFILE`, `EAGAIN`, `EIO`, `EOVERFLOW`). -/
  | transientResourceFault
  deriving Repr, BEq, Inhabited

/-- Expected host filesystem outcome for `chdir(2)` or `execve(2)`. -/
inductive FsStepOutcome where
  | ok
  | err (allowed : List Errno)
  deriving Repr, BEq, Inhabited

/-- Caller-visible parent process attributes that `spawn` must leave unchanged. -/
structure ParentState where
  pid : Pid
  pgid : Pid
  cwd : String
  fds : List FdEntry
  signals : SignalState
  /-- `true` iff parent `SIGCHLD` has `SA_NOCLDWAIT` set (auto-reaps even when not `SIG_IGN`). -/
  sigchldNoCldWait : Bool := false
  deriving Repr, BEq, Inhabited

/-- Return `true` iff parent enables kernel auto-reaping (`SIGCHLD = SIG_IGN` or `SA_NOCLDWAIT`). -/
def ParentState.autoReapsChildren (p : ParentState) : Bool :=
  ((p.signals.otherIgnoredMask &&& SIGCHLD_BIT) != 0) || p.sigchldNoCldWait

/-- Pre-call logical host state for `LeanSwe.PostFork.spawn`. -/
structure HostState where
  parent : ParentState
  handles : List HandleEntry := []
  /-- Expected outcome of closing inherited descriptors `>= 3` (`.ok` on healthy hosts; `.err` if descriptor-close fails loudly). -/
  closeUnkeptOutcome : FsStepOutcome := .ok
  chdirOutcome : FsStepOutcome := .ok
  execOutcome : FsStepOutcome := .ok
  /-- Canonical working directory when `spec.cwd = some _` and `chdirOutcome = .ok`. -/
  resolvedCwd? : Option String := none
  /-- Canonical executable image path resolved in the child's post-`chdir` working directory when `execOutcome = .ok`. -/
  resolvedExe? : Option String := none
  /-- Transient OS resource fault state (distinct from `allowExternalSignal`). -/
  envFault : EnvFault := .healthy
  /-- Whether an external fatal signal may terminate the child after `fork(2)` and before `execve(2)`. -/
  allowExternalSignal : Bool := false
  deriving Repr, BEq, Inhabited

/-- Post-`execve` attributes observed in a newly launched child process. -/
structure ObservedChild where
  pid : Pid
  pgid : Pid
  /-- Canonical executable image path launched by `execve(2)`. -/
  exe : String
  cwd : String
  argv : Array String
  envp : Array ByteArray
  fds : List FdEntry
  signals : SignalState
  deriving Repr, BEq, Inhabited

/-- Explicit 3-way child lifecycle event observed for one `spawn` call. -/
inductive ChildEvent where
  /-- `spawn` returned `.error` and left no child for the caller to reap. -/
  | notSpawned
  /-- `spawn` returned `.ok` and the new executable image entered execution. -/
  | execed (obs : ObservedChild)
  /-- `spawn` returned `.ok` because an external fatal signal (`1..64`) killed the child before `execve(2)`. -/
  | killedPreExec (sig : Nat)
  deriving Repr, BEq, Inhabited

/-- Complete observed result of one `LeanSwe.PostFork.spawn` execution. -/
structure SpawnOutcome where
  result : Except PostForkError SpawnedChild
  child : ChildEvent
  parentAfter : ParentState
  /-- Unreaped child PIDs created by this call (`[ch.pid]` on `.ok`, or `[]` when auto-reaped under
      `SIGCHLD = SIG_IGN` or `SA_NOCLDWAIT`; `[]` on `.error`). -/
  unreapedChildren : List Pid
  /-- `true` iff `spawn` returned without waiting for the launched child process to terminate. -/
  nonBlockingReturn : Bool
  deriving Repr

/-- Return `true` iff `p` is a valid positive Linux PID. -/
def validPid (p : Pid) : Bool :=
  1 ≤ p.toNat && p.toNat ≤ MAX_LINUX_PID

/-- Return `true` iff `e` is a valid positive Linux `errno` (`1..4095`). -/
def validErrno (e : Errno) : Bool :=
  1 ≤ e.toNat && e.toNat ≤ MAX_LINUX_ERRNO

/-- Return `true` iff `sig` is a valid Linux signal number (`1..64`). -/
def validSignal (sig : Nat) : Bool :=
  1 ≤ sig && sig ≤ MAX_LINUX_SIGNAL

/-- Return `true` iff `wst` is a well-formed `waitpid(2)` exit or signal status. -/
def validWaitStatus : ChildWaitStatus → Bool
  | .exited code => code.toNat ≤ 255
  | .signaled sig => validSignal sig.toNat

/-- Return `true` iff UTF-8 bytes of `s` contain an embedded NUL (`0x00`) byte. -/
def hasEmbeddedNulStr (s : String) : Bool :=
  hasEmbeddedNul s.toUTF8

/-- Return `true` iff `(k, v)` is a valid NUL-free environment binding (`k` non-empty, no `'='`). -/
def isValidEnvBinding (kv : String × String) : Bool :=
  !kv.1.isEmpty && !kv.1.contains '=' && !hasEmbeddedNulStr kv.1 && !hasEmbeddedNulStr kv.2

/-- Return `true` iff `spec` satisfies the documented pre-`fork` input contract. -/
def isValidSpec (spec : SpecView) : Bool :=
  let pathOk := !spec.path.isEmpty && !hasEmbeddedNulStr spec.path
  let argvOk := !spec.argv.isEmpty && spec.argv.all fun a => !hasEmbeddedNulStr a
  let cwdOk := match spec.cwd with | some d => !hasEmbeddedNulStr d | none => true
  let envOk := spec.env.all isValidEnvBinding && spec.rawEnv.all fun b => !hasEmbeddedNul b
  let nonneg : SpecFdRef → Bool
    | .handle _ => true
    | .raw n => decide (n.toInt ≥ 0)
  let stdioOk := match spec.stdio with
    | .inherit => true
    | .redirect sIn sOut sErr => nonneg sIn && nonneg sOut && nonneg sErr
  pathOk && argvOk && cwdOk && envOk && stdioOk

/-- Return `true` iff raw `environ(7)` entry begins with `key ++ "="`. -/
def rawEnvHasKey (key entry : ByteArray) : Bool :=
  if h : key.size < entry.size then
    entry.extract 0 key.size == key && entry[key.size] == (0x3D : UInt8)
  else
    false

/-- Logical post-`execve` environment vector: `rawEnv` entries not overridden by any key in `env`,
    followed by `env` bindings formatted as `KEY=VALUE`. -/
def effectiveEnv (rawEnv : Array ByteArray) (env : Array (String × String)) : Array ByteArray :=
  let envKeys := env.map fun (k, _) => k.toUTF8
  let keptRaw := rawEnv.filter fun b => !envKeys.any fun k => rawEnvHasKey k b
  keptRaw ++ env.map fun (k, v) => s!"{k}={v}".toUTF8

/-- Resolve a `SpecFdRef` to its parent `OpenFileId`, or `none` if the handle/descriptor is closed. -/
def resolveRef (parentFds : List FdEntry) (handles : List HandleEntry) :
    SpecFdRef → Option OpenFileId
  | .handle hid => (handles.find? (·.id == hid)).bind (·.openFile?)
  | .raw num =>
    if num.toInt < 0 then none
    else (parentFds.find? (·.fd == num.toInt.toNat)).map (·.openFile)

/-- Expected open descriptor table of the child after `execve(2)`, or `none` if any redirected stdio
    source is closed (`EBADF`). All descriptors `>= 3` are closed unconditionally. -/
def expectedChildFds (parentFds : List FdEntry) (handles : List HandleEntry) :
    SpecStdioPlan → Option (List FdEntry)
  | .inherit =>
    let kept := [0, 1, 2].filterMap fun slot =>
      match parentFds.find? (·.fd == slot) with
      | some e => if e.cloexec then none else some { fd := slot, openFile := e.openFile, cloexec := false }
      | none => none
    some kept
  | .redirect sIn sOut sErr => do
    let f0 ← resolveRef parentFds handles sIn
    let f1 ← resolveRef parentFds handles sOut
    let f2 ← resolveRef parentFds handles sErr
    return [
      { fd := 0, openFile := f0, cloexec := false },
      { fd := 1, openFile := f1, cloexec := false },
      { fd := 2, openFile := f2, cloexec := false }
    ]

/-- Expected child `SignalState` after `execve(2)` under `policy`. -/
def expectedChildSignals (parent : SignalState) (policy : SigpipePolicy) : SignalState :=
  let base := parent.normalized
  match policy with
  | .inherit => base
  | .resetDefault => { base with sigpipeIgnored := false, sigpipeBlocked := false }

/-- Expected child process-group ID under `pol`. -/
def expectedChildPgid (pol : ProcessGroupPolicy) (parentPgid childPid : Pid) : Pid :=
  match pol with
  | .inherit => parentPgid
  | .newGroup => childPid

/-- Expected child working directory after `chdir(2)` (or parent's when `specCwd = none`). -/
def expectedChildCwd (parentCwd : String) (specCwd resolvedCwd? : Option String) : String :=
  match specCwd with
  | none => parentCwd
  | some raw => resolvedCwd?.getD raw

/-- Expected canonical executable image path resolved from `specPath` after `chdir(2)`. -/
def expectedChildExe (specPath : String) (resolvedExe? : Option String) : String :=
  resolvedExe?.getD specPath

/-- Sort descriptor entries by ascending numeric descriptor without dropping duplicates. -/
def normalizeFds (fds : List FdEntry) : List FdEntry :=
  (fds.toArray.qsort fun a b => a.fd < b.fd).toList

/-- Return `true` iff parent attributes are unchanged across `spawn`. -/
def parentUnchanged (before after : ParentState) : Bool :=
  before.pid == after.pid &&
  before.pgid == after.pgid &&
  before.cwd == after.cwd &&
  normalizeFds before.fds == normalizeFds after.fds &&
  before.signals.normalized == after.signals.normalized &&
  before.sigchldNoCldWait == after.sigchldNoCldWait

/-- Return `true` iff `unreaped` matches a successful `.ok ch` spawn (`[ch.pid]`, or `[]` when
    parent auto-reaps terminated children via `SIGCHLD = SIG_IGN` or `SA_NOCLDWAIT`). -/
def validOkUnreaped (p : ParentState) (childPid : Pid) (unreaped : List Pid) : Bool :=
  unreaped == [childPid] || (p.autoReapsChildren && unreaped.isEmpty)

/-- Return `true` iff `ch` has a valid distinct PID and `pgid` matching `pol`. -/
def validSpawnedChild (pol : ProcessGroupPolicy) (parentPid : Pid) (ch : SpawnedChild) : Bool :=
  validPid ch.pid &&
  ch.pid != parentPid &&
  match pol with
  | .newGroup => ch.pgid == some ch.pid
  | .inherit => ch.pgid.isNone

/-- Return `true` iff `e` is a valid `.invalidInput` error (`errno` optional, non-empty message). -/
def validInvalidInputError (e : PostForkError) : Bool :=
  e.kind == .invalidInput &&
  e.childFailure.isNone &&
  !e.message.isEmpty &&
  match e.errno with
  | none => true
  | some code => validErrno code

/-- Return `true` iff `e` is a valid `.sysError` whose `errno` satisfies `pred`. -/
def validSysError (e : PostForkError) (pred : Errno → Bool) : Bool :=
  e.kind == .sysError &&
  e.childFailure.isNone &&
  !e.message.isEmpty &&
  match e.errno with
  | some code => validErrno code && pred code
  | none => false

/-- Return `true` iff `e` is a valid `.childFailed` error matching `stagePred` and `errnoPred`.
    Accepts `waitStatus = none` or any well-formed `some wst`, and optional consistent top-level `errno`. -/
def validChildFailedError (e : PostForkError)
    (stagePred : FailureStage → Bool) (errnoPred : Errno → Bool) : Bool :=
  e.kind == .childFailed &&
  !e.message.isEmpty &&
  match e.childFailure with
  | none => false
  | some cf =>
    stagePred cf.stage &&
    validErrno cf.errno &&
    errnoPred cf.errno &&
    (e.errno.isNone || e.errno == some cf.errno) &&
    match cf.waitStatus with
    | none => true
    | some wst => validWaitStatus wst

/-- Return `true` iff `e` validly reports a missing/closed redirected stdio descriptor (`EBADF`),
    whether detected in the parent (`.sysError`) or child (`.childFailed` at `.fdSetup`). -/
def isStdioMissingError (e : PostForkError) : Bool :=
  validSysError e (· == Errno.EBADF) ||
  validChildFailedError e (· == .fdSetup) (· == Errno.EBADF)

/-- Return `true` iff `e` is a transient OS resource-exhaustion/IO error code (`EOVERFLOW` = 75). -/
def isTransientResourceErrno (c : Errno) : Bool :=
  c == Errno.ENOMEM || c == Errno.EMFILE || c == Errno.ENFILE ||
  c == Errno.EAGAIN || c == Errno.EIO || c == (75 : Errno)

/-- Return `true` iff `e` is permitted under `EnvFault.transientResourceFault`. -/
def isTransientFaultError (e : PostForkError) : Bool :=
  validSysError e isTransientResourceErrno ||
  validChildFailedError e (· != .wireTruncated) isTransientResourceErrno ||
  validChildFailedError e (· == .wireTruncated) (· == Errno.EIO)

/-- Executable caller-facing behavior relation for `LeanSwe.PostFork.spawn`.
    Returns `true` iff `out` is a legal observation for spawning `spec` on `host`. -/
def spawnAllowed (host : HostState) (spec : SpecView) (out : SpawnOutcome) : Bool :=
  if !parentUnchanged host.parent out.parentAfter then
    false
  else if !isValidSpec spec then
    match out.result, out.child with
    | .error e, .notSpawned => out.unreapedChildren.isEmpty && validInvalidInputError e
    | _, _ => false
  else
    let expectedFds? := expectedChildFds host.parent.fds host.handles spec.stdio
    let stdioErr := expectedFds?.isNone
    let closeErr? : Option (List Errno) :=
      match host.closeUnkeptOutcome with
      | .err es => some es
      | .ok => none
    let chdirErr? : Option (List Errno) :=
      match spec.cwd, host.chdirOutcome with
      | some _, .err es => some es
      | _, _ => none
    let execErr? : Option (List Errno) :=
      match host.execOutcome with
      | .err es => some es
      | .ok => none
    match out.result, out.child with
    | .ok ch, .execed obs =>
      match expectedFds? with
      | none => false
      | some expFds =>
        closeErr?.isNone &&
        chdirErr?.isNone &&
        execErr?.isNone &&
        out.nonBlockingReturn &&
        validOkUnreaped host.parent ch.pid out.unreapedChildren &&
        validSpawnedChild spec.processGroup host.parent.pid ch &&
        obs.pid == ch.pid &&
        obs.pgid == expectedChildPgid spec.processGroup host.parent.pgid ch.pid &&
        obs.exe == expectedChildExe spec.path host.resolvedExe? &&
        obs.cwd == expectedChildCwd host.parent.cwd spec.cwd host.resolvedCwd? &&
        obs.argv == spec.argv &&
        obs.envp == effectiveEnv spec.rawEnv spec.env &&
        normalizeFds obs.fds == normalizeFds expFds &&
        obs.signals.normalized == expectedChildSignals host.parent.signals spec.sigpipe
    | .ok ch, .killedPreExec sig =>
      host.allowExternalSignal &&
      validSignal sig &&
      out.nonBlockingReturn &&
      validOkUnreaped host.parent ch.pid out.unreapedChildren &&
      validSpawnedChild spec.processGroup host.parent.pid ch
    | .error e, .notSpawned =>
      if !out.unreapedChildren.isEmpty then
        false
      else
        let hasPreExecErr := stdioErr || closeErr?.isSome || chdirErr?.isSome
        let stateErrOk :=
          if hasPreExecErr then
            (stdioErr && isStdioMissingError e) ||
            (match closeErr? with
              | some cles => validChildFailedError e (· == .closeUnkept) (cles.contains ·)
              | none => false) ||
            (match chdirErr? with
              | some ces => validChildFailedError e (· == .chdir) (ces.contains ·)
              | none => false)
          else
            match execErr? with
            | some ees => validChildFailedError e (· == .execve) (ees.contains ·)
            | none => false
        let faultErrOk :=
          host.envFault == .transientResourceFault && isTransientFaultError e
        let extSigErrOk :=
          host.allowExternalSignal &&
          validChildFailedError e (· == .wireTruncated) (· == Errno.EIO)
        stateErrOk || faultErrOk || extSigErrOk
    | _, _ => false

end LeanSwe.PostFork.Model
