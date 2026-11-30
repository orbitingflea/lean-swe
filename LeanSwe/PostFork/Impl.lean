import LeanSwe.PostFork.Types

namespace LeanSwe.PostFork.Impl

open LeanSwe.LinuxSyscall
open LeanSwe.PostFork

/-- Raw failure returned by `leanswe_postfork_spawn`. -/
inductive RawSpawnErr where
  /-- Host-side OS error before or during fork/synchronization. -/
  | sys (errno : Errno)
  /-- Child failed post-`fork` and was reaped (`none` when auto-reaped under `SIGCHLD = SIG_IGN` / `SA_NOCLDWAIT`). -/
  | child (wait : Option ChildWaitStatus) (stageTag : UInt32) (errno : Errno)
  deriving Repr, BEq, Inhabited

private def flagSetPgid : UInt32 := 1
private def flagResetSigpipe : UInt32 := 2
private def flagRedirectStdio : UInt32 := 4

private def failureStageOfTag? (tag : UInt32) : Option FailureStage :=
  match tag.toNat with
  | 1 => some .processGroup
  | 2 => some .signalReset
  | 3 => some .fdSetup
  | 4 => some .closeUnkept
  | 5 => some .chdir
  | 6 => some .execve
  | _ => none

private def normalizeErrno (raw : Errno) : Errno :=
  if 1 ≤ raw.toNat && raw.toNat ≤ 4095 then raw else Errno.EIO

/-- Convert a raw C shim failure into a structured `PostForkError`. -/
def decodeRawSpawnErr : RawSpawnErr → PostForkError
  | .sys e =>
    { kind := .sysError
      errno := some (normalizeErrno e)
      childFailure := none
      message := "postfork host syscall failed" }
  | .child wst tag e =>
    match failureStageOfTag? tag with
    | some stage =>
      let code := normalizeErrno e
      { kind := .childFailed
        errno := some code
        childFailure := some { stage, errno := code, waitStatus := wst }
        message := "child setup or execve failed" }
    | none =>
      { kind := .childFailed
        errno := some Errno.EIO
        childFailure := some { stage := .wireTruncated, errno := Errno.EIO, waitStatus := wst }
        message := "malformed child failure report" }

/-- Encode policy fields of `spec` as a C shim bitmask. -/
def flagsOfSpec (spec : ChildSpec) : UInt32 :=
  let fPgid : UInt32 := match spec.processGroup with | .newGroup => flagSetPgid | .inherit => 0
  let fSig : UInt32 := match spec.sigpipe with | .resetDefault => flagResetSigpipe | .inherit => 0
  let fStdio : UInt32 := match spec.stdio with | .redirect .. => flagRedirectStdio | .inherit => 0
  fPgid ||| fSig ||| fStdio

private def hasEmbeddedNulStr (s : String) : Bool :=
  hasEmbeddedNul s.toUTF8

private def isValidEnvBinding (kv : String × String) : Bool :=
  !kv.1.isEmpty && !kv.1.contains '=' && !hasEmbeddedNulStr kv.1 && !hasEmbeddedNulStr kv.2

private def rawEnvHasKey (key entry : ByteArray) : Bool :=
  if h : key.size < entry.size then
    entry.extract 0 key.size == key && entry[key.size] == (0x3D : UInt8)
  else
    false

/-- Encode filtered `rawEnv` entries followed by `env` bindings as NUL-terminated byte strings. -/
def formatEnvEntriesBytes (rawEnv : Array ByteArray) (env : Array (String × String)) :
    Array ByteArray :=
  let envKeys := env.map fun (k, _) => k.toUTF8
  let keptRaw := rawEnv.filter fun b => !envKeys.any fun k => rawEnvHasKey k b
  keptRaw.map (·.push 0) ++ env.map fun (k, v) => s!"{k}={v}".toUTF8.push 0

private def fdRefIsNonneg : FdRef → Bool
  | .handle _ => true
  | .raw n => decide (n.toInt ≥ 0)

/-- Validate `spec` prior to `fork(2)`. Rejects empty `path`, empty `argv`, embedded NULs,
    invalid `env` bindings, and negative raw stdio descriptor numbers. -/
def validateSpec (spec : ChildSpec) : Bool :=
  let pathOk := !spec.path.isEmpty && !hasEmbeddedNulStr spec.path
  let argvOk := !spec.argv.isEmpty && spec.argv.all fun a => !hasEmbeddedNulStr a
  let cwdOk := match spec.cwd with | some d => !hasEmbeddedNulStr d | none => true
  let envOk := spec.env.all isValidEnvBinding && spec.rawEnv.all fun b => !hasEmbeddedNul b
  let stdioOk := match spec.stdio with
    | .inherit => true
    | .redirect sIn sOut sErr =>
      fdRefIsNonneg sIn && fdRefIsNonneg sOut && fdRefIsNonneg sErr
  pathOk && argvOk && cwdOk && envOk && stdioOk

/-- Split a `FdRef` into `(Option RawFd, Int32)` for direct C FFI passing. -/
def splitFdRef : FdRef → Option RawFd × Int32
  | .handle h => (some h, -1)
  | .raw n => (none, n)

/-- Extract stdio descriptor triple (using `.raw (-1)` sentinels for `.inherit`). -/
def stdioTriple : StdioPlan → FdRef × FdRef × FdRef
  | .inherit => (.raw (-1), .raw (-1), .raw (-1))
  | .redirect sIn sOut sErr => (sIn, sOut, sErr)

end LeanSwe.PostFork.Impl
