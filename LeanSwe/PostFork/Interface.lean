import LeanSwe.PostFork.Types
import LeanSwe.PostFork.Impl

namespace LeanSwe.PostFork

open LeanSwe.LinuxSyscall
open LeanSwe.PostFork.Impl

@[extern "leanswe_postfork_spawn"]
private opaque rawSpawn :
    UInt32 →
    @& Option RawFd → UInt32 →
    @& Option RawFd → UInt32 →
    @& Option RawFd → UInt32 →
    @& Option String → @& String → @& Array String → @& Array ByteArray →
    BaseIO (Except RawSpawnErr Pid)

/-- Validate `spec`, fork, configure child process group, `SIGPIPE`, stdio, and working directory,
    close all descriptors `>= 3`, execute `spec.path` via `execve(2)`, and return the spawned child
    without waiting for it to exit. Automatically reaps the child when post-`fork` setup or `execve(2)` fails. -/
def spawn (spec : ChildSpec) : IO (Except PostForkError SpawnedChild) := do
  if !validateSpec spec then
    return .error {
      kind := .invalidInput
      message := "invalid ChildSpec"
    }
  let flags := flagsOfSpec spec
  let (sIn, sOut, sErr) := stdioTriple spec.stdio
  let (inH, inR) := splitFdRef sIn
  let (outH, outR) := splitFdRef sOut
  let (errH, errR) := splitFdRef sErr
  let envEntries := formatEnvEntriesBytes spec.rawEnv spec.env
  match ← rawSpawn flags inH inR.toUInt32 outH outR.toUInt32 errH errR.toUInt32
      spec.cwd spec.path spec.argv envEntries with
  | .error rawErr => return .error (decodeRawSpawnErr rawErr)
  | .ok pid =>
    let pgid := match spec.processGroup with
      | .newGroup => some pid
      | .inherit => none
    return .ok { pid, pgid }

end LeanSwe.PostFork
