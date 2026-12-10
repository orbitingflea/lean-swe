namespace LeanSwe.Io.ProcessSandbox

inductive NetworkMode where
  | closed
  | open
  deriving BEq, DecidableEq, Repr, Inhabited

inductive SandboxMount where
  | readOnly (hostPath boxPath : ByteArray)
  | readWrite (hostPath boxPath : ByteArray)
  | scratch (boxPath : ByteArray)
  deriving BEq, DecidableEq, Inhabited

structure BoxSpec where
  program : ByteArray
  args : Array ByteArray := #[]
  env : Array (ByteArray × ByteArray) := #[]
  cwd : Option ByteArray := none
  stdin : ByteArray := ByteArray.empty
  mounts : Array SandboxMount := #[]
  network : NetworkMode := .closed
  timeoutMs : Option UInt64 := none
  maxOutputBytes : Option UInt64 := none
  deriving BEq, DecidableEq, Inhabited

inductive SandboxOutcome where
  | exited (code : UInt8)
  | signaled (signal : UInt32)
  | timedOut
  | outputTooLarge
  deriving BEq, DecidableEq, Repr, Inhabited

structure SandboxResult where
  outcome : SandboxOutcome
  stdout : ByteArray
  stderr : ByteArray
  deriving BEq, DecidableEq, Inhabited

inductive SandboxError where
  | invalidInput
  | unavailable
  | notFound
  | permissionDenied
  | ioError
  deriving BEq, DecidableEq, Repr, Inhabited

end LeanSwe.Io.ProcessSandbox
