namespace LeanSwe.Io.Process

inductive ProcessError where
  | invalidInput
  | notFound
  | permissionDenied
  | notDir
  | notExecutable
  | symlinkLoop
  | outputTooLarge
  | timedOut
  deriving BEq, DecidableEq, Repr, Inhabited

inductive ExitStatus where
  | exited (code : UInt8)
  | signaled (sig : UInt32)
  deriving BEq, DecidableEq, Repr, Inhabited

structure RunSpec where
  program : ByteArray
  args : Array ByteArray := #[]
  cwd : Option ByteArray := none
  env : Option (Array (ByteArray × ByteArray)) := none
  stdin : ByteArray := ByteArray.empty
  maxOutputBytes : Option UInt64 := none
  timeoutMs : Option UInt64 := none
  deriving BEq, DecidableEq, Inhabited

structure RunResult where
  status : ExitStatus
  stdout : ByteArray
  stderr : ByteArray
  deriving BEq, DecidableEq, Inhabited

end LeanSwe.Io.Process
