namespace LeanSwe.Io.Fs

inductive EntryInfo where
  | file (size : Nat) (mode : UInt32)
  | dir (mode : UInt32)
  | symlink (targetSize : Nat)
  | other (mode : UInt32)
  deriving BEq, DecidableEq, Repr, Inhabited

inductive FsError where
  | invalidInput
  | notFound
  | alreadyExists
  | notDir
  | isDir
  | notEmpty
  | permissionDenied
  | symlinkLoop
  | crossDevice
  | busy
  deriving BEq, DecidableEq, Repr, Inhabited

end LeanSwe.Io.Fs
