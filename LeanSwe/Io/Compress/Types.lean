/-!
Public option, codec, and error types for one-shot stream compression and decompression.
-/

namespace LeanSwe.Io.Compress

/-- Supported stream compression formats. -/
inductive Codec where
  | zstd
  | xz
  | gzip
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Configuration options controlling one-shot stream compression. -/
structure CompressOptions where
  level : Option Nat := none
  threads : Option Nat := none
  timeoutMs : Option Nat := some 30000
  maxInputBytes : Option Nat := none
  maxOutputBytes : Option Nat := some (64 * 1024 * 1024)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Configuration options controlling one-shot stream decompression. -/
structure DecompressOptions where
  timeoutMs : Option Nat := some 30000
  maxInputBytes : Option Nat := none
  maxOutputBytes : Option Nat := some (64 * 1024 * 1024)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Typed failures returned by compression and decompression operations. -/
inductive CompressError where
  | invalidInput
  | toolNotFound
  | corruptData
  | outputTooLarge
  | timedOut
  | commandFailed
  deriving Repr, BEq, DecidableEq, Inhabited

end LeanSwe.Io.Compress
