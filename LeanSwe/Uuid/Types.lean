namespace LeanSwe.Uuid

/-- Classification of failures in `LeanSwe.Uuid`. -/
inductive UuidErrorKind where
  /-- OS entropy source failed, exhausted retries, or returned an invalid chunk length. -/
  | entropyFailed
  /-- Input byte array passed to `fromRandomBytes` did not have length 16. -/
  | invalidLength
  /-- Input string had invalid length, characters, or hyphen layout. -/
  | invalidFormat
  /-- Parsed UUID did not have RFC 9562/4122 version 4 and variant `10xx` bits. -/
  | invalidVersion
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Typed error returned by `LeanSwe.Uuid` operations. -/
structure UuidError where
  /-- Machine-checkable error category. -/
  kind : UuidErrorKind
  /-- Underlying OS `errno` code when an OS entropy syscall failed. -/
  errnoCode : Option UInt32 := none
  /-- Non-empty human-readable diagnostic message. -/
  message : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Wrapper around a 16-byte RFC 9562/4122 UUID value. -/
structure Uuid where
  /-- Raw 16-byte big-endian UUID bytes. -/
  bytes : ByteArray
  deriving BEq, DecidableEq, Inhabited

instance : Repr Uuid where
  reprPrec u prec := Repr.addAppParen ("Uuid.mk " ++ repr u.bytes.data) prec

end LeanSwe.Uuid
