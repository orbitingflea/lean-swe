import LeanSwe.Uuid.Types
import LeanSwe.Uuid.Impl

namespace LeanSwe.Uuid

/-- Construct a v4 `Uuid` from 16 raw random bytes, setting RFC 9562/4122 version (`0x40`) and variant (`0x80`) bits. -/
@[inline] def fromRandomBytes (bs : ByteArray) : Except UuidError Uuid :=
  Internal.fromRandomBytes bs

/-- Format `Uuid` as canonical lowercase `8-4-4-4-12` (36 characters), or raw lowercase hex if `bytes.size ≠ 16`. -/
@[inline] def toString (u : Uuid) : String :=
  Internal.toString u

/-- Format `Uuid` as compact lowercase hex (`32` characters for a 16-byte UUID). -/
@[inline] def toHex (u : Uuid) : String :=
  Internal.toHex u

/-- Parse a strict canonical `8-4-4-4-12` UUIDv4 string (case-insensitive hex). -/
@[inline] def parse (s : String) : Except UuidError Uuid :=
  Internal.parse s

/-- Parse a compact 32-character hex UUIDv4 string (case-insensitive hex). -/
@[inline] def parseHex (s : String) : Except UuidError Uuid :=
  Internal.parseHex s

/-- Return `true` iff `s` is a valid strict canonical `8-4-4-4-12` UUIDv4 string. -/
@[inline] def isValid (s : String) : Bool :=
  Internal.isValid s

/-- Generate a fresh RFC 9562/4122 v4 `Uuid` using Linux `getrandom(2)` via `LeanSwe.LinuxSyscall.TimeRand`. -/
@[inline] def getUuid : IO (Except UuidError Uuid) :=
  Internal.getUuid

/-- Alias of `getUuid` generating a fresh RFC 9562/4122 v4 `Uuid`. -/
@[inline] def v4 : IO (Except UuidError Uuid) :=
  Internal.getUuid

end LeanSwe.Uuid
