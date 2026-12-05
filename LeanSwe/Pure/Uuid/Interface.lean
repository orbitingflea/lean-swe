import LeanSwe.Pure.Uuid.Types
import LeanSwe.Pure.Uuid.Impl

namespace LeanSwe.Pure.Uuid

namespace Uuid

/-- The RFC 9562 nil UUID with all 128 bits cleared. -/
def nil : Uuid :=
  { hi := 0, lo := 0 }

/-- Decode a 16-byte big-endian buffer into a UUID, returning `none` for any other length. -/
def fromBytes (bs : ByteArray) : Option Uuid :=
  Impl.fromBytes bs

/-- Encode a UUID into a 16-byte big-endian buffer. -/
def toBytes (u : Uuid) : ByteArray :=
  Impl.toBytes u

/--
Construct an RFC 9562 version 4 UUID from 16 bytes, setting the version and variant bits and
preserving the remaining 122 bits. Returns `none` when `bs.size != 16`.
-/
def v4FromBytes (bs : ByteArray) : Option Uuid :=
  Impl.v4FromBytes bs

/-- Return `true` when `u` carries the RFC 9562 version 4 nibble and variant `0b10` bits. -/
def isV4 (u : Uuid) : Bool :=
  Impl.isV4 u

/-- Format a UUID as the canonical 36-character lowercase hyphenated ASCII string. -/
protected def toString (u : Uuid) : String :=
  Impl.toString u

/--
Parse a 36-character hyphenated ASCII hexadecimal UUID string case-insensitively.
Rejects inputs whose UTF-8 byte length is not 36 in O(1) time without allocating a character list.
-/
def parse (s : String) : Option Uuid :=
  Impl.parse s

end Uuid

instance : ToString Uuid := ⟨Uuid.toString⟩

end LeanSwe.Pure.Uuid
