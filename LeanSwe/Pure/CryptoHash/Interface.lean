import LeanSwe.Pure.CryptoHash.Types
import LeanSwe.Pure.CryptoHash.Impl

namespace LeanSwe.Pure.CryptoHash

/--
Compute the FIPS 180-4 SHA-256 digest of `msg`.

The 64-bit padding footer encodes `msg.size * 8` modulo `2^64`. The footer matches exact FIPS 180-4
length encoding without wraparound whenever `msg.size < 2^61`.
-/
def sha256 (msg : ByteArray) : Digest :=
  Impl.sha256 msg

/--
Compute the FIPS 180-4 SHA-512 digest of `msg`.

The 128-bit padding footer encodes `msg.size * 8` modulo `2^128`. The footer matches exact FIPS
180-4 length encoding without wraparound whenever `msg.size < 2^125`.
-/
def sha512 (msg : ByteArray) : Digest :=
  Impl.sha512 msg

/-- Compute the digest of `msg` using `alg`. -/
def digest (alg : HashAlg) (msg : ByteArray) : Digest :=
  match alg with
  | .sha256 => Impl.sha256 msg
  | .sha512 => Impl.sha512 msg

/--
Compute the RFC 2104 HMAC-SHA256 digest of `msg` under `key`.

Because the inner hash prepends a 64-byte block before `msg`, non-wrapping FIPS 180-4 length
encoding holds whenever `msg.size < 2^61 - 64` and `key.size < 2^61`. Structural equality on the
returned `Digest` is not constant-time in compiled machine code.
-/
def hmacSha256 (key msg : ByteArray) : Digest :=
  Impl.hmacSha256 key msg

namespace Digest

/-- Return the algorithm tag of `d`. -/
def alg : Digest → HashAlg
  | .sha256 .. => .sha256
  | .sha512 .. => .sha512

/-- Encode `d` as big-endian bytes (`32` bytes for SHA-256, `64` bytes for SHA-512). -/
def toBytes (d : Digest) : ByteArray :=
  Impl.toBytes d

/--
Decode `bs` as a big-endian digest for `alg`.

Returns `none` unless `bs.size == alg.digestSize`.
-/
def fromBytes (alg : HashAlg) (bs : ByteArray) : Option Digest :=
  Impl.fromBytes alg bs

/-- Encode `d` as lowercase ASCII hexadecimal (`64` chars for SHA-256, `128` chars for SHA-512). -/
def toHex (d : Digest) : String :=
  Impl.toHex d

/--
Parse `s` as ASCII hexadecimal for `alg`, accepting both lowercase and uppercase digits.

Rejects strings whose UTF-8 byte size differs from `alg.hexLength` in O(1) time without copying.
Rejects any non-ASCII or non-hexadecimal byte.
-/
def fromHex (alg : HashAlg) (s : String) : Option Digest :=
  Impl.fromHex alg s

end Digest

instance : ToString Digest := ⟨Digest.toHex⟩

end LeanSwe.Pure.CryptoHash
