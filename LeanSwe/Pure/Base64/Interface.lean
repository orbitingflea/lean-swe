import LeanSwe.Pure.Base64.Types
import LeanSwe.Pure.Base64.Impl

namespace LeanSwe.Pure.Base64

/--
Encode `data` as an ASCII RFC 4648 Base64 string using `v`.

`.standard` produces canonical `'='` padding (RFC 4648 §4). `.urlSafe` omits padding (RFC 4648 §5, §3.2).
-/
def encodeWith (v : Variant) (data : ByteArray) : String :=
  Impl.encodeWith v data

/--
Decode an RFC 4648 Base64 string `s` using `v`, returning `none` on any malformed input.

Enforces canonical zero unused pad bits (RFC 4648 §3.5), rejects whitespace, non-ASCII UTF-8 bytes,
and cross-alphabet characters. `.standard` requires canonical `'='` padding; `.urlSafe` is strictly
unpadded (RFC 4648 §3.2 padding omitted; `'='` is always rejected). Invalid lengths are rejected in
O(1) time without allocation; non-empty valid-length strings pre-allocate `(3 * n) / 4` bytes of
buffer capacity, where `n = s.utf8ByteSize`.
-/
def decodeWith (v : Variant) (s : String) : Option ByteArray :=
  Impl.decodeWith v s

/-- Encode `data` using the padded RFC 4648 §4 standard Base64 alphabet. -/
def encode (data : ByteArray) : String :=
  Impl.encodeWith .standard data

/--
Decode a canonically padded RFC 4648 §4 standard Base64 string.

Enforces canonical zero unused pad bits (RFC 4648 §3.5). Rejects inputs with `s.utf8ByteSize % 4 ≠ 0`
in O(1) time without allocation; non-empty valid-length strings pre-allocate `(3 * n) / 4` bytes of
buffer capacity, where `n = s.utf8ByteSize`.
-/
def decode (s : String) : Option ByteArray :=
  Impl.decodeWith .standard s

/-- Encode `data` using the unpadded RFC 4648 §5 URL-safe Base64 alphabet. -/
def encodeUrl (data : ByteArray) : String :=
  Impl.encodeWith .urlSafe data

/--
Decode a strictly unpadded RFC 4648 §5 URL-safe Base64 string (RFC 4648 §3.2 padding omitted;
`'='` is always rejected).

Enforces canonical zero unused pad bits (RFC 4648 §3.5). Rejects inputs with `s.utf8ByteSize % 4 = 1`
in O(1) time without allocation; non-empty valid-length strings pre-allocate `(3 * n) / 4` bytes of
buffer capacity, where `n = s.utf8ByteSize`.
-/
def decodeUrl (s : String) : Option ByteArray :=
  Impl.decodeWith .urlSafe s

end LeanSwe.Pure.Base64
