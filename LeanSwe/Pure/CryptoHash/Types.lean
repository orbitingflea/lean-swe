namespace LeanSwe.Pure.CryptoHash

/-- Supported cryptographic hash algorithms. -/
inductive HashAlg where
  | sha256
  | sha512
  deriving BEq, DecidableEq, Hashable, Ord, Repr, Inhabited

namespace HashAlg

/-- Return the digest width in bytes (`32` for SHA-256, `64` for SHA-512). -/
def digestSize : HashAlg → Nat
  | .sha256 => 32
  | .sha512 => 64

/--
Return the hexadecimal digest length in ASCII characters (`64` for SHA-256, `128` for SHA-512).
-/
def hexLength : HashAlg → Nat
  | .sha256 => 64
  | .sha512 => 128

end HashAlg

/--
Fixed-size digest tagged by algorithm (`32` bytes for SHA-256, `64` bytes for SHA-512).

Derived equality is structural and is not constant-time in compiled machine code. Derived `Ord`
orders `sha256` before `sha512`, and within each algorithm matches big-endian lexicographic byte
and lowercase hexadecimal order.
-/
inductive Digest where
  | sha256 (h0 h1 h2 h3 h4 h5 h6 h7 : UInt32)
  | sha512 (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64)
  deriving BEq, DecidableEq, Hashable, Ord, Repr, Inhabited

end LeanSwe.Pure.CryptoHash
