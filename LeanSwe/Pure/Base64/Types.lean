namespace LeanSwe.Pure.Base64

/-- RFC 4648 Base64 encoding variant. -/
inductive Variant where
  /-- Standard Base64 alphabet (RFC 4648 §4) with canonical `'='` padding. -/
  | standard
  /-- URL-safe Base64 alphabet (RFC 4648 §5), strictly unpadded. -/
  | urlSafe
  deriving BEq, DecidableEq, Hashable, Ord, Repr, Inhabited

end LeanSwe.Pure.Base64
