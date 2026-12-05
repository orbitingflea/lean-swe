namespace LeanSwe.Pure.Uuid

/--
A 128-bit RFC 9562 UUID stored in two big-endian 64-bit words.

`hi` holds bytes 0 through 7 and `lo` holds bytes 8 through 15.
-/
structure Uuid where
  hi : UInt64
  lo : UInt64
  deriving BEq, DecidableEq, Hashable, Ord, Repr, Inhabited

end LeanSwe.Pure.Uuid
