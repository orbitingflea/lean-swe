/-!
Normalized absolute POSIX byte paths shared across `LeanSweProofs.World` slices.

Representing a path as its list of raw-byte segments eliminates leading/trailing slash and
duplicate-separator ambiguities. Root (`/`) is the empty segment list `[]`.
-/

namespace LeanSweProofs.World

private def dotBytes : ByteArray := ⟨#[0x2e]⟩
private def dotDotBytes : ByteArray := ⟨#[0x2e, 0x2e]⟩

/-- Normalized absolute byte path stored as raw-byte path segments (`[]` denotes `/`). -/
structure AbsPath where
  segments : List ByteArray := []
  deriving BEq, DecidableEq, Hashable, Inhabited

/-- Root directory path (`/`). -/
def AbsPath.root : AbsPath := ⟨[]⟩

/-- True iff `seg` is non-empty, contains no NUL or `'/'`, and is neither `.` nor `..`. -/
def AbsPath.isValidSegment (seg : ByteArray) : Bool :=
  !seg.isEmpty && !seg.data.contains 0 && !seg.data.contains 0x2f &&
    seg != dotBytes && seg != dotDotBytes

/-- True iff every segment of `p` is valid (so `p` represents a normalized absolute path). -/
def AbsPath.isValid (p : AbsPath) : Bool :=
  p.segments.all isValidSegment

/-- Parent directory of a non-root path, or `none` for root (`/`). -/
def AbsPath.parent? (p : AbsPath) : Option AbsPath :=
  match p.segments with
  | [] => none
  | segs => some ⟨segs.dropLast⟩

end LeanSweProofs.World
