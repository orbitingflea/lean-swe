namespace LeanSweProofs.World

private def dotBytes : ByteArray := ⟨#[0x2e]⟩
private def dotDotBytes : ByteArray := ⟨#[0x2e, 0x2e]⟩

structure AbsPath where
  segments : List ByteArray := []
  deriving BEq, DecidableEq, Hashable, Inhabited

def AbsPath.root : AbsPath := ⟨[]⟩

def AbsPath.isValidSegment (seg : ByteArray) : Bool :=
  !seg.isEmpty && !seg.data.contains 0 && !seg.data.contains 0x2f &&
    seg != dotBytes && seg != dotDotBytes

def AbsPath.isValid (p : AbsPath) : Bool :=
  p.segments.all isValidSegment

def AbsPath.parent? (p : AbsPath) : Option AbsPath :=
  match p.segments with
  | [] => none
  | segs => some ⟨segs.dropLast⟩

end LeanSweProofs.World
