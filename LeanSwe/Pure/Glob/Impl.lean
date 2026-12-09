import LeanSwe.Pure.Glob.Types

namespace LeanSwe.Pure.Glob.Impl

inductive CharClassItem where
  | single (c : Char)
  | range (lo hi : Char)
  deriving BEq, DecidableEq, Repr, Inhabited

structure CharClass where
  negated : Bool
  items : List CharClassItem
  deriving BEq, DecidableEq, Repr, Inhabited

inductive SegAtom where
  | lit (c : Char)
  | anyChar
  | star
  | charClass (cc : CharClass)
  deriving BEq, DecidableEq, Repr, Inhabited

inductive SegmentPat where
  | globStar
  | atoms (xs : Array SegAtom)
  deriving BEq, DecidableEq, Repr, Inhabited

def splitOnCharGo (sep : Char) : List Char → List Char → List (List Char) → List (List Char)
  | [], cur, acc => (cur.reverse :: acc).reverse
  | c :: rest, cur, acc =>
    if c == sep then splitOnCharGo sep rest [] (cur.reverse :: acc)
    else splitOnCharGo sep rest (c :: cur) acc

def splitOnChar (sep : Char) (cs : List Char) : List (List Char) :=
  splitOnCharGo sep cs [] []

private def readClassAtom :
    (cs : List Char) → Except GlobError (Char × { r : List Char // r.length < cs.length })
  | [] => .error .unclosedClass
  | '\\' :: [] => .error .trailingEscape
  | '\\' :: c :: rest => .ok (c, ⟨rest, by simp; omega⟩)
  | c :: rest => .ok (c, ⟨rest, by simp⟩)

private def parseClassItems :
    (cs : List Char) → List CharClassItem →
      Except GlobError (List CharClassItem × { r : List Char // r.length ≤ cs.length })
  | [], _ => .error .unclosedClass
  | ']' :: rest, acc =>
    if acc.isEmpty then .error .emptyClass
    else .ok (acc.reverse, ⟨rest, by simp⟩)
  | c :: rest, acc => do
    let (lo, ⟨afterLo, hLo⟩) ← readClassAtom (c :: rest)
    match hAfter : afterLo with
    | '-' :: ']' :: tail =>
      .ok ((.single '-' :: .single lo :: acc).reverse,
        ⟨tail, by simp only [hAfter, List.length_cons] at hLo ⊢; omega⟩)
    | '-' :: rest2 =>
      let (hi, ⟨afterHi, hHi⟩) ← readClassAtom rest2
      have hSub : afterHi.length < (c :: rest).length := by
        simp only [hAfter, List.length_cons] at hLo ⊢; omega
      if lo ≤ hi then
        let (items, ⟨r, hr⟩) ← parseClassItems afterHi (.range lo hi :: acc)
        return (items, ⟨r, by omega⟩)
      else
        .error .invalidRange
    | rest1 =>
      let (items, ⟨r, hr⟩) ← parseClassItems rest1 (.single lo :: acc)
      return (items, ⟨r, by simp only [hAfter] at hLo; omega⟩)
termination_by cs _ => cs.length

private def parseCharClass :
    (cs : List Char) → Except GlobError (CharClass × { r : List Char // r.length ≤ cs.length })
  | '!' :: rest => do
    let (items, ⟨r, hr⟩) ← parseClassItems rest []
    return ({ negated := true, items }, ⟨r, by simp; omega⟩)
  | other => do
    let (items, ⟨r, hr⟩) ← parseClassItems other []
    return ({ negated := false, items }, ⟨r, hr⟩)

def parseAtoms : (cs : List Char) → Except GlobError (List SegAtom)
  | [] => .ok []
  | '\\' :: [] => .error .trailingEscape
  | '\\' :: c :: rest => do
    let tail ← parseAtoms rest
    return .lit c :: tail
  | '*' :: rest => do
    let tail ← parseAtoms rest
    match tail with
    | .star :: _ => return tail
    | _ => return .star :: tail
  | '?' :: rest => do
    let tail ← parseAtoms rest
    return .anyChar :: tail
  | '[' :: rest => do
    let (cc, ⟨after, _⟩) ← parseCharClass rest
    let tail ← parseAtoms after
    return .charClass cc :: tail
  | c :: rest => do
    let tail ← parseAtoms rest
    return .lit c :: tail
termination_by cs => cs.length

def parseSegment (seg : List Char) : Except GlobError SegmentPat :=
  if seg == ['*', '*'] then
    .ok .globStar
  else
    (parseAtoms seg).map (.atoms ∘ List.toArray)

def parseSegList : List (List Char) → Except GlobError (List SegmentPat)
  | [] => .ok []
  | seg :: rest => do
    let p ← parseSegment seg
    let ps ← parseSegList rest
    match p, ps with
    | .globStar, .globStar :: _ => return ps
    | _, _ => return p :: ps

def anchorGlobStars (multiSeg : Bool) (ps : List SegmentPat) : List SegmentPat :=
  let anySeg : SegmentPat := .atoms #[.star]
  if multiSeg && ps == [.globStar] then
    [anySeg, anySeg, .globStar]
  else
    let ps : List SegmentPat :=
      match ps with
      | .globStar :: .atoms #[] :: rest => .globStar :: anySeg :: .atoms #[] :: rest
      | _ => ps
    match ps.reverse with
    | .globStar :: prev :: revRest => revRest.reverse ++ [prev, anySeg, .globStar]
    | _ => ps

def compilePattern (pattern : String) : Except GlobError (Array SegmentPat) :=
  let segs := splitOnChar '/' pattern.toList
  let multiSeg := match segs with
    | _ :: _ :: _ => true
    | _ => false
  (parseSegList segs).map (List.toArray ∘ anchorGlobStars multiSeg)

def matchClassItems (c : Char) : List CharClassItem → Bool
  | [] => false
  | .single x :: rest => (x == c) || matchClassItems c rest
  | .range lo hi :: rest => (decide (lo ≤ c) && decide (c ≤ hi)) || matchClassItems c rest

def matchCharClass (cc : CharClass) (c : Char) : Bool :=
  let hit := matchClassItems c cc.items
  if cc.negated then !hit else hit

def matchSeqGo {α β : Type} [Inhabited α] [Inhabited β]
    (isStar : α → Bool) (matchOne : α → β → Bool)
    (pat : Array α) (input : Array β)
    (base off nx nextNx : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    let px := base + off
    match Nat.blt px pat.size with
    | true =>
      let p := pat.getD px default
      match isStar p with
      | true => matchSeqGo isStar matchOne pat input (px + 1) 0 nx (nx + 1) fuel
      | false =>
        let hit :=
          match Nat.blt nx input.size with
          | true => matchOne p (input.getD nx default)
          | false => false
        match hit with
        | true => matchSeqGo isStar matchOne pat input base (off + 1) (nx + 1) nextNx fuel
        | false =>
          match Nat.blt 0 nextNx && Nat.ble nextNx input.size with
          | true => matchSeqGo isStar matchOne pat input base 0 nextNx (nextNx + 1) fuel
          | false => false
    | false =>
      match Nat.blt nx input.size with
      | true =>
        match Nat.blt 0 nextNx && Nat.ble nextNx input.size with
        | true => matchSeqGo isStar matchOne pat input base 0 nextNx (nextNx + 1) fuel
        | false => false
      | false => true

def matchSeq {α β : Type} [Inhabited α] [Inhabited β]
    (isStar : α → Bool) (matchOne : α → β → Bool)
    (pat : Array α) (input : Array β) : Bool :=
  matchSeqGo isStar matchOne pat input 0 0 0 0 ((pat.size + 1) * (input.size + 2))

def isStarAtom : SegAtom → Bool
  | .star => true
  | _ => false

def matchAtom (a : SegAtom) (c : Char) : Bool :=
  match a with
  | .lit p => p == c
  | .anyChar => true
  | .charClass cc => matchCharClass cc c
  | .star => false

def matchSegAtoms (atoms : Array SegAtom) (cs : Array Char) : Bool :=
  matchSeq isStarAtom matchAtom atoms cs

def isGlobStarPat : SegmentPat → Bool
  | .globStar => true
  | .atoms _ => false

def matchSegPat (p : SegmentPat) (s : Array Char) : Bool :=
  match p with
  | .atoms a => matchSegAtoms a s
  | .globStar => false

def matchSegPats (pats : Array SegmentPat) (segs : Array (Array Char)) : Bool :=
  matchSeq isGlobStarPat matchSegPat pats segs

def splitPath (path : String) : Array (Array Char) :=
  (splitOnChar '/' path.toList).toArray.map List.toArray

def escapeChars : List Char → List Char
  | [] => []
  | c :: cs =>
    if c == '*' || c == '?' || c == '[' || c == ']' || c == '\\' then
      '\\' :: c :: escapeChars cs
    else
      c :: escapeChars cs

def validate (pattern : String) : Except GlobError Unit := do
  let _ ← compilePattern pattern
  return ()

def isMatch (pattern path : String) : Except GlobError Bool := do
  let pats ← compilePattern pattern
  return matchSegPats pats (splitPath path)

def filter (pattern : String) (paths : Array String) : Except GlobError (Array String) := do
  let pats ← compilePattern pattern
  return paths.filter fun p => matchSegPats pats (splitPath p)

def escape (literal : String) : String :=
  String.ofList (escapeChars literal.toList)

end LeanSwe.Pure.Glob.Impl
