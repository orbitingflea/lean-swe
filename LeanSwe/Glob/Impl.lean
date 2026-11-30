import LeanSwe.Glob.Types

namespace LeanSwe.Glob.Internal

open LeanSwe.Glob (GlobErrorKind GlobError)

/-- An item inside a `[...]` character class. -/
inductive CharClassItem where
  /-- Matches a single character `c`. -/
  | single (c : Char)
  /-- Matches any character `x` with `lo ≤ x ∧ x ≤ hi`. -/
  | range (lo hi : Char)
  deriving Repr, BEq, DecidableEq

/-- Parsed `[...]` or `[!...]` character class. -/
structure CharClass where
  /-- `true` if class starts with `!`. -/
  negated : Bool
  /-- List of class items. -/
  items : List CharClassItem
  deriving Repr, BEq, DecidableEq

/-- Atomic matcher within a single `/` path segment. -/
inductive SegAtom where
  /-- Literal character match. -/
  | lit (c : Char)
  /-- Single-character wildcard (`?`). -/
  | anyChar
  /-- Zero-or-more-character wildcard (`*`). -/
  | star
  /-- Bracket character class (`[...]` / `[!...]`). -/
  | charClass (cc : CharClass)
  deriving Repr, BEq, DecidableEq

/-- Parsed representation of one `/` path segment in a glob pattern. -/
inductive SegmentPat where
  /-- Recursive zero-or-more segment wildcard (`**`). -/
  | globStar
  /-- Sequence of intra-segment atoms. -/
  | atoms (xs : Array SegAtom)
  deriving Repr, BEq, DecidableEq

/-- Error returned when a `[` character class lacks a closing `]`. -/
def classUnclosedErr : GlobError :=
  { kind := .unclosedClass, message := "unclosed '[' character class in glob pattern" }

/-- Error returned when a character class `[]` or `[!]` is empty. -/
def classEmptyErr : GlobError :=
  { kind := .emptyClass, message := "empty '[]' character class in glob pattern" }

/-- Error returned when a trailing backslash appears with no character to escape. -/
def trailingEscapeErr : GlobError :=
  { kind := .trailingEscape, message := "trailing escape '\\' in glob pattern" }

/-- Error returned when `[lo-hi]` has `lo > hi`. -/
def invalidRangeErr (lo hi : Char) : GlobError :=
  { kind := .invalidRange
    message := s!"invalid character range '{lo}-{hi}' in glob pattern" }

/-- Split a character list on `sep`, always producing at least one segment. -/
def splitOnChar (sep : Char) (cs : List Char) : List (List Char) :=
  let rec go : List Char → List Char → List (List Char) → List (List Char)
    | [], cur, acc => (cur.reverse :: acc).reverse
    | c :: rest, cur, acc =>
      if c == sep then go rest [] (cur.reverse :: acc)
      else go rest (c :: cur) acc
  go cs [] []

/-- Read one possibly escaped character inside `[...]` and prove the tail strictly shrinks. -/
def readClassAtom :
    (cs : List Char) → Except GlobError (Char × { r : List Char // r.length < cs.length })
  | [] => .error classUnclosedErr
  | '\\' :: [] => .error trailingEscapeErr
  | '\\' :: c :: rest => .ok (c, ⟨rest, by simp; omega⟩)
  | c :: rest => .ok (c, ⟨rest, by simp⟩)

/-- Parse items and closing `]` inside a character class. -/
def parseClassItems :
    (cs : List Char) → List CharClassItem →
      Except GlobError (List CharClassItem × { r : List Char // r.length ≤ cs.length })
  | [], _ => .error classUnclosedErr
  | ']' :: rest, acc =>
    if acc.isEmpty then .error classEmptyErr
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
        let ⟨items, ⟨r, hr⟩⟩ ← parseClassItems afterHi (.range lo hi :: acc)
        return (items, ⟨r, by omega⟩)
      else
        .error (invalidRangeErr lo hi)
    | rest1 =>
      let ⟨items, ⟨r, hr⟩⟩ ← parseClassItems rest1 (.single lo :: acc)
      return (items, ⟨r, by simp only [hAfter] at hLo; omega⟩)
termination_by cs _ => cs.length

/-- Parse the interior and closing `]` of a character class after `[`. -/
def parseCharClass (cs : List Char) :
    Except GlobError (CharClass × { r : List Char // r.length ≤ cs.length }) :=
  match cs with
  | '!' :: rest => do
    let (items, ⟨r, hr⟩) ← parseClassItems rest []
    return ({ negated := true, items }, ⟨r, by simp; omega⟩)
  | other => do
    let (items, ⟨r, hr⟩) ← parseClassItems other []
    return ({ negated := false, items }, ⟨r, hr⟩)

/-- Parse one `/` segment's characters into intra-segment atoms (collapsing adjacent `*`). -/
def parseAtoms : (cs : List Char) → Except GlobError (List SegAtom)
  | [] => .ok []
  | '\\' :: [] => .error trailingEscapeErr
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

/-- Parse one `/` segment into either `.globStar` (`**`) or intra-segment atoms. -/
def parseSegment (seg : List Char) : Except GlobError SegmentPat :=
  if seg == ['*', '*'] then
    .ok .globStar
  else
    (parseAtoms seg).map (.atoms ∘ List.toArray)

/-- Parse all `/` segments in `segs`, coalescing consecutive `globStar` segments. -/
def parseSegList : List (List Char) → Except GlobError (List SegmentPat)
  | [] => .ok []
  | seg :: rest => do
    let p ← parseSegment seg
    let ps ← parseSegList rest
    match p, ps with
    | .globStar, .globStar :: _ => return ps
    | _, _ => return p :: ps

/-- Parse a full glob pattern string into slash-separated segment patterns. -/
def compilePattern (pattern : String) : Except GlobError (Array SegmentPat) :=
  (parseSegList (splitOnChar '/' pattern.toList)).map List.toArray

/-- Test whether `c` satisfies any item in `items`. -/
def matchClassItems (c : Char) : List CharClassItem → Bool
  | [] => false
  | .single x :: rest => (x == c) || matchClassItems c rest
  | .range lo hi :: rest => (decide (lo ≤ c) && decide (c ≤ hi)) || matchClassItems c rest

/-- Test whether `c` matches parsed character class `cc`. -/
def matchCharClass (cc : CharClass) (c : Char) : Bool :=
  let hit := matchClassItems c cc.items
  if cc.negated then !hit else hit

private def matchSeqGo {α β : Type} (isStar : α → Bool) (matchOne : α → β → Bool)
    (pat : Array α) (input : Array β)
    (px nx nextPx nextNx : Nat) (h : nextPx ≤ px) : Bool :=
  if hpx : px < pat.size then
    let p := pat[px]
    if isStar p then
      matchSeqGo isStar matchOne pat input (px + 1) nx (px + 1) (nx + 1) (Nat.le_refl _)
    else if (if hnx : nx < input.size then matchOne p input[nx] else false) then
      matchSeqGo isStar matchOne pat input (px + 1) (nx + 1) nextPx nextNx (by omega)
    else if 0 < nextNx ∧ nextNx ≤ input.size then
      matchSeqGo isStar matchOne pat input nextPx nextNx nextPx (nextNx + 1) (Nat.le_refl _)
    else
      false
  else if nx < input.size then
    if 0 < nextNx ∧ nextNx ≤ input.size then
      matchSeqGo isStar matchOne pat input nextPx nextNx nextPx (nextNx + 1) (Nat.le_refl _)
    else
      false
  else
    true
termination_by (pat.size - nextPx, input.size + 1 - nextNx, pat.size - px)

/-- Single-backtrack-point wildcard sequence matcher (`O(|pat| * |input|)` worst case). -/
private def matchSeq {α β : Type} (isStar : α → Bool) (matchOne : α → β → Bool)
    (pat : Array α) (input : Array β) : Bool :=
  matchSeqGo isStar matchOne pat input 0 0 0 0 (Nat.le_refl 0)

private def isStarAtom : SegAtom → Bool
  | .star => true
  | _ => false

private def matchAtom (a : SegAtom) (c : Char) : Bool :=
  match a with
  | .lit p => p == c
  | .anyChar => true
  | .charClass cc => matchCharClass cc c
  | .star => false

/-- Match parsed intra-segment atoms against characters of a single path segment. -/
def matchSegAtoms (atoms : Array SegAtom) (cs : Array Char) : Bool :=
  matchSeq isStarAtom matchAtom atoms cs

private def isGlobStarPat : SegmentPat → Bool
  | .globStar => true
  | .atoms _ => false

private def matchSegPat (p : SegmentPat) (s : Array Char) : Bool :=
  match p with
  | .atoms a => matchSegAtoms a s
  | .globStar => false

/-- Match compiled segment patterns against slash-separated path segments. -/
def matchSegPats (pats : Array SegmentPat) (segs : Array (Array Char)) : Bool :=
  matchSeq isGlobStarPat matchSegPat pats segs

private def splitPath (path : String) : Array (Array Char) :=
  (splitOnChar '/' path.toList).toArray.map List.toArray

/-- Filter `paths` against an already-compiled pattern `pats`. -/
def filterCompiled (pats : Array SegmentPat) (paths : Array String) : Array String :=
  paths.filter fun p => matchSegPats pats (splitPath p)

/-- Escape glob metacharacters in `cs` while leaving `/` intact. -/
def escapeChars : List Char → List Char
  | [] => []
  | c :: cs =>
    if c == '*' || c == '?' || c == '[' || c == ']' || c == '\\' then
      '\\' :: c :: escapeChars cs
    else
      c :: escapeChars cs

/-- Validate glob pattern syntax without matching against a path. -/
def validate (pattern : String) : Except GlobError Unit := do
  let _ ← compilePattern pattern
  return ()

/-- Return `true` iff `pattern` matches slash-separated `path`. -/
def isMatch (pattern path : String) : Except GlobError Bool := do
  let pats ← compilePattern pattern
  return matchSegPats pats (splitPath path)

/-- Filter `paths` in order, keeping elements matching `pattern`. -/
def filter (pattern : String) (paths : Array String) : Except GlobError (Array String) := do
  let pats ← compilePattern pattern
  return filterCompiled pats paths

/-- Count elements of `paths` matching `pattern`. -/
def countMatches (pattern : String) (paths : Array String) : Except GlobError Nat := do
  let kept ← filter pattern paths
  return kept.size

/-- Escape glob metacharacters (`*`, `?`, `[`, `]`, `\`) while preserving `/` separators. -/
def escape (literal : String) : String :=
  String.ofList (escapeChars literal.toList)

end LeanSwe.Glob.Internal
