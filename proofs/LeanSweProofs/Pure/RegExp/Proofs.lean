import LeanSwe.Pure.RegExp.Interface

namespace LeanSweProofs.Pure.RegExp

open LeanSwe.Pure.RegExp

abbrev IsAsciiDigit (c : Char) : Prop :=
  '0' ≤ c ∧ c ≤ '9'

abbrev IsAsciiWord (c : Char) : Prop :=
  ('a' ≤ c ∧ c ≤ 'z') ∨ ('A' ≤ c ∧ c ≤ 'Z') ∨ ('0' ≤ c ∧ c ≤ '9') ∨ c = '_'

abbrev IsAsciiSpace (c : Char) : Prop :=
  c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r' ∨ c.toNat = 0x0B ∨ c.toNat = 0x0C

def IsRegexSpecial (c : Char) : Prop :=
  c = '(' ∨ c = ')' ∨ c = '|' ∨ c = '^' ∨ c = '$' ∨ c = '.' ∨
    c = '*' ∨ c = '+' ∨ c = '?' ∨ c = '{' ∨ c = '}' ∨ c = '[' ∨ c = '\\'

def RegexEscapableMeta (inClass : Bool) (c : Char) : Prop :=
  c = '.' ∨ c = '*' ∨ c = '+' ∨ c = '?' ∨ c = '(' ∨ c = ')' ∨
    c = '[' ∨ c = ']' ∨ c = '{' ∨ c = '}' ∨ c = '|' ∨ c = '^' ∨
    c = '$' ∨ c = '\\' ∨ (inClass = true ∧ c = '-')

inductive RegexShorthand where
  | digit
  | nonDigit
  | word
  | nonWord
  | space
  | nonSpace

inductive RegexClassAtom where
  | char (c : Char)
  | shorthand (s : RegexShorthand)

inductive RegexClassItem where
  | single (c : Char)
  | range (lo hi : Char)
  | shorthand (s : RegexShorthand)

def RegexClassAtom.toItem : RegexClassAtom → RegexClassItem
  | .char c => .single c
  | .shorthand s => .shorthand s

structure RegexCharClass where
  negated : Bool
  items : List RegexClassItem

inductive RegexAtomPred where
  | lit (c : Char)
  | anyNonNewline
  | shorthand (s : RegexShorthand)
  | charClass (cc : RegexCharClass)

inductive RegexExpr where
  | empty
  | atom (pred : RegexAtomPred)
  | anchorStart
  | anchorEnd
  | seq (lhs rhs : RegexExpr)
  | alt (lhs rhs : RegexExpr)
  | rep (body : RegexExpr) (min : Nat) (max? : Option Nat)

def regexExpandedSize : RegexExpr → Nat
  | .empty => 1
  | .atom _ => 1
  | .anchorStart => 1
  | .anchorEnd => 1
  | .seq lhs rhs => 1 + regexExpandedSize lhs + regexExpandedSize rhs
  | .alt lhs rhs => 1 + regexExpandedSize lhs + regexExpandedSize rhs
  | .rep body min max? =>
    let count := match max? with
      | some maxVal => maxVal
      | none => if min == 0 then 1 else min
    1 + count * regexExpandedSize body

inductive RegexSyntaxKind where
  | expr
  | branch
  | piece
  | atom

def RegexDigits (ds : List Char) (n : Nat) : Prop :=
  ds ≠ [] ∧
    (∀ c ∈ ds, IsAsciiDigit c) ∧
    n = ds.foldl (fun a c => a * 10 + (c.toNat - 0x30)) 0 ∧
    n ≤ maxRepetitionCount

inductive RegexQuantifier : List Char → Nat → Option Nat → Prop where
  | star : RegexQuantifier ['*'] 0 none
  | plus : RegexQuantifier ['+'] 1 none
  | question : RegexQuantifier ['?'] 0 (some 1)
  | exact {ds : List Char} {n : Nat} :
      RegexDigits ds n →
      RegexQuantifier ('{' :: ds ++ ['}']) n (some n)
  | atLeast {ds : List Char} {n : Nat} :
      RegexDigits ds n →
      RegexQuantifier ('{' :: ds ++ [',', '}']) n none
  | between {ds1 ds2 : List Char} {m n : Nat} :
      RegexDigits ds1 m →
      RegexDigits ds2 n →
      m ≤ n →
      RegexQuantifier ('{' :: ds1 ++ ',' :: ds2 ++ ['}']) m (some n)

inductive RegexEscape (inClass : Bool) : List Char → RegexClassAtom → Prop where
  | digit : RegexEscape inClass ['\\', 'd'] (.shorthand .digit)
  | nonDigit : RegexEscape inClass ['\\', 'D'] (.shorthand .nonDigit)
  | word : RegexEscape inClass ['\\', 'w'] (.shorthand .word)
  | nonWord : RegexEscape inClass ['\\', 'W'] (.shorthand .nonWord)
  | space : RegexEscape inClass ['\\', 's'] (.shorthand .space)
  | nonSpace : RegexEscape inClass ['\\', 'S'] (.shorthand .nonSpace)
  | newline : RegexEscape inClass ['\\', 'n'] (.char '\n')
  | carriage : RegexEscape inClass ['\\', 'r'] (.char '\r')
  | tab : RegexEscape inClass ['\\', 't'] (.char '\t')
  | escapedMeta (c : Char) (h : RegexEscapableMeta inClass c) :
      RegexEscape inClass ['\\', c] (.char c)

inductive RegexClassAtomSyntax : List Char → RegexClassAtom → Prop where
  | esc {tok : List Char} {a : RegexClassAtom} :
      RegexEscape true tok a →
      RegexClassAtomSyntax tok a
  | lit (c : Char) (hneClose : c ≠ ']') (hneEsc : c ≠ '\\') :
      RegexClassAtomSyntax [c] (.char c)

inductive RegexClassItemsSyntax : List Char → List RegexClassItem → Prop where
  | nil : RegexClassItemsSyntax [] []
  | trailingHyphen {tok : List Char} {a : RegexClassAtom} :
      RegexClassAtomSyntax tok a →
      RegexClassItemsSyntax (tok ++ ['-']) [a.toItem, .single '-']
  | range {tok1 tok2 rest : List Char} {lo hi : Char} {items : List RegexClassItem} :
      RegexClassAtomSyntax tok1 (.char lo) →
      RegexClassAtomSyntax tok2 (.char hi) →
      lo ≤ hi →
      RegexClassItemsSyntax rest items →
      RegexClassItemsSyntax (tok1 ++ '-' :: tok2 ++ rest) (.range lo hi :: items)
  | item {tok rest : List Char} {a : RegexClassAtom} {items : List RegexClassItem} :
      RegexClassAtomSyntax tok a →
      rest.head? ≠ some '-' →
      RegexClassItemsSyntax rest items →
      RegexClassItemsSyntax (tok ++ rest) (a.toItem :: items)

def RegexClassSyntax (cs : List Char) (cc : RegexCharClass) : Prop :=
  ∃ body,
    cc.items ≠ [] ∧
    (cc.negated = false → body.head? ≠ some '^') ∧
    RegexClassItemsSyntax body cc.items ∧
    cs = '[' :: (if cc.negated = true then '^' :: body else body) ++ [']']

inductive RegexSyntax : RegexSyntaxKind → List Char → RegexExpr → Prop where
  | branch {s : List Char} {e : RegexExpr} :
      RegexSyntax .branch s e →
      RegexSyntax .expr s e
  | alt {s1 s2 : List Char} {e1 e2 : RegexExpr} :
      RegexSyntax .branch s1 e1 →
      RegexSyntax .expr s2 e2 →
      RegexSyntax .expr (s1 ++ '|' :: s2) (.alt e1 e2)
  | empty : RegexSyntax .branch [] .empty
  | single {s : List Char} {e : RegexExpr} :
      RegexSyntax .piece s e →
      RegexSyntax .branch s e
  | seq {s1 s2 : List Char} {e1 e2 : RegexExpr} :
      RegexSyntax .piece s1 e1 →
      RegexSyntax .branch s2 e2 →
      s2 ≠ [] →
      RegexSyntax .branch (s1 ++ s2) (.seq e1 e2)
  | anchorStart : RegexSyntax .piece ['^'] .anchorStart
  | anchorEnd : RegexSyntax .piece ['$'] .anchorEnd
  | atom {s : List Char} {e : RegexExpr} :
      RegexSyntax .atom s e →
      RegexSyntax .piece s e
  | quant {sa sq : List Char} {e : RegexExpr} {min : Nat} {max? : Option Nat} :
      RegexSyntax .atom sa e →
      RegexQuantifier sq min max? →
      RegexSyntax .piece (sa ++ sq) (.rep e min max?)
  | lit (c : Char) (h : ¬ IsRegexSpecial c) :
      RegexSyntax .atom [c] (.atom (.lit c))
  | any : RegexSyntax .atom ['.'] (.atom .anyNonNewline)
  | escChar {s : List Char} {c : Char} :
      RegexEscape false s (.char c) →
      RegexSyntax .atom s (.atom (.lit c))
  | escShorthand {s : List Char} {sh : RegexShorthand} :
      RegexEscape false s (.shorthand sh) →
      RegexSyntax .atom s (.atom (.shorthand sh))
  | charClass {s : List Char} {cc : RegexCharClass} :
      RegexClassSyntax s cc →
      RegexSyntax .atom s (.atom (.charClass cc))
  | group {s : List Char} {e : RegexExpr} :
      RegexSyntax .expr s e →
      RegexSyntax .atom ('(' :: s ++ [')']) e

def RegexShorthandMatch : RegexShorthand → Char → Prop
  | .digit, c => IsAsciiDigit c
  | .nonDigit, c => ¬ IsAsciiDigit c
  | .word, c => IsAsciiWord c
  | .nonWord, c => ¬ IsAsciiWord c
  | .space, c => IsAsciiSpace c
  | .nonSpace, c => ¬ IsAsciiSpace c

def RegexClassItemMatch : RegexClassItem → Char → Prop
  | .single x, c => x = c
  | .range lo hi, c => lo ≤ c ∧ c ≤ hi
  | .shorthand s, c => RegexShorthandMatch s c

def RegexPredMatch : RegexAtomPred → Char → Prop
  | .lit x, c => x = c
  | .anyNonNewline, c => c ≠ '\n'
  | .shorthand s, c => RegexShorthandMatch s c
  | .charClass cc, c =>
    let hit := ∃ item ∈ cc.items, RegexClassItemMatch item c
    if cc.negated = true then ¬ hit else hit

inductive RegexRepeat (len : Nat) (R : Nat → Nat → Prop) : Nat → Nat → Nat → Prop where
  | zero {i : Nat} (hi : i ≤ len) : RegexRepeat len R 0 i i
  | succ {k i mid j : Nat} :
      R i mid →
      RegexRepeat len R k mid j →
      RegexRepeat len R (k + 1) i j

def RegexMatch (cs : List Char) : RegexExpr → Nat → Nat → Prop
  | .empty, i, j => i ≤ cs.length ∧ i = j
  | .atom pred, i, j => ∃ c, cs[i]? = some c ∧ RegexPredMatch pred c ∧ j = i + 1
  | .anchorStart, i, j => i = 0 ∧ j = 0
  | .anchorEnd, i, j => i = cs.length ∧ j = cs.length
  | .seq lhs rhs, i, j => ∃ mid, RegexMatch cs lhs i mid ∧ RegexMatch cs rhs mid j
  | .alt lhs rhs, i, j => RegexMatch cs lhs i j ∨ RegexMatch cs rhs i j
  | .rep body min max?, i, j =>
    ∃ k, min ≤ k ∧ (∀ max, max? = some max → k ≤ max) ∧
      RegexRepeat cs.length (RegexMatch cs body) k i j

def RegexSpanMatch (pattern haystack : String) (start stop : Nat) : Prop :=
  ∃ e, RegexSyntax .expr pattern.toList e ∧ RegexMatch haystack.toList e start stop

def LeftmostLongestFrom (pattern haystack : String) (fromPos : Nat) (sp : MatchSpan) : Prop :=
  fromPos ≤ sp.start ∧
    RegexSpanMatch pattern haystack sp.start sp.stop ∧
    sp.start ≤ sp.stop ∧
    sp.stop ≤ haystack.length ∧
    sp.matched = String.ofList ((haystack.toList.drop sp.start).take (sp.stop - sp.start)) ∧
    (∀ s' e', fromPos ≤ s' → s' < sp.start → ¬ RegexSpanMatch pattern haystack s' e') ∧
    (∀ e', e' > sp.stop → ¬ RegexSpanMatch pattern haystack sp.start e')

def FindAllSpec (pattern haystack : String) (spans : Array MatchSpan) : Prop :=
  (∀ i (hi : i < spans.size),
    let fromPos :=
      if h0 : i = 0 then 0
      else
        let prev := spans[i - 1]'(Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.zero_lt_one) hi)
        if prev.start = prev.stop then prev.stop + 1 else prev.stop
    LeftmostLongestFrom pattern haystack fromPos spans[i]) ∧
  let endPos :=
    if h0 : spans.size = 0 then 0
    else
      let last := spans[spans.size - 1]'(Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.zero_lt_one)
      if last.start = last.stop then last.stop + 1 else last.stop
  ∀ s e, endPos ≤ s → ¬ RegexSpanMatch pattern haystack s e

def SplitBySpec (haystack : String) (spans : Array MatchSpan) (parts : Array String) : Prop :=
  parts.size = spans.size + 1 ∧
    ∀ k (hk : k < parts.size),
      let prevEnd := if k = 0 then 0 else (spans[k - 1]?.map MatchSpan.stop).getD 0
      let nextStart := (spans[k]?.map MatchSpan.start).getD haystack.length
      parts[k] = String.ofList ((haystack.toList.drop prevEnd).take (nextStart - prevEnd))

private theorem getElem?_push_inv {α : Type} {xs : Array α} {x y : α} {i : Nat}
    (h : (xs.push x)[i]? = some y) : xs[i]? = some y ∨ y = x := by
  by_cases hi : i < xs.size
  · left
    rw [Array.getElem?_push_lt hi] at h
    rw [Array.getElem?_eq_getElem hi]
    exact h
  · by_cases heq : i = xs.size
    · right
      subst heq
      rw [Array.getElem?_push_size] at h
      exact (Option.some.inj h).symm
    · rw [Array.getElem?_eq_none (by simp; omega)] at h
      cases h

private theorem getElem?_some_lt {α : Type} {xs : Array α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.size := by
  by_cases hlt : i < xs.size
  · exact hlt
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h
    cases h

private theorem getElem?_none_ge {α : Type} {xs : Array α} {i : Nat}
    (h : xs[i]? = none) : xs.size ≤ i := by
  by_cases hle : xs.size ≤ i
  · exact hle
  · rw [Array.getElem?_eq_getElem (Nat.lt_of_not_ge hle)] at h
    cases h

private theorem take_eq_take_append_slice {α : Type} (l : List α) {i j : Nat} (hij : i ≤ j) :
    l.take j = l.take i ++ (l.drop i).take (j - i) := by
  rw [← List.take_add, Nat.add_sub_cancel' hij]

private theorem array_take_succ {α : Type} (cs : Array α) {i : Nat} {c : α}
    (h : cs[i]? = some c) : cs.toList.take (i + 1) = cs.toList.take i ++ [c] := by
  have hlt : i < cs.size := getElem?_some_lt h
  rw [Array.getElem?_eq_getElem hlt] at h
  have hc : cs.toList[i]'(by simpa using hlt) = c := Option.some.inj h
  simpa [hc] using List.take_succ_eq_append_getElem (l := cs.toList) (i := i) (by simpa using hlt)

private theorem array_slice_cons {α : Type} (cs : Array α) {i j : Nat} {c : α}
    (hij : i < j) (h : cs[i]? = some c) :
    (cs.toList.drop i).take (j - i) = c :: (cs.toList.drop (i + 1)).take (j - (i + 1)) := by
  have hlt : i < cs.size := getElem?_some_lt h
  rw [Array.getElem?_eq_getElem hlt] at h
  have hc : cs.toList[i]'(by simpa using hlt) = c := Option.some.inj h
  have hdrop : cs.toList.drop i = c :: cs.toList.drop (i + 1) :=
    hc ▸ List.drop_eq_getElem_cons (by simpa using hlt)
  have hsub : j - i = (j - (i + 1)) + 1 := by omega
  rw [hdrop, hsub, List.take_succ_cons]

private theorem toSpecShorthand_match (s : Impl.Shorthand) (c : Char) :
    RegexShorthandMatch (match s with
      | Impl.Shorthand.digit => .digit
      | Impl.Shorthand.nonDigit => .nonDigit
      | Impl.Shorthand.word => .word
      | Impl.Shorthand.nonWord => .nonWord
      | Impl.Shorthand.space => .space
      | Impl.Shorthand.nonSpace => .nonSpace) c ↔ Impl.matchShorthand s c = true := by
  have hd : IsAsciiDigit c ↔ Impl.isAsciiDigit c = true := by
    simp [IsAsciiDigit, Impl.isAsciiDigit]
  have hw : IsAsciiWord c ↔ Impl.isAsciiWord c = true := by
    simp only [IsAsciiWord, Impl.isAsciiWord, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨fun h => by rcases h with h | h | h | h <;> simp [h],
      fun h => by rcases h with ((h | h) | h) | h <;> simp [h]⟩
  have hs : IsAsciiSpace c ↔ Impl.isAsciiSpace c = true := by
    simp only [IsAsciiSpace, Impl.isAsciiSpace, Bool.or_eq_true, beq_iff_eq]
    exact ⟨fun h => by rcases h with h | h | h | h | h | h <;> simp [h],
      fun h => by rcases h with ((((h | h) | h) | h) | h) | h <;> simp [h]⟩
  have neg : ∀ {P : Prop} {b : Bool}, (P ↔ b = true) → (¬ P ↔ (!b) = true) := by
    intro P b h; cases b <;> simp [h]
  cases s with
  | digit => exact hd
  | nonDigit => exact neg hd
  | word => exact hw
  | nonWord => exact neg hw
  | space => exact hs
  | nonSpace => exact neg hs

private def toSpecShorthand : Impl.Shorthand → RegexShorthand
  | .digit => .digit
  | .nonDigit => .nonDigit
  | .word => .word
  | .nonWord => .nonWord
  | .space => .space
  | .nonSpace => .nonSpace

private def toSpecClassAtom : Impl.EscapeAtom → RegexClassAtom
  | .char c => .char c
  | .shorthand s => .shorthand (toSpecShorthand s)

private def toSpecClassItem : Impl.ClassItem → RegexClassItem
  | .single c => .single c
  | .range lo hi => .range lo hi
  | .shorthand s => .shorthand (toSpecShorthand s)

private def toSpecCharClass (cc : Impl.CharClass) : RegexCharClass :=
  { negated := cc.negated, items := cc.items.map toSpecClassItem }

private def toSpecPred : Impl.AtomPred → RegexAtomPred
  | .lit c => .lit c
  | .anyNonNewline => .anyNonNewline
  | .shorthand s => .shorthand (toSpecShorthand s)
  | .charClass cc => .charClass (toSpecCharClass cc)

private def toSpecExpr : Impl.Expr → RegexExpr
  | .empty => .empty
  | .atom pred => .atom (toSpecPred pred)
  | .anchorStart => .anchorStart
  | .anchorEnd => .anchorEnd
  | .seq lhs rhs => .seq (toSpecExpr lhs) (toSpecExpr rhs)
  | .alt lhs rhs => .alt (toSpecExpr lhs) (toSpecExpr rhs)
  | .repeat body min max? => .rep (toSpecExpr body) min max?

private theorem toSpecClassItem_match (item : Impl.ClassItem) (c : Char) :
    RegexClassItemMatch (toSpecClassItem item) c ↔ Impl.matchClassItem c item = true := by
  cases item with
  | single x => simp [toSpecClassItem, RegexClassItemMatch, Impl.matchClassItem]
  | range lo hi => simp [toSpecClassItem, RegexClassItemMatch, Impl.matchClassItem]
  | shorthand s => exact toSpecShorthand_match s c

private theorem matchClassItems_iff (items : List Impl.ClassItem) (c : Char) :
    (∃ item ∈ items.map toSpecClassItem, RegexClassItemMatch item c) ↔
      Impl.matchClassItems c items = true := by
  induction items with
  | nil => simp [Impl.matchClassItems]
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, Impl.matchClassItems]
    constructor
    · rintro ⟨it, rfl | hm, hhit⟩
      · rw [(toSpecClassItem_match hd c).mp hhit]; rfl
      · cases h : Impl.matchClassItem c hd
        · exact ih.mp ⟨it, hm, hhit⟩
        · rfl
    · intro h
      cases hm : Impl.matchClassItem c hd
      · rw [hm] at h
        rcases ih.mpr h with ⟨it, hmem, hhit⟩
        exact ⟨it, Or.inr hmem, hhit⟩
      · exact ⟨toSpecClassItem hd, Or.inl rfl, (toSpecClassItem_match hd c).mpr hm⟩

private theorem toSpecPred_match (pred : Impl.AtomPred) (c : Char) :
    RegexPredMatch (toSpecPred pred) c ↔ Impl.matchPred pred c = true := by
  cases pred with
  | lit x => simp [toSpecPred, RegexPredMatch, Impl.matchPred]
  | anyNonNewline => simp [toSpecPred, RegexPredMatch, Impl.matchPred]
  | shorthand s => exact toSpecShorthand_match s c
  | charClass cc =>
    simp only [toSpecPred, toSpecCharClass, RegexPredMatch, Impl.matchPred]
    have h := matchClassItems_iff cc.items c
    cases cc.negated with
    | false => simpa using h
    | true =>
      simp only [ite_true, Bool.not_eq_true']
      exact Iff.trans (not_congr h) (by cases Impl.matchClassItems c cc.items <;> decide)

private theorem regexRepeat_bounds {len : Nat} {R : Nat → Nat → Prop}
    (hR : ∀ i j, R i j → i ≤ j ∧ j ≤ len) {k i j : Nat}
    (h : RegexRepeat len R k i j) : i ≤ j ∧ j ≤ len := by
  induction h with
  | zero hi => exact ⟨Nat.le_refl _, hi⟩
  | succ h1 _ ih =>
    have ⟨a, _⟩ := hR _ _ h1
    exact ⟨Nat.le_trans a ih.1, ih.2⟩

private theorem regexMatch_bounds (cs : List Char) (e : RegexExpr) {i j : Nat}
    (h : RegexMatch cs e i j) : i ≤ j ∧ j ≤ cs.length := by
  induction e generalizing i j with
  | empty => rcases h with ⟨h1, rfl⟩; exact ⟨Nat.le_refl _, h1⟩
  | atom pred =>
    rcases h with ⟨c, hc, _, rfl⟩
    have hlt : i < cs.length := by
      by_cases hlt' : i < cs.length
      · exact hlt'
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt')] at hc; cases hc
    exact ⟨by omega, by omega⟩
  | anchorStart => rcases h with ⟨rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.zero_le _⟩
  | anchorEnd => rcases h with ⟨rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | seq a b iha ihb =>
    rcases h with ⟨m, ha, hb⟩
    exact ⟨Nat.le_trans (iha ha).1 (ihb hb).1, (ihb hb).2⟩
  | alt a b iha ihb =>
    rcases h with ha | hb
    · exact iha ha
    · exact ihb hb
  | rep body min max? ih =>
    rcases h with ⟨_, _, _, hr⟩
    exact regexRepeat_bounds (fun _ _ => ih) hr

private theorem regexRepeat_congr {len : Nat} {R1 R2 : Nat → Nat → Prop}
    (heq : ∀ i j, R1 i j ↔ R2 i j) {k i j : Nat} :
    RegexRepeat len R1 k i j ↔ RegexRepeat len R2 k i j := by
  constructor
  · intro h
    induction h with
    | zero hi => exact .zero hi
    | succ h1 _ ih => exact .succ ((heq _ _).mp h1) ih
  · intro h
    induction h with
    | zero hi => exact .zero hi
    | succ h1 _ ih => exact .succ ((heq _ _).mpr h1) ih

private theorem regexRepeat_empty_iff {len k i j : Nat} :
    RegexRepeat len (fun a b => a ≤ len ∧ a = b) k i j ↔ i ≤ len ∧ i = j := by
  constructor
  · intro h
    induction h with
    | zero hi => exact ⟨hi, rfl⟩
    | succ h1 _ ih => exact ⟨h1.1, h1.2.trans ih.2⟩
  · rintro ⟨hi, rfl⟩
    induction k with
    | zero => exact .zero hi
    | succ k ih => exact .succ ⟨hi, rfl⟩ ih

private theorem regexRepeat_add_ok {len : Nat} {R : Nat → Nat → Prop}
    (hR : ∀ i j, R i j → i ≤ j ∧ j ≤ len) {k1 k2 i j : Nat} :
    RegexRepeat len R (k1 + k2) i j ↔
      ∃ m, RegexRepeat len R k1 i m ∧ RegexRepeat len R k2 m j := by
  induction k1 generalizing i with
  | zero =>
    simp only [Nat.zero_add]
    constructor
    · intro h
      have ⟨h1, h2⟩ := regexRepeat_bounds hR h
      exact ⟨i, .zero (Nat.le_trans h1 h2), h⟩
    · rintro ⟨m, h1, h2⟩
      cases h1
      exact h2
  | succ k1 ih =>
    rw [Nat.succ_add]
    constructor
    · intro h
      cases h with
      | succ h1 h2 =>
        rcases ih.mp h2 with ⟨m, ha, hb⟩
        exact ⟨m, .succ h1 ha, hb⟩
    · rintro ⟨m, h1, h2⟩
      cases h1 with
      | succ h1a h1b => exact .succ h1a (ih.mpr ⟨m, h1b, h2⟩)

private def ImplExprWf : Impl.Expr → Prop
  | .seq a b => ImplExprWf a ∧ ImplExprWf b
  | .alt a b => ImplExprWf a ∧ ImplExprWf b
  | .repeat body min max? => ImplExprWf body ∧ ∀ max, max? = some max → min ≤ max
  | _ => True

private def MatchEquiv (e1 e2 : RegexExpr) : Prop :=
  ∀ cs i j, RegexMatch cs e1 i j ↔ RegexMatch cs e2 i j

private theorem mkSeq_wf {a b : Impl.Expr} (ha : ImplExprWf a) (hb : ImplExprWf b) :
    ImplExprWf (Impl.mkSeq a b) := by
  unfold Impl.mkSeq
  cases a <;> cases b <;> first | exact ha | exact hb | exact ⟨ha, hb⟩

private theorem mkSeq_equiv {sa sb : RegexExpr} {a b : Impl.Expr}
    (ha : MatchEquiv sa (toSpecExpr a)) (hb : MatchEquiv sb (toSpecExpr b)) :
    MatchEquiv (.seq sa sb) (toSpecExpr (Impl.mkSeq a b)) := by
  intro cs i j
  have hbase : RegexMatch cs (.seq sa sb) i j ↔
      ∃ m, RegexMatch cs (toSpecExpr a) i m ∧ RegexMatch cs (toSpecExpr b) m j := by
    constructor
    · rintro ⟨m, h1, h2⟩; exact ⟨m, (ha _ _ _).mp h1, (hb _ _ _).mp h2⟩
    · rintro ⟨m, h1, h2⟩; exact ⟨m, (ha _ _ _).mpr h1, (hb _ _ _).mpr h2⟩
  rw [hbase]
  unfold Impl.mkSeq
  cases a with
  | empty =>
    simp only [Impl.isEmptyExpr, ite_true, toSpecExpr, RegexMatch]
    constructor
    · rintro ⟨m, ⟨_, rfl⟩, h2⟩; exact h2
    · intro h2; have ⟨h1, h3⟩ := regexMatch_bounds cs _ h2; exact ⟨i, ⟨Nat.le_trans h1 h3, rfl⟩, h2⟩
  | _ =>
    cases b with
    | empty =>
      simp only [Impl.isEmptyExpr, Bool.false_eq_true, ite_false, ite_true]
      constructor
      · rintro ⟨m, h1, ⟨_, rfl⟩⟩; exact h1
      · intro h1; exact ⟨j, h1, ⟨(regexMatch_bounds cs _ h1).2, rfl⟩⟩
    | _ => rfl

private theorem mkAlt_wf {a b : Impl.Expr} (ha : ImplExprWf a) (hb : ImplExprWf b) :
    ImplExprWf (Impl.mkAlt a b) := by
  unfold Impl.mkAlt
  cases a <;> cases b <;> first | exact ha | exact hb | exact ⟨ha, hb⟩

private theorem mkAlt_equiv {sa sb : RegexExpr} {a b : Impl.Expr}
    (ha : MatchEquiv sa (toSpecExpr a)) (hb : MatchEquiv sb (toSpecExpr b)) :
    MatchEquiv (.alt sa sb) (toSpecExpr (Impl.mkAlt a b)) := by
  intro cs i j
  unfold Impl.mkAlt
  cases a <;> cases b <;> simp [Impl.isEmptyExpr, toSpecExpr, RegexMatch, ha cs i j, hb cs i j]

private theorem mkRepeat_wf {body : Impl.Expr} {min : Nat} {max? : Option Nat}
    (hb : ImplExprWf body) (hm : ∀ max, max? = some max → min ≤ max) :
    ImplExprWf (Impl.mkRepeat body min max?) := by
  unfold Impl.mkRepeat
  split
  · trivial
  · split
    · trivial
    · exact hb
    · exact ⟨hb, hm⟩

private theorem mkRepeat_equiv {sb : RegexExpr} {body : Impl.Expr} {min : Nat} {max? : Option Nat}
    (hb : MatchEquiv sb (toSpecExpr body)) (hm : ∀ max, max? = some max → min ≤ max) :
    MatchEquiv (.rep sb min max?) (toSpecExpr (Impl.mkRepeat body min max?)) := by
  intro cs i j
  have hbase : RegexMatch cs (.rep sb min max?) i j ↔
      ∃ k, min ≤ k ∧ (∀ max, max? = some max → k ≤ max) ∧
        RegexRepeat cs.length (RegexMatch cs (toSpecExpr body)) k i j := by
    constructor
    · rintro ⟨k, h1, h2, hr⟩; exact ⟨k, h1, h2, (regexRepeat_congr (hb cs)).mp hr⟩
    · rintro ⟨k, h1, h2, hr⟩; exact ⟨k, h1, h2, (regexRepeat_congr (hb cs)).mpr hr⟩
  rw [hbase]
  unfold Impl.mkRepeat
  cases body with
  | empty =>
    simp only [Impl.isEmptyExpr, ite_true, toSpecExpr, RegexMatch]
    constructor
    · rintro ⟨k, _, _, hr⟩; exact regexRepeat_empty_iff.mp hr
    · intro h; exact ⟨min, Nat.le_refl _, hm, regexRepeat_empty_iff.mpr h⟩
  | _ =>
    simp only [Impl.isEmptyExpr, Bool.false_eq_true, ite_false]
    split
    · simp only [toSpecExpr, RegexMatch]
      constructor
      · rintro ⟨k, _, hle, hr⟩
        have hk : k = 0 := Nat.le_zero.mp (hle 0 rfl)
        subst hk
        cases hr with | zero hi => exact ⟨hi, rfl⟩
      · rintro ⟨hi, rfl⟩
        exact ⟨0, Nat.le_refl _, fun _ h => by injection h with heq; omega, .zero hi⟩
    · constructor
      · rintro ⟨k, hge, hle, hr⟩
        have hk : k = 1 := by have := hle 1 rfl; omega
        subst hk
        cases hr with
        | succ h1 h2 =>
          cases h2
          exact h1
      · intro h
        exact ⟨1, Nat.le_refl _, fun _ heq => by injection heq with e; omega,
          .succ h (.zero (regexMatch_bounds cs _ h).2)⟩
    · rfl

private theorem regexEscape_unique {inClass : Bool} {s1 s2 r1 r2 : List Char}
    {a1 a2 : RegexClassAtom}
    (h1 : RegexEscape inClass s1 a1) (h2 : RegexEscape inClass s2 a2)
    (heq : s1 ++ r1 = s2 ++ r2) : s1 = s2 ∧ a1 = a2 := by
  cases h1 <;> cases h2 <;> simp at heq
  all_goals first
    | exact ⟨rfl, rfl⟩
    | (rcases heq with ⟨rfl, _⟩; simp_all [RegexEscapableMeta])
    | (rcases heq with ⟨h, _⟩; subst h; simp_all [RegexEscapableMeta])

private theorem regexClassAtom_head {tok : List Char} {a : RegexClassAtom}
    (h : RegexClassAtomSyntax tok a) :
    ∃ c rest, tok = c :: rest ∧ c ≠ ']' := by
  cases h with
  | esc he => cases he <;> exact ⟨'\\', _, rfl, by decide⟩
  | lit c h1 _ => exact ⟨c, [], rfl, h1⟩

private theorem regexClassAtom_unique {s1 s2 r1 r2 : List Char} {a1 a2 : RegexClassAtom}
    (h1 : RegexClassAtomSyntax s1 a1) (h2 : RegexClassAtomSyntax s2 a2)
    (heq : s1 ++ r1 = s2 ++ r2) : s1 = s2 ∧ a1 = a2 := by
  cases h1 with
  | esc he1 =>
    cases h2 with
    | esc he2 => exact regexEscape_unique he1 he2 heq
    | lit c _ hne =>
      cases he1 <;> simp at heq <;> exact absurd heq.1.symm hne
  | lit c1 _ hne1 =>
    cases h2 with
    | esc he2 =>
      cases he2 <;> simp at heq <;> exact absurd heq.1 hne1
    | lit c2 _ _ =>
      simp at heq
      exact ⟨congrArg (· :: []) heq.1, congrArg RegexClassAtom.char heq.1⟩

private theorem regexClassItems_unique {b1 b2 r1 r2 : List Char} {i1 i2 : List RegexClassItem}
    (h1 : RegexClassItemsSyntax b1 i1) (h2 : RegexClassItemsSyntax b2 i2)
    (heq : b1 ++ ']' :: r1 = b2 ++ ']' :: r2) : b1 = b2 ∧ i1 = i2 := by
  induction h1 generalizing b2 i2 with
  | nil =>
    cases h2 with
    | nil => exact ⟨rfl, rfl⟩
    | trailingHyphen ha | range ha _ _ _ | item ha _ _ =>
      rcases regexClassAtom_head ha with ⟨c, rest, rfl, hne⟩
      simp at heq
      exact absurd heq.1.symm hne
  | trailingHyphen ha1 =>
    cases h2 with
    | nil =>
      rcases regexClassAtom_head ha1 with ⟨c, rest, rfl, hne⟩
      simp at heq
      exact absurd heq.1 hne
    | trailingHyphen ha2 =>
      simp only [List.append_assoc, List.cons_append, List.nil_append] at heq
      rcases regexClassAtom_unique ha1 ha2 heq with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | range ha2 hb2 _ _ =>
      simp only [List.append_assoc, List.cons_append, List.nil_append] at heq
      rcases regexClassAtom_unique ha1 ha2 heq with ⟨rfl, _⟩
      have htail := List.append_cancel_left heq
      rcases regexClassAtom_head hb2 with ⟨c, rest, rfl, hne⟩
      simp at htail
      exact absurd htail.1.symm hne
    | item ha2 hne2 _ =>
      rename_i _ rest2 _ _ _
      simp only [List.append_assoc, List.cons_append, List.nil_append] at heq
      rcases regexClassAtom_unique ha1 ha2 heq with ⟨rfl, _⟩
      have htail := List.append_cancel_left heq
      cases rest2 with
      | nil => cases htail
      | cons ch ct => injection htail with hch; exact absurd (congrArg some hch.symm) hne2
  | range ha1 hb1 _ hr1 ih =>
    cases h2 with
    | nil =>
      rcases regexClassAtom_head ha1 with ⟨c, rest, rfl, hne⟩
      simp at heq
      exact absurd heq.1 hne
    | trailingHyphen ha2 =>
      simp only [List.append_assoc, List.cons_append, List.nil_append] at heq
      rcases regexClassAtom_unique ha1 ha2 heq with ⟨rfl, _⟩
      have htail := List.append_cancel_left heq
      rcases regexClassAtom_head hb1 with ⟨c, rest, rfl, hne⟩
      simp at htail
      exact absurd htail.1 hne
    | range ha2 hb2 _ hr2 =>
      simp only [List.append_assoc, List.cons_append] at heq
      rcases regexClassAtom_unique ha1 ha2 heq with ⟨rfl, hca⟩
      injection hca with hlo
      subst hlo
      have htail := List.cons.inj (List.append_cancel_left heq)
      rcases regexClassAtom_unique hb1 hb2 htail.2 with ⟨rfl, hcb⟩
      injection hcb with hhi
      subst hhi
      have htail2 := List.append_cancel_left htail.2
      rcases ih hr2 htail2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | item ha2 hne2 _ =>
      rename_i _ rest2 _ _ _
      simp only [List.append_assoc, List.cons_append] at heq
      rcases regexClassAtom_unique ha1 ha2 heq with ⟨rfl, _⟩
      have htail := List.append_cancel_left heq
      cases rest2 with
      | nil => cases htail
      | cons ch ct => injection htail with hch; exact absurd (congrArg some hch.symm) hne2
  | item ha1 hne1 hr1 ih =>
    cases h2 with
    | nil =>
      rcases regexClassAtom_head ha1 with ⟨c, rest, rfl, hne⟩
      simp at heq
      exact absurd heq.1 hne
    | trailingHyphen ha2 =>
      simp only [List.append_assoc, List.cons_append, List.nil_append] at heq
      rcases regexClassAtom_unique ha1 ha2 heq with ⟨rfl, _⟩
      have htail := List.append_cancel_left heq
      have hbot : ∀ {r : List Char}, r.head? ≠ some '-' → r ++ ']' :: r1 = '-' :: ']' :: r2 → False := by
        intro r hne he; cases r with | nil => cases he | cons ch _ => injection he with hc; exact hne (congrArg some hc)
      exact False.elim (hbot hne1 htail)
    | range ha2 _ _ _ =>
      simp only [List.append_assoc, List.cons_append] at heq
      rcases regexClassAtom_unique ha1 ha2 heq with ⟨rfl, _⟩
      have htail := List.append_cancel_left heq
      have hbot : ∀ {r s : List Char}, r.head? ≠ some '-' → r ++ ']' :: r1 = '-' :: s → False := by
        intro r s hne he; cases r with | nil => cases he | cons ch _ => injection he with hc; exact hne (congrArg some hc)
      exact False.elim (hbot hne1 htail)
    | item ha2 _ hr2 =>
      simp only [List.append_assoc] at heq
      rcases regexClassAtom_unique ha1 ha2 heq with ⟨rfl, rfl⟩
      have htail := List.append_cancel_left heq
      rcases ih hr2 htail with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem regexClass_unique {s1 s2 r1 r2 : List Char} {c1 c2 : RegexCharClass}
    (h1 : RegexClassSyntax s1 c1) (h2 : RegexClassSyntax s2 c2)
    (heq : s1 ++ r1 = s2 ++ r2) : s1 = s2 ∧ c1 = c2 := by
  rcases h1 with ⟨b1, hne1, hhd1, hi1, rfl⟩
  rcases h2 with ⟨b2, hne2, hhd2, hi2, rfl⟩
  rcases c1 with ⟨n1, it1⟩
  rcases c2 with ⟨n2, it2⟩
  dsimp only at hne1 hne2 hhd1 hhd2 hi1 hi2 heq
  cases n1 <;> cases n2 <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    List.cons_append, List.append_assoc, List.nil_append] at heq
  · have htail := (List.cons.inj heq).2
    rcases regexClassItems_unique hi1 hi2 htail with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · have htail := (List.cons.inj heq).2
    have hneNil : ∀ {b it}, RegexClassItemsSyntax b it → it ≠ [] → b ≠ [] := by
      intro b it hbi hit hb0
      cases hbi with
      | nil => exact hit rfl
      | trailingHyphen ha | range ha _ _ _ | item ha _ _ =>
        rcases regexClassAtom_head ha with ⟨_, _, hc, _⟩
        rw [hc] at hb0; cases hb0
    cases b1 with
    | nil => exact absurd rfl (hneNil hi1 hne1)
    | cons c cs =>
      simp at htail
      exact absurd (congrArg some htail.1) (hhd1 rfl)
  · have htail := (List.cons.inj heq).2
    have hneNil : ∀ {b it}, RegexClassItemsSyntax b it → it ≠ [] → b ≠ [] := by
      intro b it hbi hit hb0
      cases hbi with
      | nil => exact hit rfl
      | trailingHyphen ha | range ha _ _ _ | item ha _ _ =>
        rcases regexClassAtom_head ha with ⟨_, _, hc, _⟩
        rw [hc] at hb0; cases hb0
    cases b2 with
    | nil => exact absurd rfl (hneNil hi2 hne2)
    | cons c cs =>
      simp at htail
      exact absurd (congrArg some htail.1.symm) (hhd2 rfl)
  · have htail := (List.cons.inj (List.cons.inj heq).2).2
    rcases regexClassItems_unique hi1 hi2 htail with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

private theorem split_digits_unique {d1 d2 r1 r2 : List Char} {c1 c2 : Char}
    (hd1 : ∀ c ∈ d1, IsAsciiDigit c) (hd2 : ∀ c ∈ d2, IsAsciiDigit c)
    (hc1 : ¬ IsAsciiDigit c1) (hc2 : ¬ IsAsciiDigit c2)
    (heq : d1 ++ c1 :: r1 = d2 ++ c2 :: r2) : d1 = d2 ∧ c1 = c2 ∧ r1 = r2 := by
  induction d1 generalizing d2 with
  | nil =>
    cases d2 with
    | nil => simp at heq; exact ⟨rfl, heq⟩
    | cons x xs =>
      simp at heq
      exact absurd (heq.1 ▸ hd2 x (List.mem_cons_self ..)) hc1
  | cons x xs ih =>
    cases d2 with
    | nil =>
      simp at heq
      exact absurd (heq.1.symm ▸ hd1 x (List.mem_cons_self ..)) hc2
    | cons y ys =>
      simp at heq
      rcases heq with ⟨rfl, hrest⟩
      rcases ih (fun c hc => hd1 c (List.mem_cons_of_mem _ hc))
        (fun c hc => hd2 c (List.mem_cons_of_mem _ hc)) hrest with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩

private theorem not_digit_rbrace : ¬ IsAsciiDigit '}' := by decide
private theorem not_digit_comma : ¬ IsAsciiDigit ',' := by decide

private theorem regexQuant_unique {s1 s2 r1 r2 : List Char} {m1 m2 : Nat} {x1 x2 : Option Nat}
    (h1 : RegexQuantifier s1 m1 x1) (h2 : RegexQuantifier s2 m2 x2)
    (heq : s1 ++ r1 = s2 ++ r2) : s1 = s2 ∧ m1 = m2 ∧ x1 = x2 := by
  match h1, h2 with
  | .star, .star | .plus, .plus | .question, .question => exact ⟨rfl, rfl, rfl⟩
  | .exact hd1, .exact hd2 =>
    simp only [List.cons_append, List.append_assoc, List.nil_append] at heq
    rcases split_digits_unique hd1.2.1 hd2.2.1 not_digit_rbrace not_digit_rbrace (List.cons.inj heq).2 with ⟨rfl, _, _⟩
    have hm := hd1.2.2.1.trans hd2.2.2.1.symm
    exact ⟨rfl, hm, congrArg some hm⟩
  | .atLeast hd1, .atLeast hd2 =>
    simp only [List.cons_append, List.append_assoc, List.nil_append] at heq
    rcases split_digits_unique hd1.2.1 hd2.2.1 not_digit_comma not_digit_comma (List.cons.inj heq).2 with ⟨rfl, _, _⟩
    exact ⟨rfl, hd1.2.2.1.trans hd2.2.2.1.symm, rfl⟩
  | .between hd1 hd2 _, .between hd3 hd4 _ =>
    simp only [List.cons_append, List.append_assoc, List.nil_append] at heq
    rcases split_digits_unique hd1.2.1 hd3.2.1 not_digit_comma not_digit_comma (List.cons.inj heq).2 with ⟨rfl, _, hr⟩
    rcases split_digits_unique hd2.2.1 hd4.2.1 not_digit_rbrace not_digit_rbrace hr with ⟨rfl, _, _⟩
    exact ⟨rfl, hd1.2.2.1.trans hd3.2.2.1.symm, congrArg some (hd2.2.2.1.trans hd4.2.2.1.symm)⟩
  | .exact hd1, .atLeast hd2 | .exact hd1, .between hd2 _ _ =>
    simp only [List.cons_append, List.append_assoc, List.nil_append] at heq
    have ⟨_, hc, _⟩ := split_digits_unique hd1.2.1 hd2.2.1 not_digit_rbrace not_digit_comma (List.cons.inj heq).2
    cases hc
  | .atLeast hd1, .exact hd2 | .between hd1 _ _, .exact hd2 =>
    simp only [List.cons_append, List.append_assoc, List.nil_append] at heq
    have ⟨_, hc, _⟩ := split_digits_unique hd1.2.1 hd2.2.1 not_digit_comma not_digit_rbrace (List.cons.inj heq).2
    cases hc
  | .atLeast hd1, .between (ds2 := d3) hd2 hd3 _ =>
    simp only [List.cons_append, List.append_assoc, List.nil_append] at heq
    have ⟨_, _, hr⟩ := split_digits_unique hd1.2.1 hd2.2.1 not_digit_comma not_digit_comma (List.cons.inj heq).2
    cases d3 with
    | nil => exact absurd rfl hd3.1
    | cons c cs => injection hr with hc; exact absurd (hc ▸ hd3.2.1 c (List.mem_cons_self ..)) not_digit_rbrace
  | .between (ds2 := d2) hd1 hd2 _, .atLeast hd3 =>
    simp only [List.cons_append, List.append_assoc, List.nil_append] at heq
    have ⟨_, _, hr⟩ := split_digits_unique hd1.2.1 hd3.2.1 not_digit_comma not_digit_comma (List.cons.inj heq).2
    cases d2 with
    | nil => exact absurd rfl hd2.1
    | cons c cs => injection hr with hc; exact absurd (hc.symm ▸ hd2.2.1 c (List.mem_cons_self ..)) not_digit_rbrace
  | .star, .plus | .star, .question | .star, .exact _ | .star, .atLeast _ | .star, .between _ _ _
  | .plus, .star | .plus, .question | .plus, .exact _ | .plus, .atLeast _ | .plus, .between _ _ _
  | .question, .star | .question, .plus | .question, .exact _ | .question, .atLeast _ | .question, .between _ _ _
  | .exact _, .star | .exact _, .plus | .exact _, .question
  | .atLeast _, .star | .atLeast _, .plus | .atLeast _, .question
  | .between _ _ _, .star | .between _ _ _, .plus | .between _ _ _, .question =>
    cases heq

private def StartsQuant (r : List Char) : Prop :=
  match r.head? with
  | some '*' | some '+' | some '?' | some '{' => True
  | _ => False

private def SyntaxFollow : RegexSyntaxKind → List Char → Prop
  | .expr, r => r = [] ∨ r.head? = some ')'
  | .branch, r => r = [] ∨ r.head? = some ')' ∨ r.head? = some '|'
  | .piece, r => ¬ StartsQuant r
  | .atom, _ => True

private theorem regexQuant_starts {s r : List Char} {m : Nat} {x : Option Nat}
    (h : RegexQuantifier s m x) : StartsQuant (s ++ r) := by
  cases h <;> trivial

private theorem regexAtom_head {s : List Char} {e : RegexExpr}
    (h : RegexSyntax .atom s e) :
    ∃ c rest, s = c :: rest ∧ c ≠ ')' ∧ c ≠ '|' ∧ c ≠ '^' ∧ c ≠ '$' ∧
      c ≠ '*' ∧ c ≠ '+' ∧ c ≠ '?' ∧ c ≠ '{' := by
  cases h with
  | lit c hns =>
    exact ⟨c, [], rfl,
      fun he => hns (by simp [IsRegexSpecial, he]),
      fun he => hns (by simp [IsRegexSpecial, he]),
      fun he => hns (by simp [IsRegexSpecial, he]),
      fun he => hns (by simp [IsRegexSpecial, he]),
      fun he => hns (by simp [IsRegexSpecial, he]),
      fun he => hns (by simp [IsRegexSpecial, he]),
      fun he => hns (by simp [IsRegexSpecial, he]),
      fun he => hns (by simp [IsRegexSpecial, he])⟩
  | any => exact ⟨'.', [], rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  | escChar he | escShorthand he =>
    cases he <;> exact ⟨'\\', _, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  | charClass hcc =>
    rcases hcc with ⟨_, _, _, _, rfl⟩
    exact ⟨'[', _, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  | group _ => exact ⟨'(', _, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem regexPiece_head {s : List Char} {e : RegexExpr}
    (h : RegexSyntax .piece s e) :
    ∃ c rest, s = c :: rest ∧ c ≠ ')' ∧ c ≠ '|' ∧
      c ≠ '*' ∧ c ≠ '+' ∧ c ≠ '?' ∧ c ≠ '{' := by
  cases h with
  | anchorStart => exact ⟨'^', [], rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
  | anchorEnd => exact ⟨'$', [], rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
  | atom ha =>
    rcases regexAtom_head ha with ⟨c, r, rfl, h1, h2, _, _, h5, h6, h7, h8⟩
    exact ⟨c, r, rfl, h1, h2, h5, h6, h7, h8⟩
  | quant ha _ =>
    rcases regexAtom_head ha with ⟨c, r, rfl, h1, h2, _, _, h5, h6, h7, h8⟩
    exact ⟨c, r ++ _, rfl, h1, h2, h5, h6, h7, h8⟩

private theorem regexBranch_head {s : List Char} {e : RegexExpr}
    (h : RegexSyntax .branch s e) (hne : s ≠ []) :
    ∃ c rest, s = c :: rest ∧ c ≠ ')' ∧ c ≠ '|' ∧
      c ≠ '*' ∧ c ≠ '+' ∧ c ≠ '?' ∧ c ≠ '{' := by
  cases h with
  | empty => exact absurd rfl hne
  | single hp => exact regexPiece_head hp
  | seq hp _ _ =>
    rcases regexPiece_head hp with ⟨c, r, rfl, h1, h2, h3, h4, h5, h6⟩
    exact ⟨c, r ++ _, rfl, h1, h2, h3, h4, h5, h6⟩

private theorem syntaxFollow_branch_not_startsQuant {r : List Char}
    (hf : SyntaxFollow .branch r) : ¬ StartsQuant r := by
  rcases hf with rfl | h | h
  · simp [StartsQuant]
  · simp [StartsQuant, h]
  · simp [StartsQuant, h]

private theorem regexBranch_not_startsQuant {s r : List Char} {e : RegexExpr}
    (hb : RegexSyntax .branch s e) (hf : SyntaxFollow .branch r) :
    ¬ StartsQuant (s ++ r) := by
  by_cases hne : s = []
  · subst hne; exact syntaxFollow_branch_not_startsQuant hf
  · rcases regexBranch_head hb hne with ⟨c, rest, rfl, _, _, h1, h2, h3, h4⟩
    simp only [List.cons_append, StartsQuant, List.head?_cons]
    split <;> simp_all

private theorem regexSyntax_unique {k : RegexSyntaxKind} {s1 s2 r1 r2 : List Char}
    {e1 e2 : RegexExpr}
    (h1 : RegexSyntax k s1 e1) (h2 : RegexSyntax k s2 e2)
    (hf1 : SyntaxFollow k r1) (hf2 : SyntaxFollow k r2)
    (heq : s1 ++ r1 = s2 ++ r2) : s1 = s2 ∧ e1 = e2 := by
  induction h1 generalizing s2 r1 r2 e2 with
  | branch hb1 ih =>
    have hfb1 : SyntaxFollow .branch r1 := by rcases hf1 with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inl h)
    cases h2 with
    | branch hb2 =>
      have hfb2 : SyntaxFollow .branch r2 := by rcases hf2 with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inl h)
      exact ih hb2 hfb1 hfb2 heq
    | alt hb2 _ =>
      simp only [List.append_assoc, List.cons_append] at heq
      rcases ih hb2 hfb1 (Or.inr (Or.inr rfl)) heq with ⟨rfl, _⟩
      have ht := List.append_cancel_left heq
      rcases hf1 with rfl | h
      · cases ht
      · rw [ht] at h; cases h
  | alt hb1 he1 ihb ihe =>
    simp only [List.append_assoc, List.cons_append] at heq
    cases h2 with
    | branch hb2 =>
      have hfb2 : SyntaxFollow .branch r2 := by rcases hf2 with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inl h)
      rcases ihb hb2 (Or.inr (Or.inr rfl)) hfb2 heq with ⟨rfl, _⟩
      have ht := List.append_cancel_left heq
      rcases hf2 with rfl | h
      · cases ht
      · rw [← ht] at h; cases h
    | alt hb2 he2 =>
      simp only [List.append_assoc, List.cons_append] at heq
      rcases ihb hb2 (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) heq with ⟨rfl, rfl⟩
      have ht := (List.cons.inj (List.append_cancel_left heq)).2
      rcases ihe he2 hf1 hf2 ht with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | empty =>
    cases h2 with
    | empty => exact ⟨rfl, rfl⟩
    | single hp2 | seq hp2 _ _ =>
      rcases regexPiece_head hp2 with ⟨c, rest, rfl, h1, h2, _, _, _, _⟩
      simp only [List.nil_append, List.cons_append] at heq
      rcases hf1 with rfl | h | h
      · cases heq
      · rw [heq] at h; exact absurd (Option.some.inj h) h1
      · rw [heq] at h; exact absurd (Option.some.inj h) h2
  | single hp1 ihp =>
    cases h2 with
    | empty =>
      rcases regexPiece_head hp1 with ⟨c, rest, rfl, h1, h2, _, _, _, _⟩
      simp only [List.nil_append, List.cons_append] at heq
      rcases hf2 with rfl | h | h
      · cases heq
      · rw [← heq] at h; exact absurd (Option.some.inj h) h1
      · rw [← heq] at h; exact absurd (Option.some.inj h) h2
    | single hp2 =>
      exact ihp hp2 (syntaxFollow_branch_not_startsQuant hf1)
        (syntaxFollow_branch_not_startsQuant hf2) heq
    | seq hp2 hb2 hne2 =>
      simp only [List.append_assoc] at heq
      rcases ihp hp2 (syntaxFollow_branch_not_startsQuant hf1)
        (regexBranch_not_startsQuant hb2 hf2) heq with ⟨rfl, _⟩
      have ht := List.append_cancel_left heq
      rcases regexBranch_head hb2 hne2 with ⟨c, rest, hc, h1, h2, _, _, _, _⟩
      rw [hc] at ht
      rcases hf1 with rfl | h | h
      · cases ht
      · rw [ht] at h; exact absurd (Option.some.inj h) h1
      · rw [ht] at h; exact absurd (Option.some.inj h) h2
  | seq hp1 hb1 hne1 ihp ihb =>
    simp only [List.append_assoc] at heq
    cases h2 with
    | empty =>
      rcases regexPiece_head hp1 with ⟨c, rest, rfl, h1, h2, _, _, _, _⟩
      simp only [List.nil_append, List.cons_append] at heq
      rcases hf2 with rfl | h | h
      · cases heq
      · rw [← heq] at h; exact absurd (Option.some.inj h) h1
      · rw [← heq] at h; exact absurd (Option.some.inj h) h2
    | single hp2 =>
      rcases ihp hp2 (regexBranch_not_startsQuant hb1 hf1)
        (syntaxFollow_branch_not_startsQuant hf2) heq with ⟨rfl, _⟩
      have ht := List.append_cancel_left heq
      rcases regexBranch_head hb1 hne1 with ⟨c, rest, hc, h1, h2, _, _, _, _⟩
      rw [hc] at ht
      rcases hf2 with rfl | h | h
      · cases ht
      · rw [← ht] at h; exact absurd (Option.some.inj h) h1
      · rw [← ht] at h; exact absurd (Option.some.inj h) h2
    | seq hp2 hb2 _ =>
      simp only [List.append_assoc] at heq
      rcases ihp hp2 (regexBranch_not_startsQuant hb1 hf1) (regexBranch_not_startsQuant hb2 hf2) heq with ⟨rfl, rfl⟩
      rcases ihb hb2 hf1 hf2 (List.append_cancel_left heq) with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | anchorStart =>
    cases h2 with
    | anchorStart => exact ⟨rfl, rfl⟩
    | anchorEnd => simp at heq
    | atom ha2 | quant ha2 _ =>
      rcases regexAtom_head ha2 with ⟨c, rest, rfl, _, _, hne, _⟩
      simp at heq; exact absurd heq.1.symm hne
  | anchorEnd =>
    cases h2 with
    | anchorEnd => exact ⟨rfl, rfl⟩
    | anchorStart => simp at heq
    | atom ha2 | quant ha2 _ =>
      rcases regexAtom_head ha2 with ⟨c, rest, rfl, _, _, _, hne, _⟩
      simp at heq; exact absurd heq.1.symm hne
  | atom ha1 iha =>
    cases h2 with
    | anchorStart =>
      rcases regexAtom_head ha1 with ⟨c, rest, rfl, _, _, hne, _⟩
      simp at heq; exact absurd heq.1 hne
    | anchorEnd =>
      rcases regexAtom_head ha1 with ⟨c, rest, rfl, _, _, _, hne, _⟩
      simp at heq; exact absurd heq.1 hne
    | atom ha2 => exact iha ha2 trivial trivial heq
    | quant ha2 hq2 =>
      simp only [List.append_assoc] at heq
      rcases iha ha2 trivial trivial heq with ⟨rfl, _⟩
      have ht := List.append_cancel_left heq
      exact absurd (ht ▸ regexQuant_starts hq2) hf1
  | quant ha1 hq1 iha =>
    simp only [List.append_assoc] at heq
    cases h2 with
    | anchorStart =>
      rcases regexAtom_head ha1 with ⟨c, rest, rfl, _, _, hne, _⟩
      simp at heq; exact absurd heq.1 hne
    | anchorEnd =>
      rcases regexAtom_head ha1 with ⟨c, rest, rfl, _, _, _, hne, _⟩
      simp at heq; exact absurd heq.1 hne
    | atom ha2 =>
      rcases iha ha2 trivial trivial heq with ⟨rfl, _⟩
      have ht := List.append_cancel_left heq
      exact absurd (ht.symm ▸ regexQuant_starts hq1) hf2
    | quant ha2 hq2 =>
      simp only [List.append_assoc] at heq
      rcases iha ha2 trivial trivial heq with ⟨rfl, rfl⟩
      rcases regexQuant_unique hq1 hq2 (List.append_cancel_left heq) with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | lit c1 hns1 =>
    cases h2 with
    | lit c2 _ => simp at heq; exact ⟨congrArg (· :: []) heq.1, by simp [heq.1]⟩
    | any => simp at heq; exact absurd (by simp [IsRegexSpecial, heq.1]) hns1
    | escChar he | escShorthand he =>
      cases he <;> simp at heq <;> exact absurd (by simp [IsRegexSpecial, heq.1]) hns1
    | charClass hcc =>
      rcases hcc with ⟨_, _, _, _, rfl⟩
      simp at heq; exact absurd (by simp [IsRegexSpecial, heq.1]) hns1
    | group _ => simp at heq; exact absurd (by simp [IsRegexSpecial, heq.1]) hns1
  | any =>
    cases h2 with
    | any => exact ⟨rfl, rfl⟩
    | lit c2 hns2 => simp at heq; exact absurd (by simp [IsRegexSpecial, heq.1.symm]) hns2
    | escChar he | escShorthand he => cases he <;> simp at heq
    | charClass hcc => rcases hcc with ⟨_, _, _, _, rfl⟩; simp at heq
    | group _ => simp at heq
  | escChar he1 =>
    cases h2 with
    | escChar he2 =>
      rcases regexEscape_unique he1 he2 heq with ⟨rfl, ha⟩
      injection ha with hc; exact ⟨rfl, congrArg (RegexExpr.atom ∘ RegexAtomPred.lit) hc⟩
    | escShorthand he2 =>
      rcases regexEscape_unique he1 he2 heq with ⟨_, ha⟩; cases ha
    | lit c2 hns2 => cases he1 <;> simp at heq <;> exact absurd (by simp [IsRegexSpecial, heq.1.symm]) hns2
    | any => cases he1 <;> simp at heq
    | charClass hcc => rcases hcc with ⟨_, _, _, _, rfl⟩; cases he1 <;> simp at heq
    | group _ => cases he1 <;> simp at heq
  | escShorthand he1 =>
    cases h2 with
    | escShorthand he2 =>
      rcases regexEscape_unique he1 he2 heq with ⟨rfl, ha⟩
      injection ha with hs; exact ⟨rfl, congrArg (RegexExpr.atom ∘ RegexAtomPred.shorthand) hs⟩
    | escChar he2 =>
      rcases regexEscape_unique he1 he2 heq with ⟨_, ha⟩; cases ha
    | lit c2 hns2 => cases he1 <;> simp at heq <;> exact absurd (by simp [IsRegexSpecial, heq.1.symm]) hns2
    | any => cases he1 <;> simp at heq
    | charClass hcc => rcases hcc with ⟨_, _, _, _, rfl⟩; cases he1 <;> simp at heq
    | group _ => cases he1 <;> simp at heq
  | charClass hcc1 =>
    rcases hcc1 with ⟨b1, hne1, hhd1, hi1, rfl⟩
    cases h2 with
    | charClass hcc2 =>
      rcases regexClass_unique ⟨b1, hne1, hhd1, hi1, rfl⟩ hcc2 heq with ⟨hs, hc⟩
      exact ⟨hs, congrArg (RegexExpr.atom ∘ RegexAtomPred.charClass) hc⟩
    | lit c2 hns2 => simp at heq; exact absurd (by simp [IsRegexSpecial, heq.1.symm]) hns2
    | any => simp at heq
    | escChar he | escShorthand he => cases he <;> simp at heq
    | group _ => simp at heq
  | group hg1 ih =>
    cases h2 with
    | group hg2 =>
      simp only [List.cons_append, List.append_assoc, List.nil_append] at heq
      rcases ih hg2 (Or.inr rfl) (Or.inr rfl) (List.cons.inj heq).2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | lit c2 hns2 => simp at heq; exact absurd (by simp [IsRegexSpecial, heq.1.symm]) hns2
    | any => simp at heq
    | escChar he | escShorthand he => cases he <;> simp at heq
    | charClass hcc => rcases hcc with ⟨_, _, _, _, rfl⟩; simp at heq

private theorem scanEscape_sound {cs : Array Char} {i next : Nat} {inClass : Bool}
    {esc : Impl.EscapeAtom} (hbs : cs[i]? = some '\\')
    (h : Impl.scanEscape cs i inClass = .ok (esc, next)) :
    next = i + 2 ∧ next ≤ cs.size ∧
      RegexEscape inClass ((cs.toList.drop i).take (next - i)) (toSpecClassAtom esc) := by
  have hmk : ∀ c, cs[i + 1]? = some c →
      i + 2 ≤ cs.size ∧ (cs.toList.drop i).take (i + 2 - i) = ['\\', c] := by
    intro c hc
    have hlt : i + 1 < cs.size := getElem?_some_lt hc
    refine ⟨hlt, ?_⟩
    rw [array_slice_cons cs (by omega) hbs, array_slice_cons cs (by omega) hc]
    simp
  unfold Impl.scanEscape at h
  split at h
  · cases h
  · next hc =>
    injection h with hp; injection hp with h1 h2; subst h1 h2
    have ⟨h1, h2⟩ := hmk 'd' hc; exact ⟨rfl, h1, h2 ▸ .digit⟩
  · next hc =>
    injection h with hp; injection hp with h1 h2; subst h1 h2
    have ⟨h1, h2⟩ := hmk 'D' hc; exact ⟨rfl, h1, h2 ▸ .nonDigit⟩
  · next hc =>
    injection h with hp; injection hp with h1 h2; subst h1 h2
    have ⟨h1, h2⟩ := hmk 'w' hc; exact ⟨rfl, h1, h2 ▸ .word⟩
  · next hc =>
    injection h with hp; injection hp with h1 h2; subst h1 h2
    have ⟨h1, h2⟩ := hmk 'W' hc; exact ⟨rfl, h1, h2 ▸ .nonWord⟩
  · next hc =>
    injection h with hp; injection hp with h1 h2; subst h1 h2
    have ⟨h1, h2⟩ := hmk 's' hc; exact ⟨rfl, h1, h2 ▸ .space⟩
  · next hc =>
    injection h with hp; injection hp with h1 h2; subst h1 h2
    have ⟨h1, h2⟩ := hmk 'S' hc; exact ⟨rfl, h1, h2 ▸ .nonSpace⟩
  · next hc =>
    injection h with hp; injection hp with h1 h2; subst h1 h2
    have ⟨h1, h2⟩ := hmk 'n' hc; exact ⟨rfl, h1, h2 ▸ .newline⟩
  · next hc =>
    injection h with hp; injection hp with h1 h2; subst h1 h2
    have ⟨h1, h2⟩ := hmk 'r' hc; exact ⟨rfl, h1, h2 ▸ .carriage⟩
  · next hc =>
    injection h with hp; injection hp with h1 h2; subst h1 h2
    have ⟨h1, h2⟩ := hmk 't' hc; exact ⟨rfl, h1, h2 ▸ .tab⟩
  · next c _ _ _ _ _ _ _ _ _ hc =>
    split at h
    · next hm =>
      injection h with hp; injection hp with h1 h2; subst h1 h2
      have ⟨h1, h2⟩ := hmk c hc
      refine ⟨rfl, h1, h2 ▸ .escapedMeta c ?_⟩
      simp only [Impl.isEscapableMeta, RegexEscapableMeta, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm ⊢
      rcases hm with (((((((((((((hm | hm) | hm) | hm) | hm) | hm) | hm) | hm) | hm) | hm) | hm) | hm) | hm) | hm) | ⟨h1m, h2m⟩ <;> simp [*]
    · cases h

private theorem readClassAtom_sound {cs : Array Char} {i openIdx next : Nat} {c0 : Char}
    {a : Impl.EscapeAtom} (hci : cs[i]? = some c0) (hne : c0 ≠ ']')
    (h : Impl.readClassAtom cs i openIdx = .ok (a, next)) :
    i < next ∧ next ≤ cs.size ∧
      RegexClassAtomSyntax ((cs.toList.drop i).take (next - i)) (toSpecClassAtom a) := by
  unfold Impl.readClassAtom at h
  split at h
  · cases h
  · next hbs =>
    rcases scanEscape_sound hbs h with ⟨rfl, hle, he⟩
    exact ⟨by omega, hle, .esc he⟩
  · next c hnb hc =>
    rw [hci] at hc; injection hc with hce; subst hce
    have hlt : i < cs.size := getElem?_some_lt hci
    injection h with hp; injection hp with h1 h2; subst h1 h2
    have hslice : (cs.toList.drop i).take (i + 1 - i) = [c0] := by
      rw [array_slice_cons cs (by omega) hci]; simp
    exact ⟨by omega, hlt, hslice ▸ .lit c0 hne hnb⟩

private theorem toSpec_escapeToClassItem (a : Impl.EscapeAtom) :
    toSpecClassItem (Impl.escapeToClassItem a) = (toSpecClassAtom a).toItem := by
  cases a <;> rfl

private theorem parseCharClassGo_sound {cs : Array Char} {openIdx i fuel next : Nat}
    {negated : Bool} {acc : List Impl.ClassItem} {cc : Impl.CharClass}
    (h : Impl.parseCharClassGo cs openIdx i negated acc fuel = .ok (cc, next)) :
    i < next ∧ next ≤ cs.size ∧ cc.negated = negated ∧
      cs[next - 1]? = some ']' ∧
      ∃ tail, cc.items = acc.reverse ++ tail ∧
        (acc = [] → tail ≠ []) ∧
        RegexClassItemsSyntax ((cs.toList.drop i).take (next - 1 - i)) (tail.map toSpecClassItem) := by
  induction fuel generalizing i acc with
  | zero => cases h
  | succ f ih =>
    unfold Impl.parseCharClassGo at h
    split at h
    · cases h
    · next hci =>
      have hlt : i < cs.size := getElem?_some_lt hci
      split at h
      · cases h
      · next hne =>
        injection h with hp; injection hp with h1 h2; subst h1 h2
        refine ⟨by omega, hlt, rfl, by simpa using hci, [], by simp, ?_, ?_⟩
        · intro hemp; subst hemp; simp at hne
        · simp [RegexClassItemsSyntax.nil]
    · next c0 hcl hci =>
      cases hra : Impl.readClassAtom cs i openIdx with
        | error e => rw [hra] at h; cases h
        | ok p1 =>
          rcases p1 with ⟨first, nxt⟩
          rw [hra] at h
          dsimp only at h
          rcases readClassAtom_sound hci hcl hra with ⟨h1lt, h1le, hs1⟩
          by_cases hdash : cs[nxt]? == some '-'
          · simp only [hdash, ite_true] at h
            have hdn : cs[nxt]? = some '-' := beq_iff_eq.mp hdash
            have hnlt : nxt < cs.size := getElem?_some_lt hdn
            split at h
            · cases h
            · next hn1 =>
              have hn1lt : nxt + 1 < cs.size := getElem?_some_lt hn1
              injection h with hp; injection hp with h1 h2; subst h1 h2
              refine ⟨by omega, hn1lt, rfl, by simpa using hn1,
                [Impl.escapeToClassItem first, .single '-'], by simp [List.append_assoc],
                by simp, ?_⟩
              have hcat : (cs.toList.drop i).take (nxt + 2 - 1 - i) =
                  (cs.toList.drop i).take (nxt - i) ++ ['-'] := by
                have hsub : nxt + 2 - 1 - i = (nxt - i) + 1 := by omega
                rw [hsub, List.take_add, List.drop_drop, Nat.add_sub_cancel' (by omega)]
                have h1s : (cs.toList.drop nxt).take 1 = ['-'] := by
                  simpa using array_slice_cons cs (i := nxt) (j := nxt + 1) (by omega) hdn
                rw [h1s]
              rw [hcat, List.map_cons, List.map_singleton, toSpec_escapeToClassItem]
              exact RegexClassItemsSyntax.trailingHyphen hs1
            · next c1 hc1 hn1 =>
              have hn1lt : nxt + 1 < cs.size := getElem?_some_lt hn1
              cases first with
                | shorthand _ => cases h
                | char lo =>
                  cases hrb : Impl.readClassAtom cs (nxt + 1) openIdx with
                  | error e => rw [hrb] at h; cases h
                  | ok p2 =>
                    rcases p2 with ⟨second, afterHi⟩
                    rw [hrb] at h
                    cases second with
                    | shorthand _ => cases h
                    | char hi =>
                      dsimp only at h
                      split at h
                      · next hlohi =>
                        rcases readClassAtom_sound hn1 hc1 hrb with ⟨h2lt, h2le, hs2⟩
                        rcases ih h with ⟨hlt', hle', hneg, hend, tail, hit, _, hst⟩
                        refine ⟨by omega, hle', hneg, hend, .range lo hi :: tail,
                          by simp [hit, List.append_assoc], by simp, ?_⟩
                        have hcat : (cs.toList.drop i).take (next - 1 - i) =
                            (cs.toList.drop i).take (nxt - i) ++ '-' ::
                              (cs.toList.drop (nxt + 1)).take (afterHi - (nxt + 1)) ++
                              (cs.toList.drop afterHi).take (next - 1 - afterHi) := by
                          have he1 : next - 1 - i = (nxt - i) + (next - 1 - nxt) := by omega
                          rw [he1, List.take_add, List.drop_drop, Nat.add_sub_cancel' (by omega),
                            array_slice_cons cs (by omega) hdn]
                          have he2 : next - 1 - (nxt + 1) = (afterHi - (nxt + 1)) + (next - 1 - afterHi) := by omega
                          rw [he2, List.take_add, List.drop_drop, Nat.add_sub_cancel' (by omega)]
                          simp [List.cons_append, List.append_assoc]
                        rw [hcat]
                        exact .range hs1 hs2 hlohi hst
                      · cases h
          · simp only [hdash, Bool.false_eq_true, ite_false] at h
            rcases ih h with ⟨hlt', hle', hneg, hend, tail, hit, _, hst⟩
            refine ⟨by omega, hle', hneg, hend, Impl.escapeToClassItem first :: tail,
              by simp [hit, List.append_assoc], by simp, ?_⟩
            have hcat : (cs.toList.drop i).take (next - 1 - i) =
                (cs.toList.drop i).take (nxt - i) ++
                  (cs.toList.drop nxt).take (next - 1 - nxt) := by
              have he1 : next - 1 - i = (nxt - i) + (next - 1 - nxt) := by omega
              rw [he1, List.take_add, List.drop_drop, Nat.add_sub_cancel' (by omega)]
            have hneDash : ((cs.toList.drop nxt).take (next - 1 - nxt)).head? ≠ some '-' := by
              by_cases heq : next - 1 = nxt
              · simp [heq]
              · have hlt2 : nxt < next - 1 := by omega
                cases hnx : cs[nxt]? with
                | none => have := getElem?_none_ge hnx; omega
                | some cx =>
                  rw [array_slice_cons cs hlt2 hnx]
                  intro he
                  have : cx = '-' := Option.some.inj he
                  subst this
                  simp [hnx] at hdash
            rw [hcat, List.map_cons, toSpec_escapeToClassItem]
            exact .item hs1 hneDash hst

private theorem parseCharClass_sound {cs : Array Char} {openIdx next : Nat} {cc : Impl.CharClass}
    (hop : cs[openIdx]? = some '[')
    (h : Impl.parseCharClass cs openIdx = .ok (cc, next)) :
    openIdx < next ∧ next ≤ cs.size ∧
      RegexClassSyntax ((cs.toList.drop openIdx).take (next - openIdx)) (toSpecCharClass cc) := by
  unfold Impl.parseCharClass at h
  dsimp only at h
  by_cases hcar : cs[openIdx + 1]? == some '^'
  · have hc1 : cs[openIdx + 1]? = some '^' := beq_iff_eq.mp hcar
    simp only [hcar, ite_true] at h
    rcases parseCharClassGo_sound h with ⟨hlt, hle, hneg, hend, tail, hit, hne, hst⟩
    refine ⟨by omega, hle, (cs.toList.drop (openIdx + 2)).take (next - 1 - (openIdx + 2)), ?_, ?_, ?_, ?_⟩
    · simp [toSpecCharClass, hit, hne rfl]
    · simp [toSpecCharClass, hneg]
    · simpa [toSpecCharClass, hit] using hst
    · simp only [toSpecCharClass, hneg, ite_true]
      rw [array_slice_cons cs (by omega) hop, array_slice_cons cs (by omega) hc1]
      have he1 : next - (openIdx + 2) = (next - 1 - (openIdx + 2)) + 1 := by omega
      rw [he1, List.take_add, List.drop_drop, Nat.add_sub_cancel' (by omega)]
      have hlast : (cs.toList.drop (next - 1)).take 1 = [']'] := by
        have h1 := array_slice_cons cs (i := next - 1) (j := next) (by omega) hend
        rw [show next - (next - 1) = 1 by omega, show next - (next - 1 + 1) = 0 by omega] at h1
        simpa using h1
      rw [hlast]
      simp [List.cons_append]
  · simp only [hcar, Bool.false_eq_true, ite_false] at h
    rcases parseCharClassGo_sound h with ⟨hlt, hle, hneg, hend, tail, hit, hne, hst⟩
    refine ⟨by omega, hle, (cs.toList.drop (openIdx + 1)).take (next - 1 - (openIdx + 1)), ?_, ?_, ?_, ?_⟩
    · simp [toSpecCharClass, hit, hne rfl]
    · intro _
      by_cases hemp : next - 1 = openIdx + 1
      · simp [hemp]
      · cases hc1 : cs[openIdx + 1]? with
        | none => have := getElem?_none_ge hc1; omega
        | some cx =>
          rw [array_slice_cons cs (by omega) hc1]
          intro he
          have : cx = '^' := Option.some.inj he
          subst this; simp [hc1] at hcar
    · simpa [toSpecCharClass, hit] using hst
    · simp only [toSpecCharClass, hneg, Bool.false_eq_true, ite_false]
      rw [array_slice_cons cs (by omega) hop]
      have he1 : next - (openIdx + 1) = (next - 1 - (openIdx + 1)) + 1 := by omega
      rw [he1, List.take_add, List.drop_drop, Nat.add_sub_cancel' (by omega)]
      have hlast : (cs.toList.drop (next - 1)).take 1 = [']'] := by
        have h1 := array_slice_cons cs (i := next - 1) (j := next) (by omega) hend
        rw [show next - (next - 1) = 1 by omega, show next - (next - 1 + 1) = 0 by omega] at h1
        simpa using h1
      rw [hlast]
      simp [List.cons_append]

private theorem scanBoundDigitsGo_sound {cs : Array Char} {braceIdx i acc count fuel j val outCount : Nat}
    (hi : i ≤ cs.size) (hacc : acc ≤ maxRepetitionCount)
    (h : Impl.scanBoundDigitsGo cs braceIdx i acc count fuel = .ok (j, val, outCount)) :
    i ≤ j ∧ j ≤ cs.size ∧ outCount = count + (j - i) ∧
      (∀ c ∈ (cs.toList.drop i).take (j - i), IsAsciiDigit c) ∧
      val = ((cs.toList.drop i).take (j - i)).foldl (fun a c => a * 10 + (c.toNat - 0x30)) acc ∧
      val ≤ maxRepetitionCount := by
  induction fuel generalizing i acc count with
  | zero =>
    injection h with hp; injection hp with h1 h2; injection h2 with h2 h3
    subst h1 h2 h3
    exact ⟨Nat.le_refl _, hi, by omega, by simp, by simp, hacc⟩
  | succ f ih =>
    unfold Impl.scanBoundDigitsGo at h
    cases hc : cs[i]? with
    | none =>
      rw [hc] at h
      injection h with hp; injection hp with h1 h2; injection h2 with h2 h3
      subst h1 h2 h3
      exact ⟨Nat.le_refl _, hi, by omega, by simp, by simp, hacc⟩
    | some c =>
      have hlt : i < cs.size := getElem?_some_lt hc
      rw [hc] at h
      dsimp only at h
      cases hd : Impl.isAsciiDigit c with
      | false =>
        simp only [hd, Bool.false_eq_true, ite_false] at h
        injection h with hp; injection hp with h1 h2; injection h2 with h2 h3
        subst h1 h2 h3
        exact ⟨Nat.le_refl _, hi, by omega, by simp, by simp, hacc⟩
      | true =>
        simp only [hd, ite_true] at h
        split at h
        · cases h
        · next hle =>
          rcases ih hlt (Nat.le_of_not_gt hle) h with ⟨hj, hjs, hoc, halls, hval, hvle⟩
          have hslice := array_slice_cons cs (by omega : i < j) hc
          have hdig : IsAsciiDigit c := by simpa [Impl.isAsciiDigit, IsAsciiDigit] using hd
          refine ⟨by omega, hjs, by omega, ?_, ?_, hvle⟩
          · intro x hx
            rw [hslice] at hx
            rcases List.mem_cons.mp hx with rfl | hm
            · exact hdig
            · exact halls x hm
          · rw [hslice, List.foldl_cons]
            exact hval

private theorem parseBraceQuantifier_sound {cs : Array Char} {braceIdx minVal next : Nat}
    {max? : Option Nat} (hob : cs[braceIdx]? = some '{')
    (h : Impl.parseBraceQuantifier cs braceIdx = .ok (minVal, max?, next)) :
    braceIdx < next ∧ next ≤ cs.size ∧
      (∀ max, max? = some max → minVal ≤ max) ∧
      RegexQuantifier ((cs.toList.drop braceIdx).take (next - braceIdx)) minVal max? := by
  have hlt : braceIdx < cs.size := getElem?_some_lt hob
  unfold Impl.parseBraceQuantifier at h
  dsimp only at h
  cases hs1 : Impl.scanBoundDigitsGo cs braceIdx (braceIdx + 1) 0 0 (cs.size - (braceIdx + 1)) with
  | error e => rw [hs1] at h; cases h
  | ok p1 =>
    rcases p1 with ⟨j, mv, mc⟩
    rw [hs1] at h
    rcases scanBoundDigitsGo_sound hlt (Nat.zero_le _) hs1 with ⟨hj1, hjs, hmc, hd1, hv1, hvle1⟩
    dsimp only at h
    split at h
    · cases h
    · next hmcNe =>
      have hne1 : (cs.toList.drop (braceIdx + 1)).take (j - (braceIdx + 1)) ≠ [] := by
        intro hemp
        have hlen := congrArg List.length hemp
        simp only [List.length_take, List.length_drop, Array.length_toList, List.length_nil] at hlen
        have : mc ≠ 0 := by intro h0; subst h0; simp at hmcNe
        omega
      have hdig1 : RegexDigits ((cs.toList.drop (braceIdx + 1)).take (j - (braceIdx + 1))) mv :=
        ⟨hne1, hd1, hv1, hvle1⟩
      cases hcj : cs[j]? with
      | none => rw [hcj] at h; cases h
      | some cj =>
        have hjlt : j < cs.size := getElem?_some_lt hcj
        rw [hcj] at h
        by_cases hrb : cj = '}'
        · subst hrb
          injection h with hp; injection hp with h1 h2; injection h2 with h2 h3
          subst h1 h2 h3
          refine ⟨by omega, hjlt, fun _ he => by injection he with e; omega, ?_⟩
          rw [array_slice_cons cs (by omega) hob]
          have he : j + 1 - (braceIdx + 1) = (j - (braceIdx + 1)) + 1 := by omega
          rw [he, List.take_add, List.drop_drop, Nat.add_sub_cancel' (by omega)]
          have hl : (cs.toList.drop j).take 1 = ['}'] := by
            simpa using array_slice_cons cs (i := j) (j := j + 1) (by omega) hcj
          rw [hl]
          exact .exact hdig1
        · by_cases hcm : cj = ','
          · subst hcm
            by_cases hrb2 : cs[j + 1]? == some '}'
            · have hcj1 : cs[j + 1]? = some '}' := beq_iff_eq.mp hrb2
              have hj1lt : j + 1 < cs.size := getElem?_some_lt hcj1
              simp only [hrb2, ite_true] at h
              injection h with hp; injection hp with h1 h2; injection h2 with h2 h3
              subst h1 h2 h3
              refine ⟨by omega, hj1lt, (fun _ he => by cases he), ?_⟩
              rw [array_slice_cons cs (by omega) hob]
              have he : j + 1 + 1 - (braceIdx + 1) = (j - (braceIdx + 1)) + 2 := by omega
              rw [he, List.take_add, List.drop_drop, Nat.add_sub_cancel' (by omega)]
              have h2s : (cs.toList.drop j).take 2 = [',', '}'] := by
                have ha := array_slice_cons cs (i := j) (j := j + 2) (by omega) hcj
                have hb := array_slice_cons cs (i := j + 1) (j := j + 2) (by omega) hcj1
                rw [show j + 2 - j = 2 by omega, show j + 2 - (j + 1) = 1 by omega] at ha
                rw [show j + 2 - (j + 1) = 1 by omega, show j + 2 - (j + 1 + 1) = 0 by omega] at hb
                simpa using ha.trans (congrArg (',' :: ·) hb)
              rw [h2s]
              exact .atLeast hdig1
            · simp only [hrb2, Bool.false_eq_true, ite_false] at h
              cases hs2 : Impl.scanBoundDigitsGo cs braceIdx (j + 1) 0 0 (cs.size - (j + 1)) with
              | error e => rw [hs2] at h; cases h
              | ok p2 =>
                rcases p2 with ⟨k, xv, xc⟩
                rw [hs2] at h
                rcases scanBoundDigitsGo_sound hjlt (Nat.zero_le _) hs2 with ⟨hk1, hks, hxc, hd2, hv2, hvle2⟩
                dsimp only at h
                split at h
                · cases h
                · next hok =>
                  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, not_or] at hok
                  rcases hok with ⟨⟨hxcNe, hckNe⟩, hmn⟩
                  have hck : cs[k]? = some '}' := by
                    cases hx : cs[k]? with
                    | none => exact absurd (by simp [hx]) hckNe
                    | some ch =>
                      by_cases he : ch = '}'
                      · subst he; rfl
                      · exact absurd (by simp [hx, he]) hckNe
                  have hklt : k < cs.size := getElem?_some_lt hck
                  have hne2 : (cs.toList.drop (j + 1)).take (k - (j + 1)) ≠ [] := by
                    intro hemp
                    have hlen := congrArg List.length hemp
                    simp at hlen
                    omega
                  have hdig2 : RegexDigits ((cs.toList.drop (j + 1)).take (k - (j + 1))) xv :=
                    ⟨hne2, hd2, hv2, hvle2⟩
                  injection h with hp; injection hp with h1 h2; injection h2 with h2 h3
                  subst h1 h2 h3
                  refine ⟨by omega, hklt, fun _ he => by injection he with e; omega, ?_⟩
                  rw [array_slice_cons cs (by omega) hob]
                  have he1 : k + 1 - (braceIdx + 1) = (j - (braceIdx + 1)) + (k + 1 - j) := by omega
                  rw [he1, List.take_add, List.drop_drop, Nat.add_sub_cancel' (by omega),
                    array_slice_cons cs (by omega) hcj]
                  have he2 : k + 1 - (j + 1) = (k - (j + 1)) + 1 := by omega
                  rw [he2, List.take_add, List.drop_drop, Nat.add_sub_cancel' (by omega)]
                  have hl : (cs.toList.drop k).take 1 = ['}'] := by
                    simpa using array_slice_cons cs (i := k) (j := k + 1) (by omega) hck
                  rw [hl]
                  simpa [List.append_assoc, List.cons_append] using
                    RegexQuantifier.between hdig1 hdig2 (Nat.le_of_not_gt hmn)
          · simp [hrb, hcm] at h

private def capSize (n : Nat) : Nat :=
  min (maxExpandedNodes + 1) n

private theorem capSize_one : capSize 1 = 1 := by
  decide

private theorem addCap_eq (a b : Nat) :
    Impl.addCap (capSize a) (capSize b) = capSize (a + b) := by
  unfold Impl.addCap capSize; omega

private theorem addCap_one_eq (a : Nat) :
    Impl.addCap 1 (capSize a) = capSize (1 + a) := by
  unfold Impl.addCap capSize maxExpandedNodes; omega

private theorem mulCap_eq (k a : Nat) :
    Impl.mulCap k (capSize a) = capSize (k * a) := by
  unfold Impl.mulCap capSize
  cases k with
  | zero => simp
  | succ m =>
    have hne : (Nat.succ m == 0) = false := rfl
    rw [hne]
    simp only [Bool.false_eq_true, ite_false]
    by_cases ha : a ≤ maxExpandedNodes + 1
    · rw [Nat.min_eq_right ha]
    · have hgt : maxExpandedNodes + 1 ≤ a := Nat.le_of_not_ge ha
      rw [Nat.min_eq_left hgt]
      have h1 : maxExpandedNodes + 1 ≤ (m + 1) * (maxExpandedNodes + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
      have h2 : maxExpandedNodes + 1 ≤ (m + 1) * a :=
        Nat.le_trans h1 (Nat.mul_le_mul_left _ hgt)
      rw [Nat.min_eq_left h1, Nat.min_eq_left h2]

private theorem repCap_eq (a minVal : Nat) (max? : Option Nat) :
    Impl.repCap (capSize a) minVal max? =
      capSize (1 + (match max? with | some maxVal => maxVal | none => if minVal == 0 then 1 else minVal) * a) := by
  unfold Impl.repCap Impl.repCount
  rw [mulCap_eq, addCap_one_eq]
  rfl

private theorem combineSeq_size {a b : Impl.Expr × Nat} {sa sb : RegexExpr}
    (ha : a.2 = capSize (regexExpandedSize sa)) (hb : b.2 = capSize (regexExpandedSize sb)) :
    (Impl.combineSeq a b).2 = capSize (regexExpandedSize (.seq sa sb)) := by
  simp only [Impl.combineSeq, regexExpandedSize, ha, hb, addCap_eq, addCap_one_eq]
  exact congrArg capSize (Nat.add_assoc ..).symm

private theorem combineAlt_size {a b : Impl.Expr × Nat} {sa sb : RegexExpr}
    (ha : a.2 = capSize (regexExpandedSize sa)) (hb : b.2 = capSize (regexExpandedSize sb)) :
    (Impl.combineAlt a b).2 = capSize (regexExpandedSize (.alt sa sb)) := by
  simp only [Impl.combineAlt, regexExpandedSize, ha, hb, addCap_eq, addCap_one_eq]
  exact congrArg capSize (Nat.add_assoc ..).symm

private theorem combineRep_size {a : Impl.Expr × Nat} {sa : RegexExpr}
    (minVal : Nat) (max? : Option Nat)
    (ha : a.2 = capSize (regexExpandedSize sa)) :
    (Impl.combineRep a minVal max?).2 = capSize (regexExpandedSize (.rep sa minVal max?)) := by
  simp only [Impl.combineRep, regexExpandedSize, ha]
  exact repCap_eq (regexExpandedSize sa) minVal max?

private def SeqSrc : List Char → List (Impl.Expr × Nat) → Prop
  | src, [] => src = []
  | src, p :: rest =>
    ∃ rSrc pSrc sp,
      src = rSrc ++ pSrc ∧
      SeqSrc rSrc rest ∧
      ImplExprWf p.1 ∧
      RegexSyntax .piece pSrc sp ∧
      MatchEquiv sp (toSpecExpr p.1) ∧
      p.2 = capSize (regexExpandedSize sp)

private def AltsSrc : List Char → List (Impl.Expr × Nat) → Prop
  | src, [] => src = []
  | src, b :: rest =>
    ∃ rSrc bSrc sb,
      src = rSrc ++ bSrc ++ ['|'] ∧
      AltsSrc rSrc rest ∧
      ImplExprWf b.1 ∧
      RegexSyntax .branch bSrc sb ∧
      MatchEquiv sb (toSpecExpr b.1) ∧
      b.2 = capSize (regexExpandedSize sb)

private def LastSrc (src : List Char) : Option (Impl.Expr × Nat) → Prop
  | none => src = []
  | some p =>
    ImplExprWf p.1 ∧ ∃ sa, RegexSyntax .atom src sa ∧
      MatchEquiv sa (toSpecExpr p.1) ∧ p.2 = capSize (regexExpandedSize sa)

private def FramesSrc (src : List Char) : List Impl.GroupFrame → Prop
  | [] => src = []
  | f :: rest =>
    ∃ rSrc aSrc sSrc,
      src = rSrc ++ aSrc ++ sSrc ++ ['('] ∧
      FramesSrc rSrc rest ∧
      AltsSrc aSrc f.altsRev ∧
      SeqSrc sSrc f.seqRev

private theorem seqSrc_snoc {sSrc pSrc : List Char} {seqRev : List (Impl.Expr × Nat)}
    {p : Impl.Expr × Nat} {sp : RegexExpr} (hs : SeqSrc sSrc seqRev)
    (hwf : ImplExprWf p.1) (hp : RegexSyntax .piece pSrc sp)
    (heq : MatchEquiv sp (toSpecExpr p.1)) (hsz : p.2 = capSize (regexExpandedSize sp)) :
    SeqSrc (sSrc ++ pSrc) (p :: seqRev) :=
  ⟨sSrc, pSrc, sp, rfl, hs, hwf, hp, heq, hsz⟩

private theorem flushLast_src {sSrc lSrc : List Char} {seqRev : List (Impl.Expr × Nat)}
    {lastQuant : Option (Impl.Expr × Nat)} (hs : SeqSrc sSrc seqRev) (hl : LastSrc lSrc lastQuant) :
    SeqSrc (sSrc ++ lSrc) (Impl.flushLast seqRev lastQuant) := by
  cases lastQuant with
  | none => subst hl; simpa [Impl.flushLast] using hs
  | some p =>
    rcases hl with ⟨hwf, sa, hsa, heq, hsz⟩
    exact seqSrc_snoc hs hwf (.atom hsa) heq hsz

private theorem foldSeqGo_src {sSrc cSrc : List Char} {seqRev : List (Impl.Expr × Nat)}
    {cPair : Impl.Expr × Nat} {sc : RegexExpr}
    (hs : SeqSrc sSrc seqRev) (hcne : cSrc ≠ []) (hcwf : ImplExprWf cPair.1)
    (hsc : RegexSyntax .branch cSrc sc) (hceq : MatchEquiv sc (toSpecExpr cPair.1))
    (hcsz : cPair.2 = capSize (regexExpandedSize sc)) :
    ImplExprWf (Impl.foldSeqGo cPair seqRev).1 ∧
      ∃ sb, RegexSyntax .branch (sSrc ++ cSrc) sb ∧
        MatchEquiv sb (toSpecExpr (Impl.foldSeqGo cPair seqRev).1) ∧
        (Impl.foldSeqGo cPair seqRev).2 = capSize (regexExpandedSize sb) := by
  induction seqRev generalizing sSrc cSrc cPair sc with
  | nil =>
    subst hs
    exact ⟨hcwf, sc, by simpa using hsc, hceq, hcsz⟩
  | cons p rest ih =>
    rcases hs with ⟨rSrc, pSrc, sp, rfl, hr, hpwf, hp, hpeq, hpsz⟩
    rw [List.append_assoc]
    exact ih hr (by simp [hcne]) (mkSeq_wf hpwf hcwf) (.seq hp hsc hcne)
      (mkSeq_equiv hpeq hceq) (combineSeq_size hpsz hcsz)

private theorem finishSeq_src {sSrc lSrc : List Char} {seqRev : List (Impl.Expr × Nat)}
    {lastQuant : Option (Impl.Expr × Nat)} (hs : SeqSrc sSrc seqRev) (hl : LastSrc lSrc lastQuant) :
    ImplExprWf (Impl.finishSeq seqRev lastQuant).1 ∧
      ∃ sb, RegexSyntax .branch (sSrc ++ lSrc) sb ∧
        MatchEquiv sb (toSpecExpr (Impl.finishSeq seqRev lastQuant).1) ∧
        (Impl.finishSeq seqRev lastQuant).2 = capSize (regexExpandedSize sb) := by
  have hfl := flushLast_src hs hl
  unfold Impl.finishSeq
  cases hf : Impl.flushLast seqRev lastQuant with
  | nil =>
    rw [hf] at hfl
    exact ⟨trivial, .empty, hfl ▸ .empty, fun _ _ _ => Iff.rfl, capSize_one.symm⟩
  | cons last rest =>
    rw [hf] at hfl
    rcases hfl with ⟨rSrc, pSrc, sp, heq, hr, hpwf, hp, hpeq, hpsz⟩
    have hpNe : pSrc ≠ [] := by
      rcases regexPiece_head hp with ⟨_, _, hcons, _⟩
      simp [hcons]
    rw [heq]
    exact foldSeqGo_src hr hpNe hpwf (.single hp) hpeq hpsz

private theorem foldAltGo_src {aSrc cSrc : List Char} {altsRev : List (Impl.Expr × Nat)}
    {cPair : Impl.Expr × Nat} {sc : RegexExpr}
    (ha : AltsSrc aSrc altsRev) (hcwf : ImplExprWf cPair.1)
    (hsc : RegexSyntax .expr cSrc sc) (hceq : MatchEquiv sc (toSpecExpr cPair.1))
    (hcsz : cPair.2 = capSize (regexExpandedSize sc)) :
    ImplExprWf (Impl.foldAltGo cPair altsRev).1 ∧
      ∃ se, RegexSyntax .expr (aSrc ++ cSrc) se ∧
        MatchEquiv se (toSpecExpr (Impl.foldAltGo cPair altsRev).1) ∧
        (Impl.foldAltGo cPair altsRev).2 = capSize (regexExpandedSize se) := by
  induction altsRev generalizing aSrc cSrc cPair sc with
  | nil =>
    subst ha
    exact ⟨hcwf, sc, by simpa using hsc, hceq, hcsz⟩
  | cons b rest ih =>
    rcases ha with ⟨rSrc, bSrc, sb, rfl, hr, hbwf, hb, hbeq, hbsz⟩
    have hsrc : rSrc ++ bSrc ++ ['|'] ++ cSrc = rSrc ++ (bSrc ++ '|' :: cSrc) := by
      simp [List.append_assoc]
    rw [hsrc]
    exact ih hr (mkAlt_wf hbwf hcwf) (.alt hb hsc)
      (mkAlt_equiv hbeq hceq) (combineAlt_size hbsz hcsz)

private theorem finishAlt_src {aSrc sSrc lSrc : List Char} {altsRev seqRev : List (Impl.Expr × Nat)}
    {lastQuant : Option (Impl.Expr × Nat)} (ha : AltsSrc aSrc altsRev)
    (hs : SeqSrc sSrc seqRev) (hl : LastSrc lSrc lastQuant) :
    ImplExprWf (Impl.foldAltGo (Impl.finishSeq seqRev lastQuant) altsRev).1 ∧
      ∃ se, RegexSyntax .expr (aSrc ++ sSrc ++ lSrc) se ∧
        MatchEquiv se (toSpecExpr (Impl.foldAltGo (Impl.finishSeq seqRev lastQuant) altsRev).1) ∧
        (Impl.foldAltGo (Impl.finishSeq seqRev lastQuant) altsRev).2 = capSize (regexExpandedSize se) := by
  rcases finishSeq_src hs hl with ⟨hwf, sb, hsb, heq, hsz⟩
  rw [List.append_assoc]
  exact foldAltGo_src ha hwf (.branch hsb) heq hsz

private theorem parseLoop_sound {cs : Array Char} {i fuel : Nat}
    {frames : List Impl.GroupFrame} {altsRev seqRev : List (Impl.Expr × Nat)}
    {lastQuant : Option (Impl.Expr × Nat)} {res : Impl.Expr × Nat}
    (fSrc aSrc sSrc lSrc : List Char)
    (hi : i ≤ cs.size)
    (htake : fSrc ++ aSrc ++ sSrc ++ lSrc = cs.toList.take i)
    (hf : FramesSrc fSrc frames) (ha : AltsSrc aSrc altsRev)
    (hs : SeqSrc sSrc seqRev) (hl : LastSrc lSrc lastQuant)
    (h : Impl.parseLoop cs i frames altsRev seqRev lastQuant fuel = .ok res) :
    ImplExprWf res.1 ∧ ∃ se, RegexSyntax .expr cs.toList se ∧
      MatchEquiv se (toSpecExpr res.1) ∧ res.2 = capSize (regexExpandedSize se) := by
  induction fuel generalizing i frames altsRev seqRev lastQuant fSrc aSrc sSrc lSrc with
  | zero => cases h
  | succ f ih =>
    unfold Impl.parseLoop at h
    cases hci : cs[i]? with
    | none =>
      have hge : cs.size ≤ i := getElem?_none_ge hci
      have hfull : cs.toList.take i = cs.toList := List.take_of_length_le (by simpa using hge)
      rw [hci] at h
      cases frames with
      | cons _ _ => cases h
      | nil =>
        injection h with heq; subst heq
        subst hf
        have hres := finishAlt_src ha hs hl
        have hsrc : aSrc ++ sSrc ++ lSrc = cs.toList := by simpa [hfull] using htake
        rwa [hsrc] at hres
    | some c =>
      have hlt : i < cs.size := getElem?_some_lt hci
      have htake1 : fSrc ++ aSrc ++ sSrc ++ lSrc ++ [c] = cs.toList.take (i + 1) := by
        rw [htake, array_take_succ cs hci]
      rw [hci] at h
      by_cases h1 : c = '('
      · subst h1
        exact ih (frames := { openIdx := i, altsRev, seqRev := Impl.flushLast seqRev lastQuant } :: frames)
          (altsRev := []) (seqRev := []) (lastQuant := none)
          (fSrc ++ aSrc ++ sSrc ++ lSrc ++ ['(']) [] [] [] hlt
          (by simpa [List.append_assoc] using htake1)
          ⟨fSrc, aSrc, sSrc ++ lSrc, by simp [List.append_assoc], hf, ha, flushLast_src hs hl⟩
          rfl rfl rfl h
      by_cases h2 : c = ')'
      · subst h2
        cases frames with
        | nil => cases h
        | cons fr rest =>
          rcases hf with ⟨rSrc, paSrc, psSrc, rfl, hrf, hpa, hps⟩
          rcases finishAlt_src ha hs hl with ⟨gwf, ge, hge, hgeq, hgsz⟩
          exact ih (frames := rest) (altsRev := fr.altsRev) (seqRev := fr.seqRev)
            (lastQuant := some (Impl.foldAltGo (Impl.finishSeq seqRev lastQuant) altsRev))
            rSrc paSrc psSrc ('(' :: (aSrc ++ sSrc ++ lSrc) ++ [')']) hlt
            (by simpa [List.append_assoc] using htake1)
            hrf hpa hps ⟨gwf, ge, .group hge, hgeq, hgsz⟩ h
      by_cases h3 : c = '|'
      · subst h3
        rcases finishSeq_src hs hl with ⟨bwf, sb, hsb, hbeq, hbsz⟩
        exact ih (frames := frames) (altsRev := Impl.finishSeq seqRev lastQuant :: altsRev)
          (seqRev := []) (lastQuant := none)
          fSrc (aSrc ++ (sSrc ++ lSrc) ++ ['|']) [] [] hlt
          (by simpa [List.append_assoc] using htake1) hf
          ⟨aSrc, sSrc ++ lSrc, sb, rfl, ha, bwf, hsb, hbeq, hbsz⟩ rfl rfl h
      by_cases h4 : c = '^'
      · subst h4
        exact ih (frames := frames) (altsRev := altsRev)
          (seqRev := (.anchorStart, 1) :: Impl.flushLast seqRev lastQuant) (lastQuant := none)
          fSrc aSrc (sSrc ++ lSrc ++ ['^']) [] hlt
          (by simpa [List.append_assoc] using htake1) hf ha
          (seqSrc_snoc (flushLast_src hs hl) trivial .anchorStart (fun _ _ _ => Iff.rfl) capSize_one.symm) rfl h
      by_cases h5 : c = '$'
      · subst h5
        exact ih (frames := frames) (altsRev := altsRev)
          (seqRev := (.anchorEnd, 1) :: Impl.flushLast seqRev lastQuant) (lastQuant := none)
          fSrc aSrc (sSrc ++ lSrc ++ ['$']) [] hlt
          (by simpa [List.append_assoc] using htake1) hf ha
          (seqSrc_snoc (flushLast_src hs hl) trivial .anchorEnd (fun _ _ _ => Iff.rfl) capSize_one.symm) rfl h
      by_cases h6 : c = '.'
      · subst h6
        exact ih (frames := frames) (altsRev := altsRev)
          (seqRev := Impl.flushLast seqRev lastQuant) (lastQuant := some (.atom .anyNonNewline, 1))
          fSrc aSrc (sSrc ++ lSrc) ['.'] hlt
          (by simpa [List.append_assoc] using htake1) hf ha (flushLast_src hs hl)
          ⟨trivial, .atom .anyNonNewline, .any, (fun _ _ _ => Iff.rfl), capSize_one.symm⟩ h
      by_cases h7 : c = '*'
      · subst h7
        cases lastQuant with
        | none => cases h
        | some e =>
          rcases hl with ⟨ewf, sa, hsa, heq, esz⟩
          exact ih (frames := frames) (altsRev := altsRev)
            (seqRev := Impl.combineRep e 0 none :: seqRev) (lastQuant := none)
            fSrc aSrc (sSrc ++ (lSrc ++ ['*'])) [] hlt
            (by simpa [List.append_assoc] using htake1) hf ha
            (seqSrc_snoc hs (mkRepeat_wf (min := 0) (max? := none) ewf fun _ hm => by cases hm)
              (.quant hsa .star) (mkRepeat_equiv (min := 0) (max? := none) heq fun _ hm => by cases hm)
              (combineRep_size 0 none esz)) rfl h
      by_cases h8 : c = '+'
      · subst h8
        cases lastQuant with
        | none => cases h
        | some e =>
          rcases hl with ⟨ewf, sa, hsa, heq, esz⟩
          exact ih (frames := frames) (altsRev := altsRev)
            (seqRev := Impl.combineRep e 1 none :: seqRev) (lastQuant := none)
            fSrc aSrc (sSrc ++ (lSrc ++ ['+'])) [] hlt
            (by simpa [List.append_assoc] using htake1) hf ha
            (seqSrc_snoc hs (mkRepeat_wf (min := 1) (max? := none) ewf fun _ hm => by cases hm)
              (.quant hsa .plus) (mkRepeat_equiv (min := 1) (max? := none) heq fun _ hm => by cases hm)
              (combineRep_size 1 none esz)) rfl h
      by_cases h9 : c = '?'
      · subst h9
        cases lastQuant with
        | none => cases h
        | some e =>
          rcases hl with ⟨ewf, sa, hsa, heq, esz⟩
          exact ih (frames := frames) (altsRev := altsRev)
            (seqRev := Impl.combineRep e 0 (some 1) :: seqRev) (lastQuant := none)
            fSrc aSrc (sSrc ++ (lSrc ++ ['?'])) [] hlt
            (by simpa [List.append_assoc] using htake1) hf ha
            (seqSrc_snoc hs (mkRepeat_wf (min := 0) (max? := some 1) ewf fun _ hm => by injection hm with e; omega)
              (.quant hsa .question) (mkRepeat_equiv (min := 0) (max? := some 1) heq fun _ hm => by injection hm with e; omega)
              (combineRep_size 0 (some 1) esz)) rfl h
      by_cases h10 : c = '{'
      · subst h10
        cases lastQuant with
        | none => cases h
        | some e =>
          rcases hl with ⟨ewf, sa, hsa, heq, esz⟩
          dsimp only at h
          cases hbq : Impl.parseBraceQuantifier cs i with
          | error err => rw [hbq] at h; cases h
          | ok pq =>
            rcases pq with ⟨mv, mx, nxt⟩
            rw [hbq] at h
            rcases parseBraceQuantifier_sound hci hbq with ⟨hnlt, hnle, hle, hqs⟩
            exact ih (frames := frames) (altsRev := altsRev)
              (seqRev := Impl.combineRep e mv mx :: seqRev) (lastQuant := none)
              fSrc aSrc (sSrc ++ (lSrc ++ (cs.toList.drop i).take (nxt - i))) [] hnle
              (by rw [take_eq_take_append_slice cs.toList (by omega : i ≤ nxt), ← htake]; simp [List.append_assoc])
              hf ha (seqSrc_snoc hs (mkRepeat_wf ewf hle) (.quant hsa hqs) (mkRepeat_equiv heq hle)
                (combineRep_size mv mx esz)) rfl h
      by_cases h11 : c = '}'
      · subst h11; cases h
      by_cases h12 : c = '['
      · subst h12
        cases hcc : Impl.parseCharClass cs i with
        | error err => rw [hcc] at h; cases h
        | ok pc =>
          rcases pc with ⟨cc, nxt⟩
          rw [hcc] at h
          rcases parseCharClass_sound hci hcc with ⟨hnlt, hnle, hcs⟩
          exact ih (frames := frames) (altsRev := altsRev)
            (seqRev := Impl.flushLast seqRev lastQuant) (lastQuant := some (.atom (.charClass cc), 1))
            fSrc aSrc (sSrc ++ lSrc) ((cs.toList.drop i).take (nxt - i)) hnle
            (by rw [take_eq_take_append_slice cs.toList (by omega : i ≤ nxt), ← htake]; simp [List.append_assoc])
            hf ha (flushLast_src hs hl)
            ⟨trivial, .atom (.charClass (toSpecCharClass cc)), .charClass hcs,
              (fun _ _ _ => Iff.rfl), capSize_one.symm⟩ h
      by_cases h13 : c = '\\'
      · subst h13
        cases hesc : Impl.scanEscape cs i false with
        | error err => rw [hesc] at h; cases h
        | ok pe =>
          rcases pe with ⟨esc, nxt⟩
          rw [hesc] at h
          rcases scanEscape_sound hci hesc with ⟨rfl, hnle, hes⟩
          have htk : fSrc ++ aSrc ++ (sSrc ++ lSrc) ++ (cs.toList.drop i).take (i + 2 - i) =
              cs.toList.take (i + 2) := by
            rw [take_eq_take_append_slice cs.toList (by omega : i ≤ i + 2), ← htake]
            simp [List.append_assoc]
          cases esc with
          | char ch =>
            exact ih (frames := frames) (altsRev := altsRev)
              (seqRev := Impl.flushLast seqRev lastQuant) (lastQuant := some (.atom (.lit ch), 1))
              fSrc aSrc (sSrc ++ lSrc) ((cs.toList.drop i).take (i + 2 - i)) hnle htk
              hf ha (flushLast_src hs hl)
              ⟨trivial, .atom (.lit ch), .escChar hes, (fun _ _ _ => Iff.rfl), capSize_one.symm⟩ h
          | shorthand sh =>
            exact ih (frames := frames) (altsRev := altsRev)
              (seqRev := Impl.flushLast seqRev lastQuant) (lastQuant := some (.atom (.shorthand sh), 1))
              fSrc aSrc (sSrc ++ lSrc) ((cs.toList.drop i).take (i + 2 - i)) hnle htk
              hf ha (flushLast_src hs hl)
              ⟨trivial, .atom (.shorthand (toSpecShorthand sh)), .escShorthand hes,
                (fun _ _ _ => Iff.rfl), capSize_one.symm⟩ h
      · have hns : ¬ IsRegexSpecial c := by
          simp [IsRegexSpecial, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
        have hstep : Impl.parseLoop cs (i + 1) frames altsRev (Impl.flushLast seqRev lastQuant) (some (.atom (.lit c), 1)) f = .ok res := by
          split at h <;> simp_all
        exact ih (frames := frames) (altsRev := altsRev)
          (seqRev := Impl.flushLast seqRev lastQuant) (lastQuant := some (.atom (.lit c), 1))
          fSrc aSrc (sSrc ++ lSrc) [c] hlt
          (by simpa [List.append_assoc] using htake1) hf ha (flushLast_src hs hl)
          ⟨trivial, .atom (.lit c), .lit c hns, (fun _ _ _ => Iff.rfl), capSize_one.symm⟩ hstep

private theorem getElem?_of_drop_cons {cs : Array Char} {i : Nat} {c : Char} {rest : List Char}
    (h : cs.toList.drop i = c :: rest) :
    cs[i]? = some c ∧ i < cs.size ∧ cs.toList.drop (i + 1) = rest := by
  have hlt : i < cs.size := by
    by_cases hl : i < cs.size
    · exact hl
    · rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hl)] at h; cases h
  have hcons := List.drop_eq_getElem_cons (l := cs.toList) (i := i) (by simpa using hlt)
  rw [hcons] at h
  injection h with hc hrest
  refine ⟨?_, hlt, hrest⟩
  rw [Array.getElem?_eq_getElem hlt]
  exact congrArg some hc

private theorem drop_add_of_drop_append {cs : Array Char} {i : Nat} {s rest : List Char}
    (h : cs.toList.drop i = s ++ rest) : cs.toList.drop (i + s.length) = rest := by
  rw [← List.drop_drop, h, List.drop_left]

private theorem scanEscape_complete {cs : Array Char} {i : Nat} {inClass : Bool}
    {tok rest : List Char} {a : RegexClassAtom}
    (he : RegexEscape inClass tok a) (hdrop : cs.toList.drop i = tok ++ rest) :
    ∃ esc, Impl.scanEscape cs i inClass = .ok (esc, i + tok.length) ∧ toSpecClassAtom esc = a := by
  cases he with
  | digit =>
    have ⟨_, _, h1⟩ := getElem?_of_drop_cons hdrop
    have ⟨hc1, _, _⟩ := getElem?_of_drop_cons h1
    exact ⟨.shorthand .digit, by simp [Impl.scanEscape, hc1], rfl⟩
  | nonDigit =>
    have ⟨_, _, h1⟩ := getElem?_of_drop_cons hdrop
    have ⟨hc1, _, _⟩ := getElem?_of_drop_cons h1
    exact ⟨.shorthand .nonDigit, by simp [Impl.scanEscape, hc1], rfl⟩
  | word =>
    have ⟨_, _, h1⟩ := getElem?_of_drop_cons hdrop
    have ⟨hc1, _, _⟩ := getElem?_of_drop_cons h1
    exact ⟨.shorthand .word, by simp [Impl.scanEscape, hc1], rfl⟩
  | nonWord =>
    have ⟨_, _, h1⟩ := getElem?_of_drop_cons hdrop
    have ⟨hc1, _, _⟩ := getElem?_of_drop_cons h1
    exact ⟨.shorthand .nonWord, by simp [Impl.scanEscape, hc1], rfl⟩
  | space =>
    have ⟨_, _, h1⟩ := getElem?_of_drop_cons hdrop
    have ⟨hc1, _, _⟩ := getElem?_of_drop_cons h1
    exact ⟨.shorthand .space, by simp [Impl.scanEscape, hc1], rfl⟩
  | nonSpace =>
    have ⟨_, _, h1⟩ := getElem?_of_drop_cons hdrop
    have ⟨hc1, _, _⟩ := getElem?_of_drop_cons h1
    exact ⟨.shorthand .nonSpace, by simp [Impl.scanEscape, hc1], rfl⟩
  | newline =>
    have ⟨_, _, h1⟩ := getElem?_of_drop_cons hdrop
    have ⟨hc1, _, _⟩ := getElem?_of_drop_cons h1
    exact ⟨.char '\n', by simp [Impl.scanEscape, hc1], rfl⟩
  | carriage =>
    have ⟨_, _, h1⟩ := getElem?_of_drop_cons hdrop
    have ⟨hc1, _, _⟩ := getElem?_of_drop_cons h1
    exact ⟨.char '\r', by simp [Impl.scanEscape, hc1], rfl⟩
  | tab =>
    have ⟨_, _, h1⟩ := getElem?_of_drop_cons hdrop
    have ⟨hc1, _, _⟩ := getElem?_of_drop_cons h1
    exact ⟨.char '\t', by simp [Impl.scanEscape, hc1], rfl⟩
  | escapedMeta c hm =>
    have ⟨_, _, h1⟩ := getElem?_of_drop_cons hdrop
    have ⟨hc1, _, _⟩ := getElem?_of_drop_cons h1
    refine ⟨.char c, ?_, rfl⟩
    unfold RegexEscapableMeta at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩ <;>
      simp [Impl.scanEscape, Impl.isEscapableMeta, hc1]

private theorem readClassAtom_complete {cs : Array Char} {i openIdx : Nat}
    {tok rest : List Char} {a : RegexClassAtom}
    (ha : RegexClassAtomSyntax tok a) (hdrop : cs.toList.drop i = tok ++ rest) :
    ∃ esc, Impl.readClassAtom cs i openIdx = .ok (esc, i + tok.length) ∧ toSpecClassAtom esc = a := by
  cases ha with
  | esc he =>
    have hbs : cs[i]? = some '\\' := by
      cases he <;> exact (getElem?_of_drop_cons hdrop).1
    simpa [Impl.readClassAtom, hbs] using scanEscape_complete he hdrop
  | lit c _ _ =>
    have ⟨hc, _, _⟩ := getElem?_of_drop_cons hdrop
    exact ⟨.char c, by simp [Impl.readClassAtom, hc], rfl⟩

private theorem parseCharClassGo_complete {cs : Array Char} {openIdx i fuel : Nat}
    {negated : Bool} {acc : List Impl.ClassItem} {body rest : List Char}
    {items : List RegexClassItem}
    (hitems : RegexClassItemsSyntax body items)
    (hdrop : cs.toList.drop i = body ++ ']' :: rest)
    (hne : acc = [] → items ≠ [])
    (hfuel : body.length + 1 ≤ fuel) :
    ∃ cc, Impl.parseCharClassGo cs openIdx i negated acc fuel = .ok (cc, i + body.length + 1) := by
  induction hitems generalizing i acc fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f =>
      have ⟨hc, _, _⟩ := getElem?_of_drop_cons hdrop
      have haccNe : acc.isEmpty = false := by
        cases acc with
        | nil => exact absurd rfl (hne rfl)
        | cons _ _ => rfl
      exact ⟨{ negated, items := acc.reverse }, by simp [Impl.parseCharClassGo, hc, haccNe]⟩
  | trailingHyphen ha =>
    rename_i tok a
    cases fuel with
    | zero => omega
    | succ f =>
      rw [List.append_assoc, List.cons_append, List.nil_append] at hdrop
      rcases regexClassAtom_head ha with ⟨c0, c0r, hc0tok, hc0ne⟩
      have hdrop0 : cs.toList.drop i = c0 :: (c0r ++ '-' :: ']' :: rest) := by
        simpa [hc0tok] using hdrop
      have ⟨hc0, _, _⟩ := getElem?_of_drop_cons hdrop0
      rcases readClassAtom_complete (openIdx := openIdx) ha hdrop with ⟨first, hra, _⟩
      have hdrop1 : cs.toList.drop (i + tok.length) = '-' :: ']' :: rest :=
        drop_add_of_drop_append hdrop
      have ⟨hdash, _, hdrop2⟩ := getElem?_of_drop_cons hdrop1
      have ⟨hclose, _, _⟩ := getElem?_of_drop_cons hdrop2
      refine ⟨{ negated, items := (Impl.ClassItem.single '-' :: Impl.escapeToClassItem first :: acc).reverse }, ?_⟩
      unfold Impl.parseCharClassGo
      rw [hc0]
      split
      · cases ‹some c0 = none›
      · exact absurd (Option.some.inj ‹some c0 = some ']'›) hc0ne
      · rw [hra]; dsimp only; rw [hdash]
        simp only [beq_self_eq_true, ite_true]
        rw [hclose]
        simp [Nat.add_assoc]
  | range ha hb hlohi hr ih =>
    rename_i tok1 tok2 tail lo hi restItems
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.append_assoc, List.cons_append] at hdrop
      rcases regexClassAtom_head ha with ⟨c0, c0r, hc0tok, hc0ne⟩
      have hdrop0 : cs.toList.drop i = c0 :: (c0r ++ '-' :: (tok2 ++ (tail ++ ']' :: rest))) := by
        simpa [hc0tok] using hdrop
      have ⟨hc0, _, _⟩ := getElem?_of_drop_cons hdrop0
      rcases readClassAtom_complete (openIdx := openIdx) ha hdrop with ⟨first, hra, hfa⟩
      have hfirst : first = .char lo := by
        cases first with
        | char x => injection hfa with hx; subst hx; rfl
        | shorthand _ => cases hfa
      subst hfirst
      have hdrop1 : cs.toList.drop (i + tok1.length) = '-' :: (tok2 ++ (tail ++ ']' :: rest)) :=
        drop_add_of_drop_append hdrop
      have ⟨hdash, _, hdrop2⟩ := getElem?_of_drop_cons hdrop1
      rcases regexClassAtom_head hb with ⟨c1, c1r, hc1tok, hc1ne⟩
      have hdrop2' : cs.toList.drop (i + tok1.length + 1) = c1 :: (c1r ++ (tail ++ ']' :: rest)) := by
        simpa [hc1tok] using hdrop2
      have ⟨hc1, _, _⟩ := getElem?_of_drop_cons hdrop2'
      rcases readClassAtom_complete (openIdx := openIdx) hb hdrop2 with ⟨second, hrb, hsb⟩
      have hsecond : second = .char hi := by
        cases second with
        | char x => injection hsb with hx; subst hx; rfl
        | shorthand _ => cases hsb
      subst hsecond
      have hdrop3 : cs.toList.drop (i + tok1.length + 1 + tok2.length) = tail ++ ']' :: rest :=
        drop_add_of_drop_append hdrop2
      have ht1pos : 1 ≤ tok1.length := by rw [hc0tok]; simp
      rcases ih (acc := .range lo hi :: acc) (fuel := f) hdrop3 (fun h => by cases h) (by simp only [List.length_append, List.length_cons] at hfuel; omega) with ⟨cc, hcc⟩
      refine ⟨cc, ?_⟩
      unfold Impl.parseCharClassGo
      rw [hc0]
      split
      · cases ‹some c0 = none›
      · exact absurd (Option.some.inj ‹some c0 = some ']'›) hc0ne
      · rw [hra]; dsimp only; rw [hdash]
        simp only [beq_self_eq_true, ite_true]
        rw [hc1]
        split
        · cases ‹some c1 = none›
        · exact absurd (Option.some.inj ‹some c1 = some ']'›) hc1ne
        · rw [hrb]
          simp only [hlohi, ite_true, List.length_append, List.length_cons]
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hcc
  | item ha hneDash hr ih =>
    rename_i tok tail a restItems
    cases fuel with
    | zero => omega
    | succ f =>
      rw [List.append_assoc] at hdrop
      rcases regexClassAtom_head ha with ⟨c0, c0r, hc0tok, hc0ne⟩
      have hdrop0 : cs.toList.drop i = c0 :: (c0r ++ (tail ++ ']' :: rest)) := by
        simpa [hc0tok] using hdrop
      have ⟨hc0, _, _⟩ := getElem?_of_drop_cons hdrop0
      rcases readClassAtom_complete (openIdx := openIdx) ha hdrop with ⟨first, hra, _⟩
      have hdrop1 : cs.toList.drop (i + tok.length) = tail ++ ']' :: rest :=
        drop_add_of_drop_append hdrop
      have hnoDash : (cs[i + tok.length]? == some '-') = false := by
        cases tail with
        | nil =>
          have ⟨hclose, _, _⟩ := getElem?_of_drop_cons hdrop1
          simp [hclose]
        | cons ch ct =>
          have ⟨hch, _, _⟩ := getElem?_of_drop_cons hdrop1
          have hne' : ch ≠ '-' := fun he => hneDash (congrArg some he)
          simp [hch, hne']
      have htpos : 1 ≤ tok.length := by rw [hc0tok]; simp
      rcases ih (acc := Impl.escapeToClassItem first :: acc) (fuel := f) hdrop1 (fun h => by cases h) (by simp only [List.length_append] at hfuel; omega) with ⟨cc, hcc⟩
      refine ⟨cc, ?_⟩
      unfold Impl.parseCharClassGo
      rw [hc0]
      split
      · cases ‹some c0 = none›
      · exact absurd (Option.some.inj ‹some c0 = some ']'›) hc0ne
      · rw [hra]
        simp only [hnoDash, Bool.false_eq_true, ite_false, List.length_append]
        simpa [Nat.add_assoc] using hcc

private theorem parseCharClass_complete {cs : Array Char} {openIdx : Nat}
    {tok rest : List Char} {cc : RegexCharClass}
    (hcc : RegexClassSyntax tok cc) (hdrop : cs.toList.drop openIdx = tok ++ rest) :
    ∃ icc, Impl.parseCharClass cs openIdx = .ok (icc, openIdx + tok.length) := by
  rcases hcc with ⟨body, hne, hhead, hitems, rfl⟩
  cases hneg : cc.negated with
  | true =>
    simp only [hneg, ite_true, List.cons_append, List.append_assoc, List.nil_append] at hdrop ⊢
    have ⟨_, _, h1⟩ := getElem?_of_drop_cons hdrop
    have ⟨hcar, _, h2⟩ := getElem?_of_drop_cons h1
    have hlen : body.length + 1 + rest.length = cs.size - (openIdx + 2) := by
      have := congrArg List.length h2
      simp only [List.length_drop, Array.length_toList, List.length_append, List.length_cons] at this
      omega
    rcases parseCharClassGo_complete (openIdx := openIdx) (i := openIdx + 2)
      (fuel := cs.size - (openIdx + 2) + 1) (negated := true) (acc := [])
      (body := body) hitems h2 (fun _ => hne) (by omega) with ⟨icc, hicc⟩
    refine ⟨icc, ?_⟩
    simp only [Impl.parseCharClass, hcar, List.length_cons, List.length_append]
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hicc
  | false =>
    simp only [hneg, Bool.false_eq_true, ite_false, List.cons_append, List.append_assoc, List.nil_append] at hdrop ⊢
    have ⟨_, _, h1⟩ := getElem?_of_drop_cons hdrop
    have hnoCar : (cs[openIdx + 1]? == some '^') = false := by
      cases body with
      | nil =>
        have ⟨hclose, _, _⟩ := getElem?_of_drop_cons h1
        simp [hclose]
      | cons ch ct =>
        have ⟨hch, _, _⟩ := getElem?_of_drop_cons h1
        have hne' : ch ≠ '^' := fun he => hhead hneg (congrArg some he)
        simp [hch, hne']
    have hlen : body.length + 1 + rest.length = cs.size - (openIdx + 1) := by
      have := congrArg List.length h1
      simp only [List.length_drop, Array.length_toList, List.length_append, List.length_cons] at this
      omega
    rcases parseCharClassGo_complete (openIdx := openIdx) (i := openIdx + 1)
      (fuel := cs.size - (openIdx + 1) + 1) (negated := false) (acc := [])
      (body := body) hitems h1 (fun _ => hne) (by omega) with ⟨icc, hicc⟩
    refine ⟨icc, ?_⟩
    simp only [Impl.parseCharClass, hnoCar, List.length_cons, List.length_append]
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hicc

private theorem foldl_digits_ge_init (ds : List Char) (acc : Nat) :
    acc ≤ ds.foldl (fun a c => a * 10 + (c.toNat - 0x30)) acc := by
  induction ds generalizing acc with
  | nil => exact Nat.le_refl _
  | cons c tl ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (by omega) (ih _)

private theorem scanBoundDigitsGo_complete {cs : Array Char} {braceIdx i acc count fuel : Nat}
    {ds rest : List Char} {term : Char}
    (hdig : ∀ c ∈ ds, IsAsciiDigit c)
    (hterm : ¬ IsAsciiDigit term)
    (hle : ds.foldl (fun a c => a * 10 + (c.toNat - 0x30)) acc ≤ maxRepetitionCount)
    (hdrop : cs.toList.drop i = ds ++ term :: rest)
    (hfuel : ds.length ≤ fuel) :
    Impl.scanBoundDigitsGo cs braceIdx i acc count fuel =
      .ok (i + ds.length, ds.foldl (fun a c => a * 10 + (c.toNat - 0x30)) acc, count + ds.length) := by
  induction ds generalizing i acc count fuel with
  | nil =>
    cases fuel with
    | zero => simp [Impl.scanBoundDigitsGo]
    | succ f =>
      have ⟨ht, _, _⟩ := getElem?_of_drop_cons hdrop
      have hnd : Impl.isAsciiDigit term = false := by
        simp only [Impl.isAsciiDigit, Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
        exact fun h1 h2 => hterm ⟨h1, h2⟩
      simp [Impl.scanBoundDigitsGo, ht, hnd]
  | cons c tl ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      have ⟨hc, _, h1⟩ := getElem?_of_drop_cons hdrop
      have hcd : Impl.isAsciiDigit c = true := by
        have ⟨hlo, hhi⟩ := hdig c (List.mem_cons_self ..)
        simp [Impl.isAsciiDigit, hlo, hhi]
      simp only [List.foldl_cons] at hle ⊢
      have haccLe : acc * 10 + (c.toNat - 0x30) ≤ maxRepetitionCount :=
        Nat.le_trans (foldl_digits_ge_init tl _) hle
      have hng : ¬(acc * 10 + (c.toNat - 0x30) > maxRepetitionCount) := by omega
      simp only [Impl.scanBoundDigitsGo, hc, hcd, ite_true, hng, ite_false]
      have hrec := ih (count := count + 1) (fun x hx => hdig x (List.mem_cons_of_mem _ hx)) hle h1 (by simp at hfuel; omega)
      simpa [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hrec

private theorem parseBraceQuantifier_complete {cs : Array Char} {braceIdx : Nat}
    {sq rest : List Char} {minVal : Nat} {max? : Option Nat}
    (hq : RegexQuantifier sq minVal max?)
    (hbrace : sq.head? = some '{')
    (hdrop : cs.toList.drop braceIdx = sq ++ rest) :
    Impl.parseBraceQuantifier cs braceIdx = .ok (minVal, max?, braceIdx + sq.length) := by
  cases hq with
  | star | plus | question => cases hbrace
  | @exact ds _ hd =>
    rcases hd with ⟨hne, hdig, rfl, hle⟩
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hdrop ⊢
    have ⟨_, _, h1⟩ := getElem?_of_drop_cons hdrop
    have hlen : ds.length ≤ cs.size - (braceIdx + 1) := by
      have := congrArg List.length h1
      simp only [List.length_drop, Array.length_toList, List.length_append, List.length_cons] at this
      omega
    have hs1 := scanBoundDigitsGo_complete (braceIdx := braceIdx) (acc := 0) (count := 0)
      hdig not_digit_rbrace hle h1 hlen
    have ⟨hrb, _, _⟩ := getElem?_of_drop_cons (drop_add_of_drop_append h1)
    have hlenNe : (ds.length == 0) = false := beq_false_of_ne (fun h0 => hne (List.eq_nil_of_length_eq_zero h0))
    simp only [Impl.parseBraceQuantifier, hs1, Nat.zero_add, hlenNe, Bool.false_eq_true, ite_false, hrb]
    congr 1
    simp [Nat.add_assoc]
    omega
  | @atLeast ds _ hd =>
    rcases hd with ⟨hne, hdig, rfl, hle⟩
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hdrop ⊢
    have ⟨_, _, h1⟩ := getElem?_of_drop_cons hdrop
    have hlen : ds.length ≤ cs.size - (braceIdx + 1) := by
      have := congrArg List.length h1
      simp only [List.length_drop, Array.length_toList, List.length_append, List.length_cons] at this
      omega
    have hs1 := scanBoundDigitsGo_complete (braceIdx := braceIdx) (acc := 0) (count := 0)
      hdig not_digit_comma hle h1 hlen
    have ⟨hcm, _, h2⟩ := getElem?_of_drop_cons (drop_add_of_drop_append h1)
    have ⟨hrb, _, _⟩ := getElem?_of_drop_cons h2
    have hlenNe : (ds.length == 0) = false := beq_false_of_ne (fun h0 => hne (List.eq_nil_of_length_eq_zero h0))
    simp only [Impl.parseBraceQuantifier, hs1, Nat.zero_add, hlenNe, Bool.false_eq_true, ite_false,
      hcm, hrb, beq_self_eq_true, ite_true]
    congr 1
    simp [Nat.add_assoc]
    omega
  | @between ds1 ds2 _ _ hd1 hd2 hmn =>
    rcases hd1 with ⟨hne1, hdig1, rfl, hle1⟩
    rcases hd2 with ⟨hne2, hdig2, rfl, hle2⟩
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hdrop ⊢
    have ⟨_, _, h1⟩ := getElem?_of_drop_cons hdrop
    have hlen1 : ds1.length ≤ cs.size - (braceIdx + 1) := by
      have := congrArg List.length h1
      simp only [List.length_drop, Array.length_toList, List.length_append, List.length_cons] at this
      omega
    have hs1 := scanBoundDigitsGo_complete (braceIdx := braceIdx) (acc := 0) (count := 0)
      hdig1 not_digit_comma hle1 h1 hlen1
    have ⟨hcm, _, h2⟩ := getElem?_of_drop_cons (drop_add_of_drop_append h1)
    have hnoRb : (cs[braceIdx + 1 + ds1.length + 1]? == some '}') = false := by
      cases ds2 with
      | nil => exact absurd rfl hne2
      | cons d dt =>
        have ⟨hd0, _, _⟩ := getElem?_of_drop_cons h2
        have hne' : d ≠ '}' := fun he => not_digit_rbrace (he ▸ hdig2 d (List.mem_cons_self ..))
        simp [hd0, hne']
    have hlen2 : ds2.length ≤ cs.size - (braceIdx + 1 + ds1.length + 1) := by
      have := congrArg List.length h2
      simp only [List.length_drop, Array.length_toList, List.length_append, List.length_cons] at this
      omega
    have hs2 := scanBoundDigitsGo_complete (braceIdx := braceIdx) (acc := 0) (count := 0)
      hdig2 not_digit_rbrace hle2 h2 hlen2
    have ⟨hrb, _, _⟩ := getElem?_of_drop_cons (drop_add_of_drop_append h2)
    have hlenNe1 : (ds1.length == 0) = false := beq_false_of_ne (fun h0 => hne1 (List.eq_nil_of_length_eq_zero h0))
    have hlenNe2 : (ds2.length == 0) = false := beq_false_of_ne (fun h0 => hne2 (List.eq_nil_of_length_eq_zero h0))
    have hng : ¬(ds1.foldl (fun a c => a * 10 + (c.toNat - 0x30)) 0 >
        ds2.foldl (fun a c => a * 10 + (c.toNat - 0x30)) 0) := by omega
    simp only [Impl.parseBraceQuantifier, hs1, Nat.zero_add, hlenNe1, Bool.false_eq_true, ite_false,
      hcm, hnoRb, hs2, hlenNe2, hrb, bne_self_eq_false, hng, decide_false, Bool.or_self]
    congr 1
    simp [Nat.add_assoc]
    omega

private def exprInstCost : Impl.Expr → Nat
  | .empty => 0
  | .atom _ | .anchorStart | .anchorEnd => 1
  | .seq a b => exprInstCost a + exprInstCost b
  | .alt a b => 2 + exprInstCost a + exprInstCost b
  | .repeat body 0 none => 2 + exprInstCost body
  | .repeat body (m + 1) none => (m + 1) * exprInstCost body + 1
  | .repeat body minVal (some maxVal) =>
    minVal * exprInstCost body + (maxVal - minVal) * (exprInstCost body + 1)

private def exprFuelCost : Impl.Expr → Nat
  | .empty | .atom _ | .anchorStart | .anchorEnd => 1
  | .seq a b => 1 + exprFuelCost a + exprFuelCost b
  | .alt a b => 3 + exprFuelCost a + exprFuelCost b
  | .repeat body 0 none => 2 + exprFuelCost body
  | .repeat body (m + 1) none => (m + 1) * (exprFuelCost body + 1) + 3
  | .repeat body minVal (some maxVal) =>
    minVal * (exprFuelCost body + 1) + (maxVal - minVal) * (exprFuelCost body + 2) + 3

private def SizedOk (p : Impl.Expr × Nat) (e : RegexExpr) : Prop :=
  exprInstCost p.1 + 1 ≤ 3 * regexExpandedSize e ∧
    exprFuelCost p.1 + 2 ≤ 5 * regexExpandedSize e ∧
    p.2 = capSize (regexExpandedSize e)

private theorem sizedOk_leaf {e : Impl.Expr} {se : RegexExpr}
    (hi : exprInstCost e ≤ 1) (hf : exprFuelCost e = 1) (hs : regexExpandedSize se = 1) :
    SizedOk (e, 1) se :=
  ⟨by dsimp only; omega, by dsimp only; omega, by rw [hs, capSize_one]⟩

private theorem mkSeq_costs {a b : Impl.Expr} :
    exprInstCost (Impl.mkSeq a b) ≤ exprInstCost a + exprInstCost b ∧
      exprFuelCost (Impl.mkSeq a b) ≤ 1 + exprFuelCost a + exprFuelCost b := by
  unfold Impl.mkSeq
  cases a <;> cases b <;> simp [Impl.isEmptyExpr, exprInstCost, exprFuelCost] <;> omega

private theorem mkAlt_costs {a b : Impl.Expr} :
    exprInstCost (Impl.mkAlt a b) ≤ 2 + exprInstCost a + exprInstCost b ∧
      exprFuelCost (Impl.mkAlt a b) ≤ 3 + exprFuelCost a + exprFuelCost b := by
  unfold Impl.mkAlt
  cases a <;> cases b <;> simp [Impl.isEmptyExpr, exprInstCost, exprFuelCost] <;> omega

private theorem combineSeq_sizedOk {a b : Impl.Expr × Nat} {sa sb : RegexExpr}
    (ha : SizedOk a sa) (hb : SizedOk b sb) :
    SizedOk (Impl.combineSeq a b) (.seq sa sb) := by
  have ⟨hi, hf⟩ := mkSeq_costs (a := a.1) (b := b.1)
  refine ⟨?_, ?_, combineSeq_size ha.2.2 hb.2.2⟩
  · simp only [Impl.combineSeq, regexExpandedSize]; have := ha.1; have := hb.1; omega
  · simp only [Impl.combineSeq, regexExpandedSize]; have := ha.2.1; have := hb.2.1; omega

private theorem combineAlt_sizedOk {a b : Impl.Expr × Nat} {sa sb : RegexExpr}
    (ha : SizedOk a sa) (hb : SizedOk b sb) :
    SizedOk (Impl.combineAlt a b) (.alt sa sb) := by
  have ⟨hi, hf⟩ := mkAlt_costs (a := a.1) (b := b.1)
  refine ⟨?_, ?_, combineAlt_size ha.2.2 hb.2.2⟩
  · simp only [Impl.combineAlt, regexExpandedSize]; have := ha.1; have := hb.1; omega
  · simp only [Impl.combineAlt, regexExpandedSize]; have := ha.2.1; have := hb.2.1; omega

private theorem combineRep_sizedOk {a : Impl.Expr × Nat} {sa : RegexExpr}
    {minVal : Nat} {max? : Option Nat}
    (ha : SizedOk a sa) (hm : ∀ maxVal, max? = some maxVal → minVal ≤ maxVal) :
    SizedOk (Impl.combineRep a minVal max?) (.rep sa minVal max?) := by
  refine ⟨?_, ?_, combineRep_size minVal max? ha.2.2⟩
  · simp only [Impl.combineRep, Impl.mkRepeat, regexExpandedSize]
    split
    · simp only [exprInstCost]; omega
    · split
      · simp only [exprInstCost]; omega
      · have := ha.1; simp only [Nat.one_mul]; omega
      · cases max? with
        | none =>
          cases minVal with
          | zero =>
            change (2 + exprInstCost a.1) + 1 ≤ 3 * (1 + 1 * regexExpandedSize sa)
            have := ha.1; omega
          | succ m =>
            have hne : (Nat.succ m == 0) = false := rfl
            dsimp only [exprInstCost]
            rw [hne]
            simp only [Bool.false_eq_true, ite_false]
            have hmul : (m + 1) * (exprInstCost a.1 + 1) ≤ (m + 1) * (3 * regexExpandedSize sa) :=
              Nat.mul_le_mul_left _ ha.1
            rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (m + 1) 3, Nat.mul_assoc] at hmul
            omega
        | some maxVal =>
          have hle := hm maxVal rfl
          dsimp only [exprInstCost]
          have h1 : minVal * exprInstCost a.1 + (maxVal - minVal) * (exprInstCost a.1 + 1) ≤
              maxVal * (exprInstCost a.1 + 1) := by
            have hstep : minVal * exprInstCost a.1 ≤ minVal * (exprInstCost a.1 + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
            calc minVal * exprInstCost a.1 + (maxVal - minVal) * (exprInstCost a.1 + 1)
                ≤ minVal * (exprInstCost a.1 + 1) + (maxVal - minVal) * (exprInstCost a.1 + 1) :=
                  Nat.add_le_add_right hstep _
              _ = (minVal + (maxVal - minVal)) * (exprInstCost a.1 + 1) := (Nat.add_mul ..).symm
              _ = maxVal * (exprInstCost a.1 + 1) := by rw [Nat.add_sub_cancel' hle]
          have h2 : maxVal * (exprInstCost a.1 + 1) ≤ maxVal * (3 * regexExpandedSize sa) :=
            Nat.mul_le_mul_left _ ha.1
          rw [← Nat.mul_assoc, Nat.mul_comm maxVal 3, Nat.mul_assoc] at h2
          rw [exprInstCost]
          omega
  · simp only [Impl.combineRep, Impl.mkRepeat, regexExpandedSize]
    split
    · simp only [exprFuelCost]; omega
    · split
      · simp only [exprFuelCost]; omega
      · have := ha.2.1; simp only [Nat.one_mul]; omega
      · cases max? with
        | none =>
          cases minVal with
          | zero =>
            change (2 + exprFuelCost a.1) + 2 ≤ 5 * (1 + 1 * regexExpandedSize sa)
            have := ha.2.1; omega
          | succ m =>
            have hne : (Nat.succ m == 0) = false := rfl
            dsimp only [exprFuelCost]
            rw [hne]
            simp only [Bool.false_eq_true, ite_false]
            have hmul : (m + 1) * (exprFuelCost a.1 + 2) ≤ (m + 1) * (5 * regexExpandedSize sa) :=
              Nat.mul_le_mul_left _ ha.2.1
            rw [show exprFuelCost a.1 + 2 = (exprFuelCost a.1 + 1) + 1 by omega, Nat.mul_add, Nat.mul_one,
              ← Nat.mul_assoc, Nat.mul_comm (m + 1) 5, Nat.mul_assoc] at hmul
            omega
        | some maxVal =>
          have hle := hm maxVal rfl
          dsimp only [exprFuelCost]
          have h1 : minVal * (exprFuelCost a.1 + 1) + (maxVal - minVal) * (exprFuelCost a.1 + 2) ≤
              maxVal * (exprFuelCost a.1 + 2) := by
            have hstep : minVal * (exprFuelCost a.1 + 1) ≤ minVal * (exprFuelCost a.1 + 2) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
            calc minVal * (exprFuelCost a.1 + 1) + (maxVal - minVal) * (exprFuelCost a.1 + 2)
                ≤ minVal * (exprFuelCost a.1 + 2) + (maxVal - minVal) * (exprFuelCost a.1 + 2) :=
                  Nat.add_le_add_right hstep _
              _ = (minVal + (maxVal - minVal)) * (exprFuelCost a.1 + 2) := (Nat.add_mul ..).symm
              _ = maxVal * (exprFuelCost a.1 + 2) := by rw [Nat.add_sub_cancel' hle]
          have h2 : maxVal * (exprFuelCost a.1 + 2) ≤ maxVal * (5 * regexExpandedSize sa) :=
            Nat.mul_le_mul_left _ ha.2.1
          rw [← Nat.mul_assoc, Nat.mul_comm maxVal 5, Nat.mul_assoc] at h2
          rw [exprFuelCost]
          omega

private theorem foldSeqGo_append_singleton (acc x : Impl.Expr × Nat) (xs : List (Impl.Expr × Nat)) :
    Impl.foldSeqGo acc (xs ++ [x]) = Impl.combineSeq x (Impl.foldSeqGo acc xs) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons y ys ih => exact ih (Impl.combineSeq y acc)

private theorem foldAltGo_append_singleton (acc x : Impl.Expr × Nat) (xs : List (Impl.Expr × Nat)) :
    Impl.foldAltGo acc (xs ++ [x]) = Impl.combineAlt x (Impl.foldAltGo acc xs) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons y ys ih => exact ih (Impl.combineAlt y acc)

private def ParseCompleteGoal (cs : Array Char) :
    RegexSyntaxKind → List Char → RegexExpr → Prop
  | .atom, s, e =>
    ∀ i rest frames altsRev seqRev lastQuant,
      cs.toList.drop i = s ++ rest →
      ∃ p d, d ≤ s.length ∧ SizedOk p e ∧
        ∀ f, d ≤ f →
          Impl.parseLoop cs i frames altsRev seqRev lastQuant f =
            Impl.parseLoop cs (i + s.length) frames altsRev (Impl.flushLast seqRev lastQuant) (some p) (f - d)
  | .piece, s, e =>
    ∀ i rest frames altsRev seqRev lastQuant,
      cs.toList.drop i = s ++ rest →
      ∃ p d seqRev' lastQuant', d ≤ s.length ∧ SizedOk p e ∧
        Impl.flushLast seqRev' lastQuant' = p :: Impl.flushLast seqRev lastQuant ∧
        ∀ f, d ≤ f →
          Impl.parseLoop cs i frames altsRev seqRev lastQuant f =
            Impl.parseLoop cs (i + s.length) frames altsRev seqRev' lastQuant' (f - d)
  | .branch, s, e =>
    ∀ i rest frames altsRev seqRev lastQuant,
      cs.toList.drop i = s ++ rest →
      ∃ psRev d seqRev' lastQuant', d ≤ s.length ∧
        Impl.flushLast seqRev' lastQuant' = psRev ++ Impl.flushLast seqRev lastQuant ∧
        (s = [] → psRev = [] ∧ e = .empty) ∧
        (s ≠ [] → match psRev with | [] => False | last :: pre => SizedOk (Impl.foldSeqGo last pre) e) ∧
        ∀ f, d ≤ f →
          Impl.parseLoop cs i frames altsRev seqRev lastQuant f =
            Impl.parseLoop cs (i + s.length) frames altsRev seqRev' lastQuant' (f - d)
  | .expr, s, e =>
    ∀ i rest frames altsRev,
      cs.toList.drop i = s ++ rest →
      ∃ bPre d seqRev' lastQuant', d ≤ s.length ∧
        SizedOk (Impl.foldAltGo (Impl.finishSeq seqRev' lastQuant') bPre) e ∧
        ∀ f, d ≤ f →
          Impl.parseLoop cs i frames altsRev [] none f =
            Impl.parseLoop cs (i + s.length) frames (bPre ++ altsRev) seqRev' lastQuant' (f - d)

private theorem parseLoop_complete {cs : Array Char} {k : RegexSyntaxKind} {s : List Char}
    {e : RegexExpr} (hs : RegexSyntax k s e) : ParseCompleteGoal cs k s e := by
  induction hs with
  | branch hb ih =>
    rename_i s e
    intro i rest frames altsRev hdrop
    rcases ih i rest frames altsRev [] none hdrop with ⟨psRev, d, seqRev', lastQuant', hd, hfl, hemp, hne, hrun⟩
    refine ⟨[], d, seqRev', lastQuant', hd, ?_, by simpa using hrun⟩
    unfold Impl.finishSeq
    rw [hfl]
    simp only [Impl.flushLast, List.append_nil, Impl.foldAltGo]
    by_cases hs0 : s = []
    · rcases hemp hs0 with ⟨rfl, rfl⟩
      exact sizedOk_leaf (Nat.zero_le _) rfl rfl
    · have hok := hne hs0
      cases psRev with
      | nil => cases hok
      | cons last pre => exact hok
  | alt hb he ihb ihe =>
    rename_i s1 s2 e1 e2
    intro i rest frames altsRev hdrop
    simp only [List.append_assoc, List.cons_append] at hdrop
    rcases ihb i ('|' :: s2 ++ rest) frames altsRev [] none hdrop with
      ⟨psRev1, d1, seqRev1, lastQuant1, hd1, hfl1, hemp1, hne1, hrun1⟩
    have hb1Ok : SizedOk (Impl.finishSeq seqRev1 lastQuant1) e1 := by
      unfold Impl.finishSeq
      rw [hfl1]
      simp only [Impl.flushLast, List.append_nil]
      by_cases hs0 : s1 = []
      · rcases hemp1 hs0 with ⟨rfl, rfl⟩
        exact sizedOk_leaf (Nat.zero_le _) rfl rfl
      · have hok := hne1 hs0
        cases psRev1 with
        | nil => cases hok
        | cons last pre => exact hok
    have hdropMid : cs.toList.drop (i + s1.length) = '|' :: (s2 ++ rest) :=
      drop_add_of_drop_append hdrop
    have ⟨hbar, _, hdrop2⟩ := getElem?_of_drop_cons hdropMid
    rcases ihe (i + s1.length + 1) rest frames (Impl.finishSeq seqRev1 lastQuant1 :: altsRev) hdrop2 with
      ⟨bPre2, d2, seqRev2, lastQuant2, hd2, hok2, hrun2⟩
    refine ⟨bPre2 ++ [Impl.finishSeq seqRev1 lastQuant1], d1 + 1 + d2, seqRev2, lastQuant2,
      by simp only [List.length_append, List.length_cons]; omega, ?_, ?_⟩
    · rw [foldAltGo_append_singleton]
      exact combineAlt_sizedOk hb1Ok hok2
    · intro f hf
      rw [hrun1 f (by omega)]
      have hpos : 1 ≤ f - d1 := by omega
      obtain ⟨f1, hf1⟩ := Nat.exists_eq_add_of_le' hpos
      rw [hf1]
      simp only [Impl.parseLoop, hbar]
      rw [hrun2 f1 (by omega)]
      simp only [List.length_append, List.length_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [show i + s1.length + 1 + s2.length = i + (s1.length + (s2.length + 1)) by omega,
        show f1 - d2 = f - (d1 + 1 + d2) by omega]
  | empty =>
    intro i rest frames altsRev seqRev lastQuant _
    exact ⟨[], 0, seqRev, lastQuant, Nat.le_refl _, rfl, fun _ => ⟨rfl, rfl⟩,
      fun h => absurd rfl h, fun _ _ => rfl⟩
  | single hp ih =>
    rename_i s e
    intro i rest frames altsRev seqRev lastQuant hdrop
    rcases ih i rest frames altsRev seqRev lastQuant hdrop with ⟨p, d, seqRev', lastQuant', hd, hok, hfl, hrun⟩
    exact ⟨[p], d, seqRev', lastQuant', hd, by simpa using hfl,
      (fun hs0 => by rcases regexPiece_head hp with ⟨_, _, hc, _⟩; rw [hc] at hs0; cases hs0),
      (fun _ => hok), hrun⟩
  | seq hp hb hne2 ihp ihb =>
    rename_i s1 s2 e1 e2
    intro i rest frames altsRev seqRev lastQuant hdrop
    rw [List.append_assoc] at hdrop
    rcases ihp i (s2 ++ rest) frames altsRev seqRev lastQuant hdrop with
      ⟨p1, d1, seqRev1, lastQuant1, hd1, hok1, hfl1, hrun1⟩
    rcases ihb (i + s1.length) rest frames altsRev seqRev1 lastQuant1 (drop_add_of_drop_append hdrop) with
      ⟨psRev2, d2, seqRev2, lastQuant2, hd2, hfl2, _, hneOk2, hrun2⟩
    refine ⟨psRev2 ++ [p1], d1 + d2, seqRev2, lastQuant2,
      by simp only [List.length_append]; omega,
      by rw [hfl2, hfl1, List.append_assoc, List.singleton_append],
      fun hs0 => by simp [hne2] at hs0, ?_, ?_⟩
    · intro _
      have hok2 := hneOk2 hne2
      cases psRev2 with
      | nil => cases hok2
      | cons last pre =>
        simp only [List.cons_append]
        rw [foldSeqGo_append_singleton]
        exact combineSeq_sizedOk hok1 hok2
    · intro f hf
      rw [hrun1 f (by omega), hrun2 (f - d1) (by omega), Nat.sub_sub, Nat.add_assoc, List.length_append]
  | anchorStart =>
    intro i rest frames altsRev seqRev lastQuant hdrop
    have ⟨hc, _, _⟩ := getElem?_of_drop_cons hdrop
    refine ⟨(.anchorStart, 1), 1, (.anchorStart, 1) :: Impl.flushLast seqRev lastQuant, none,
      Nat.le_refl _, sizedOk_leaf (Nat.le_refl _) rfl rfl, rfl, fun f hf => ?_⟩
    obtain ⟨f1, rfl⟩ := Nat.exists_eq_add_of_le' hf
    simp [Impl.parseLoop, hc]
  | anchorEnd =>
    intro i rest frames altsRev seqRev lastQuant hdrop
    have ⟨hc, _, _⟩ := getElem?_of_drop_cons hdrop
    refine ⟨(.anchorEnd, 1), 1, (.anchorEnd, 1) :: Impl.flushLast seqRev lastQuant, none,
      Nat.le_refl _, sizedOk_leaf (Nat.le_refl _) rfl rfl, rfl, fun f hf => ?_⟩
    obtain ⟨f1, rfl⟩ := Nat.exists_eq_add_of_le' hf
    simp [Impl.parseLoop, hc]
  | atom ha ih =>
    intro i rest frames altsRev seqRev lastQuant hdrop
    rcases ih i rest frames altsRev seqRev lastQuant hdrop with ⟨p, d, hd, hok, hrun⟩
    exact ⟨p, d, Impl.flushLast seqRev lastQuant, some p, hd, hok, rfl, hrun⟩
  | quant ha hq ih =>
    rename_i sa sq ea minVal max?
    intro i rest frames altsRev seqRev lastQuant hdrop
    rw [List.append_assoc] at hdrop
    rcases ih i (sq ++ rest) frames altsRev seqRev lastQuant hdrop with ⟨pa, d1, hd1, hok1, hrun1⟩
    have hdropQ : cs.toList.drop (i + sa.length) = sq ++ rest := drop_add_of_drop_append hdrop
    cases hq with
    | star =>
      have ⟨hc, _, _⟩ := getElem?_of_drop_cons hdropQ
      refine ⟨Impl.combineRep pa 0 none, d1 + 1,
        Impl.combineRep pa 0 none :: Impl.flushLast seqRev lastQuant, none,
        by simp; omega, combineRep_sizedOk hok1 (fun _ h => by cases h), rfl, fun f hf => ?_⟩
      rw [hrun1 f (by omega)]
      obtain ⟨f1, hf1⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ f - d1 by omega)
      rw [hf1]
      simp only [Impl.parseLoop, hc, List.length_append, List.length_singleton, Nat.add_assoc]
      rw [show f1 = f - (d1 + 1) by omega]
    | plus =>
      have ⟨hc, _, _⟩ := getElem?_of_drop_cons hdropQ
      refine ⟨Impl.combineRep pa 1 none, d1 + 1,
        Impl.combineRep pa 1 none :: Impl.flushLast seqRev lastQuant, none,
        by simp; omega, combineRep_sizedOk hok1 (fun _ h => by cases h), rfl, fun f hf => ?_⟩
      rw [hrun1 f (by omega)]
      obtain ⟨f1, hf1⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ f - d1 by omega)
      rw [hf1]
      simp only [Impl.parseLoop, hc, List.length_append, List.length_singleton, Nat.add_assoc]
      rw [show f1 = f - (d1 + 1) by omega]
    | question =>
      have ⟨hc, _, _⟩ := getElem?_of_drop_cons hdropQ
      refine ⟨Impl.combineRep pa 0 (some 1), d1 + 1,
        Impl.combineRep pa 0 (some 1) :: Impl.flushLast seqRev lastQuant, none,
        by simp; omega, combineRep_sizedOk hok1 (fun _ h => by injection h with e; omega), rfl, fun f hf => ?_⟩
      rw [hrun1 f (by omega)]
      obtain ⟨f1, hf1⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ f - d1 by omega)
      rw [hf1]
      simp only [Impl.parseLoop, hc, List.length_append, List.length_singleton, Nat.add_assoc]
      rw [show f1 = f - (d1 + 1) by omega]
    | exact hdg =>
      have hq' := RegexQuantifier.exact hdg
      have ⟨hc, _, _⟩ := getElem?_of_drop_cons hdropQ
      have hbq := parseBraceQuantifier_complete hq' rfl hdropQ
      refine ⟨Impl.combineRep pa _ (some _), d1 + 1,
        Impl.combineRep pa _ (some _) :: Impl.flushLast seqRev lastQuant, none,
        by simp; omega, combineRep_sizedOk hok1 (fun _ h => by injection h with e; omega), rfl, fun f hf => ?_⟩
      rw [hrun1 f (by omega)]
      obtain ⟨f1, hf1⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ f - d1 by omega)
      rw [hf1]
      simp only [Impl.parseLoop, hc, hbq, List.length_append, Nat.add_assoc]
      rw [show f1 = f - (d1 + 1) by omega]
    | atLeast hdg =>
      have hq' := RegexQuantifier.atLeast hdg
      have ⟨hc, _, _⟩ := getElem?_of_drop_cons hdropQ
      have hbq := parseBraceQuantifier_complete hq' rfl hdropQ
      refine ⟨Impl.combineRep pa _ none, d1 + 1,
        Impl.combineRep pa _ none :: Impl.flushLast seqRev lastQuant, none,
        by simp; omega, combineRep_sizedOk hok1 (fun _ h => by cases h), rfl, fun f hf => ?_⟩
      rw [hrun1 f (by omega)]
      obtain ⟨f1, hf1⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ f - d1 by omega)
      rw [hf1]
      simp only [Impl.parseLoop, hc, hbq, List.length_append, Nat.add_assoc]
      rw [show f1 = f - (d1 + 1) by omega]
    | between hdg1 hdg2 hmn =>
      have hq' := RegexQuantifier.between hdg1 hdg2 hmn
      have ⟨hc, _, _⟩ := getElem?_of_drop_cons hdropQ
      have hbq := parseBraceQuantifier_complete hq' rfl hdropQ
      refine ⟨Impl.combineRep pa _ (some _), d1 + 1,
        Impl.combineRep pa _ (some _) :: Impl.flushLast seqRev lastQuant, none,
        by simp; omega, combineRep_sizedOk hok1 (fun _ h => by injection h with e; omega), rfl, fun f hf => ?_⟩
      rw [hrun1 f (by omega)]
      obtain ⟨f1, hf1⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ f - d1 by omega)
      rw [hf1]
      simp only [Impl.parseLoop, hc, hbq, List.length_append, Nat.add_assoc]
      rw [show f1 = f - (d1 + 1) by omega]
  | lit c hns =>
    intro i rest frames altsRev seqRev lastQuant hdrop
    have ⟨hc, _, _⟩ := getElem?_of_drop_cons hdrop
    refine ⟨(.atom (.lit c), 1), 1, Nat.le_refl _, sizedOk_leaf (Nat.le_refl _) rfl rfl, fun f hf => ?_⟩
    obtain ⟨f1, rfl⟩ := Nat.exists_eq_add_of_le' hf
    rw [show Impl.parseLoop cs i frames altsRev seqRev lastQuant (f1 + 1) =
        match cs[i]? with
        | none => match frames with | f :: _ => .error (.unclosedGroup f.openIdx) | [] => .ok (Impl.foldAltGo (Impl.finishSeq seqRev lastQuant) altsRev)
        | some '(' => Impl.parseLoop cs (i + 1) ({ openIdx := i, altsRev, seqRev := Impl.flushLast seqRev lastQuant } :: frames) [] [] none f1
        | some ')' => match frames with | [] => .error (.unmatchedCloseParen i) | f :: rest => Impl.parseLoop cs (i + 1) rest f.altsRev f.seqRev (some (Impl.foldAltGo (Impl.finishSeq seqRev lastQuant) altsRev)) f1
        | some '|' => Impl.parseLoop cs (i + 1) frames (Impl.finishSeq seqRev lastQuant :: altsRev) [] none f1
        | some '^' => Impl.parseLoop cs (i + 1) frames altsRev ((.anchorStart, 1) :: Impl.flushLast seqRev lastQuant) none f1
        | some '$' => Impl.parseLoop cs (i + 1) frames altsRev ((.anchorEnd, 1) :: Impl.flushLast seqRev lastQuant) none f1
        | some '.' => Impl.parseLoop cs (i + 1) frames altsRev (Impl.flushLast seqRev lastQuant) (some (.atom .anyNonNewline, 1)) f1
        | some '*' => match lastQuant with | none => .error (.invalidQuantifier i) | some e => Impl.parseLoop cs (i + 1) frames altsRev (Impl.combineRep e 0 none :: seqRev) none f1
        | some '+' => match lastQuant with | none => .error (.invalidQuantifier i) | some e => Impl.parseLoop cs (i + 1) frames altsRev (Impl.combineRep e 1 none :: seqRev) none f1
        | some '?' => match lastQuant with | none => .error (.invalidQuantifier i) | some e => Impl.parseLoop cs (i + 1) frames altsRev (Impl.combineRep e 0 (some 1) :: seqRev) none f1
        | some '{' => match lastQuant with | none => .error (.invalidQuantifier i) | some e => match Impl.parseBraceQuantifier cs i with | .error err => .error err | .ok (minVal, max?, next) => Impl.parseLoop cs next frames altsRev (Impl.combineRep e minVal max? :: seqRev) none f1
        | some '}' => .error (.invalidQuantifier i)
        | some '[' => match Impl.parseCharClass cs i with | .error err => .error err | .ok (cc, next) => Impl.parseLoop cs next frames altsRev (Impl.flushLast seqRev lastQuant) (some (.atom (.charClass cc), 1)) f1
        | some '\\' => match Impl.scanEscape cs i false with | .error err => .error err | .ok (esc, next) => Impl.parseLoop cs next frames altsRev (Impl.flushLast seqRev lastQuant) (some (.atom (match esc with | .char ch => .lit ch | .shorthand sh => .shorthand sh), 1)) f1
        | some ch => Impl.parseLoop cs (i + 1) frames altsRev (Impl.flushLast seqRev lastQuant) (some (.atom (.lit ch), 1)) f1 from rfl]
    rw [hc]
    split <;> simp_all [IsRegexSpecial]
  | any =>
    intro i rest frames altsRev seqRev lastQuant hdrop
    have ⟨hc, _, _⟩ := getElem?_of_drop_cons hdrop
    refine ⟨(.atom .anyNonNewline, 1), 1, Nat.le_refl _, sizedOk_leaf (Nat.le_refl _) rfl rfl, fun f hf => ?_⟩
    obtain ⟨f1, rfl⟩ := Nat.exists_eq_add_of_le' hf
    simp [Impl.parseLoop, hc]
  | escChar he =>
    rename_i tok ch
    intro i rest frames altsRev seqRev lastQuant hdrop
    have hbs : cs[i]? = some '\\' := by cases he <;> exact (getElem?_of_drop_cons hdrop).1
    have htlen : 1 ≤ tok.length := by cases he <;> simp
    rcases scanEscape_complete he hdrop with ⟨esc, hesc, hsa⟩
    have hch : esc = .char ch := by cases esc with | char x => injection hsa with e; subst e; rfl | shorthand _ => cases hsa
    subst hch
    refine ⟨(.atom (.lit ch), 1), 1, htlen, sizedOk_leaf (Nat.le_refl _) rfl rfl, fun f hf => ?_⟩
    obtain ⟨f1, rfl⟩ := Nat.exists_eq_add_of_le' hf
    simp [Impl.parseLoop, hbs, hesc]
  | escShorthand he =>
    rename_i tok sh
    intro i rest frames altsRev seqRev lastQuant hdrop
    have hbs : cs[i]? = some '\\' := by cases he <;> exact (getElem?_of_drop_cons hdrop).1
    have htlen : 1 ≤ tok.length := by cases he <;> simp
    rcases scanEscape_complete he hdrop with ⟨esc, hesc, hsa⟩
    cases esc with
    | char _ => cases hsa
    | shorthand ish =>
      refine ⟨(.atom (.shorthand ish), 1), 1, htlen, sizedOk_leaf (Nat.le_refl _) rfl rfl, fun f hf => ?_⟩
      obtain ⟨f1, rfl⟩ := Nat.exists_eq_add_of_le' hf
      simp [Impl.parseLoop, hbs, hesc]
  | charClass hcc =>
    rename_i tok cc
    intro i rest frames altsRev seqRev lastQuant hdrop
    have hob : cs[i]? = some '[' := by rcases hcc with ⟨_, _, _, _, rfl⟩; exact (getElem?_of_drop_cons hdrop).1
    have htlen : 1 ≤ tok.length := by rcases hcc with ⟨_, _, _, _, rfl⟩; simp
    rcases parseCharClass_complete hcc hdrop with ⟨icc, hicc⟩
    refine ⟨(.atom (.charClass icc), 1), 1, htlen, sizedOk_leaf (Nat.le_refl _) rfl rfl, fun f hf => ?_⟩
    obtain ⟨f1, rfl⟩ := Nat.exists_eq_add_of_le' hf
    simp [Impl.parseLoop, hob, hicc]
  | group hg ih =>
    rename_i inner eg
    intro i rest frames altsRev seqRev lastQuant hdrop
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hdrop
    have ⟨hop, _, hdrop1⟩ := getElem?_of_drop_cons hdrop
    let frame : Impl.GroupFrame := { openIdx := i, altsRev, seqRev := Impl.flushLast seqRev lastQuant }
    rcases ih (i + 1) (')' :: rest) (frame :: frames) [] hdrop1 with
      ⟨bPre, d1, seqRev1, lastQuant1, hd1, hok1, hrun1⟩
    have ⟨hcl, _, _⟩ := getElem?_of_drop_cons (drop_add_of_drop_append hdrop1)
    refine ⟨Impl.foldAltGo (Impl.finishSeq seqRev1 lastQuant1) bPre, 1 + d1 + 1,
      by simp only [List.length_cons, List.length_append]; omega,
      hok1, fun f hf => ?_⟩
    obtain ⟨f1, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ f by omega)
    simp only [Impl.parseLoop, hop]
    rw [hrun1 f1 (by omega)]
    obtain ⟨f2, hf2⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ f1 - d1 by omega)
    rw [hf2]
    simp only [Impl.parseLoop, hcl, List.append_nil, List.length_cons, List.length_append, List.length_nil, frame]
    rw [show i + 1 + inner.length + 1 = i + (inner.length + 1 + (0 + 1)) by omega,
      show f2 = f1 + 1 - (1 + d1 + 1) by omega]

private def FitsRepReq (R : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | 0, p, q => p = q
  | n + 1, p, q => ∃ m, R p m ∧ FitsRepReq R n m q

private def FitsRepOpt (prog : Array Impl.Inst) (R : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | 0, p, q => p = q
  | n + 1, p, q =>
    ∃ m, prog[p]? = some (.split (p + 1) m) ∧ R (p + 1) m ∧ FitsRepOpt prog R n m q

private def FitsAt (prog : Array Impl.Inst) (p q : Nat) : Impl.Expr → Prop
  | .empty => p = q
  | .atom pred => q = p + 1 ∧ prog[p]? = some (.atom pred)
  | .anchorStart => q = p + 1 ∧ prog[p]? = some .assertStart
  | .anchorEnd => q = p + 1 ∧ prog[p]? = some .assertEnd
  | .seq a b => ∃ m, FitsAt prog p m a ∧ FitsAt prog m q b
  | .alt a b =>
    ∃ jmpPc, FitsAt prog (p + 1) jmpPc a ∧
      prog[p]? = some (.split (p + 1) (jmpPc + 1)) ∧
      FitsAt prog (jmpPc + 1) q b ∧
      prog[jmpPc]? = some (.jmp q)
  | .repeat body min (some max) =>
    ∃ mid, FitsRepReq (fun a b => FitsAt prog a b body) min p mid ∧
      FitsRepOpt prog (fun a b => FitsAt prog a b body) (max - min) mid q
  | .repeat body 0 none =>
    ∃ jmpPc, FitsAt prog (p + 1) jmpPc body ∧
      q = jmpPc + 1 ∧
      prog[p]? = some (.split (p + 1) q) ∧
      prog[jmpPc]? = some (.jmp p)
  | .repeat body (m + 1) none =>
    ∃ bs sp, FitsRepReq (fun a b => FitsAt prog a b body) m p bs ∧
      FitsAt prog bs sp body ∧
      q = sp + 1 ∧
      prog[sp]? = some (.split bs q)

private def TasksFit (prog : Array Impl.Inst) (p fin : Nat) : List Impl.CompileTask → Prop
  | [] => p = fin
  | .emit e :: rest => ∃ q, FitsAt prog p q e ∧ TasksFit prog q fin rest
  | .altMid splitPc rhs :: rest =>
    ∃ q, prog[splitPc]? = some (.split (splitPc + 1) (p + 1)) ∧
      FitsAt prog (p + 1) q rhs ∧ prog[p]? = some (.jmp q) ∧ TasksFit prog q fin rest
  | .patchJmp jmpPc :: rest =>
    prog[jmpPc]? = some (.jmp p) ∧ TasksFit prog p fin rest
  | .patchSplitSecond splitPc :: rest =>
    prog[splitPc]? = some (.split (splitPc + 1) p) ∧ TasksFit prog p fin rest
  | .emitJmpAndPatchSplit loopPc splitPc :: rest =>
    prog[p]? = some (.jmp loopPc) ∧
      prog[splitPc]? = some (.split (splitPc + 1) (p + 1)) ∧
      TasksFit prog (p + 1) fin rest
  | .startPlus body :: rest =>
    ∃ sp, FitsAt prog p sp body ∧ prog[sp]? = some (.split p (sp + 1)) ∧
      TasksFit prog (sp + 1) fin rest
  | .emitPlusSplit bodyStart :: rest =>
    prog[p]? = some (.split bodyStart (p + 1)) ∧ TasksFit prog (p + 1) fin rest
  | .repReq body n :: rest =>
    ∃ q, FitsRepReq (fun a b => FitsAt prog a b body) n p q ∧ TasksFit prog q fin rest
  | .repOpt body n :: rest =>
    ∃ q, FitsRepOpt prog (fun a b => FitsAt prog a b body) n p q ∧ TasksFit prog q fin rest

private def taskHole : Impl.CompileTask → Option Nat
  | .altMid splitPc _ => some splitPc
  | .patchJmp jmpPc => some jmpPc
  | .patchSplitSecond splitPc => some splitPc
  | .emitJmpAndPatchSplit _ splitPc => some splitPc
  | _ => none

private def taskHoles (tasks : List Impl.CompileTask) : List Nat :=
  tasks.filterMap taskHole

private theorem applyPatches_size (arr : Array Impl.Inst) (ps : List (Nat × Impl.Inst)) :
    (Impl.applyPatches arr ps).size = arr.size := by
  induction ps generalizing arr with
  | nil => rfl
  | cons p rest ih => exact (ih _).trans (Array.size_setIfInBounds)

private theorem applyPatches_get_notin (arr : Array Impl.Inst) (ps : List (Nat × Impl.Inst))
    {i : Nat} (hni : i ∉ ps.map Prod.fst) :
    (Impl.applyPatches arr ps)[i]? = arr[i]? := by
  induction ps generalizing arr with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hni
    rw [Impl.applyPatches, ih _ hni.2, Array.getElem?_setIfInBounds_ne (Ne.symm hni.1)]

private theorem applyPatches_get_mem (arr : Array Impl.Inst) (ps : List (Nat × Impl.Inst))
    (hnd : (ps.map Prod.fst).Nodup) {i : Nat} {v : Impl.Inst}
    (hlt : i < arr.size) (hmem : (i, v) ∈ ps) :
    (Impl.applyPatches arr ps)[i]? = some v := by
  induction ps generalizing arr with
  | nil => cases hmem
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hm
    · rw [Impl.applyPatches, applyPatches_get_notin _ rest hnd.1]
      simp [hlt]
    · exact ih _ hnd.2 (by simpa using hlt) hm

private theorem pushInst_ok {pr pr' : List Impl.Inst} {pl pl' idx : Nat} {inst : Impl.Inst}
    (h : Impl.pushInst pr pl inst = .ok (pr', pl', idx)) :
    pr' = inst :: pr ∧ pl' = pl + 1 ∧ idx = pl := by
  unfold Impl.pushInst at h
  split at h
  · injection h with hp; injection hp with h1 h2; injection h2 with h2 h3
    exact ⟨h1.symm, h2.symm, h3.symm⟩
  · cases h

private theorem compileLoop_sound {tasks : List Impl.CompileTask} {progRev : List Impl.Inst}
    {progLen fuel : Nat} {patches : List (Nat × Impl.Inst)} {prog : Array Impl.Inst}
    (hlen : progRev.length = progLen)
    (hholes : ∀ x ∈ taskHoles tasks, x < progLen)
    (hpatches : ∀ p ∈ patches, p.1 < progLen)
    (hnd : (taskHoles tasks ++ patches.map Prod.fst).Nodup)
    (h : Impl.compileLoop tasks progRev progLen patches fuel = .ok prog) :
    progLen < prog.size ∧
      prog[prog.size - 1]? = some .accept ∧
      (∀ p ∈ patches, prog[p.1]? = some p.2) ∧
      (∀ i, i < progLen → i ∉ taskHoles tasks → i ∉ patches.map Prod.fst →
        prog[i]? = progRev.reverse[i]?) ∧
      TasksFit prog progLen (prog.size - 1) tasks := by
  induction fuel generalizing tasks progRev progLen patches with
  | zero => cases h
  | succ f ih =>
    have hstepPush : ∀ (inst : Impl.Inst) (next : List Impl.CompileTask)
        (pr' : List Impl.Inst) (pl' idx : Nat) (hpush : Impl.pushInst progRev progLen inst = .ok (pr', pl', idx))
        (hrec : Impl.compileLoop next pr' pl' patches f = .ok prog)
        (hnextEq : taskHoles next = taskHoles tasks.tail),
        progLen < prog.size ∧ prog[prog.size - 1]? = some .accept ∧
          (∀ p ∈ patches, prog[p.1]? = some p.2) ∧
          prog[progLen]? = some inst ∧
          (∀ i, i < progLen → i ∉ taskHoles tasks.tail → i ∉ patches.map Prod.fst →
            prog[i]? = progRev.reverse[i]?) ∧
          TasksFit prog (progLen + 1) (prog.size - 1) next := by
      intro inst next pr' pl' idx hpush hrec hnextEq
      rcases pushInst_ok hpush with ⟨hpr, hpl, hidx⟩
      subst hpr hpl; try rw [hidx]
      clear hidx
      have hsub : ∀ x ∈ taskHoles tasks.tail, x ∈ taskHoles tasks := by
        cases tasks with
        | nil => intro x hx; exact hx
        | cons t ts =>
          simp only [taskHoles, List.tail_cons, List.filterMap_cons]
          cases hth : taskHole t with
          | none => intro x hx; exact hx
          | some _ => intro x hx; exact List.mem_cons_of_mem _ hx
      have hnd' : (taskHoles next ++ patches.map Prod.fst).Nodup := by
        rw [hnextEq]
        cases tasks with
        | nil => exact hnd
        | cons t ts =>
          simp only [taskHoles, List.tail_cons, List.filterMap_cons] at hnd ⊢
          cases hth : taskHole t with
          | none => simpa [hth] using hnd
          | some _ => simp only [hth, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).2
      rcases ih (by simp [hlen])
        (fun x hx => Nat.lt_succ_of_lt (hholes x (hsub x (hnextEq ▸ hx))))
        (fun p hp => Nat.lt_succ_of_lt (hpatches p hp)) hnd' hrec with
        ⟨hsz, hacc, hp, hget, htf⟩
      refine ⟨by omega, hacc, hp, ?_, ?_, htf⟩
      · have h1 : progLen ∉ taskHoles next := fun hm =>
          Nat.lt_irrefl progLen (hholes progLen (hsub progLen (hnextEq ▸ hm)))
        have h2 : progLen ∉ patches.map Prod.fst := by
          intro hm
          rcases List.mem_map.mp hm with ⟨p, hpm, rfl⟩
          exact Nat.lt_irrefl p.1 (hpatches p hpm)
        simpa [hlen] using hget progLen (Nat.lt_succ_self _) h1 h2
      · intro i hi hni1 hni2
        have hg := hget i (Nat.lt_succ_of_lt hi) (hnextEq ▸ hni1) hni2
        rw [List.reverse_cons, List.getElem?_append_left (by simp [hlen]; omega)] at hg
        exact hg
    have hstepHole : ∀ (inst : Impl.Inst) (next : List Impl.CompileTask)
        (pr' : List Impl.Inst) (pl' idx : Nat) (hpush : Impl.pushInst progRev progLen inst = .ok (pr', pl', idx))
        (hrec : Impl.compileLoop next pr' pl' patches f = .ok prog)
        (hnextEq : taskHoles next = progLen :: taskHoles tasks.tail),
        idx = progLen ∧ progLen < prog.size ∧ prog[prog.size - 1]? = some .accept ∧
          (∀ p ∈ patches, prog[p.1]? = some p.2) ∧
          (∀ i, i < progLen → i ∉ taskHoles tasks.tail → i ∉ patches.map Prod.fst →
            prog[i]? = progRev.reverse[i]?) ∧
          TasksFit prog (progLen + 1) (prog.size - 1) next := by
      intro inst next pr' pl' idx hpush hrec hnextEq
      rcases pushInst_ok hpush with ⟨hpr, hpl, hidx⟩
      subst hpr hpl; try rw [hidx]
      clear hidx
      have hsub : ∀ x ∈ taskHoles tasks.tail, x ∈ taskHoles tasks := by
        cases tasks with
        | nil => intro x hx; exact hx
        | cons t ts =>
          simp only [taskHoles, List.tail_cons, List.filterMap_cons]
          cases hth : taskHole t with
          | none => intro x hx; exact hx
          | some _ => intro x hx; exact List.mem_cons_of_mem _ hx
      have hndTail : (taskHoles tasks.tail ++ patches.map Prod.fst).Nodup := by
        cases tasks with
        | nil => exact hnd
        | cons t ts =>
          simp only [taskHoles, List.tail_cons, List.filterMap_cons] at hnd ⊢
          cases hth : taskHole t with
          | none => simpa [hth] using hnd
          | some _ => simp only [hth, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).2
      have hfresh : progLen ∉ taskHoles tasks.tail ++ patches.map Prod.fst := by
        intro hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact Nat.lt_irrefl _ (hholes _ (hsub _ h1))
        · rcases List.mem_map.mp h2 with ⟨p, hpm, rfl⟩
          exact Nat.lt_irrefl _ (hpatches p hpm)
      have hnd' : (taskHoles next ++ patches.map Prod.fst).Nodup := by
        rw [hnextEq]; exact List.nodup_cons.mpr ⟨hfresh, hndTail⟩
      rcases ih (by simp [hlen])
        (fun x hx => by
          rw [hnextEq] at hx
          rcases List.mem_cons.mp hx with rfl | hm
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (hholes x (hsub x hm)))
        (fun p hp => Nat.lt_succ_of_lt (hpatches p hp)) hnd' hrec with
        ⟨hsz, hacc, hp, hget, htf⟩
      refine ⟨rfl, by omega, hacc, hp, ?_, htf⟩
      · intro i hi hni1 hni2
        have hg := hget i (Nat.lt_succ_of_lt hi)
          (by rw [hnextEq]; exact fun hm => by rcases List.mem_cons.mp hm with rfl | hm; omega; exact hni1 hm)
          hni2
        rw [List.reverse_cons, List.getElem?_append_left (by simp [hlen]; omega)] at hg
        exact hg
    unfold Impl.compileLoop at h
    cases tasks with
    | nil =>
      cases hp : Impl.pushInst progRev progLen .accept with
      | error e => rw [hp] at h; cases h
      | ok res =>
        rcases res with ⟨pr', pl', idx⟩
        rw [hp] at h
        injection h with hprog; subst hprog
        rcases pushInst_ok hp with ⟨rfl, rfl, _⟩
        have hsz : (Impl.applyPatches (Impl.Inst.accept :: progRev).reverse.toArray patches).size = progLen + 1 := by
          rw [applyPatches_size]; simp [hlen]
        have hndp : (patches.map Prod.fst).Nodup := by simpa [taskHoles] using hnd
        have hniEnd : progLen ∉ patches.map Prod.fst := by
          intro hm; rcases List.mem_map.mp hm with ⟨p, hpm, rfl⟩
          exact Nat.lt_irrefl _ (hpatches p hpm)
        refine ⟨by omega, ?_, ?_, ?_, ?_⟩
        · rw [hsz, Nat.add_sub_cancel, applyPatches_get_notin _ patches hniEnd]
          simp [hlen]
        · intro p hpm
          exact applyPatches_get_mem _ patches hndp (by simp [hlen]; exact Nat.lt_succ_of_lt (hpatches p hpm)) hpm
        · intro i hi _ hni
          rw [applyPatches_get_notin _ patches hni]
          rw [List.getElem?_toArray, List.reverse_cons, List.getElem?_append_left (by simp [hlen]; omega)]
        · show progLen = (Impl.applyPatches (Impl.Inst.accept :: progRev).reverse.toArray patches).size - 1
          omega
    | cons task rest =>
      cases task with
      | emit e =>
        cases e with
        | empty =>
          dsimp only at h
          rcases ih (tasks := rest) hlen hholes hpatches hnd h with ⟨hsz, hacc, hp, hget, htf⟩
          exact ⟨hsz, hacc, hp, hget, progLen, rfl, htf⟩
        | atom pred =>
          dsimp only at h
          cases hpu : Impl.pushInst progRev progLen (.atom pred) with
          | error err => rw [hpu] at h; cases h
          | ok res =>
            rcases res with ⟨pr', pl', idx⟩; rw [hpu] at h
            rcases hstepPush (.atom pred) rest pr' pl' idx hpu h rfl with ⟨hsz, hacc, hp, hat, hget, htf⟩
            exact ⟨hsz, hacc, hp, hget, progLen + 1, ⟨rfl, hat⟩, htf⟩
        | anchorStart =>
          cases hpu : Impl.pushInst progRev progLen .assertStart with
          | error err => rw [hpu] at h; cases h
          | ok res =>
            rcases res with ⟨pr', pl', idx⟩; rw [hpu] at h
            rcases hstepPush .assertStart rest pr' pl' idx hpu h rfl with ⟨hsz, hacc, hp, hat, hget, htf⟩
            exact ⟨hsz, hacc, hp, hget, progLen + 1, ⟨rfl, hat⟩, htf⟩
        | anchorEnd =>
          cases hpu : Impl.pushInst progRev progLen .assertEnd with
          | error err => rw [hpu] at h; cases h
          | ok res =>
            rcases res with ⟨pr', pl', idx⟩; rw [hpu] at h
            rcases hstepPush .assertEnd rest pr' pl' idx hpu h rfl with ⟨hsz, hacc, hp, hat, hget, htf⟩
            exact ⟨hsz, hacc, hp, hget, progLen + 1, ⟨rfl, hat⟩, htf⟩
        | seq a b =>
          rcases ih (tasks := .emit a :: .emit b :: rest) hlen hholes hpatches hnd h with ⟨hsz, hacc, hp, hget, m, ha, q, hb, htf⟩
          exact ⟨hsz, hacc, hp, hget, q, ⟨m, ha, hb⟩, htf⟩
        | alt a b =>
          cases hpu : Impl.pushInst progRev progLen (.split (progLen + 1) 0) with
          | error err => rw [hpu] at h; cases h
          | ok res =>
            rcases res with ⟨pr', pl', sp⟩; rw [hpu] at h
            have hsp : sp = progLen := (pushInst_ok hpu).2.2
            subst hsp
            rcases hstepHole _ (.emit a :: .altMid sp b :: rest) pr' pl' sp hpu h rfl with
              ⟨_, hsz, hacc, hp, hget, jmpPc, ha, q, hspl, hb, hjmp, htf⟩
            exact ⟨hsz, hacc, hp, hget, q, ⟨jmpPc, ha, hspl, hb, hjmp⟩, htf⟩
        | «repeat» body minVal max? =>
          cases max? with
          | none =>
            cases minVal with
            | zero =>
              cases hpu : Impl.pushInst progRev progLen (.split (progLen + 1) 0) with
              | error err => rw [hpu] at h; cases h
              | ok res =>
                rcases res with ⟨pr', pl', sp⟩; rw [hpu] at h
                have hsp : sp = progLen := (pushInst_ok hpu).2.2
                subst hsp
                rcases hstepHole _ (.emit body :: .emitJmpAndPatchSplit sp sp :: rest) pr' pl' sp hpu h
                  rfl with
                  ⟨_, hsz, hacc, hp, hget, jmpPc, hb, hjmp, hspl, htf⟩
                exact ⟨hsz, hacc, hp, hget, jmpPc + 1, ⟨jmpPc, hb, rfl, hspl, hjmp⟩, htf⟩
            | succ m =>
              dsimp only at h
              by_cases hm : m == 0
              · have hm0 : m = 0 := beq_iff_eq.mp hm
                subst hm0
                simp only [hm, ite_true] at h
                rcases ih (tasks := .startPlus body :: rest) hlen hholes hpatches hnd h with ⟨hsz, hacc, hp, hget, sp, hb, hspl, htf⟩
                exact ⟨hsz, hacc, hp, hget, sp + 1, ⟨progLen, sp, rfl, hb, rfl, hspl⟩, htf⟩
              · simp only [hm, Bool.false_eq_true, ite_false] at h
                rcases ih (tasks := .repReq body m :: .startPlus body :: rest) hlen hholes hpatches hnd h with ⟨hsz, hacc, hp, hget, bs, hreq, sp, hb, hspl, htf⟩
                exact ⟨hsz, hacc, hp, hget, sp + 1, ⟨bs, sp, hreq, hb, rfl, hspl⟩, htf⟩
          | some maxVal =>
            dsimp only at h
            by_cases hopt : maxVal - minVal == 0 <;> by_cases hmin : minVal == 0
            · have h1 : maxVal - minVal = 0 := beq_iff_eq.mp hopt
              have h2 : minVal = 0 := beq_iff_eq.mp hmin
              simp only [hopt, hmin, ite_true] at h
              rcases ih (tasks := rest) hlen hholes hpatches hnd h with ⟨hsz, hacc, hp, hget, htf⟩
              exact ⟨hsz, hacc, hp, hget, progLen, ⟨progLen, h2 ▸ rfl, h1 ▸ rfl⟩, htf⟩
            · have h1 : maxVal - minVal = 0 := beq_iff_eq.mp hopt
              simp only [hopt, hmin, ite_true, Bool.false_eq_true, ite_false] at h
              rcases ih (tasks := .repReq body minVal :: rest) hlen hholes hpatches hnd h with ⟨hsz, hacc, hp, hget, mid, hreq, htf⟩
              exact ⟨hsz, hacc, hp, hget, mid, ⟨mid, hreq, h1 ▸ rfl⟩, htf⟩
            · have h2 : minVal = 0 := beq_iff_eq.mp hmin
              simp only [hopt, hmin, ite_true, Bool.false_eq_true, ite_false] at h
              rcases ih (tasks := .repOpt body (maxVal - minVal) :: rest) hlen hholes hpatches hnd h with ⟨hsz, hacc, hp, hget, q, hropt, htf⟩
              exact ⟨hsz, hacc, hp, hget, q, ⟨progLen, h2 ▸ rfl, hropt⟩, htf⟩
            · simp only [hopt, hmin, Bool.false_eq_true, ite_false] at h
              rcases ih (tasks := .repReq body minVal :: .repOpt body (maxVal - minVal) :: rest) hlen hholes hpatches hnd h with ⟨hsz, hacc, hp, hget, mid, hreq, q, hropt, htf⟩
              exact ⟨hsz, hacc, hp, hget, q, ⟨mid, hreq, hropt⟩, htf⟩
      | altMid splitPc rhs =>
        dsimp only at h
        cases hpu : Impl.pushInst progRev progLen (.jmp 0) with
        | error err => rw [hpu] at h; cases h
        | ok res =>
          rcases res with ⟨pr', pl', jmpPc⟩; rw [hpu] at h
          rcases pushInst_ok hpu with ⟨hpr, hpl, hidx⟩
          subst hpr hpl; rw [hidx] at h; clear hidx
          simp only [taskHoles, taskHole, List.filterMap_cons, List.cons_append, List.nodup_cons] at hnd
          have hspLt : splitPc < progLen := hholes splitPc (by simp [taskHoles, taskHole])
          have hfresh : progLen ∉ taskHoles rest ++ splitPc :: patches.map Prod.fst := by
            intro hm
            rcases List.mem_append.mp hm with h1 | h2
            · exact Nat.lt_irrefl _ (hholes _ (List.mem_cons_of_mem _ h1))
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact Nat.lt_irrefl _ hspLt
              · rcases List.mem_map.mp h3 with ⟨p, hpm, rfl⟩
                exact Nat.lt_irrefl _ (hpatches p hpm)
          have hnd' : (taskHoles (.emit rhs :: .patchJmp progLen :: rest) ++
              ((splitPc, Impl.Inst.split (splitPc + 1) (progLen + 1)) :: patches).map Prod.fst).Nodup := by
            simp only [taskHoles, taskHole, List.filterMap_cons, List.map_cons, List.cons_append]
            refine List.nodup_cons.mpr ⟨hfresh, List.nodup_append.mpr ?_⟩
            have ⟨ha, hb, hab⟩ := List.nodup_append.mp hnd.2
            refine ⟨ha, List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_append_right _ hm), hb⟩, ?_⟩
            intro x hx y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact fun he => hnd.1 (List.mem_append_left _ (he ▸ hx))
            · exact hab x hx y hy'
          rcases ih (tasks := .emit rhs :: .patchJmp progLen :: rest) (by simp [hlen])
            (fun x hx => by
              simp only [taskHoles, taskHole, List.filterMap_cons, List.mem_cons] at hx
              rcases hx with rfl | hm
              · exact Nat.lt_succ_self _
              · exact Nat.lt_succ_of_lt (hholes x (by simp [taskHoles, taskHole, hm])))
            (fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hm
              · exact Nat.lt_succ_of_lt hspLt
              · exact Nat.lt_succ_of_lt (hpatches p hm))
            hnd' h with ⟨hsz, hacc, hp, hget, q, hrhs, hjmp, htf⟩
          refine ⟨by omega, hacc, fun p hpm => hp p (List.mem_cons_of_mem _ hpm), ?_,
            q, hp _ (List.mem_cons_self ..), hrhs, hjmp, htf⟩
          intro i hi hni1 hni2
          simp only [taskHoles, taskHole, List.filterMap_cons, List.mem_cons, not_or] at hni1
          have hg := hget i (Nat.lt_succ_of_lt hi)
            (by simp only [taskHoles, taskHole, List.filterMap_cons, List.mem_cons, not_or]; exact ⟨Nat.ne_of_lt hi, hni1.2⟩)
            (by simp [hni1.1, hni2])
          rw [List.reverse_cons, List.getElem?_append_left (by simp [hlen]; omega)] at hg
          exact hg
      | patchJmp jmpPc =>
        dsimp only at h
        simp only [taskHoles, taskHole, List.filterMap_cons, List.cons_append, List.nodup_cons] at hnd
        have hjLt : jmpPc < progLen := hholes jmpPc (by simp [taskHoles, taskHole])
        have hnd' : (taskHoles rest ++ ((jmpPc, Impl.Inst.jmp progLen) :: patches).map Prod.fst).Nodup := by
          simp only [List.map_cons]
          have ⟨ha, hb, hab⟩ := List.nodup_append.mp hnd.2
          refine List.nodup_append.mpr ⟨ha, List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_append_right _ hm), hb⟩, ?_⟩
          intro x hx y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact fun he => hnd.1 (List.mem_append_left _ (he ▸ hx))
          · exact hab x hx y hy'
        rcases ih (tasks := rest) hlen
          (fun x hx => hholes x (List.mem_cons_of_mem _ hx))
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hm; exact hjLt; exact hpatches p hm)
          hnd' h with ⟨hsz, hacc, hp, hget, htf⟩
        refine ⟨hsz, hacc, fun p hpm => hp p (List.mem_cons_of_mem _ hpm), ?_,
          hp _ (List.mem_cons_self ..), htf⟩
        intro i hi hni1 hni2
        simp only [taskHoles, taskHole, List.filterMap_cons, List.mem_cons, not_or] at hni1
        exact hget i hi hni1.2 (by simp [hni1.1, hni2])
      | patchSplitSecond splitPc =>
        dsimp only at h
        simp only [taskHoles, taskHole, List.filterMap_cons, List.cons_append, List.nodup_cons] at hnd
        have hsLt : splitPc < progLen := hholes splitPc (by simp [taskHoles, taskHole])
        have hnd' : (taskHoles rest ++ ((splitPc, Impl.Inst.split (splitPc + 1) progLen) :: patches).map Prod.fst).Nodup := by
          simp only [List.map_cons]
          have ⟨ha, hb, hab⟩ := List.nodup_append.mp hnd.2
          refine List.nodup_append.mpr ⟨ha, List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_append_right _ hm), hb⟩, ?_⟩
          intro x hx y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact fun he => hnd.1 (List.mem_append_left _ (he ▸ hx))
          · exact hab x hx y hy'
        rcases ih (tasks := rest) hlen
          (fun x hx => hholes x (List.mem_cons_of_mem _ hx))
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hm; exact hsLt; exact hpatches p hm)
          hnd' h with ⟨hsz, hacc, hp, hget, htf⟩
        refine ⟨hsz, hacc, fun p hpm => hp p (List.mem_cons_of_mem _ hpm), ?_,
          hp _ (List.mem_cons_self ..), htf⟩
        intro i hi hni1 hni2
        simp only [taskHoles, taskHole, List.filterMap_cons, List.mem_cons, not_or] at hni1
        exact hget i hi hni1.2 (by simp [hni1.1, hni2])
      | emitJmpAndPatchSplit loopPc splitPc =>
        dsimp only at h
        cases hpu : Impl.pushInst progRev progLen (.jmp loopPc) with
        | error err => rw [hpu] at h; cases h
        | ok res =>
          rcases res with ⟨pr', pl', _⟩; rw [hpu] at h
          rcases pushInst_ok hpu with ⟨hpr, hpl, hidx⟩
          subst hpr hpl; clear hidx
          simp only [taskHoles, taskHole, List.filterMap_cons, List.cons_append, List.nodup_cons] at hnd
          have hsLt : splitPc < progLen := hholes splitPc (by simp [taskHoles, taskHole])
          have hnd' : (taskHoles rest ++ ((splitPc, Impl.Inst.split (splitPc + 1) (progLen + 1)) :: patches).map Prod.fst).Nodup := by
            simp only [List.map_cons]
            have ⟨ha, hb, hab⟩ := List.nodup_append.mp hnd.2
            refine List.nodup_append.mpr ⟨ha, List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_append_right _ hm), hb⟩, ?_⟩
            intro x hx y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact fun he => hnd.1 (List.mem_append_left _ (he ▸ hx))
            · exact hab x hx y hy'
          rcases ih (tasks := rest) (by simp [hlen])
            (fun x hx => Nat.lt_succ_of_lt (hholes x (List.mem_cons_of_mem _ hx)))
            (fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hm
              · exact Nat.lt_succ_of_lt hsLt
              · exact Nat.lt_succ_of_lt (hpatches p hm))
            hnd' h with ⟨hsz, hacc, hp, hget, htf⟩
          have hjmp : prog[progLen]? = some (.jmp loopPc) := by
            have h1 : progLen ∉ taskHoles rest := fun hm =>
              Nat.lt_irrefl _ (hholes _ (List.mem_cons_of_mem _ hm))
            have h2 : progLen ∉ ((splitPc, Impl.Inst.split (splitPc + 1) (progLen + 1)) :: patches).map Prod.fst := by
              intro hm
              rcases List.mem_cons.mp hm with he | hm'
              · omega
              · rcases List.mem_map.mp hm' with ⟨p, hpm, rfl⟩
                exact Nat.lt_irrefl _ (hpatches p hpm)
            simpa [hlen] using hget progLen (Nat.lt_succ_self _) h1 h2
          refine ⟨by omega, hacc, fun p hpm => hp p (List.mem_cons_of_mem _ hpm), ?_,
            hjmp, hp _ (List.mem_cons_self ..), htf⟩
          intro i hi hni1 hni2
          simp only [taskHoles, taskHole, List.filterMap_cons, List.mem_cons, not_or] at hni1
          have hg := hget i (Nat.lt_succ_of_lt hi) hni1.2 (by simp [hni1.1, hni2])
          rw [List.reverse_cons, List.getElem?_append_left (by simp [hlen]; omega)] at hg
          exact hg
      | startPlus body =>
        dsimp only at h
        rcases ih (tasks := .emit body :: .emitPlusSplit progLen :: rest) hlen hholes hpatches hnd h with ⟨hsz, hacc, hp, hget, sp, hb, hspl, htf⟩
        exact ⟨hsz, hacc, hp, hget, sp, hb, hspl, htf⟩
      | emitPlusSplit bodyStart =>
        dsimp only at h
        cases hpu : Impl.pushInst progRev progLen (.split bodyStart (progLen + 1)) with
        | error err => rw [hpu] at h; cases h
        | ok res =>
          rcases res with ⟨pr', pl', idx⟩; rw [hpu] at h
          rcases hstepPush _ rest pr' pl' idx hpu h rfl with ⟨hsz, hacc, hp, hat, hget, htf⟩
          exact ⟨hsz, hacc, hp, hget, hat, htf⟩
      | repReq body n =>
        dsimp only at h
        cases n with
        | zero =>
          rcases ih (tasks := rest) hlen hholes hpatches hnd h with ⟨hsz, hacc, hp, hget, htf⟩
          exact ⟨hsz, hacc, hp, hget, progLen, rfl, htf⟩
        | succ k =>
          dsimp only at h
          by_cases hk : k == 0
          · have hk0 : k = 0 := beq_iff_eq.mp hk
            subst hk0
            simp only [hk, ite_true] at h
            rcases ih (tasks := .emit body :: rest) hlen hholes hpatches hnd h with ⟨hsz, hacc, hp, hget, q, hb, htf⟩
            exact ⟨hsz, hacc, hp, hget, q, ⟨q, hb, rfl⟩, htf⟩
          · simp only [hk, Bool.false_eq_true, ite_false] at h
            rcases ih (tasks := .emit body :: .repReq body k :: rest) hlen hholes hpatches hnd h with ⟨hsz, hacc, hp, hget, m, hb, q, hr, htf⟩
            exact ⟨hsz, hacc, hp, hget, q, ⟨m, hb, hr⟩, htf⟩
      | repOpt body n =>
        dsimp only at h
        cases n with
        | zero =>
          rcases ih (tasks := rest) hlen hholes hpatches hnd h with ⟨hsz, hacc, hp, hget, htf⟩
          exact ⟨hsz, hacc, hp, hget, progLen, rfl, htf⟩
        | succ k =>
          cases hpu : Impl.pushInst progRev progLen (.split (progLen + 1) 0) with
          | error err => rw [hpu] at h; cases h
          | ok res =>
            rcases res with ⟨pr', pl', sp⟩; rw [hpu] at h
            have hsp : sp = progLen := (pushInst_ok hpu).2.2
            subst hsp
            dsimp only at h
            by_cases hk : k == 0
            · have hk0 : k = 0 := beq_iff_eq.mp hk
              subst hk0
              simp only [hk, ite_true] at h
              rcases hstepHole _ (.emit body :: .patchSplitSecond sp :: rest) pr' pl' sp hpu h
                rfl with
                ⟨_, hsz, hacc, hp, hget, m, hb, hspl, htf⟩
              exact ⟨hsz, hacc, hp, hget, m, ⟨m, hspl, hb, rfl⟩, htf⟩
            · simp only [hk, Bool.false_eq_true, ite_false] at h
              rcases hstepHole _ (.emit body :: .patchSplitSecond sp :: .repOpt body k :: rest) pr' pl' sp hpu h
                rfl with
                ⟨_, hsz, hacc, hp, hget, m, hb, hspl, q, hr, htf⟩
              exact ⟨hsz, hacc, hp, hget, q, ⟨m, hspl, hb, hr⟩, htf⟩

private def taskInstCost : Impl.CompileTask → Nat
  | .emit e => exprInstCost e
  | .altMid _ rhs => 1 + exprInstCost rhs
  | .patchJmp _ | .patchSplitSecond _ => 0
  | .emitJmpAndPatchSplit _ _ => 1
  | .startPlus body => exprInstCost body + 1
  | .emitPlusSplit _ => 1
  | .repReq body n => n * exprInstCost body
  | .repOpt body n => n * (exprInstCost body + 1)

private def taskFuelCost : Impl.CompileTask → Nat
  | .emit e => exprFuelCost e
  | .altMid _ rhs => 2 + exprFuelCost rhs
  | .patchJmp _ | .patchSplitSecond _ => 1
  | .emitJmpAndPatchSplit _ _ => 1
  | .startPlus body => exprFuelCost body + 2
  | .emitPlusSplit _ => 1
  | .repReq body n => n * (exprFuelCost body + 1) + 1
  | .repOpt body n => n * (exprFuelCost body + 2) + 1

private def tasksInstCost : List Impl.CompileTask → Nat
  | [] => 0
  | t :: rest => taskInstCost t + tasksInstCost rest

private def tasksFuelCost : List Impl.CompileTask → Nat
  | [] => 0
  | t :: rest => taskFuelCost t + tasksFuelCost rest

private theorem compileLoop_complete (tasks : List Impl.CompileTask)
    (progRev : List Impl.Inst) (progLen : Nat) (patches : List (Nat × Impl.Inst))
    (fuel : Nat)
    (hinst : progLen + tasksInstCost tasks < 4 * maxExpandedNodes + 1)
    (hfuel : tasksFuelCost tasks < fuel) :
    ∃ prog, Impl.compileLoop tasks progRev progLen patches fuel = .ok prog := by
  induction fuel generalizing tasks progRev progLen patches with
  | zero => omega
  | succ f ih =>
    unfold Impl.compileLoop
    cases tasks with
    | nil =>
      simp only [Impl.pushInst, show progLen < 4 * maxExpandedNodes + 1 by simp [tasksInstCost] at hinst; omega, ite_true]
      exact ⟨_, rfl⟩
    | cons task rest =>
      simp only [tasksInstCost, tasksFuelCost] at hinst hfuel
      cases task with
      | emit e =>
        cases e with
        | empty =>
          exact ih rest progRev progLen patches (by simp only [taskInstCost, exprInstCost] at hinst; omega)
            (by simp only [taskFuelCost, exprFuelCost] at hfuel; omega)
        | atom pred =>
          simp only [Impl.pushInst, show progLen < 4 * maxExpandedNodes + 1 by simp only [taskInstCost, exprInstCost] at hinst; omega, ite_true]
          exact ih rest _ (progLen + 1) patches (by simp only [taskInstCost, exprInstCost] at hinst; omega)
            (by simp only [taskFuelCost, exprFuelCost] at hfuel; omega)
        | anchorStart =>
          simp only [Impl.pushInst, show progLen < 4 * maxExpandedNodes + 1 by simp only [taskInstCost, exprInstCost] at hinst; omega, ite_true]
          exact ih rest _ (progLen + 1) patches (by simp only [taskInstCost, exprInstCost] at hinst; omega)
            (by simp only [taskFuelCost, exprFuelCost] at hfuel; omega)
        | anchorEnd =>
          simp only [Impl.pushInst, show progLen < 4 * maxExpandedNodes + 1 by simp only [taskInstCost, exprInstCost] at hinst; omega, ite_true]
          exact ih rest _ (progLen + 1) patches (by simp only [taskInstCost, exprInstCost] at hinst; omega)
            (by simp only [taskFuelCost, exprFuelCost] at hfuel; omega)
        | seq a b =>
          exact ih (.emit a :: .emit b :: rest) progRev progLen patches
            (by simp only [tasksInstCost, taskInstCost, exprInstCost] at hinst ⊢; omega)
            (by simp only [tasksFuelCost, taskFuelCost, exprFuelCost] at hfuel ⊢; omega)
        | alt a b =>
          simp only [Impl.pushInst, show progLen < 4 * maxExpandedNodes + 1 by simp only [taskInstCost, exprInstCost] at hinst; omega, ite_true]
          exact ih (.emit a :: .altMid progLen b :: rest) _ (progLen + 1) patches
            (by simp only [tasksInstCost, taskInstCost, exprInstCost] at hinst ⊢; omega)
            (by simp only [tasksFuelCost, taskFuelCost, exprFuelCost] at hfuel ⊢; omega)
        | «repeat» body minVal max? =>
          cases max? with
          | none =>
            cases minVal with
            | zero =>
              simp only [Impl.pushInst, show progLen < 4 * maxExpandedNodes + 1 by simp only [taskInstCost, exprInstCost] at hinst; omega, ite_true]
              exact ih (.emit body :: .emitJmpAndPatchSplit progLen progLen :: rest) _ (progLen + 1) patches
                (by simp only [tasksInstCost, taskInstCost, exprInstCost] at hinst ⊢; omega)
                (by simp only [tasksFuelCost, taskFuelCost, exprFuelCost] at hfuel ⊢; omega)
            | succ m =>
              simp only [taskInstCost, exprInstCost, Nat.succ_mul] at hinst
              simp only [taskFuelCost, exprFuelCost, Nat.succ_mul] at hfuel
              by_cases hm : m == 0
              · simp only [hm, ite_true]
                exact ih (.startPlus body :: rest) progRev progLen patches
                  (by simp only [tasksInstCost, taskInstCost]; omega)
                  (by simp only [tasksFuelCost, taskFuelCost]; omega)
              · simp only [hm, Bool.false_eq_true, ite_false]
                exact ih (.repReq body m :: .startPlus body :: rest) progRev progLen patches
                  (by simp only [tasksInstCost, taskInstCost]; omega)
                  (by simp only [tasksFuelCost, taskFuelCost]; omega)
          | some maxVal =>
            simp only [taskInstCost, exprInstCost] at hinst
            simp only [taskFuelCost, exprFuelCost] at hfuel
            by_cases hopt : maxVal - minVal == 0 <;> by_cases hmin : minVal == 0
            · simp only [hopt, hmin, ite_true]
              exact ih rest progRev progLen patches (by omega) (by omega)
            · simp only [hopt, hmin, ite_true, Bool.false_eq_true, ite_false]
              exact ih (.repReq body minVal :: rest) progRev progLen patches
                (by simp only [tasksInstCost, taskInstCost]; omega)
                (by simp only [tasksFuelCost, taskFuelCost]; omega)
            · simp only [hopt, hmin, ite_true, Bool.false_eq_true, ite_false]
              exact ih (.repOpt body (maxVal - minVal) :: rest) progRev progLen patches
                (by simp only [tasksInstCost, taskInstCost]; omega)
                (by simp only [tasksFuelCost, taskFuelCost]; omega)
            · simp only [hopt, hmin, Bool.false_eq_true, ite_false]
              exact ih (.repReq body minVal :: .repOpt body (maxVal - minVal) :: rest) progRev progLen patches
                (by simp only [tasksInstCost, taskInstCost]; omega)
                (by simp only [tasksFuelCost, taskFuelCost]; omega)
      | altMid splitPc rhs =>
        simp only [Impl.pushInst, show progLen < 4 * maxExpandedNodes + 1 by simp only [taskInstCost] at hinst; omega, ite_true]
        exact ih (.emit rhs :: .patchJmp progLen :: rest) _ (progLen + 1) _
          (by simp only [tasksInstCost, taskInstCost] at hinst ⊢; omega)
          (by simp only [tasksFuelCost, taskFuelCost] at hfuel ⊢; omega)
      | patchJmp jmpPc =>
        exact ih rest progRev progLen _ (by simp only [taskInstCost] at hinst; omega)
          (by simp only [taskFuelCost] at hfuel; omega)
      | patchSplitSecond splitPc =>
        exact ih rest progRev progLen _ (by simp only [taskInstCost] at hinst; omega)
          (by simp only [taskFuelCost] at hfuel; omega)
      | emitJmpAndPatchSplit loopPc splitPc =>
        simp only [Impl.pushInst, show progLen < 4 * maxExpandedNodes + 1 by simp only [taskInstCost] at hinst; omega, ite_true]
        exact ih rest _ (progLen + 1) _ (by simp only [taskInstCost] at hinst; omega)
          (by simp only [taskFuelCost] at hfuel; omega)
      | startPlus body =>
        exact ih (.emit body :: .emitPlusSplit progLen :: rest) progRev progLen patches
          (by simp only [tasksInstCost, taskInstCost] at hinst ⊢; omega)
          (by simp only [tasksFuelCost, taskFuelCost] at hfuel ⊢; omega)
      | emitPlusSplit bodyStart =>
        simp only [Impl.pushInst, show progLen < 4 * maxExpandedNodes + 1 by simp only [taskInstCost] at hinst; omega, ite_true]
        exact ih rest _ (progLen + 1) patches (by simp only [taskInstCost] at hinst; omega)
          (by simp only [taskFuelCost] at hfuel; omega)
      | repReq body n =>
        cases n with
        | zero =>
          exact ih rest progRev progLen patches (by simp only [taskInstCost] at hinst; omega)
            (by simp only [taskFuelCost] at hfuel; omega)
        | succ k =>
          simp only [taskInstCost, Nat.succ_mul] at hinst
          simp only [taskFuelCost, Nat.succ_mul] at hfuel
          by_cases hk : k == 0
          · simp only [hk, ite_true]
            exact ih (.emit body :: rest) progRev progLen patches
              (by simp only [tasksInstCost, taskInstCost]; omega)
              (by simp only [tasksFuelCost, taskFuelCost]; omega)
          · simp only [hk, Bool.false_eq_true, ite_false]
            exact ih (.emit body :: .repReq body k :: rest) progRev progLen patches
              (by simp only [tasksInstCost, taskInstCost]; omega)
              (by simp only [tasksFuelCost, taskFuelCost]; omega)
      | repOpt body n =>
        cases n with
        | zero =>
          exact ih rest progRev progLen patches (by simp only [taskInstCost] at hinst; omega)
            (by simp only [taskFuelCost] at hfuel; omega)
        | succ k =>
          simp only [taskInstCost, Nat.succ_mul] at hinst
          simp only [taskFuelCost, Nat.succ_mul] at hfuel
          simp only [Impl.pushInst, show progLen < 4 * maxExpandedNodes + 1 by omega, ite_true]
          by_cases hk : k == 0
          · simp only [hk, ite_true]
            exact ih (.emit body :: .patchSplitSecond progLen :: rest) _ (progLen + 1) patches
              (by simp only [tasksInstCost, taskInstCost]; omega)
              (by simp only [tasksFuelCost, taskFuelCost]; omega)
          · simp only [hk, Bool.false_eq_true, ite_false]
            exact ih (.emit body :: .patchSplitSecond progLen :: .repOpt body k :: rest) _ (progLen + 1) patches
              (by simp only [tasksInstCost, taskInstCost]; omega)
              (by simp only [tasksFuelCost, taskFuelCost]; omega)

private def InstBounded (prog : Array Impl.Inst) (lo hi : Nat) : Prop :=
  ∀ pc, lo ≤ pc → pc < hi →
    match prog[pc]? with
    | some (.atom _) => pc + 1 ≤ hi
    | some .assertStart => pc + 1 ≤ hi
    | some .assertEnd => pc + 1 ≤ hi
    | some (.jmp o) => lo ≤ o ∧ o ≤ hi
    | some (.split o1 o2) => lo ≤ o1 ∧ o1 ≤ hi ∧ lo ≤ o2 ∧ o2 ≤ hi
    | _ => False

private theorem instBounded_mono {prog : Array Impl.Inst} {lo hi lo' hi' : Nat}
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') (hb : InstBounded prog lo hi) :
    ∀ pc, lo ≤ pc → pc < hi →
      match prog[pc]? with
      | some (.atom _) => pc + 1 ≤ hi'
      | some .assertStart => pc + 1 ≤ hi'
      | some .assertEnd => pc + 1 ≤ hi'
      | some (.jmp o) => lo' ≤ o ∧ o ≤ hi'
      | some (.split o1 o2) => lo' ≤ o1 ∧ o1 ≤ hi' ∧ lo' ≤ o2 ∧ o2 ≤ hi'
      | _ => False := by
  intro pc hlo hhi
  have h := hb pc hlo hhi
  cases hi'c : prog[pc]? with
  | none => rw [hi'c] at h; exact h
  | some inst =>
    rw [hi'c] at h
    cases inst <;> simp_all <;> omega

private theorem fitsRepReq_bounds {prog : Array Impl.Inst} {R : Nat → Nat → Prop}
    (hR : ∀ a b, R a b → a ≤ b ∧ InstBounded prog a b) {n p q : Nat}
    (h : FitsRepReq R n p q) : p ≤ q ∧ InstBounded prog p q := by
  induction n generalizing p with
  | zero => subst h; exact ⟨Nat.le_refl _, fun _ h1 h2 => by omega⟩
  | succ k ih =>
    rcases h with ⟨m, hm, hr⟩
    have ⟨h1, hb1⟩ := hR p m hm
    have ⟨h2, hb2⟩ := ih hr
    refine ⟨Nat.le_trans h1 h2, fun pc hlo hhi => ?_⟩
    by_cases hlt : pc < m
    · exact instBounded_mono (Nat.le_refl _) h2 hb1 pc hlo hlt
    · exact instBounded_mono h1 (Nat.le_refl _) hb2 pc (Nat.le_of_not_lt hlt) hhi

private theorem fitsRepOpt_bounds {prog : Array Impl.Inst} {R : Nat → Nat → Prop}
    (hR : ∀ a b, R a b → a ≤ b ∧ InstBounded prog a b) {n p q : Nat}
    (h : FitsRepOpt prog R n p q) : p ≤ q ∧ InstBounded prog p q := by
  induction n generalizing p with
  | zero => subst h; exact ⟨Nat.le_refl _, fun _ h1 h2 => by omega⟩
  | succ k ih =>
    rcases h with ⟨m, hspl, hm, hr⟩
    have ⟨h1, hb1⟩ := hR (p + 1) m hm
    have ⟨h2, hb2⟩ := ih hr
    refine ⟨by omega, fun pc hlo hhi => ?_⟩
    by_cases hp : pc = p
    · subst hp; simp [hspl]; omega
    · by_cases hlt : pc < m
      · exact instBounded_mono (by omega) h2 hb1 pc (by omega) hlt
      · exact instBounded_mono (by omega) (Nat.le_refl _) hb2 pc (Nat.le_of_not_lt hlt) hhi

private theorem fitsAt_bounds {prog : Array Impl.Inst} {e : Impl.Expr} {p q : Nat}
    (h : FitsAt prog p q e) : p ≤ q ∧ InstBounded prog p q := by
  induction e generalizing p q with
  | empty => subst h; exact ⟨Nat.le_refl _, fun _ h1 h2 => by omega⟩
  | atom pred =>
    rcases h with ⟨rfl, hp⟩
    refine ⟨Nat.le_succ _, fun pc h1 h2 => ?_⟩
    have he : pc = p := by omega
    subst he; simp [hp]
  | anchorStart =>
    rcases h with ⟨rfl, hp⟩
    refine ⟨Nat.le_succ _, fun pc h1 h2 => ?_⟩
    have he : pc = p := by omega
    subst he; simp [hp]
  | anchorEnd =>
    rcases h with ⟨rfl, hp⟩
    refine ⟨Nat.le_succ _, fun pc h1 h2 => ?_⟩
    have he : pc = p := by omega
    subst he; simp [hp]
  | seq a b iha ihb =>
    rcases h with ⟨m, ha, hb⟩
    have ⟨h1, hb1⟩ := iha ha
    have ⟨h2, hb2⟩ := ihb hb
    refine ⟨Nat.le_trans h1 h2, fun pc hlo hhi => ?_⟩
    by_cases hlt : pc < m
    · exact instBounded_mono (Nat.le_refl _) h2 hb1 pc hlo hlt
    · exact instBounded_mono h1 (Nat.le_refl _) hb2 pc (Nat.le_of_not_lt hlt) hhi
  | alt a b iha ihb =>
    rcases h with ⟨j, ha, hspl, hb, hjmp⟩
    have ⟨h1, hb1⟩ := iha ha
    have ⟨h2, hb2⟩ := ihb hb
    refine ⟨by omega, fun pc hlo hhi => ?_⟩
    by_cases hp : pc = p
    · subst hp; simp [hspl]; omega
    · by_cases hlt : pc < j
      · exact instBounded_mono (by omega) (by omega) hb1 pc (by omega) hlt
      · by_cases hj : pc = j
        · subst hj; simp [hjmp]; omega
        · exact instBounded_mono (by omega) (Nat.le_refl _) hb2 pc (by omega) hhi
  | «repeat» body min max? ih =>
    cases max? with
    | none =>
      cases min with
      | zero =>
        rcases h with ⟨j, hb, rfl, hspl, hjmp⟩
        have ⟨h1, hb1⟩ := ih hb
        refine ⟨by omega, fun pc hlo hhi => ?_⟩
        by_cases hp : pc = p
        · subst hp; simp [hspl]; omega
        · by_cases hlt : pc < j
          · exact instBounded_mono (by omega) (by omega) hb1 pc (by omega) hlt
          · have : pc = j := by omega
            subst this; simp [hjmp]; omega
      | succ m =>
        rcases h with ⟨bs, sp, hreq, hb, rfl, hspl⟩
        have ⟨h1, hb1⟩ := fitsRepReq_bounds (fun _ _ => ih) hreq
        have ⟨h2, hb2⟩ := ih hb
        refine ⟨by omega, fun pc hlo hhi => ?_⟩
        by_cases hlt1 : pc < bs
        · exact instBounded_mono (Nat.le_refl _) (by omega) hb1 pc hlo hlt1
        · by_cases hlt2 : pc < sp
          · exact instBounded_mono h1 (by omega) hb2 pc (Nat.le_of_not_lt hlt1) hlt2
          · have : pc = sp := by omega
            subst this; simp [hspl]; omega
    | some max =>
      rcases h with ⟨mid, hreq, hropt⟩
      have ⟨h1, hb1⟩ := fitsRepReq_bounds (fun _ _ => ih) hreq
      have ⟨h2, hb2⟩ := fitsRepOpt_bounds (fun _ _ => ih) hropt
      refine ⟨Nat.le_trans h1 h2, fun pc hlo hhi => ?_⟩
      by_cases hlt : pc < mid
      · exact instBounded_mono (Nat.le_refl _) h2 hb1 pc hlo hlt
      · exact instBounded_mono h1 (Nat.le_refl _) hb2 pc (Nat.le_of_not_lt hlt) hhi

private inductive EpsStep (prog : Array Impl.Inst) (inputLen pos : Nat) : Nat → Nat → Prop where
  | jmp {pc o : Nat} : prog[pc]? = some (.jmp o) → EpsStep prog inputLen pos pc o
  | split1 {pc o1 o2 : Nat} : prog[pc]? = some (.split o1 o2) → EpsStep prog inputLen pos pc o1
  | split2 {pc o1 o2 : Nat} : prog[pc]? = some (.split o1 o2) → EpsStep prog inputLen pos pc o2
  | assertStart {pc : Nat} : prog[pc]? = some .assertStart → pos = 0 → EpsStep prog inputLen pos pc (pc + 1)
  | assertEnd {pc : Nat} : prog[pc]? = some .assertEnd → pos = inputLen → EpsStep prog inputLen pos pc (pc + 1)

private inductive EpsReach (prog : Array Impl.Inst) (inputLen pos : Nat) : Nat → Nat → Prop where
  | refl (pc : Nat) : EpsReach prog inputLen pos pc pc
  | step {a b c : Nat} :
      EpsStep prog inputLen pos a b →
      EpsReach prog inputLen pos b c →
      EpsReach prog inputLen pos a c

private theorem epsReach_trans {prog : Array Impl.Inst} {inputLen pos a b c : Nat}
    (h1 : EpsReach prog inputLen pos a b) (h2 : EpsReach prog inputLen pos b c) :
    EpsReach prog inputLen pos a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

private inductive NfaRun (prog : Array Impl.Inst) (input : Array Char) :
    Nat → Nat → Nat → Nat → Nat → Prop where
  | refl (pc i : Nat) (hi : i ≤ input.size) : NfaRun prog input 0 pc i pc i
  | eps {n pc mid q i j : Nat} :
      EpsStep prog input.size i pc mid →
      NfaRun prog input n mid i q j →
      NfaRun prog input (n + 1) pc i q j
  | char {n pc q i j : Nat} {pred : Impl.AtomPred} {c : Char} :
      prog[pc]? = some (.atom pred) →
      input[i]? = some c →
      Impl.matchPred pred c = true →
      NfaRun prog input n (pc + 1) (i + 1) q j →
      NfaRun prog input (n + 1) pc i q j

private theorem nfaRun_trans {prog : Array Impl.Inst} {input : Array Char}
    {n1 n2 p i m k q j : Nat}
    (h1 : NfaRun prog input n1 p i m k) (h2 : NfaRun prog input n2 m k q j) :
    NfaRun prog input (n1 + n2) p i q j := by
  induction h1 with
  | refl _ _ _ => simpa using h2
  | eps hs _ ih => rw [Nat.succ_add]; exact .eps hs (ih h2)
  | char hp hi hm _ ih => rw [Nat.succ_add]; exact .char hp hi hm (ih h2)

private theorem nfaRun_bounds {prog : Array Impl.Inst} {input : Array Char}
    {n p i q j : Nat} (h : NfaRun prog input n p i q j) : i ≤ j ∧ j ≤ input.size := by
  induction h with
  | refl _ _ hi => exact ⟨Nat.le_refl _, hi⟩
  | eps _ _ ih => exact ih
  | char _ _ _ _ ih => exact ⟨by omega, ih.2⟩

private def CanReach (prog : Array Impl.Inst) (input : Array Char) (p i q j : Nat) : Prop :=
  ∃ n, NfaRun prog input n p i q j

private theorem canReach_of_eps {prog : Array Impl.Inst} {input : Array Char} {pos p q : Nat}
    (hpos : pos ≤ input.size) (he : EpsReach prog input.size pos p q) :
    CanReach prog input p pos q pos := by
  induction he with
  | refl pc => exact ⟨0, .refl pc pos hpos⟩
  | step hs _ ih => rcases ih with ⟨n, hr⟩; exact ⟨n + 1, .eps hs hr⟩

private theorem canReach_eq_pos_iff {prog : Array Impl.Inst} {input : Array Char} {pos p q : Nat} :
    CanReach prog input p pos q pos ↔ pos ≤ input.size ∧ EpsReach prog input.size pos p q := by
  constructor
  · rintro ⟨n, hr⟩
    have aux : ∀ n p i q j, NfaRun prog input n p i q j → i = j → i ≤ input.size ∧ EpsReach prog input.size i p q := by
      intro n p i q j hr heq
      induction hr with
      | refl pc i hi => exact ⟨hi, .refl pc⟩
      | eps hs _ ih =>
        rcases ih heq with ⟨hi, he⟩
        exact ⟨hi, .step hs he⟩
      | char _ _ _ hr' _ =>
        have ⟨h1, _⟩ := nfaRun_bounds hr'
        omega
    exact aux n p pos q pos hr rfl
  · rintro ⟨hpos, he⟩
    exact canReach_of_eps hpos he

private theorem canReach_split_at {prog : Array Impl.Inst} {input : Array Char}
    {p i q pos j : Nat} (hi : i ≤ pos) (hj : pos < j)
    (h : CanReach prog input p i q j) :
    ∃ ap pred c,
      CanReach prog input p i ap pos ∧
      prog[ap]? = some (.atom pred) ∧
      input[pos]? = some c ∧
      Impl.matchPred pred c = true ∧
      CanReach prog input (ap + 1) (pos + 1) q j := by
  rcases h with ⟨n, hr⟩
  induction hr with
  | refl _ _ _ => omega
  | eps hs _ ih =>
    rcases ih hi hj with ⟨ap, pred, c, h1, h2, h3, h4, h5⟩
    rcases h1 with ⟨n1, hr1⟩
    exact ⟨ap, pred, c, ⟨n1 + 1, .eps hs hr1⟩, h2, h3, h4, h5⟩
  | char hp hc hm hr' ih =>
    rename_i n' pc' q' i' j' pred' c'
    by_cases heq : i' = pos
    · subst heq
      exact ⟨pc', pred', c', ⟨0, .refl pc' i' (Nat.le_of_lt (getElem?_some_lt hc))⟩,
        hp, hc, hm, ⟨n', hr'⟩⟩
    · rcases ih (by omega) hj with ⟨ap, pred, c, ⟨n1, hr1⟩, h2, h3, h4, h5⟩
      exact ⟨ap, pred, c, ⟨n1 + 1, .char hp hc hm hr1⟩, h2, h3, h4, h5⟩

private theorem canReach_complete_repReq {prog : Array Impl.Inst} {input : Array Char}
    {F : Nat → Nat → Prop} {M : Nat → Nat → Prop}
    (hstep : ∀ p q i j, F p q → M i j → CanReach prog input p i q j)
    {k p q i j : Nat} (hf : FitsRepReq F k p q) (hm : RegexRepeat input.size M k i j) :
    CanReach prog input p i q j := by
  induction k generalizing p i with
  | zero =>
    subst hf
    cases hm with | zero hi => exact ⟨0, .refl p _ hi⟩
  | succ k ih =>
    rcases hf with ⟨m, hf1, hfr⟩
    cases hm with
    | succ hm1 hmr =>
      rcases hstep p m i _ hf1 hm1 with ⟨n1, r1⟩
      rcases ih hfr hmr with ⟨n2, r2⟩
      exact ⟨n1 + n2, nfaRun_trans r1 r2⟩

private theorem canReach_complete_repOpt {prog : Array Impl.Inst} {input : Array Char}
    {F : Nat → Nat → Prop} {M : Nat → Nat → Prop}
    (hstep : ∀ p q i j, F p q → M i j → CanReach prog input p i q j)
    {cap k p q i j : Nat} (hkle : k ≤ cap)
    (hf : FitsRepOpt prog F cap p q) (hm : RegexRepeat input.size M k i j) :
    CanReach prog input p i q j := by
  induction cap generalizing k p i with
  | zero =>
    subst hf
    have hk : k = 0 := Nat.le_zero.mp hkle
    subst hk
    cases hm with | zero hi => exact ⟨0, .refl p _ hi⟩
  | succ cap ih =>
    rcases hf with ⟨m, hspl, hf1, hfr⟩
    cases hm with
    | zero hi =>
      rcases ih (Nat.zero_le _) hfr (.zero hi) with ⟨n2, r2⟩
      exact ⟨n2 + 1, .eps (.split2 hspl) r2⟩
    | succ hm1 hmr =>
      rcases hstep (p + 1) m i _ hf1 hm1 with ⟨n1, r1⟩
      rcases ih (Nat.le_of_succ_le_succ hkle) hfr hmr with ⟨n2, r2⟩
      exact ⟨n1 + n2 + 1, .eps (.split1 hspl) (nfaRun_trans r1 r2)⟩

private theorem fitsAt_complete {prog : Array Impl.Inst} {input : Array Char}
    {e : Impl.Expr} {p q i j : Nat}
    (hf : FitsAt prog p q e) (hm : RegexMatch input.toList (toSpecExpr e) i j) :
    CanReach prog input p i q j := by
  induction e generalizing p q i j with
  | empty =>
    subst hf
    rcases hm with ⟨h1, rfl⟩
    exact ⟨0, .refl p i (by simpa using h1)⟩
  | atom pred =>
    rcases hf with ⟨rfl, hp⟩
    rcases hm with ⟨c, hc, hpm, rfl⟩
    have hca : input[i]? = some c := by simpa using hc
    have hlt := getElem?_some_lt hca
    exact ⟨1, .char hp hca ((toSpecPred_match pred c).mp hpm) (.refl (p + 1) (i + 1) hlt)⟩
  | anchorStart =>
    rcases hf with ⟨rfl, hp⟩
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨1, .eps (.assertStart hp rfl) (.refl (p + 1) 0 (Nat.zero_le _))⟩
  | anchorEnd =>
    rcases hf with ⟨rfl, hp⟩
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨1, .eps (.assertEnd hp (by simp)) (.refl (p + 1) input.toList.length (by simp))⟩
  | seq a b iha ihb =>
    rcases hf with ⟨m, ha, hb⟩
    rcases hm with ⟨mid, hma, hmb⟩
    rcases iha ha hma with ⟨n1, r1⟩
    rcases ihb hb hmb with ⟨n2, r2⟩
    exact ⟨n1 + n2, nfaRun_trans r1 r2⟩
  | alt a b iha ihb =>
    rcases hf with ⟨jmpPc, ha, hspl, hb, hjmp⟩
    rcases hm with hma | hmb
    · rcases iha ha hma with ⟨n1, r1⟩
      have hj := (nfaRun_bounds r1).2
      exact ⟨n1 + 1 + 1, .eps (.split1 hspl) (nfaRun_trans r1 (.eps (.jmp hjmp) (.refl q j hj)))⟩
    · rcases ihb hb hmb with ⟨n2, r2⟩
      exact ⟨n2 + 1, .eps (.split2 hspl) r2⟩
  | «repeat» body min max? ih =>
    rcases hm with ⟨k, hmin, hmax, hrep⟩
    have hrep' : RegexRepeat input.size (RegexMatch input.toList (toSpecExpr body)) k i j := by
      simpa using hrep
    cases max? with
    | none =>
      cases min with
      | zero =>
        rcases hf with ⟨jmpPc, hb, rfl, hspl, hjmp⟩
        have hstar : ∀ k' a, RegexRepeat input.size (RegexMatch input.toList (toSpecExpr body)) k' a j →
            CanReach prog input p a (jmpPc + 1) j := by
          intro k' a hr
          clear hrep' hrep
          induction hr with
          | zero hi => exact ⟨1, .eps (.split2 hspl) (.refl (jmpPc + 1) _ hi)⟩
          | succ h1 _ ihr =>
            rcases ih hb h1 with ⟨n1, r1⟩
            rcases ihr with ⟨n2, r2⟩
            exact ⟨_, .eps (.split1 hspl) (nfaRun_trans r1 (.eps (.jmp hjmp) r2))⟩
        exact hstar k i hrep'
      | succ m =>
        rcases hf with ⟨bs, sp, hreq, hb, rfl, hspl⟩
        have hsplit : k = m + (k - m) := by omega
        rw [hsplit] at hrep'
        rcases (regexRepeat_add_ok (fun _ _ hm => by simpa using regexMatch_bounds input.toList _ hm)).mp hrep' with
          ⟨mid, hr1, hr2⟩
        rcases canReach_complete_repReq (fun _ _ _ _ => ih) hreq hr1 with ⟨n1, r1⟩
        have hpos : 0 < k - m := by omega
        have hplus : ∀ r a, 0 < r →
            RegexRepeat input.size (RegexMatch input.toList (toSpecExpr body)) r a j →
            CanReach prog input bs a (sp + 1) j := by
          intro r
          induction r with
          | zero => intro _ h0; omega
          | succ r ihp =>
            intro a _ hr
            cases hr with
            | succ h1 hrest =>
              rcases ih hb h1 with ⟨na, ra⟩
              cases r with
              | zero =>
                cases hrest with
                | zero hi => exact ⟨na + 1, nfaRun_trans ra (.eps (.split2 hspl) (.refl (sp + 1) _ hi))⟩
              | succ r' =>
                rcases ihp _ (Nat.succ_pos _) hrest with ⟨nb, rb⟩
                exact ⟨na + (nb + 1), by
                  have htr := nfaRun_trans ra (.eps (.split1 hspl) rb)
                  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htr⟩
        rcases hplus (k - m) mid hpos hr2 with ⟨n2, r2⟩
        exact ⟨n1 + n2, nfaRun_trans r1 r2⟩
    | some max =>
      rcases hf with ⟨mid, hreq, hropt⟩
      have hle : k ≤ max := hmax max rfl
      have hsplit : k = min + (k - min) := by omega
      rw [hsplit] at hrep'
      rcases (regexRepeat_add_ok (fun _ _ hm => by simpa using regexMatch_bounds input.toList _ hm)).mp hrep' with
        ⟨im, hr1, hr2⟩
      rcases canReach_complete_repReq (fun _ _ _ _ => ih) hreq hr1 with ⟨n1, r1⟩
      rcases canReach_complete_repOpt (fun _ _ _ _ => ih) (by omega) hropt hr2 with ⟨n2, r2⟩
      exact ⟨n1 + n2, nfaRun_trans r1 r2⟩

private theorem fitsAt_sound_repReq {prog : Array Impl.Inst} {input : Array Char}
    {F : Nat → Nat → Prop} {M : Nat → Nat → Prop}
    (hb : ∀ p q, F p q → p ≤ q)
    (hs : ∀ p q i r j n, F p q → (r < p ∨ q ≤ r) → NfaRun prog input n p i r j →
      ∃ k n2, n2 ≤ n ∧ M i k ∧ NfaRun prog input n2 q k r j)
    {cnt p q i r j n : Nat} (hf : FitsRepReq F cnt p q) (hout : r < p ∨ q ≤ r)
    (hrun : NfaRun prog input n p i r j) :
    ∃ k n2, n2 ≤ n ∧ RegexRepeat input.size M cnt i k ∧ NfaRun prog input n2 q k r j := by
  induction cnt generalizing p i n with
  | zero =>
    subst hf
    exact ⟨i, n, Nat.le_refl _, .zero (Nat.le_trans (nfaRun_bounds hrun).1 (nfaRun_bounds hrun).2), hrun⟩
  | succ cnt ih =>
    rcases hf with ⟨m, hf1, hfr⟩
    have h1 := hb p m hf1
    have h2 : m ≤ q := by
      have hleAll : ∀ c a, FitsRepReq F c a q → a ≤ q := by
        intro c
        induction c with
        | zero => intro a h0; subst h0; exact Nat.le_refl _
        | succ _ ihl => rintro a ⟨x, hx, hxr⟩; exact Nat.le_trans (hb a x hx) (ihl x hxr)
      exact hleAll cnt m hfr
    rcases hs p m i r j n hf1 (by omega) hrun with ⟨k1, n1, hle1, hm1, hr1⟩
    rcases ih hfr (by omega) hr1 with ⟨k2, n2, hle2, hm2, hr2⟩
    exact ⟨k2, n2, Nat.le_trans hle2 hle1, .succ hm1 hm2, hr2⟩

private theorem fitsAt_sound_repOpt {prog : Array Impl.Inst} {input : Array Char}
    {F : Nat → Nat → Prop} {M : Nat → Nat → Prop}
    (hb : ∀ p q, F p q → p ≤ q)
    (hs : ∀ p q i r j n, F p q → (r < p ∨ q ≤ r) → NfaRun prog input n p i r j →
      ∃ k n2, n2 ≤ n ∧ M i k ∧ NfaRun prog input n2 q k r j)
    {cap p q i r j n : Nat} (hf : FitsRepOpt prog F cap p q) (hout : r < p ∨ q ≤ r)
    (hrun : NfaRun prog input n p i r j) :
    ∃ cnt k n2, cnt ≤ cap ∧ n2 ≤ n ∧ RegexRepeat input.size M cnt i k ∧
      NfaRun prog input n2 q k r j := by
  induction cap generalizing p i n with
  | zero =>
    subst hf
    exact ⟨0, i, n, Nat.le_refl _, Nat.le_refl _,
      .zero (Nat.le_trans (nfaRun_bounds hrun).1 (nfaRun_bounds hrun).2), hrun⟩
  | succ cap ih =>
    rcases hf with ⟨m, hspl, hf1, hfr⟩
    have h1 := hb (p + 1) m hf1
    have h2 : m ≤ q := by
      have hleAll : ∀ c a, FitsRepOpt prog F c a q → a ≤ q := by
        intro c
        induction c with
        | zero => intro a h0; subst h0; exact Nat.le_refl _
        | succ _ ihl => rintro a ⟨x, _, hx, hxr⟩; exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) (hb (a + 1) x hx)) (ihl x hxr)
      exact hleAll cap m hfr
    cases hrun with
    | refl _ _ _ => omega
    | char hp _ _ _ => rw [hspl] at hp; cases hp
    | eps hstep hr1 =>
      cases hstep with
      | jmp hp | assertStart hp _ | assertEnd hp _ => rw [hspl] at hp; cases hp
      | split1 hp =>
        rw [hspl] at hp; injection hp with hsi; injection hsi with h1e _
        subst h1e
        rcases hs (p + 1) m i r j _ hf1 (by omega) hr1 with ⟨k1, n1, hle1, hm1, hr2⟩
        rcases ih hfr (by omega) hr2 with ⟨cnt, k2, n2, hcle, hle2, hm2, hr3⟩
        exact ⟨cnt + 1, k2, n2, Nat.succ_le_succ hcle, by omega, .succ hm1 hm2, hr3⟩
      | split2 hp =>
        rw [hspl] at hp; injection hp with hsi; injection hsi with _ h2e
        subst h2e
        rcases ih hfr (by omega) hr1 with ⟨cnt, k2, n2, hcle, hle2, hm2, hr3⟩
        exact ⟨cnt, k2, n2, Nat.le_succ_of_le hcle, by omega, hm2, hr3⟩

private theorem fitsAt_sound {prog : Array Impl.Inst} {input : Array Char}
    {e : Impl.Expr} {p q i r j n : Nat}
    (hwf : ImplExprWf e)
    (hf : FitsAt prog p q e) (hout : r < p ∨ q ≤ r)
    (hrun : NfaRun prog input n p i r j) :
    ∃ k n2, n2 ≤ n ∧ RegexMatch input.toList (toSpecExpr e) i k ∧
      NfaRun prog input n2 q k r j := by
  induction e generalizing p q i r j n with
  | empty =>
    subst hf
    exact ⟨i, n, Nat.le_refl _,
      ⟨by simpa using Nat.le_trans (nfaRun_bounds hrun).1 (nfaRun_bounds hrun).2, rfl⟩, hrun⟩
  | atom pred =>
    rcases hf with ⟨rfl, hp⟩
    cases hrun with
    | refl _ _ _ => omega
    | eps hs _ => cases hs <;> simp_all
    | char hp' hc hm hr1 =>
      rw [hp] at hp'; injection hp' with hi; injection hi with hpe; subst hpe
      exact ⟨i + 1, _, Nat.le_succ _, ⟨_, by simpa using hc, (toSpecPred_match pred _).mpr hm, rfl⟩, hr1⟩
  | anchorStart =>
    rcases hf with ⟨rfl, hp⟩
    cases hrun with
    | refl _ _ _ => omega
    | char hp' _ _ _ => rw [hp] at hp'; cases hp'
    | eps hs hr1 =>
      cases hs with
      | assertStart hp' hi => subst hi; exact ⟨0, _, Nat.le_succ _, ⟨rfl, rfl⟩, hr1⟩
      | _ => simp_all
  | anchorEnd =>
    rcases hf with ⟨rfl, hp⟩
    cases hrun with
    | refl _ _ _ => omega
    | char hp' _ _ _ => rw [hp] at hp'; cases hp'
    | eps hs hr1 =>
      cases hs with
      | assertEnd hp' hi =>
        have hi' : i = input.toList.length := by simpa [Array.length_toList] using hi
        exact ⟨input.toList.length, _, Nat.le_succ _, ⟨hi', rfl⟩, hi' ▸ hr1⟩
      | _ => simp_all
  | seq a b iha ihb =>
    rcases hf with ⟨m, ha, hb⟩
    have h1 := (fitsAt_bounds ha).1
    have h2 := (fitsAt_bounds hb).1
    rcases iha hwf.1 ha (by omega) hrun with ⟨k1, n1, hle1, hma, hr1⟩
    rcases ihb hwf.2 hb (by omega) hr1 with ⟨k2, n2, hle2, hmb, hr2⟩
    exact ⟨k2, n2, Nat.le_trans hle2 hle1, ⟨k1, hma, hmb⟩, hr2⟩
  | alt a b iha ihb =>
    rcases hf with ⟨jmpPc, ha, hspl, hb, hjmp⟩
    have h1 := (fitsAt_bounds ha).1
    have h2 := (fitsAt_bounds hb).1
    cases hrun with
    | refl _ _ _ => omega
    | char hp _ _ _ => rw [hspl] at hp; cases hp
    | eps hs hr1 =>
      cases hs with
      | jmp hp | assertStart hp _ | assertEnd hp _ => rw [hspl] at hp; cases hp
      | split1 hp =>
        rw [hspl] at hp; injection hp with hsi; injection hsi with h1e _
        subst h1e
        rcases iha hwf.1 ha (by omega) hr1 with ⟨k1, n1, hle1, hma, hr2⟩
        cases hr2 with
        | refl _ _ _ => omega
        | char hp' _ _ _ => rw [hjmp] at hp'; cases hp'
        | eps hs2 hr3 =>
          cases hs2 with
          | jmp hp' =>
            rw [hjmp] at hp'; injection hp' with hji; injection hji with hqe; subst hqe
            exact ⟨k1, _, by omega, Or.inl hma, hr3⟩
          | _ => simp_all
      | split2 hp =>
        rw [hspl] at hp; injection hp with hsi; injection hsi with _ h2e
        subst h2e
        rcases ihb hwf.2 hb (by omega) hr1 with ⟨k2, n2, hle2, hmb, hr2⟩
        exact ⟨k2, n2, by omega, Or.inr hmb, hr2⟩
  | «repeat» body min max? ih =>
    cases max? with
    | none =>
      cases min with
      | zero =>
        rcases hf with ⟨jmpPc, hb, rfl, hspl, hjmp⟩
        have h1 := (fitsAt_bounds hb).1
        have hloop : ∀ m i, m ≤ n → NfaRun prog input m p i r j →
            ∃ cnt k n2, n2 ≤ m ∧
              RegexRepeat input.size (RegexMatch input.toList (toSpecExpr body)) cnt i k ∧
              NfaRun prog input n2 (jmpPc + 1) k r j := by
          intro m
          induction m using Nat.strongRecOn with
          | ind m ihm =>
            intro i hmn hr
            cases hr with
            | refl _ _ _ => omega
            | char hp _ _ _ => rw [hspl] at hp; cases hp
            | eps hs hr1 =>
              cases hs with
              | jmp hp | assertStart hp _ | assertEnd hp _ => rw [hspl] at hp; cases hp
              | split2 hp =>
                rw [hspl] at hp; injection hp with hsi; injection hsi with _ h2e
                subst h2e
                exact ⟨0, i, _, Nat.le_succ _,
                  .zero (Nat.le_trans (nfaRun_bounds hr1).1 (nfaRun_bounds hr1).2), hr1⟩
              | split1 hp =>
                rw [hspl] at hp; injection hp with hsi; injection hsi with h1e _
                subst h1e
                rcases ih hwf.1 hb (by omega) hr1 with ⟨k1, n1, hle1, hm1, hr2⟩
                cases hr2 with
                | refl _ _ _ => omega
                | char hp' _ _ _ => rw [hjmp] at hp'; cases hp'
                | eps hs2 hr3 =>
                  cases hs2 with
                  | jmp hp' =>
                    rw [hjmp] at hp'; injection hp' with hji; injection hji with hpe; subst hpe
                    rcases ihm _ (by omega) k1 (by omega) hr3 with ⟨cnt, k2, n2, hle2, hmr, hr4⟩
                    exact ⟨cnt + 1, k2, n2, by omega, .succ hm1 hmr, hr4⟩
                  | _ => simp_all
        rcases hloop n i (Nat.le_refl _) hrun with ⟨cnt, k, n2, hle, hmr, hr'⟩
        exact ⟨k, n2, hle, ⟨cnt, Nat.zero_le _, (fun _ hm => by cases hm), by simpa [Array.length_toList] using hmr⟩, hr'⟩
      | succ m =>
        rcases hf with ⟨bs, sp, hreq, hb, rfl, hspl⟩
        have h1 := (fitsRepReq_bounds (fun _ _ => fitsAt_bounds) hreq).1
        have h2 := (fitsAt_bounds hb).1
        rcases fitsAt_sound_repReq (fun _ _ h => (fitsAt_bounds h).1)
          (fun _ _ _ _ _ _ hf' ho' hr' => ih hwf.1 hf' ho' hr') hreq (by omega) hrun with
          ⟨km, nm, hlem, hrm, hr1⟩
        have hloop : ∀ t a, t ≤ nm → NfaRun prog input t bs a r j →
            ∃ cnt k n2, 1 ≤ cnt ∧ n2 ≤ t ∧
              RegexRepeat input.size (RegexMatch input.toList (toSpecExpr body)) cnt a k ∧
              NfaRun prog input n2 (sp + 1) k r j := by
          intro t
          induction t using Nat.strongRecOn with
          | ind t iht =>
            intro a ht hr
            rcases ih hwf.1 hb (by omega) hr with ⟨k1, n1, hle1, hm1, hr2⟩
            cases hr2 with
            | refl _ _ _ => omega
            | char hp _ _ _ => rw [hspl] at hp; cases hp
            | eps hs hr3 =>
              cases hs with
              | jmp hp | assertStart hp _ | assertEnd hp _ => rw [hspl] at hp; cases hp
              | split2 hp =>
                rw [hspl] at hp; injection hp with hsi; injection hsi with _ h2e
                subst h2e
                exact ⟨1, k1, _, Nat.le_refl _, by omega,
                  .succ hm1 (.zero (Nat.le_trans (nfaRun_bounds hr3).1 (nfaRun_bounds hr3).2)), hr3⟩
              | split1 hp =>
                rw [hspl] at hp; injection hp with hsi; injection hsi with h1e _
                subst h1e
                rcases iht _ (by omega) k1 (by omega) hr3 with ⟨cnt, k2, n2, hge, hle2, hmr, hr4⟩
                exact ⟨cnt + 1, k2, n2, by omega, by omega, .succ hm1 hmr, hr4⟩
        rcases hloop nm km (Nat.le_refl _) hr1 with ⟨cnt, k, n2, hge, hle2, hrc, hr2⟩
        have hcomb := (regexRepeat_add_ok (fun _ _ hm => by simpa using regexMatch_bounds input.toList _ hm)).mpr
          ⟨km, hrm, hrc⟩
        exact ⟨k, n2, Nat.le_trans hle2 hlem,
          ⟨m + cnt, by omega, (fun _ hm => by cases hm), by simpa using hcomb⟩, hr2⟩
    | some max =>
      rcases hf with ⟨mid, hreq, hropt⟩
      have h1 := (fitsRepReq_bounds (fun _ _ => fitsAt_bounds) hreq).1
      have h2 := (fitsRepOpt_bounds (fun _ _ => fitsAt_bounds) hropt).1
      rcases fitsAt_sound_repReq (fun _ _ h => (fitsAt_bounds h).1)
        (fun _ _ _ _ _ _ hf' ho' hr' => ih hwf.1 hf' ho' hr') hreq (by omega) hrun with
        ⟨km, nm, hlem, hrm, hr1⟩
      rcases fitsAt_sound_repOpt (fun _ _ h => (fitsAt_bounds h).1)
        (fun _ _ _ _ _ _ hf' ho' hr' => ih hwf.1 hf' ho' hr') hropt (by omega) hr1 with
        ⟨cnt, k, n2, hcle, hle2, hrc, hr2⟩
      have hminmax : min ≤ max := hwf.2 max rfl
      have hcomb := (regexRepeat_add_ok (fun _ _ hm => by simpa using regexMatch_bounds input.toList _ hm)).mpr
        ⟨km, hrm, hrc⟩
      exact ⟨k, n2, Nat.le_trans hle2 hlem,
        ⟨min + cnt, Nat.le_add_right _ _, fun _ hm => by injection hm with e; subst e; omega,
          by simpa using hcomb⟩, hr2⟩

private def BetterOrEq (a b : Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)

private theorem betterOrEq_refl (a : Nat × Nat) : BetterOrEq a a :=
  Or.inr ⟨rfl, Nat.le_refl _⟩

private theorem betterOrEq_trans {a b c : Nat × Nat} (h1 : BetterOrEq a b) (h2 : BetterOrEq b c) :
    BetterOrEq a c := by
  unfold BetterOrEq at *; omega

private theorem betterOrEq_antisymm {a b : Nat × Nat} (h1 : BetterOrEq a b) (h2 : BetterOrEq b a) :
    a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  unfold BetterOrEq at *; exact Prod.ext (by omega) (by omega)

private def OptBetterOrEq (o : Option (Nat × Nat)) (p : Nat × Nat) : Prop :=
  ∃ b, o = some b ∧ BetterOrEq b p

private theorem updateBest_self (best : Option (Nat × Nat)) (s pos : Nat) :
    OptBetterOrEq (Impl.updateBest best s pos) (s, pos) := by
  unfold Impl.updateBest
  cases best with
  | none => exact ⟨(s, pos), rfl, betterOrEq_refl _⟩
  | some b =>
    rcases b with ⟨bs, be⟩
    dsimp only
    split
    · exact ⟨(s, pos), rfl, betterOrEq_refl _⟩
    · next h =>
      refine ⟨(bs, be), rfl, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      unfold BetterOrEq; omega

private theorem updateBest_mono {best : Option (Nat × Nat)} {p : Nat × Nat} (s pos : Nat)
    (h : OptBetterOrEq best p) : OptBetterOrEq (Impl.updateBest best s pos) p := by
  rcases h with ⟨⟨bs, be⟩, rfl, hbe⟩
  unfold Impl.updateBest
  dsimp only
  split
  · next hlt =>
    refine ⟨(s, pos), rfl, betterOrEq_trans ?_ hbe⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlt
    unfold BetterOrEq; omega
  · exact ⟨(bs, be), rfl, hbe⟩

private def SortedSeeds (xs : Array (Nat × Nat)) : Prop :=
  ∀ (i j : Nat), i < j → ∀ (p q : Nat × Nat), xs[i]? = some p → xs[j]? = some q → p.2 ≤ q.2

private theorem sortedSeeds_push {xs : Array (Nat × Nat)} {pc s : Nat}
    (hsort : SortedSeeds xs) (hle : ∀ (i : Nat) (p : Nat × Nat), xs[i]? = some p → p.2 ≤ s) :
    SortedSeeds (xs.push (pc, s)) := by
  intro i j hij p q hp hq
  by_cases hj : j < xs.size
  · have hi : i < xs.size := Nat.lt_trans hij hj
    rw [Array.getElem?_push_lt hi] at hp
    rw [Array.getElem?_push_lt hj] at hq
    exact hsort i j hij p q (by rw [Array.getElem?_eq_getElem hi]; exact hp)
      (by rw [Array.getElem?_eq_getElem hj]; exact hq)
  · have hje : j = xs.size := by have := getElem?_some_lt hq; simp at this; omega
    subst hje
    rw [Array.getElem?_push_size] at hq
    injection hq with hqe; subst hqe
    rw [Array.getElem?_push_lt hij] at hp
    exact hle i p (by rw [Array.getElem?_eq_getElem hij]; exact hp)

private def countFalse (xs : Array Bool) : Nat :=
  xs.toList.count false

private theorem countFalse_replicate (n : Nat) : countFalse (Array.replicate n false) = n := by
  simp [countFalse]

private theorem list_count_false_set_true (l : List Bool) (i : Nat) (hlt : i < l.length)
    (hgi : l[i] = false) : (l.set i true).count false + 1 = l.count false := by
  induction l generalizing i with
  | nil => cases hlt
  | cons b tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hgi
      subst hgi
      simp [List.set]
    | succ k =>
      simp only [List.getElem_cons_succ] at hgi
      have h := ih k (Nat.lt_of_succ_lt_succ hlt) hgi
      simp only [List.set, List.count_cons]
      omega

private theorem countFalse_set_true {xs : Array Bool} {i : Nat} (h : xs[i]? = some false) :
    countFalse (xs.setIfInBounds i true) + 1 = countFalse xs := by
  have hlt : i < xs.size := getElem?_some_lt h
  have hltL : i < xs.toList.length := by simpa using hlt
  rw [Array.getElem?_eq_getElem hlt] at h
  have hgi : xs.toList[i]'hltL = false := Option.some.inj h
  simp only [countFalse, Array.setIfInBounds, dite_eq_left, hlt, Array.toList_set]
  exact list_count_false_set_true xs.toList i hltL hgi

private theorem mem_toList_iff_getElem? {α : Type} {xs : Array α} {x : α} :
    x ∈ xs.toList ↔ ∃ (i : Nat), xs[i]? = some x := by
  constructor
  · intro hm
    rcases List.getElem_of_mem hm with ⟨i, hi, rfl⟩
    exact ⟨i, by rw [Array.getElem?_eq_getElem (by simpa using hi)]; rfl⟩
  · rintro ⟨i, hi⟩
    have hlt := getElem?_some_lt hi
    rw [Array.getElem?_eq_getElem hlt] at hi
    injection hi with he; subst he
    exact List.getElem_mem (by simpa using hlt)

private theorem mem_pop_iff {α : Type} {xs : Array α} {x : α} (hpos : 0 < xs.size) :
    x ∈ xs.toList ↔ x ∈ xs.pop.toList ∨ x = xs[xs.size - 1] := by
  rw [mem_toList_iff_getElem?, mem_toList_iff_getElem?]
  constructor
  · rintro ⟨i, hi⟩
    have hlt := getElem?_some_lt hi
    rw [Array.getElem?_eq_getElem hlt] at hi
    injection hi with he; subst he
    by_cases h1 : i < xs.size - 1
    · left; exact ⟨i, by rw [Array.getElem?_eq_getElem (by simp; omega)]; simp⟩
    · right; simp [show i = xs.size - 1 by omega]
  · rintro (⟨i, hi⟩ | rfl)
    · have hlt : i < xs.size - 1 := by simpa using getElem?_some_lt hi
      rw [Array.getElem?_eq_getElem (by simp; omega)] at hi
      exact ⟨i, by rw [Array.getElem?_eq_getElem (by omega)]; simpa using hi⟩
    · exact ⟨xs.size - 1, by rw [Array.getElem?_eq_getElem (by omega)]⟩

private def ProgWf (prog : Array Impl.Inst) : Prop :=
  0 < prog.size ∧
    prog[prog.size - 1]? = some .accept ∧
    InstBounded prog 0 (prog.size - 1)

private theorem epsStep_lt {prog : Array Impl.Inst} {inputLen pos pc pc' : Nat}
    (hwf : ProgWf prog) (hlt : pc < prog.size) (hs : EpsStep prog inputLen pos pc pc') :
    pc' < prog.size := by
  by_cases he : pc = prog.size - 1
  · subst he; have hacc := hwf.2.1; cases hs <;> simp_all
  · have hb := hwf.2.2 pc (Nat.zero_le _) (by omega)
    cases hs <;> simp_all <;> omega

private theorem epsStep_none {prog : Array Impl.Inst} {inputLen pos pc v : Nat}
    (hp : prog[pc]? = none) (hs : EpsStep prog inputLen pos pc v) : False := by
  cases hs <;> simp_all

private theorem epsStep_jmp {prog : Array Impl.Inst} {inputLen pos pc o v : Nat}
    (hp : prog[pc]? = some (.jmp o)) (hs : EpsStep prog inputLen pos pc v) : v = o := by
  cases hs <;> simp_all

private theorem epsStep_split {prog : Array Impl.Inst} {inputLen pos pc o1 o2 v : Nat}
    (hp : prog[pc]? = some (.split o1 o2)) (hs : EpsStep prog inputLen pos pc v) : v = o1 ∨ v = o2 := by
  cases hs <;> simp_all

private theorem epsStep_assertStart {prog : Array Impl.Inst} {inputLen pos pc v : Nat}
    (hp : prog[pc]? = some .assertStart) (hs : EpsStep prog inputLen pos pc v) : pos = 0 ∧ v = pc + 1 := by
  cases hs <;> simp_all

private theorem epsStep_assertEnd {prog : Array Impl.Inst} {inputLen pos pc v : Nat}
    (hp : prog[pc]? = some .assertEnd) (hs : EpsStep prog inputLen pos pc v) : pos = inputLen ∧ v = pc + 1 := by
  cases hs <;> simp_all

private theorem epsStep_accept {prog : Array Impl.Inst} {inputLen pos pc v : Nat}
    (hp : prog[pc]? = some .accept) (hs : EpsStep prog inputLen pos pc v) : False := by
  cases hs <;> simp_all

private theorem epsStep_atom {prog : Array Impl.Inst} {inputLen pos pc v : Nat} {pred : Impl.AtomPred}
    (hp : prog[pc]? = some (.atom pred)) (hs : EpsStep prog inputLen pos pc v) : False := by
  cases hs <;> simp_all

private theorem epsClosureGo_full {prog : Array Impl.Inst} {inputLen pos : Nat}
    (hwf : ProgWf prog) (seeds : Array (Nat × Nat))
    (hsort : SortedSeeds seeds)
    (hseedsLt : ∀ (i pc s : Nat), seeds[i]? = some (pc, s) → pc < prog.size)
    (seedIdx curStart : Nat) (stack : Array Nat) (visited : Array Bool)
    (out : Array (Nat × Nat)) (best : Option (Nat × Nat)) (fuel : Nat)
    (rank : Nat → Nat)
    (hfuel : 2 * (seeds.size - seedIdx) + stack.size + 2 * countFalse visited < fuel)
    (hvisSz : visited.size = prog.size)
    (hstLt : ∀ x ∈ stack.toList, x < prog.size)
    (hstSeed : stack.size > 0 → ∃ k pc0, k < seeds.size ∧ seeds[k]? = some (pc0, curStart) ∧
      ∀ x ∈ stack.toList, EpsReach prog inputLen pos pc0 x)
    (hstOrd : stack.size > 0 → ∀ (k : Nat) (p : Nat × Nat), seedIdx ≤ k → seeds[k]? = some p → curStart ≤ p.2)
    (houtSort : SortedSeeds out)
    (houtCur : stack.size > 0 → ∀ (i : Nat) (p : Nat × Nat), out[i]? = some p → p.2 ≤ curStart)
    (houtSeed : ∀ (i : Nat) (p : Nat × Nat) (k : Nat) (q : Nat × Nat), out[i]? = some p → seedIdx ≤ k → seeds[k]? = some q → p.2 ≤ q.2)
    (houtSound : ∀ (i pc s : Nat), out[i]? = some (pc, s) →
      ∃ k pc0 pred, k < seeds.size ∧ seeds[k]? = some (pc0, s) ∧
        EpsReach prog inputLen pos pc0 pc ∧ prog[pc]? = some (.atom pred))
    (hrankCur : ∀ (pc : Nat), visited[pc]? = some true → stack.size > 0 → rank pc ≤ curStart)
    (hrankSeed : ∀ (pc k : Nat) (p : Nat × Nat), visited[pc]? = some true → seedIdx ≤ k → seeds[k]? = some p → rank pc ≤ p.2)
    (hrankStep : ∀ pc pc', visited[pc]? = some true → EpsStep prog inputLen pos pc pc' →
      (visited[pc']? = some true ∧ rank pc' ≤ rank pc) ∨ (pc' ∈ stack.toList ∧ rank pc = curStart))
    (hrankAtom : ∀ pc pred, visited[pc]? = some true → prog[pc]? = some (.atom pred) →
      ∃ s', (pc, s') ∈ out.toList ∧ s' ≤ rank pc)
    (hrankAcc : ∀ pc, visited[pc]? = some true → prog[pc]? = some .accept →
      OptBetterOrEq best (rank pc, pos))
    (hseedDone : ∀ k pc0 s0, k < seedIdx → seeds[k]? = some (pc0, s0) →
      (visited[pc0]? = some true ∧ rank pc0 ≤ s0) ∨ (pc0 ∈ stack.toList ∧ curStart ≤ s0)) :
    let res := Impl.epsClosureGo prog inputLen pos seeds seedIdx curStart stack visited out best fuel
    SortedSeeds res.1 ∧
    (∀ (i pc s : Nat), res.1[i]? = some (pc, s) →
      ∃ k pc0 pred, k < seeds.size ∧ seeds[k]? = some (pc0, s) ∧
        EpsReach prog inputLen pos pc0 pc ∧ prog[pc]? = some (.atom pred)) ∧
    (∀ p, OptBetterOrEq best p → OptBetterOrEq res.2 p) ∧
    (∀ bs be, res.2 = some (bs, be) → best = some (bs, be) ∨
      (be = pos ∧ ∃ k pc0, k < seeds.size ∧ seeds[k]? = some (pc0, bs) ∧
        EpsReach prog inputLen pos pc0 (prog.size - 1))) ∧
    (∀ (k pc0 s0 pc : Nat), seeds[k]? = some (pc0, s0) → EpsReach prog inputLen pos pc0 pc →
      (∃ b, res.2 = some b ∧ b.1 < s0) ∨
      ((∀ pred, prog[pc]? = some (.atom pred) → ∃ s', (pc, s') ∈ res.1.toList ∧ s' ≤ s0) ∧
       (prog[pc]? = some .accept → OptBetterOrEq res.2 (s0, pos)))) := by
  induction fuel generalizing seedIdx curStart stack visited out best rank with
  | zero => omega
  | succ f ih =>
    unfold Impl.epsClosureGo
    split
    · next hst =>
      let pc := stack[stack.size - 1]
      have hpcMem : pc ∈ stack.toList := List.getElem_mem (by simpa using Nat.sub_lt hst Nat.zero_lt_one)
      have hpcLt : pc < prog.size := hstLt pc hpcMem
      have hpcVlt : pc < visited.size := hvisSz ▸ hpcLt
      have hpopMem : ∀ x, x ∈ stack.pop.toList → x ∈ stack.toList := fun x hx =>
        (mem_pop_iff hst).mpr (Or.inl hx)
      rcases hstSeed hst with ⟨sk, spc0, hskLt, hskEq, hskReach⟩
      have hpcReach : EpsReach prog inputLen pos spc0 pc := hskReach pc hpcMem
      cases hvis : visited[stack[stack.size - 1]]? with
      | none => exact absurd (getElem?_none_ge hvis) (Nat.not_le_of_lt hpcVlt)
      | some b =>
        cases b with
        | true =>
          simp only [hvis]
          refine ih seedIdx curStart stack.pop visited out best rank
            (by simp only [Array.size_pop]; omega) hvisSz
            (fun x hx => hstLt x (hpopMem x hx))
            (fun _ => ⟨sk, spc0, hskLt, hskEq, fun x hx => hskReach x (hpopMem x hx)⟩)
            (fun _ => hstOrd hst) houtSort (fun _ => houtCur hst) houtSeed houtSound
            (fun u hu _ => hrankCur u hu hst) hrankSeed ?_ hrankAtom hrankAcc ?_
          · intro u v hu huv
            rcases hrankStep u v hu huv with h1 | ⟨hmem, hrk⟩
            · exact Or.inl h1
            · rcases (mem_pop_iff hst).mp hmem with hpop | hpeq
              · exact Or.inr ⟨hpop, hrk⟩
              · exact Or.inl ⟨hpeq ▸ hvis, hrk ▸ hrankCur v (hpeq ▸ hvis) hst⟩
          · intro k pc0 s0 hk hs0
            rcases hseedDone k pc0 s0 hk hs0 with h1 | ⟨hmem, hle⟩
            · exact Or.inl h1
            · rcases (mem_pop_iff hst).mp hmem with hpop | hpeq
              · exact Or.inr ⟨hpop, hle⟩
              · exact Or.inl ⟨hpeq ▸ hvis, Nat.le_trans (hrankCur pc0 (hpeq ▸ hvis) hst) hle⟩
        | false =>
          let vis' := visited.setIfInBounds pc true
          let rank' : Nat → Nat := fun x => if x = pc then curStart else rank x
          have hcf : countFalse vis' + 1 = countFalse visited := countFalse_set_true hvis
          have hvis'Sz : vis'.size = prog.size := by simp [vis', hvisSz]
          have hgetVis' : ∀ x, vis'[x]? = some true ↔ x = pc ∨ visited[x]? = some true := by
            intro x
            by_cases hxp : x = pc
            · subst hxp; simp [vis', hpcVlt]
            · simp [vis', Array.getElem?_setIfInBounds_ne (Ne.symm hxp), hxp]
          have hneVis : ∀ x, visited[x]? = some true → x ≠ pc := by
            intro x hx hxp; subst hxp; rw [hvis] at hx; cases hx
          have hrc' : ∀ u, vis'[u]? = some true → rank' u ≤ curStart := by
            intro u hu
            rcases (hgetVis' u).mp hu with rfl | hu'
            · simp [rank']
            · simp [rank', hneVis u hu', hrankCur u hu' hst]
          have hrs' : ∀ u k p, vis'[u]? = some true → seedIdx ≤ k → seeds[k]? = some p → rank' u ≤ p.2 := by
            intro u k p hu hk hp
            exact Nat.le_trans (hrc' u hu) (hstOrd hst k p hk hp)
          have hsd' : ∀ (st' : Array Nat), (∀ x ∈ stack.pop.toList, x ∈ st'.toList) →
              ∀ k pc0 s0, k < seedIdx → seeds[k]? = some (pc0, s0) →
                (vis'[pc0]? = some true ∧ rank' pc0 ≤ s0) ∨ (pc0 ∈ st'.toList ∧ curStart ≤ s0) := by
            intro st' hsub k pc0 s0 hk hs0
            rcases hseedDone k pc0 s0 hk hs0 with ⟨hv, hr⟩ | ⟨hmem, hle⟩
            · exact Or.inl ⟨(hgetVis' pc0).mpr (Or.inr hv), by simp [rank', hneVis pc0 hv, hr]⟩
            · rcases (mem_pop_iff hst).mp hmem with hpop | hpeq
              · exact Or.inr ⟨hsub pc0 hpop, hle⟩
              · exact Or.inl ⟨(hgetVis' pc0).mpr (Or.inl hpeq), by simpa [rank', pc, hpeq] using hle⟩
          have hstepBase : ∀ (st' : Array Nat) (out' : Array (Nat × Nat)) (best' : Option (Nat × Nat)),
              st'.size ≤ stack.size + 1 →
              (∀ x ∈ stack.pop.toList, x ∈ st'.toList) →
              (∀ x ∈ st'.toList, x ∈ stack.pop.toList ∨ EpsStep prog inputLen pos pc x) →
              (∀ v, EpsStep prog inputLen pos pc v → v ∈ st'.toList) →
              SortedSeeds out' →
              (∀ (i : Nat) (p : Nat × Nat), out'[i]? = some p → p.2 ≤ curStart) →
              (∀ (i pc1 s1 : Nat), out'[i]? = some (pc1, s1) →
                ∃ k pc0 pred, k < seeds.size ∧ seeds[k]? = some (pc0, s1) ∧
                  EpsReach prog inputLen pos pc0 pc1 ∧ prog[pc1]? = some (.atom pred)) →
              (∀ x ∈ out.toList, x ∈ out'.toList) →
              (∀ pred, prog[pc]? = some (.atom pred) → (pc, curStart) ∈ out'.toList) →
              (∀ p, OptBetterOrEq best p → OptBetterOrEq best' p) →
              (∀ bs be, best' = some (bs, be) → best = some (bs, be) ∨
                (bs = curStart ∧ be = pos ∧ prog[pc]? = some .accept)) →
              (prog[pc]? = some .accept → OptBetterOrEq best' (curStart, pos)) →
              let res := Impl.epsClosureGo prog inputLen pos seeds seedIdx curStart st' vis' out' best' f
              SortedSeeds res.1 ∧
              (∀ (i pc1 s1 : Nat), res.1[i]? = some (pc1, s1) →
                ∃ k pc0 pred, k < seeds.size ∧ seeds[k]? = some (pc0, s1) ∧
                  EpsReach prog inputLen pos pc0 pc1 ∧ prog[pc1]? = some (.atom pred)) ∧
              (∀ p, OptBetterOrEq best p → OptBetterOrEq res.2 p) ∧
              (∀ bs be, res.2 = some (bs, be) → best = some (bs, be) ∨
                (be = pos ∧ ∃ k pc0, k < seeds.size ∧ seeds[k]? = some (pc0, bs) ∧
                  EpsReach prog inputLen pos pc0 (prog.size - 1))) ∧
              (∀ (k pc0 s0 pc1 : Nat), seeds[k]? = some (pc0, s0) → EpsReach prog inputLen pos pc0 pc1 →
                (∃ b, res.2 = some b ∧ b.1 < s0) ∨
                ((∀ pred, prog[pc1]? = some (.atom pred) → ∃ s', (pc1, s') ∈ res.1.toList ∧ s' ≤ s0) ∧
                 (prog[pc1]? = some .accept → OptBetterOrEq res.2 (s0, pos)))) := by
            intro st' out' best' hstSz hpopSub hstIn hsucc hso' hoc' hos' hoo' hpa' hbm' hbs' hpacc'
            have hres := ih seedIdx curStart st' vis' out' best' rank'
              (by omega) hvis'Sz
              (fun x hx => by
                rcases hstIn x hx with hp1 | hs1
                · exact hstLt x (hpopMem x hp1)
                · exact epsStep_lt hwf hpcLt hs1)
              (fun _ => ⟨sk, spc0, hskLt, hskEq, fun x hx => by
                rcases hstIn x hx with hp1 | hs1
                · exact hskReach x (hpopMem x hp1)
                · exact epsReach_trans hpcReach (.step hs1 (.refl x))⟩)
              (fun _ => hstOrd hst) hso' (fun _ => hoc')
              (fun i p k q hp hk hq => Nat.le_trans (hoc' i p hp) (hstOrd hst k q hk hq))
              hos' (fun u hu _ => hrc' u hu) hrs'
              (fun u v hu huv => by
                rcases (hgetVis' u).mp hu with rfl | hu'
                · exact Or.inr ⟨hsucc v huv, by simp [rank']⟩
                · have hne := hneVis u hu'
                  rcases hrankStep u v hu' huv with ⟨hv, hr⟩ | ⟨hmem, hrk⟩
                  · exact Or.inl ⟨(hgetVis' v).mpr (Or.inr hv), by simp [rank', hne, hneVis v hv, hr]⟩
                  · rcases (mem_pop_iff hst).mp hmem with hpop | hveq
                    · exact Or.inr ⟨hpopSub v hpop, by simp [rank', hne, hrk]⟩
                    · exact Or.inl ⟨(hgetVis' v).mpr (Or.inl hveq), by simp [rank', pc, hveq, hne, hrk]⟩)
              (fun u pred hu hpu => by
                rcases (hgetVis' u).mp hu with rfl | hu'
                · exact ⟨curStart, hpa' pred hpu, by simp [rank']⟩
                · rcases hrankAtom u pred hu' hpu with ⟨s', hm', hle'⟩
                  exact ⟨s', hoo' _ hm', by simp [rank', hneVis u hu', hle']⟩)
              (fun u hu hpu => by
                rcases (hgetVis' u).mp hu with rfl | hu'
                · simpa [rank'] using hpacc' hpu
                · simpa [rank', hneVis u hu'] using hbm' _ (hrankAcc u hu' hpu))
              (hsd' st' hpopSub)
            refine ⟨hres.1, hres.2.1, fun p hp => hres.2.2.1 p (hbm' p hp), fun bs be hb => ?_, hres.2.2.2.2⟩
            rcases hres.2.2.2.1 bs be hb with hb' | hnew
            · rcases hbs' bs be hb' with hb0 | ⟨rfl, rfl, hpacc⟩
              · exact Or.inl hb0
              · have he : pc = prog.size - 1 := by
                  by_cases hne : pc = prog.size - 1
                  · exact hne
                  · have hbd := hwf.2.2 pc (Nat.zero_le _) (by omega)
                    simp [hpacc] at hbd
                exact Or.inr ⟨rfl, sk, spc0, hskLt, hskEq, he ▸ hpcReach⟩
            · exact Or.inr hnew
          simp only [hvis]
          have houtCur0 : ∀ (i : Nat) (p : Nat × Nat), out[i]? = some p → p.2 ≤ curStart := houtCur hst
          cases hinst : prog[stack[stack.size - 1]]? with
          | none =>
            exact hstepBase stack.pop out best (by simp; omega) (fun _ h => h) (fun _ h => Or.inl h)
              (fun _ hs => False.elim (epsStep_none hinst hs))
              houtSort houtCur0 houtSound (fun _ h => h) (fun _ h => by rw [hinst] at h; cases h)
              (fun _ h => h) (fun _ _ h => Or.inl h) (fun h => by rw [hinst] at h; cases h)
          | some inst =>
            cases inst with
            | jmp o =>
              exact hstepBase (stack.pop.push o) out best (by simp only [Array.size_push, Array.size_pop]; omega)
                (fun x hx => by simp only [Array.toList_push, List.mem_append, List.mem_singleton]; exact Or.inl hx)
                (fun x hx => by simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx; rcases hx with h | rfl; exact Or.inl h; exact Or.inr (.jmp hinst))
                (fun v hs => by rw [epsStep_jmp hinst hs]; simp only [Array.toList_push, List.mem_append, List.mem_singleton]; exact Or.inr trivial)
                houtSort houtCur0 houtSound (fun _ h => h) (fun _ h => by rw [hinst] at h; cases h)
                (fun _ h => h) (fun _ _ h => Or.inl h) (fun h => by rw [hinst] at h; cases h)
            | split o1 o2 =>
              exact hstepBase ((stack.pop.push o2).push o1) out best (by simp only [Array.size_push, Array.size_pop]; omega)
                (fun x hx => by simp only [Array.toList_push, List.mem_append, List.mem_singleton]; exact Or.inl (Or.inl hx))
                (fun x hx => by
                  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                  rcases hx with (h | rfl) | rfl
                  · exact Or.inl h
                  · exact Or.inr (.split2 hinst)
                  · exact Or.inr (.split1 hinst))
                (fun v hs => by
                  simp only [Array.toList_push, List.mem_append, List.mem_singleton]
                  rcases epsStep_split hinst hs with rfl | rfl
                  · exact Or.inr rfl
                  · exact Or.inl (Or.inr rfl))
                houtSort houtCur0 houtSound (fun _ h => h) (fun _ h => by rw [hinst] at h; cases h)
                (fun _ h => h) (fun _ _ h => Or.inl h) (fun h => by rw [hinst] at h; cases h)
            | assertStart =>
              by_cases hp0 : pos == 0
              · have hp0' : pos = 0 := beq_iff_eq.mp hp0
                simp only [hp0, ite_true]
                exact hstepBase (stack.pop.push (pc + 1)) out best (by simp only [Array.size_push, Array.size_pop]; omega)
                  (fun x hx => by simp only [Array.toList_push, List.mem_append, List.mem_singleton]; exact Or.inl hx)
                  (fun x hx => by simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx; rcases hx with h | rfl; exact Or.inl h; exact Or.inr (.assertStart hinst hp0'))
                  (fun v hs => by rw [(epsStep_assertStart hinst hs).2]; simp only [Array.toList_push, List.mem_append, List.mem_singleton]; exact Or.inr rfl)
                  houtSort houtCur0 houtSound (fun _ h => h) (fun _ h => by rw [hinst] at h; cases h)
                  (fun _ h => h) (fun _ _ h => Or.inl h) (fun h => by rw [hinst] at h; cases h)
              · simp only [hp0, Bool.false_eq_true, ite_false]
                exact hstepBase stack.pop out best (by simp only [Array.size_pop]; omega) (fun _ h => h) (fun _ h => Or.inl h)
                  (fun _ hs => absurd (beq_iff_eq.mpr (epsStep_assertStart hinst hs).1) hp0)
                  houtSort houtCur0 houtSound (fun _ h => h) (fun _ h => by rw [hinst] at h; cases h)
                  (fun _ h => h) (fun _ _ h => Or.inl h) (fun h => by rw [hinst] at h; cases h)
            | assertEnd =>
              by_cases hpe : pos == inputLen
              · have hpe' : pos = inputLen := beq_iff_eq.mp hpe
                simp only [hpe, ite_true]
                exact hstepBase (stack.pop.push (pc + 1)) out best (by simp only [Array.size_push, Array.size_pop]; omega)
                  (fun x hx => by simp only [Array.toList_push, List.mem_append, List.mem_singleton]; exact Or.inl hx)
                  (fun x hx => by simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx; rcases hx with h | rfl; exact Or.inl h; exact Or.inr (.assertEnd hinst hpe'))
                  (fun v hs => by rw [(epsStep_assertEnd hinst hs).2]; simp only [Array.toList_push, List.mem_append, List.mem_singleton]; exact Or.inr rfl)
                  houtSort houtCur0 houtSound (fun _ h => h) (fun _ h => by rw [hinst] at h; cases h)
                  (fun _ h => h) (fun _ _ h => Or.inl h) (fun h => by rw [hinst] at h; cases h)
              · simp only [hpe, Bool.false_eq_true, ite_false]
                exact hstepBase stack.pop out best (by simp; omega) (fun _ h => h) (fun _ h => Or.inl h)
                  (fun _ hs => absurd (beq_iff_eq.mpr (epsStep_assertEnd hinst hs).1) hpe)
                  houtSort houtCur0 houtSound (fun _ h => h) (fun _ h => by rw [hinst] at h; cases h)
                  (fun _ h => h) (fun _ _ h => Or.inl h) (fun h => by rw [hinst] at h; cases h)
            | accept =>
              exact hstepBase stack.pop out (Impl.updateBest best curStart pos) (by simp; omega)
                (fun _ h => h) (fun _ h => Or.inl h) (fun _ hs => False.elim (epsStep_accept hinst hs))
                houtSort houtCur0 houtSound (fun _ h => h) (fun _ h => by rw [hinst] at h; cases h)
                (fun _ h => updateBest_mono curStart pos h)
                (fun bs be h => by
                  unfold Impl.updateBest at h
                  cases best with
                  | none =>
                    injection h with hp; injection hp with h1 h2; subst h1 h2
                    exact Or.inr ⟨rfl, rfl, hinst⟩
                  | some b =>
                    dsimp only at h
                    split at h
                    · injection h with hp; injection hp with h1 h2; subst h1 h2
                      exact Or.inr ⟨rfl, rfl, hinst⟩
                    · exact Or.inl h)
                (fun _ => updateBest_self best curStart pos)
            | atom pred =>
              exact hstepBase stack.pop (out.push (pc, curStart)) best (by simp; omega)
                (fun _ h => h) (fun _ h => Or.inl h) (fun _ hs => False.elim (epsStep_atom hinst hs))
                (sortedSeeds_push houtSort houtCur0)
                (fun i p hp => by
                  rcases getElem?_push_inv hp with h0 | rfl
                  · exact houtCur0 i p h0
                  · exact Nat.le_refl _)
                (fun i pc1 s1 hp => by
                  rcases getElem?_push_inv hp with h0 | he
                  · exact houtSound i pc1 s1 h0
                  · injection he with h1 h2; subst h1 h2
                    exact ⟨sk, spc0, pred, hskLt, hskEq, hpcReach, hinst⟩)
                (fun x hx => by simp [hx]) (fun _ _ => by simp)
                (fun _ h => h) (fun _ _ h => Or.inl h) (fun h => by rw [hinst] at h; cases h)
    · next hnot =>
      have hst0 : stack.size = 0 := Nat.eq_zero_of_not_pos hnot
      have hstNil : stack.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hst0)
      have hclosed : ∀ u v, visited[u]? = some true → EpsReach prog inputLen pos u v →
          visited[v]? = some true ∧ rank v ≤ rank u := by
        intro u v hu hreach
        induction hreach with
        | refl _ => exact ⟨hu, Nat.le_refl _⟩
        | step hs _ ihr =>
          rcases hrankStep _ _ hu hs with ⟨hv, hle⟩ | ⟨hm, _⟩
          · rcases ihr hv with ⟨hw, hle2⟩
            exact ⟨hw, Nat.le_trans hle2 hle⟩
          · rw [hstNil] at hm; cases hm
      have hdoneFinish : ∀ k pc0 s0 pc, k < seedIdx → seeds[k]? = some (pc0, s0) →
          EpsReach prog inputLen pos pc0 pc →
          (∀ pred, prog[pc]? = some (.atom pred) → ∃ s', (pc, s') ∈ out.toList ∧ s' ≤ s0) ∧
          (prog[pc]? = some .accept → OptBetterOrEq best (s0, pos)) := by
        intro k pc0 s0 pc hk hs0 hreach
        rcases hseedDone k pc0 s0 hk hs0 with ⟨hv0, hr0⟩ | ⟨hm0, _⟩
        · rcases hclosed pc0 pc hv0 hreach with ⟨hv, hr⟩
          refine ⟨fun pred hp => ?_, fun hp => ?_⟩
          · rcases hrankAtom pc pred hv hp with ⟨s', hm, hle⟩
            exact ⟨s', hm, Nat.le_trans hle (Nat.le_trans hr hr0)⟩
          · rcases hrankAcc pc hv hp with ⟨b, hb, hbe⟩
            exact ⟨b, hb, betterOrEq_trans hbe (by unfold BetterOrEq; omega)⟩
        · rw [hstNil] at hm0; cases hm0
      cases hs : seeds[seedIdx]? with
      | none =>
        have hge : seeds.size ≤ seedIdx := getElem?_none_ge hs
        exact ⟨houtSort, houtSound, fun _ h => h, fun _ _ h => Or.inl h,
          fun k pc0 s0 pc hs0 hr => Or.inr (hdoneFinish k pc0 s0 pc (Nat.lt_of_lt_of_le (getElem?_some_lt hs0) hge) hs0 hr)⟩
      | some pair =>
        rcases pair with ⟨pc, s⟩
        have hlt : seedIdx < seeds.size := getElem?_some_lt hs
        dsimp only
        have hskipCase : (match best with | some (bs, _) => decide (s > bs) | none => false) = true →
            SortedSeeds out ∧
            (∀ (i pc1 s1 : Nat), out[i]? = some (pc1, s1) →
              ∃ k pc0 pred, k < seeds.size ∧ seeds[k]? = some (pc0, s1) ∧
                EpsReach prog inputLen pos pc0 pc1 ∧ prog[pc1]? = some (.atom pred)) ∧
            (∀ p, OptBetterOrEq best p → OptBetterOrEq best p) ∧
            (∀ bs be, best = some (bs, be) → best = some (bs, be) ∨
              (be = pos ∧ ∃ k pc0, k < seeds.size ∧ seeds[k]? = some (pc0, bs) ∧
                EpsReach prog inputLen pos pc0 (prog.size - 1))) ∧
            (∀ (k pc0 s0 pc1 : Nat), seeds[k]? = some (pc0, s0) → EpsReach prog inputLen pos pc0 pc1 →
              (∃ b, best = some b ∧ b.1 < s0) ∨
              ((∀ pred, prog[pc1]? = some (.atom pred) → ∃ s', (pc1, s') ∈ out.toList ∧ s' ≤ s0) ∧
               (prog[pc1]? = some .accept → OptBetterOrEq best (s0, pos)))) := by
          intro hsk
          refine ⟨houtSort, houtSound, fun _ h => h, fun _ _ h => Or.inl h, fun k pc0 s0 pc1 hs0 hr => ?_⟩
          by_cases hk : k < seedIdx
          · exact Or.inr (hdoneFinish k pc0 s0 pc1 hk hs0 hr)
          · cases best with
            | none => cases hsk
            | some b =>
              rcases b with ⟨bs, be⟩
              have hgt : bs < s := of_decide_eq_true hsk
              have hsle : s ≤ s0 := by
                by_cases he : seedIdx = k
                · subst he; rw [hs] at hs0; injection hs0 with hpe; injection hpe with _ hse; omega
                · exact hsort seedIdx k (by omega) (pc, s) (pc0, s0) hs hs0
              exact Or.inl ⟨(bs, be), rfl, Nat.lt_of_lt_of_le hgt hsle⟩
        have hfuel' : 2 * (seeds.size - (seedIdx + 1)) + (stack.push pc).size + 2 * countFalse visited < f := by
          have aux : ∀ a b c d : Nat, d < a → 2 * (a - d) + 0 + c < b + 1 → 2 * (a - (d + 1)) + 1 + c < b := by omega
          rw [Array.size_push, hst0]
          exact aux seeds.size f (2 * countFalse visited) seedIdx hlt (hst0 ▸ hfuel)
        have hcont := ih (seedIdx + 1) s (stack.push pc) visited out best rank hfuel' hvisSz
          (fun x hx => by simp only [Array.toList_push, hstNil, List.nil_append, List.mem_singleton] at hx; subst hx; exact hseedsLt seedIdx x s hs)
          (fun _ => ⟨seedIdx, pc, hlt, hs, fun x hx => by simp only [Array.toList_push, hstNil, List.nil_append, List.mem_singleton] at hx; subst hx; exact .refl x⟩)
          (fun _ k p hk hp => hsort seedIdx k (by omega) (pc, s) p hs hp)
          houtSort (fun _ i p hp => houtSeed i p seedIdx (pc, s) hp (Nat.le_refl _) hs)
          (fun i p k q hp hk hq => houtSeed i p k q hp (by omega) hq) houtSound
          (fun u hu _ => hrankSeed u seedIdx (pc, s) hu (Nat.le_refl _) hs)
          (fun u k p hu hk hp => hrankSeed u k p hu (by omega) hp)
          (fun u v hu huv => by
            rcases hrankStep u v hu huv with h1 | ⟨hm, _⟩
            · exact Or.inl h1
            · rw [hstNil] at hm; cases hm)
          hrankAtom hrankAcc
          (fun k pc0 s0 hk hs0 => by
            by_cases hk' : k < seedIdx
            · rcases hseedDone k pc0 s0 hk' hs0 with h1 | ⟨hm, _⟩
              · exact Or.inl h1
              · rw [hstNil] at hm; cases hm
            · have he : k = seedIdx := by omega
              subst he; rw [hs] at hs0; injection hs0 with hpe; injection hpe with h1 h2; subst h1 h2
              exact Or.inr ⟨by simp only [Array.toList_push, List.mem_append, List.mem_singleton]; exact Or.inr trivial, Nat.le_refl _⟩)
        cases best with
        | none =>
          dsimp only at hcont ⊢
          exact hcont
        | some b =>
          rcases b with ⟨bs, be⟩
          by_cases hgt : s > bs
          · have hsk : (match some (bs, be) with | some (bs, _) => decide (s > bs) | none => false) = true := decide_eq_true hgt
            simpa only [hgt, decide_true, ite_true] using hskipCase hsk
          · simpa only [hgt, decide_false, Bool.false_eq_true, ite_false] using hcont

private theorem epsClosure_full {prog : Array Impl.Inst} {inputLen pos : Nat}
    (hwf : ProgWf prog) (seeds : Array (Nat × Nat))
    (hsort : SortedSeeds seeds)
    (hseedsLt : ∀ (i pc s : Nat), seeds[i]? = some (pc, s) → pc < prog.size)
    (best : Option (Nat × Nat)) :
    let res := Impl.epsClosure prog inputLen pos seeds best
    SortedSeeds res.1 ∧
    (∀ (i pc s : Nat), res.1[i]? = some (pc, s) →
      ∃ k pc0 pred, k < seeds.size ∧ seeds[k]? = some (pc0, s) ∧
        EpsReach prog inputLen pos pc0 pc ∧ prog[pc]? = some (.atom pred)) ∧
    (∀ p, OptBetterOrEq best p → OptBetterOrEq res.2 p) ∧
    (∀ bs be, res.2 = some (bs, be) → best = some (bs, be) ∨
      (be = pos ∧ ∃ k pc0, k < seeds.size ∧ seeds[k]? = some (pc0, bs) ∧
        EpsReach prog inputLen pos pc0 (prog.size - 1))) ∧
    (∀ (k pc0 s0 pc : Nat), seeds[k]? = some (pc0, s0) → EpsReach prog inputLen pos pc0 pc →
      (∃ b, res.2 = some b ∧ b.1 < s0) ∨
      ((∀ pred, prog[pc]? = some (.atom pred) → ∃ s', (pc, s') ∈ res.1.toList ∧ s' ≤ s0) ∧
       (prog[pc]? = some .accept → OptBetterOrEq res.2 (s0, pos)))) := by
  unfold Impl.epsClosure
  exact epsClosureGo_full hwf seeds hsort hseedsLt 0 0 #[] (Array.replicate prog.size false)
    #[] best (2 * seeds.size + 2 * prog.size + 1) (fun _ => 0)
    (by simp [countFalse_replicate]) (by simp)
    (fun _ h => by simp at h) (fun h => by simp at h) (fun h => by simp at h)
    (fun _ _ _ _ _ hp => by simp at hp) (fun h => by simp at h)
    (fun _ _ _ _ hp => by simp at hp) (fun _ _ _ hp => by simp at hp)
    (fun pc hv => by simp [Array.getElem?_replicate] at hv)
    (fun pc _ _ hv => by simp [Array.getElem?_replicate] at hv)
    (fun pc _ hv => by simp [Array.getElem?_replicate] at hv)
    (fun pc _ hv => by simp [Array.getElem?_replicate] at hv)
    (fun pc hv => by simp [Array.getElem?_replicate] at hv)
    (fun _ _ _ hk => by omega)

private theorem stepCharsGo_full (prog : Array Impl.Inst) (c : Char) (maxStart? : Option Nat)
    (states : Array (Nat × Nat)) (hsort : SortedSeeds states)
    (i : Nat) (acc : Array (Nat × Nat)) (fuel : Nat) (hfuel : i + fuel = states.size)
    (haccSort : SortedSeeds acc)
    (haccOrd : ∀ (j : Nat) (p : Nat × Nat) (k : Nat) (q : Nat × Nat), acc[j]? = some p → i ≤ k → states[k]? = some q → p.2 ≤ q.2)
    (haccSound : ∀ (j pc s : Nat), acc[j]? = some (pc, s) →
      ∃ pc0 pred, (pc0, s) ∈ states.toList ∧ prog[pc0]? = some (.atom pred) ∧
        Impl.matchPred pred c = true ∧ pc = pc0 + 1 ∧
        ∀ ms, maxStart? = some ms → s ≤ ms)
    (haccComp : ∀ k pc0 s0 pred, k < i → states[k]? = some (pc0, s0) →
      prog[pc0]? = some (.atom pred) → Impl.matchPred pred c = true →
      (∃ ms, maxStart? = some ms ∧ ms < s0) ∨ (pc0 + 1, s0) ∈ acc.toList) :
    let res := Impl.stepCharsGo prog c maxStart? states i acc fuel
    SortedSeeds res ∧
    (∀ (j pc s : Nat), res[j]? = some (pc, s) →
      ∃ pc0 pred, (pc0, s) ∈ states.toList ∧ prog[pc0]? = some (.atom pred) ∧
        Impl.matchPred pred c = true ∧ pc = pc0 + 1 ∧
        ∀ ms, maxStart? = some ms → s ≤ ms) ∧
    (∀ pc0 s0 pred, (pc0, s0) ∈ states.toList →
      prog[pc0]? = some (.atom pred) → Impl.matchPred pred c = true →
      (∃ ms, maxStart? = some ms ∧ ms < s0) ∨ (pc0 + 1, s0) ∈ res.toList) := by
  induction fuel generalizing i acc with
  | zero =>
    unfold Impl.stepCharsGo
    refine ⟨haccSort, haccSound, fun pc0 s0 pred hm hp hmp => ?_⟩
    rcases mem_toList_iff_getElem?.mp hm with ⟨k, hk⟩
    exact haccComp k pc0 s0 pred (by have := getElem?_some_lt hk; omega) hk hp hmp
  | succ f ih =>
    have hilt : i < states.size := by omega
    unfold Impl.stepCharsGo
    cases hsi : states[i]? with
    | none => exact absurd (getElem?_none_ge hsi) (Nat.not_le_of_lt hilt)
    | some pair =>
      rcases pair with ⟨pc, s⟩
      dsimp only
      have hkeepGoal : ∀ (k : Bool),
          (match maxStart? with | some ms => decide (s ≤ ms) | none => true) = k →
          let res := if (!k) = true then acc
            else Impl.stepCharsGo prog c maxStart? states (i + 1)
              (match prog[pc]? with
              | some (.atom pred) => if Impl.matchPred pred c then acc.push (pc + 1, s) else acc
              | _ => acc) f
          SortedSeeds res ∧
          (∀ (j pc s : Nat), res[j]? = some (pc, s) →
            ∃ pc0 pred, (pc0, s) ∈ states.toList ∧ prog[pc0]? = some (.atom pred) ∧
              Impl.matchPred pred c = true ∧ pc = pc0 + 1 ∧
              ∀ ms, maxStart? = some ms → s ≤ ms) ∧
          (∀ pc0 s0 pred, (pc0, s0) ∈ states.toList →
            prog[pc0]? = some (.atom pred) → Impl.matchPred pred c = true →
            (∃ ms, maxStart? = some ms ∧ ms < s0) ∨ (pc0 + 1, s0) ∈ res.toList) := by
        intro keep hkeep
        cases keep with
        | true =>
          dsimp only
          have hms : ∀ ms, maxStart? = some ms → s ≤ ms := by
            intro ms hm; subst hm; exact of_decide_eq_true hkeep
          have hstep : ∀ (acc' : Array (Nat × Nat)),
              SortedSeeds acc' →
              (∀ (j : Nat) (p : Nat × Nat), acc'[j]? = some p → p.2 ≤ s) →
              (∀ (j pc1 s1 : Nat), acc'[j]? = some (pc1, s1) →
                ∃ pc0 pred, (pc0, s1) ∈ states.toList ∧ prog[pc0]? = some (.atom pred) ∧
                  Impl.matchPred pred c = true ∧ pc1 = pc0 + 1 ∧
                  ∀ ms, maxStart? = some ms → s1 ≤ ms) →
              (∀ x ∈ acc.toList, x ∈ acc'.toList) →
              (∀ pred, prog[pc]? = some (.atom pred) → Impl.matchPred pred c = true →
                (pc + 1, s) ∈ acc'.toList) →
              let res := Impl.stepCharsGo prog c maxStart? states (i + 1) acc' f
              SortedSeeds res ∧
              (∀ (j pc1 s1 : Nat), res[j]? = some (pc1, s1) →
                ∃ pc0 pred, (pc0, s1) ∈ states.toList ∧ prog[pc0]? = some (.atom pred) ∧
                  Impl.matchPred pred c = true ∧ pc1 = pc0 + 1 ∧
                  ∀ ms, maxStart? = some ms → s1 ≤ ms) ∧
              (∀ pc0 s0 pred, (pc0, s0) ∈ states.toList →
                prog[pc0]? = some (.atom pred) → Impl.matchPred pred c = true →
                (∃ ms, maxStart? = some ms ∧ ms < s0) ∨ (pc0 + 1, s0) ∈ res.toList) := by
            intro acc' hs' ho' hsd' hsub hcur
            exact ih (i + 1) acc' (by omega) hs'
              (fun j p k q hp hk hq => Nat.le_trans (ho' j p hp) (hsort i k (by omega) (pc, s) q hsi hq))
              hsd'
              (fun k pc0 s0 pred hk hsk hp hmp => by
                by_cases hki : k < i
                · rcases haccComp k pc0 s0 pred hki hsk hp hmp with h1 | h2
                  · exact Or.inl h1
                  · exact Or.inr (hsub _ h2)
                · have he : k = i := by omega
                  subst he; rw [hsi] at hsk; injection hsk with hpe; injection hpe with h1 h2; subst h1 h2
                  exact Or.inr (hcur pred hp hmp))
          have ho0 : ∀ (j : Nat) (p : Nat × Nat), acc[j]? = some p → p.2 ≤ s := fun j p hp => haccOrd j p i (pc, s) hp (Nat.le_refl _) hsi
          cases hp : prog[pc]? with
          | none =>
            exact hstep acc haccSort ho0 haccSound (fun _ h => h) (fun _ hp' _ => by rw [hp] at hp'; cases hp')
          | some inst =>
            cases inst with
            | atom pred =>
              by_cases hm : Impl.matchPred pred c = true
              · simp only [hm, ite_true]
                exact hstep (acc.push (pc + 1, s)) (sortedSeeds_push haccSort ho0)
                  (fun j p hj => by rcases getElem?_push_inv hj with h0 | rfl; exact ho0 j p h0; exact Nat.le_refl _)
                  (fun j pc1 s1 hj => by
                    rcases getElem?_push_inv hj with h0 | he
                    · exact haccSound j pc1 s1 h0
                    · injection he with h1 h2; subst h1 h2
                      exact ⟨pc, pred, mem_toList_iff_getElem?.mpr ⟨i, hsi⟩, hp, hm, rfl, hms⟩)
                  (fun x hx => by simp [hx]) (fun _ _ _ => by simp)
              · simp only [hm, Bool.false_eq_true, ite_false]
                exact hstep acc haccSort ho0 haccSound (fun _ h => h) (fun pred' hp' hm' => by
                  rw [hp] at hp'; injection hp' with h1; injection h1 with h2; subst h2; exact absurd hm' hm)
            | assertStart | assertEnd | jmp _ | split _ _ | accept =>
              exact hstep acc haccSort ho0 haccSound (fun _ h => h) (fun _ hp' _ => by rw [hp] at hp'; cases hp')
        | false =>
          dsimp only
          refine ⟨haccSort, haccSound, fun pc0 s0 pred hm hp hmp => ?_⟩
          rcases mem_toList_iff_getElem?.mp hm with ⟨k, hk⟩
          by_cases hki : k < i
          · exact haccComp k pc0 s0 pred hki hk hp hmp
          · cases maxStart? with
            | none => cases hkeep
            | some ms =>
              have hlt : ms < s := Nat.lt_of_not_ge (of_decide_eq_false hkeep)
              have hsle : s ≤ s0 := by
                by_cases he : i = k
                · subst he; rw [hsi] at hk; injection hk with hpe; injection hpe with _ hse; omega
                · exact hsort i k (by omega) (pc, s) (pc0, s0) hsi hk
              exact Or.inl ⟨ms, rfl, Nat.lt_of_lt_of_le hlt hsle⟩
      cases maxStart? <;> exact hkeepGoal _ rfl

private theorem fullMatchLoop_iff {prog : Array Impl.Inst} {input : Array Char}
    (hwf : ProgWf prog) (pos : Nat) (seeds : Array (Nat × Nat)) (fuel : Nat)
    (hpos : pos ≤ input.size) (hfuel : fuel = input.size - pos + 1)
    (hseeds : ∀ (i pc s : Nat), seeds[i]? = some (pc, s) →
      pc < prog.size ∧ s = 0 ∧ CanReach prog input 0 0 pc pos)
    (hcov : ∀ pc, CanReach prog input 0 0 pc pos →
      ∃ pc0, (pc0, 0) ∈ seeds.toList ∧ EpsReach prog input.size pos pc0 pc) :
    Impl.fullMatchLoop prog input pos seeds fuel = true ↔
      CanReach prog input 0 0 (prog.size - 1) input.size := by
  induction fuel generalizing pos seeds with
  | zero => omega
  | succ f ih =>
    unfold Impl.fullMatchLoop
    have hsort : SortedSeeds seeds := fun i j _ p q hp hq => by
      have h1 := (hseeds i p.1 p.2 hp).2.1
      have h2 := (hseeds j q.1 q.2 hq).2.1
      omega
    have heps := epsClosure_full (inputLen := input.size) (pos := pos) hwf seeds hsort (fun i pc s h => (hseeds i pc s h).1) none
    rcases hc : Impl.epsClosure prog input.size pos seeds none with ⟨active, matched?⟩
    rw [hc] at heps
    dsimp only at heps ⊢
    rcases heps with ⟨haSort, haSound, _, hmSound, heComp⟩
    cases hin : input[pos]? with
    | none =>
      have hge := getElem?_none_ge hin
      have hpeq : pos = input.size := by omega
      subst hpeq
      constructor
      · intro hsome
        cases matched? with
        | none => cases hsome
        | some b =>
          rcases b with ⟨bs, be⟩
          rcases hmSound bs be rfl with h0 | ⟨_, k, pc0, _, hsk, hreach⟩
          · cases h0
          · rcases hseeds k pc0 bs hsk with ⟨_, rfl, ⟨n1, r1⟩⟩
            rcases canReach_of_eps hpos hreach with ⟨n2, r2⟩
            exact ⟨n1 + n2, nfaRun_trans r1 r2⟩
      · intro hreach
        rcases hcov (prog.size - 1) hreach with ⟨pc0, hm0, he0⟩
        rcases mem_toList_iff_getElem?.mp hm0 with ⟨k, hk⟩
        rcases heComp k pc0 0 (prog.size - 1) hk he0 with ⟨b, hb, _⟩ | ⟨_, hacc⟩
        · simp [hb]
        · rcases hacc hwf.2.1 with ⟨b, hb, _⟩
          simp [hb]
    | some c =>
      have hlt := getElem?_some_lt hin
      have hst := stepCharsGo_full prog c none active haSort 0 #[] active.size (by simp)
        (fun _ _ _ _ _ hp => by simp at hp) (fun _ _ _ _ hp => by simp at hp)
        (fun _ _ _ hp => by simp at hp) (fun _ _ _ _ hk => by omega)
      change (if active.isEmpty = true then false
        else if (Impl.stepChars prog c none active).isEmpty = true then false
        else Impl.fullMatchLoop prog input (pos + 1) (Impl.stepChars prog c none active) f) = true ↔ _
      have hstepEq : Impl.stepCharsGo prog c none active 0 #[] active.size =
          Impl.stepChars prog c none active := rfl
      rw [hstepEq] at hst
      rcases hst with ⟨_, hsSound, hsComp⟩
      have hcovNext : ∀ pc, CanReach prog input 0 0 pc (pos + 1) →
          ∃ pc0, (pc0, 0) ∈ (Impl.stepChars prog c none active).toList ∧
            EpsReach prog input.size (pos + 1) pc0 pc := by
        intro pc hr
        rcases canReach_split_at (Nat.zero_le pos) (Nat.lt_succ_self pos) hr with
          ⟨ap, pred, c', hr1, hap, hc', hmp, hr2⟩
        rw [hin] at hc'; injection hc' with hce; subst hce
        rcases hcov ap hr1 with ⟨pc1, hm1, he1⟩
        rcases mem_toList_iff_getElem?.mp hm1 with ⟨k, hk⟩
        rcases heComp k pc1 0 ap hk he1 with ⟨_, _, hneg⟩ | ⟨hat, _⟩
        · omega
        · rcases hat pred hap with ⟨s', hms', hs'0⟩
          have hs0 : s' = 0 := by omega
          subst hs0
          rcases hsComp ap 0 pred hms' hap hmp with ⟨_, hm0, _⟩ | hmem
          · cases hm0
          · exact ⟨ap + 1, hmem, (canReach_eq_pos_iff.mp hr2).2⟩
      have hnextSound : ∀ (i pc s : Nat), (Impl.stepChars prog c none active)[i]? = some (pc, s) →
          pc < prog.size ∧ s = 0 ∧ CanReach prog input 0 0 pc (pos + 1) := by
        intro i pc s hi
        rcases hsSound i pc s hi with ⟨ap, pred, hma, hap, hmp, rfl, _⟩
        rcases mem_toList_iff_getElem?.mp hma with ⟨ja, hja⟩
        rcases haSound ja ap s hja with ⟨k, pc0, _, _, hsk, he, _⟩
        rcases hseeds k pc0 s hsk with ⟨_, rfl, ⟨n1, r1⟩⟩
        rcases canReach_of_eps hpos he with ⟨n2, r2⟩
        have hapLt : ap + 1 < prog.size := by
          have h1 := getElem?_some_lt hap
          by_cases hlast : ap = prog.size - 1
          · subst hlast; rw [hwf.2.1] at hap; cases hap
          · have hbd := hwf.2.2 ap (Nat.zero_le _) (by omega)
            rw [hap] at hbd; omega
        exact ⟨hapLt, rfl, n1 + n2 + 1, nfaRun_trans (nfaRun_trans r1 r2)
          (.char hap hin hmp (.refl (ap + 1) (pos + 1) hlt))⟩
      have hnoReachOfEmpty : (Impl.stepChars prog c none active).isEmpty = true →
          ¬ CanReach prog input 0 0 (prog.size - 1) input.size := by
        intro hemp hreach
        rcases canReach_split_at (Nat.zero_le pos) hlt hreach with ⟨ap, pred, c', hr1, hap, hc', hmp, _⟩
        have hstep1 : CanReach prog input 0 0 (ap + 1) (pos + 1) := by
          rcases hr1 with ⟨n1, r1⟩
          exact ⟨n1 + 1, nfaRun_trans r1 (.char hap hc' hmp (.refl (ap + 1) (pos + 1) hlt))⟩
        rcases hcovNext (ap + 1) hstep1 with ⟨pc0, hm0, _⟩
        rcases mem_toList_iff_getElem?.mp hm0 with ⟨k, hk⟩
        have hsz : (Impl.stepChars prog c none active).size = 0 := by simpa [Array.isEmpty] using hemp
        have := getElem?_some_lt hk; omega
      by_cases hae : active.isEmpty = true
      · simp only [hae, ite_true, Bool.false_eq_true, false_iff]
        intro hreach
        rcases canReach_split_at (Nat.zero_le pos) hlt hreach with ⟨ap, pred, c', hr1, hap, hc', hmp, _⟩
        have hstep1 : CanReach prog input 0 0 (ap + 1) (pos + 1) := by
          rcases hr1 with ⟨n1, r1⟩
          exact ⟨n1 + 1, nfaRun_trans r1 (.char hap hc' hmp (.refl (ap + 1) (pos + 1) hlt))⟩
        rcases hcovNext (ap + 1) hstep1 with ⟨pc0, hm0, _⟩
        rcases mem_toList_iff_getElem?.mp hm0 with ⟨k, hk⟩
        rcases hsSound k pc0 0 hk with ⟨ap', _, hma, _⟩
        rcases mem_toList_iff_getElem?.mp hma with ⟨ja, hja⟩
        have hsz : active.size = 0 := by simpa [Array.isEmpty] using hae
        have := getElem?_some_lt hja; omega
      · simp only [hae, Bool.false_eq_true, ite_false]
        by_cases hse : (Impl.stepChars prog c none active).isEmpty = true
        · simp only [hse, ite_true, Bool.false_eq_true, false_iff]
          exact hnoReachOfEmpty hse
        · simp only [hse, Bool.false_eq_true, ite_false]
          exact ih (pos + 1) (Impl.stepChars prog c none active) hlt (by omega) hnextSound hcovNext

private def NfaMatch (prog : Array Impl.Inst) (input : Array Char) (s e : Nat) : Prop :=
  s ≤ e ∧ e ≤ input.size ∧ CanReach prog input 0 s (prog.size - 1) e

private theorem findFirstLoop_full {prog : Array Impl.Inst} {input : Array Char}
    (hwf : ProgWf prog) (fromPos pos : Nat) (seeds : Array (Nat × Nat))
    (best : Option (Nat × Nat)) (fuel : Nat)
    (hfrom : fromPos ≤ pos) (hpos : pos ≤ input.size) (hfuel : fuel = input.size - pos + 1)
    (hsort : SortedSeeds seeds)
    (hseeds : ∀ (i pc s : Nat), seeds[i]? = some (pc, s) →
      pc < prog.size ∧ fromPos ≤ s ∧ s ≤ pos ∧ CanReach prog input 0 s pc pos)
    (hbestWf : ∀ bs be, best = some (bs, be) → fromPos ≤ bs ∧ NfaMatch prog input bs be ∧ be ≤ pos)
    (hbestDone : ∀ s e, fromPos ≤ s → NfaMatch prog input s e → e < pos → OptBetterOrEq best (s, e))
    (hcov : ∀ s pc, fromPos ≤ s → s ≤ pos → CanReach prog input 0 s pc pos →
      (∃ b, best = some b ∧ b.1 < s) ∨
      (∃ pc0 s', s' ≤ s ∧ (pc0, s') ∈ seeds.toList ∧ EpsReach prog input.size pos pc0 pc)) :
    let res := Impl.findFirstLoop prog input pos seeds best fuel
    (∀ bs be, res = some (bs, be) → fromPos ≤ bs ∧ NfaMatch prog input bs be) ∧
    (∀ s e, fromPos ≤ s → NfaMatch prog input s e → OptBetterOrEq res (s, e)) := by
  induction fuel generalizing pos seeds best with
  | zero => omega
  | succ f ih =>
    unfold Impl.findFirstLoop
    have heps := epsClosure_full (inputLen := input.size) (pos := pos) hwf seeds hsort (fun i pc s h => (hseeds i pc s h).1) best
    rcases hc : Impl.epsClosure prog input.size pos seeds best with ⟨active, best'⟩
    rw [hc] at heps
    dsimp only at heps ⊢
    rcases heps with ⟨haSort, haSound, hbMono, hbSound, heComp⟩
    have hbest'Wf : ∀ bs be, best' = some (bs, be) → fromPos ≤ bs ∧ NfaMatch prog input bs be ∧ be ≤ pos := by
      intro bs be hb
      rcases hbSound bs be hb with h0 | ⟨rfl, k, pc0, _, hsk, he⟩
      · exact hbestWf bs be h0
      · rcases hseeds k pc0 bs hsk with ⟨_, hfs, hsle, ⟨n1, r1⟩⟩
        rcases canReach_of_eps hpos he with ⟨n2, r2⟩
        exact ⟨hfs, ⟨hsle, hpos, n1 + n2, nfaRun_trans r1 r2⟩, Nat.le_refl _⟩
    have hltLift : ∀ s, (∃ b, best = some b ∧ b.1 < s) → ∃ b', best' = some b' ∧ b'.1 < s := by
      rintro s ⟨b, hb, hlt⟩
      rcases hbMono b ⟨b, hb, betterOrEq_refl _⟩ with ⟨b', hb', hbe⟩
      exact ⟨b', hb', by unfold BetterOrEq at hbe; omega⟩
    have hbest'Done : ∀ s e, fromPos ≤ s → NfaMatch prog input s e → e ≤ pos → OptBetterOrEq best' (s, e) := by
      intro s e hfs hm he
      by_cases hlt : e < pos
      · exact hbMono (s, e) (hbestDone s e hfs hm hlt)
      · have hpe : e = pos := by omega
        subst hpe
        rcases hcov s (prog.size - 1) hfs hm.1 hm.2.2 with hbeat | ⟨pc0, s', hsle, hm0, he0⟩
        · rcases hltLift s hbeat with ⟨b', hb', hlt'⟩
          exact ⟨b', hb', Or.inl hlt'⟩
        · rcases mem_toList_iff_getElem?.mp hm0 with ⟨k, hk⟩
          rcases heComp k pc0 s' (prog.size - 1) hk he0 with ⟨b', hb', hlt'⟩ | ⟨_, hacc⟩
          · exact ⟨b', hb', Or.inl (Nat.lt_of_lt_of_le hlt' hsle)⟩
          · rcases hacc hwf.2.1 with ⟨b', hb', hbe⟩
            exact ⟨b', hb', betterOrEq_trans hbe (by unfold BetterOrEq; omega)⟩
    cases hin : input[pos]? with
    | none =>
      have hge := getElem?_none_ge hin
      exact ⟨fun bs be hb => ⟨(hbest'Wf bs be hb).1, (hbest'Wf bs be hb).2.1⟩,
        fun s e hfs hm => hbest'Done s e hfs hm (Nat.le_trans hm.2.1 hge)⟩
    | some c =>
      have hlt := getElem?_some_lt hin
      let stepped := Impl.stepChars prog c (best'.map Prod.fst) active
      let nextSeeds := if best'.isNone then stepped.push (0, pos + 1) else stepped
      have hst := stepCharsGo_full prog c (best'.map Prod.fst) active haSort 0 #[] active.size (by simp)
        (fun _ _ _ _ _ hp => by simp at hp) (fun _ _ _ _ hp => by simp at hp)
        (fun _ _ _ hp => by simp at hp) (fun _ _ _ _ hk => by omega)
      change (let res := if nextSeeds.isEmpty = true then best'
        else Impl.findFirstLoop prog input (pos + 1) nextSeeds best' f; _)
      have hstepEq : Impl.stepCharsGo prog c (best'.map Prod.fst) active 0 #[] active.size = stepped := rfl
      rw [hstepEq] at hst
      rcases hst with ⟨hsSort, hsSound, hsComp⟩
      have hstepWf : ∀ (i pc s : Nat), stepped[i]? = some (pc, s) →
          pc < prog.size ∧ fromPos ≤ s ∧ s ≤ pos ∧ CanReach prog input 0 s pc (pos + 1) := by
        intro i pc s hi
        rcases hsSound i pc s hi with ⟨ap, pred, hma, hap, hmp, rfl, _⟩
        rcases mem_toList_iff_getElem?.mp hma with ⟨ja, hja⟩
        rcases haSound ja ap s hja with ⟨k, pc0, _, _, hsk, he, _⟩
        rcases hseeds k pc0 s hsk with ⟨_, hfs, hsle, ⟨n1, r1⟩⟩
        rcases canReach_of_eps hpos he with ⟨n2, r2⟩
        have hapLt : ap + 1 < prog.size := by
          by_cases hlast : ap = prog.size - 1
          · subst hlast; rw [hwf.2.1] at hap; cases hap
          · have hbd := hwf.2.2 ap (Nat.zero_le _) (by have := getElem?_some_lt hap; omega)
            rw [hap] at hbd; omega
        exact ⟨hapLt, hfs, hsle, n1 + n2 + 1, nfaRun_trans (nfaRun_trans r1 r2)
          (.char hap hin hmp (.refl (ap + 1) (pos + 1) hlt))⟩
      have hnextSort : SortedSeeds nextSeeds := by
        dsimp only [nextSeeds]
        cases best'.isNone
        · exact hsSort
        · exact sortedSeeds_push hsSort (fun i p hp => Nat.le_succ_of_le (hstepWf i p.1 p.2 hp).2.2.1)
      have hnextWf : ∀ (i pc s : Nat), nextSeeds[i]? = some (pc, s) →
          pc < prog.size ∧ fromPos ≤ s ∧ s ≤ pos + 1 ∧ CanReach prog input 0 s pc (pos + 1) := by
        intro i pc s hi
        dsimp only [nextSeeds] at hi
        cases hbn : best'.isNone with
        | false =>
          rw [hbn] at hi
          have ⟨h1, h2, h3, h4⟩ := hstepWf i pc s hi
          exact ⟨h1, h2, Nat.le_succ_of_le h3, h4⟩
        | true =>
          rw [hbn] at hi
          rcases getElem?_push_inv hi with h0 | he
          · have ⟨h1, h2, h3, h4⟩ := hstepWf i pc s h0
            exact ⟨h1, h2, Nat.le_succ_of_le h3, h4⟩
          · injection he with h1 h2; subst h1 h2
            exact ⟨hwf.1, by omega, Nat.le_refl _, 0, .refl 0 (pos + 1) hlt⟩
      have hstepSub : ∀ x ∈ stepped.toList, x ∈ nextSeeds.toList := by
        intro x hx
        dsimp only [nextSeeds]
        cases best'.isNone
        · exact hx
        · simp [hx]
      have hnextCov : ∀ s pc, fromPos ≤ s → s ≤ pos + 1 → CanReach prog input 0 s pc (pos + 1) →
          (∃ b, best' = some b ∧ b.1 < s) ∨
          (∃ pc0 s', s' ≤ s ∧ (pc0, s') ∈ nextSeeds.toList ∧ EpsReach prog input.size (pos + 1) pc0 pc) := by
        intro s pc hfs hsle hreach
        by_cases hseq : s = pos + 1
        · subst hseq
          cases hb' : best' with
          | some b =>
            have ⟨_, hm, hble⟩ := hbest'Wf b.1 b.2 hb'
            have h12 := hm.1
            exact Or.inl ⟨b, rfl, by omega⟩
          | none =>
            exact Or.inr ⟨0, pos + 1, Nat.le_refl _, by simp [nextSeeds, hb'],
              (canReach_eq_pos_iff.mp hreach).2⟩
        · rcases canReach_split_at (by omega : s ≤ pos) (Nat.lt_succ_self pos) hreach with
            ⟨ap, pred, c', hr1, hap, hc', hmp, hr2⟩
          rw [hin] at hc'; injection hc' with hce; subst hce
          rcases hcov s ap hfs (by omega) hr1 with hbeat | ⟨pc1, s1, hs1le, hm1, he1⟩
          · exact Or.inl (hltLift s hbeat)
          · rcases mem_toList_iff_getElem?.mp hm1 with ⟨k, hk⟩
            rcases heComp k pc1 s1 ap hk he1 with ⟨b, hb, hblt⟩ | ⟨hat, _⟩
            · exact Or.inl ⟨b, hb, Nat.lt_of_lt_of_le hblt hs1le⟩
            · rcases hat pred hap with ⟨s2, hm2, hs2le⟩
              rcases hsComp ap s2 pred hm2 hap hmp with ⟨ms, hms, hmlt⟩ | hmem
              · cases hb' : best' with
                | none => rw [hb'] at hms; cases hms
                | some b =>
                  rw [hb'] at hms; injection hms with hbe; subst hbe
                  exact Or.inl ⟨b, rfl, by omega⟩
              · exact Or.inr ⟨ap + 1, s2, by omega, hstepSub _ hmem, (canReach_eq_pos_iff.mp hr2).2⟩
      show (let res := if nextSeeds.isEmpty = true then best'
          else Impl.findFirstLoop prog input (pos + 1) nextSeeds best' f
        (∀ bs be, res = some (bs, be) → fromPos ≤ bs ∧ NfaMatch prog input bs be) ∧
        (∀ s e, fromPos ≤ s → NfaMatch prog input s e → OptBetterOrEq res (s, e)))
      dsimp only
      split
      · next hemp =>
        refine ⟨fun bs be hb => ⟨(hbest'Wf bs be hb).1, (hbest'Wf bs be hb).2.1⟩, fun s e hfs hm => ?_⟩
        by_cases hle : e ≤ pos
        · exact hbest'Done s e hfs hm hle
        · have hsz : nextSeeds.size = 0 := by simpa [Array.isEmpty, nextSeeds, stepped] using hemp
          by_cases hsgt : pos < s
          · cases hb' : best' with
            | none => simp [nextSeeds, hb'] at hsz
            | some b =>
              have ⟨_, hmb, hble⟩ := hbest'Wf b.1 b.2 hb'
              have h12 := hmb.1
              exact ⟨b, rfl, Or.inl (by omega)⟩
          · rcases canReach_split_at (by omega) (by omega : pos < e) hm.2.2 with
              ⟨ap, pred, c', hr1, hap, hc', hmp, _⟩
            rcases hr1 with ⟨n1, r1⟩
            have hrp : CanReach prog input 0 s (ap + 1) (pos + 1) :=
              ⟨n1 + 1, nfaRun_trans r1 (.char hap hc' hmp (.refl (ap + 1) (pos + 1) hlt))⟩
            rcases hnextCov s (ap + 1) hfs (by omega) hrp with ⟨b, hb, hblt⟩ | ⟨_, _, _, hm0, _⟩
            · exact ⟨b, hb, Or.inl hblt⟩
            · rcases mem_toList_iff_getElem?.mp hm0 with ⟨k, hk⟩
              have := getElem?_some_lt hk; omega
      · exact ih (pos + 1) nextSeeds best' (by omega) hlt (by omega) hnextSort hnextWf
          (fun bs be hb => have ⟨h1, h2, h3⟩ := hbest'Wf bs be hb; ⟨h1, h2, Nat.le_succ_of_le h3⟩)
          (fun s e hfs hm he => hbest'Done s e hfs hm (Nat.le_of_lt_succ he))
          hnextCov

private theorem compilePattern_sound {pattern : String} {prog : Array Impl.Inst}
    (h : Impl.compilePattern pattern = .ok prog) :
    ProgWf prog ∧
      (∃ se, RegexSyntax .expr pattern.toList se ∧ regexExpandedSize se ≤ maxExpandedNodes) ∧
      ∀ haystack s e,
        CanReach prog haystack.toList.toArray 0 s (prog.size - 1) e ↔
          RegexSpanMatch pattern haystack s e := by
  unfold Impl.compilePattern at h
  let cs := pattern.toList.toArray
  dsimp only at h
  cases hp : Impl.parseLoop cs 0 [] [] [] none (cs.size + 1) with
  | error err => rw [hp] at h; cases h
  | ok res =>
    rcases res with ⟨expr, expandedNodes⟩
    rw [hp] at h
    dsimp only at h
    split at h
    · next hszLe =>
      rcases parseLoop_sound (frames := []) (altsRev := []) (seqRev := []) (lastQuant := none)
        [] [] [] [] (Nat.zero_le _) (by simp) rfl rfl rfl rfl hp with
        ⟨hwfExpr, se, hse, hequiv, hcap⟩
      have hse' : RegexSyntax .expr pattern.toList se := by simpa [cs] using hse
      have hexpLe : regexExpandedSize se ≤ maxExpandedNodes := by
        unfold capSize at hcap; dsimp only at hcap; omega
      rcases compileLoop_sound (tasks := [.emit expr]) (progRev := []) (progLen := 0) (patches := [])
        rfl (fun _ hx => by cases hx) (fun _ hx => by cases hx)
        List.nodup_nil h with ⟨hsz, hacc, _, _, q, hfit, hqfin⟩
      dsimp only [TasksFit] at hqfin
      subst hqfin
      have ⟨_, hbd⟩ := fitsAt_bounds hfit
      refine ⟨⟨hsz, hacc, hbd⟩, ⟨se, hse', hexpLe⟩, fun haystack s e => ?_⟩
      let input := haystack.toList.toArray
      have hmatchIff : CanReach prog input 0 s (prog.size - 1) e ↔ RegexMatch haystack.toList (toSpecExpr expr) s e := by
        constructor
        · rintro ⟨n, hrun⟩
          rcases fitsAt_sound hwfExpr hfit (Or.inr (Nat.le_refl (prog.size - 1))) hrun with ⟨k, n2, _, hm, hrem⟩
          have hke : k = e := by
            cases hrem with
            | refl _ _ _ => rfl
            | eps hs _ => cases hs <;> simp_all
            | char hp' _ _ _ => rw [hacc] at hp'; cases hp'
          subst hke
          simpa [input] using hm
        · intro hm
          exact fitsAt_complete hfit (by simpa [input] using hm)
      rw [hmatchIff]
      constructor
      · intro hm
        exact ⟨se, hse', (hequiv haystack.toList s e).mpr hm⟩
      · rintro ⟨se2, hse2, hm2⟩
        have ⟨_, hEq⟩ := regexSyntax_unique hse' hse2 (Or.inl rfl) (Or.inl rfl) (by simp)
        subst hEq
        exact (hequiv haystack.toList s e).mp hm2
    · cases h

private theorem compilePattern_complete {pattern : String} {e : RegexExpr}
    (hs : RegexSyntax .expr pattern.toList e) (hsz : regexExpandedSize e ≤ maxExpandedNodes) :
    ∃ prog, Impl.compilePattern pattern = .ok prog := by
  unfold Impl.compilePattern
  let cs := pattern.toList.toArray
  have hdrop : cs.toList.drop 0 = pattern.toList ++ [] := by simp [cs]
  rcases parseLoop_complete hs 0 [] [] [] hdrop with ⟨bPre, d, seqRev', lastQuant', hd, hok, hrun⟩
  have hparse : Impl.parseLoop cs 0 [] [] [] none (cs.size + 1) =
      .ok (Impl.foldAltGo (Impl.finishSeq seqRev' lastQuant') bPre) := by
    rw [hrun (cs.size + 1) (by simp [cs]; omega)]
    have hrem : 1 ≤ cs.size + 1 - d := by simp [cs]; omega
    obtain ⟨f1, hf1⟩ := Nat.exists_eq_add_of_le' hrem
    rw [hf1]
    have hnone : cs[0 + pattern.toList.length]? = none :=
      Array.getElem?_eq_none (by simp [cs])
    simp only [Nat.zero_add, List.append_nil] at hnone ⊢
    rw [show Impl.parseLoop cs pattern.toList.length [] bPre seqRev' lastQuant' (f1 + 1) =
        match cs[pattern.toList.length]? with
        | none => .ok (Impl.foldAltGo (Impl.finishSeq seqRev' lastQuant') bPre)
        | some _ => Impl.parseLoop cs pattern.toList.length [] bPre seqRev' lastQuant' (f1 + 1) by
      cases hq : cs[pattern.toList.length]? with
      | none => rw [Impl.parseLoop.eq_def, hq]
      | some _ => rfl]
    rw [hnone]
  dsimp only
  rw [show Impl.parseLoop pattern.toList.toArray 0 [] [] [] none (pattern.toList.toArray.size + 1) =
      .ok (Impl.foldAltGo (Impl.finishSeq seqRev' lastQuant') bPre) from hparse]
  rcases hok with ⟨hinst, hfuel, hcap⟩
  have hle : (Impl.foldAltGo (Impl.finishSeq seqRev' lastQuant') bPre).2 ≤ maxExpandedNodes := by
    rw [hcap]; unfold capSize; omega
  simp only [hle, ite_true]
  exact compileLoop_complete [.emit _] [] 0 [] (8 * maxExpandedNodes + 1)
    (by simp only [tasksInstCost, taskInstCost]; omega)
    (by simp only [tasksFuelCost, taskFuelCost]; omega)

private theorem updateBest_spec (startPos pos s : Nat) (best : Option (Nat × Nat))
    (hs : startPos ≤ s) (hsp : s ≤ pos)
    (hb : ∀ bs be, best = some (bs, be) → startPos ≤ bs ∧ bs ≤ be ∧ be ≤ pos) :
    ∀ bs be, Impl.updateBest best s pos = some (bs, be) → startPos ≤ bs ∧ bs ≤ be ∧ be ≤ pos := by
  intro bs be h
  unfold Impl.updateBest at h
  cases best with
  | none =>
    injection h with hp
    injection hp with h1 h2
    subst h1 h2
    exact ⟨hs, hsp, Nat.le_refl _⟩
  | some p =>
    rcases p with ⟨os, oe⟩
    dsimp only at h
    split at h
    · injection h with hp
      injection hp with h1 h2
      subst h1 h2
      exact ⟨hs, hsp, Nat.le_refl _⟩
    · exact hb bs be h

private theorem epsClosureGo_spec (prog : Array Impl.Inst) (inputLen pos startPos : Nat)
    (seeds : Array (Nat × Nat)) (seedIdx curStart : Nat)
    (stack : Array Nat) (visited : Array Bool) (out : Array (Nat × Nat))
    (best : Option (Nat × Nat)) (fuel : Nat)
    (hseeds : ∀ (i pc s : Nat), seeds[i]? = some (pc, s) → startPos ≤ s ∧ s ≤ pos)
    (hcur : stack.size > 0 → startPos ≤ curStart ∧ curStart ≤ pos)
    (hout : ∀ (i pc s : Nat), out[i]? = some (pc, s) → startPos ≤ s ∧ s ≤ pos)
    (hb : ∀ bs be, best = some (bs, be) → startPos ≤ bs ∧ bs ≤ be ∧ be ≤ pos) :
    let res := Impl.epsClosureGo prog inputLen pos seeds seedIdx curStart stack visited out best fuel
    (∀ (i pc s : Nat), res.1[i]? = some (pc, s) → startPos ≤ s ∧ s ≤ pos) ∧
    (∀ bs be, res.2 = some (bs, be) → startPos ≤ bs ∧ bs ≤ be ∧ be ≤ pos) := by
  induction fuel generalizing seedIdx curStart stack visited out best with
  | zero => exact ⟨hout, hb⟩
  | succ f ih =>
    unfold Impl.epsClosureGo
    split
    · next hst =>
      have hc := hcur hst
      dsimp only
      cases visited[stack[stack.size - 1]]? with
      | none => exact ih seedIdx curStart _ _ out best (fun _ => hc) hout hb
      | some b =>
        cases b with
        | true => exact ih seedIdx curStart _ _ out best (fun _ => hc) hout hb
        | false =>
          dsimp only
          cases prog[stack[stack.size - 1]]? with
          | none => exact ih seedIdx curStart _ _ out best (fun _ => hc) hout hb
          | some inst =>
            cases inst with
            | jmp _ => exact ih seedIdx curStart _ _ out best (fun _ => hc) hout hb
            | split _ _ => exact ih seedIdx curStart _ _ out best (fun _ => hc) hout hb
            | assertStart => exact ih seedIdx curStart _ _ out best (fun _ => hc) hout hb
            | assertEnd => exact ih seedIdx curStart _ _ out best (fun _ => hc) hout hb
            | accept =>
              exact ih seedIdx curStart _ _ out _ (fun _ => hc) hout
                (updateBest_spec startPos pos curStart best hc.1 hc.2 hb)
            | atom _ =>
              refine ih seedIdx curStart _ _ _ best (fun _ => hc) ?_ hb
              intro i pc s hi
              rcases getElem?_push_inv hi with ho | heq
              · exact hout i pc s ho
              · injection heq with _ hs
                exact hs ▸ hc
    · split
      · exact ⟨hout, hb⟩
      · next pc s hseed =>
        dsimp only
        have hrec := ih (seedIdx + 1) s (stack.push pc) visited out best
          (fun _ => hseeds seedIdx pc s hseed) hout hb
        cases best with
        | none => exact hrec
        | some p =>
          by_cases hgt : s > p.1
          · simp only [hgt, decide_true, ite_true]
            exact ⟨hout, hb⟩
          · simp only [hgt, decide_false, Bool.false_eq_true, ite_false]
            exact hrec

private theorem stepCharsGo_spec (prog : Array Impl.Inst) (c : Char) (maxStart? : Option Nat)
    (startPos pos : Nat) (states : Array (Nat × Nat)) (i : Nat)
    (acc : Array (Nat × Nat)) (fuel : Nat)
    (hstates : ∀ (j pc s : Nat), states[j]? = some (pc, s) → startPos ≤ s ∧ s ≤ pos)
    (hacc : ∀ (j pc s : Nat), acc[j]? = some (pc, s) → startPos ≤ s ∧ s ≤ pos) :
    ∀ (j pc s : Nat), (Impl.stepCharsGo prog c maxStart? states i acc fuel)[j]? = some (pc, s) →
      startPos ≤ s ∧ s ≤ pos := by
  induction fuel generalizing i acc with
  | zero => exact hacc
  | succ f ih =>
    unfold Impl.stepCharsGo
    cases hs : states[i]? with
    | none => exact hacc
    | some pair =>
      rcases pair with ⟨pc0, s0⟩
      dsimp only
      have hrec : ∀ (j pc s : Nat),
          (Impl.stepCharsGo prog c maxStart? states (i + 1)
            (match prog[pc0]? with
            | some (.atom pred) => if Impl.matchPred pred c then acc.push (pc0 + 1, s0) else acc
            | _ => acc) f)[j]? = some (pc, s) → startPos ≤ s ∧ s ≤ pos := by
        refine ih (i + 1) _ ?_
        intro j pc s hj
        cases hp : prog[pc0]? with
        | none =>
          rw [hp] at hj
          exact hacc j pc s hj
        | some inst =>
          rw [hp] at hj
          cases inst with
          | atom pred =>
            dsimp only at hj
            cases hm : Impl.matchPred pred c with
            | false =>
              rw [hm] at hj
              simp only [Bool.false_eq_true, ite_false] at hj
              exact hacc j pc s hj
            | true =>
              rw [hm] at hj
              simp only [ite_true] at hj
              rcases getElem?_push_inv hj with ha | heq
              · exact hacc j pc s ha
              · injection heq with _ hseq
                exact hseq ▸ hstates i pc0 s0 hs
          | _ => exact hacc j pc s hj
      cases maxStart? with
      | none => exact hrec
      | some ms =>
        by_cases hle : s0 ≤ ms
        · simp only [hle, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
          exact hrec
        · simp only [hle, decide_false, Bool.not_false, ite_true]
          exact hacc

private theorem findFirstLoop_spec (prog : Array Impl.Inst) (input : Array Char)
    (startPos pos : Nat) (seeds : Array (Nat × Nat)) (best : Option (Nat × Nat)) (fuel : Nat)
    (hstart : startPos ≤ pos) (hpos : pos ≤ input.size)
    (hseeds : ∀ (i pc s : Nat), seeds[i]? = some (pc, s) → startPos ≤ s ∧ s ≤ pos)
    (hb : ∀ bs be, best = some (bs, be) → startPos ≤ bs ∧ bs ≤ be ∧ be ≤ pos) :
    ∀ bs be, Impl.findFirstLoop prog input pos seeds best fuel = some (bs, be) →
      startPos ≤ bs ∧ bs ≤ be ∧ be ≤ input.size := by
  induction fuel generalizing pos seeds best with
  | zero =>
    intro bs be h
    have ⟨h1, h2, h3⟩ := hb bs be h
    exact ⟨h1, h2, Nat.le_trans h3 hpos⟩
  | succ f ih =>
    intro bs be h
    unfold Impl.findFirstLoop at h
    have heps := epsClosureGo_spec prog input.size pos startPos seeds 0 0 #[]
      (Array.replicate prog.size false) #[] best (2 * seeds.size + 2 * prog.size + 1)
      hseeds (fun h0 => by simp at h0) (fun _ _ _ hi => by simp at hi) hb
    rcases hc : Impl.epsClosure prog input.size pos seeds best with ⟨active, best'⟩
    rw [hc] at h
    unfold Impl.epsClosure at hc
    rw [hc] at heps
    dsimp only at heps h
    cases hin : input[pos]? with
    | none =>
      rw [hin] at h
      have ⟨h1, h2, h3⟩ := heps.2 bs be h
      exact ⟨h1, h2, Nat.le_trans h3 hpos⟩
    | some c =>
      have hlt : pos < input.size := getElem?_some_lt hin
      rw [hin] at h
      dsimp only at h
      let stepped := Impl.stepChars prog c (best'.map Prod.fst) active
      let nextSeeds := if best'.isNone then stepped.push (0, pos + 1) else stepped
      change (if nextSeeds.isEmpty = true then best'
        else Impl.findFirstLoop prog input (pos + 1) nextSeeds best' f) = some (bs, be) at h
      cases hemp : nextSeeds.isEmpty with
      | true =>
        rw [hemp] at h
        have ⟨h1, h2, h3⟩ := heps.2 bs be h
        exact ⟨h1, h2, Nat.le_trans h3 hpos⟩
      | false =>
        rw [hemp] at h
        have hstep := stepCharsGo_spec prog c (best'.map Prod.fst) startPos pos active 0 #[]
          active.size heps.1 (fun _ _ _ hi => by simp at hi)
        refine ih (pos + 1) nextSeeds best' (by omega) (by omega) ?_ ?_ bs be h
        · intro i pc s hi
          dsimp only [nextSeeds] at hi
          cases hn : best'.isNone with
          | true =>
            rw [hn] at hi
            rcases getElem?_push_inv hi with hs | heq
            · have ⟨a, b⟩ := hstep i pc s hs
              exact ⟨a, by omega⟩
            · injection heq with _ hseq
              subst hseq
              exact ⟨by omega, Nat.le_refl _⟩
          | false =>
            rw [hn] at hi
            have ⟨a, b⟩ := hstep i pc s hi
            exact ⟨a, by omega⟩
        · intro s1 e1 h1
          have ⟨a, b, d⟩ := heps.2 s1 e1 h1
          exact ⟨a, b, by omega⟩

private theorem findFirstBounds_spec (prog : Array Impl.Inst) (input : Array Char)
    (startPos s e : Nat) (h : Impl.findFirstBounds prog input startPos = some (s, e)) :
    startPos ≤ s ∧ s ≤ e ∧ e ≤ input.size := by
  unfold Impl.findFirstBounds at h
  split at h
  · cases h
  · next hle =>
    refine findFirstLoop_spec prog input startPos startPos #[(0, startPos)] none
      (input.size - startPos + 1) (Nat.le_refl _) (by omega) ?_ (fun _ _ hb => by cases hb) s e h
    intro i pc s0 hi
    cases i with
    | zero =>
      simp at hi
      exact ⟨by omega, by omega⟩
    | succ k =>
      simp at hi

private theorem push_ofList_cons (acc : String) (c : Char) (cs : List Char) :
    acc.push c ++ String.ofList cs = acc ++ String.ofList (c :: cs) := by
  apply String.toList_inj.mp
  simp [String.toList_append, String.toList_push, List.append_assoc]

private theorem sliceCharsGo_eq (cs : Array Char) (i fuel : Nat) (acc : String) :
    Impl.sliceCharsGo cs i acc fuel = acc ++ String.ofList ((cs.toList.drop i).take fuel) := by
  induction fuel generalizing i acc with
  | zero => simp [Impl.sliceCharsGo]
  | succ f ih =>
    unfold Impl.sliceCharsGo
    cases hc : cs[i]? with
    | none =>
      have hge : cs.size ≤ i := getElem?_none_ge hc
      have hdrop : cs.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using hge)
      simp [hdrop]
    | some c =>
      have hlt : i < cs.size := getElem?_some_lt hc
      rw [Array.getElem?_eq_getElem hlt] at hc
      have hci : cs.toList[i]'(by simpa using hlt) = c := Option.some.inj hc
      have hdrop : cs.toList.drop i = c :: cs.toList.drop (i + 1) :=
        hci ▸ List.drop_eq_getElem_cons (by simpa using hlt)
      dsimp only
      rw [hdrop, List.take_succ_cons, ih, push_ofList_cons]

private theorem mkSpan_matched (haystack : String) (s e : Nat) :
    (Impl.mkSpan haystack.toList.toArray (s, e)).matched =
      String.ofList ((haystack.toList.drop s).take (e - s)) := by
  simpa [Impl.mkSpan, Impl.sliceChars] using
    sliceCharsGo_eq haystack.toList.toArray s (e - s) ""

private theorem mapSpansGo_eq (cs : Array Char) (bounds : Array (Nat × Nat))
    (i : Nat) (acc : Array MatchSpan) (fuel : Nat)
    (hi : i + fuel = bounds.size) :
    (Impl.mapSpansGo cs bounds i acc fuel).toList =
      acc.toList ++ (bounds.toList.drop i).map (Impl.mkSpan cs) := by
  induction fuel generalizing i acc with
  | zero =>
    have hdrop : bounds.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    simp [Impl.mapSpansGo, hdrop]
  | succ f ih =>
    have hlt : i < bounds.size := by omega
    unfold Impl.mapSpansGo
    rw [Array.getElem?_eq_getElem hlt]
    dsimp only
    rw [ih (i + 1) (acc.push (Impl.mkSpan cs bounds[i])) (by omega)]
    have hltL : i < bounds.toList.length := by simpa using hlt
    rw [List.drop_eq_getElem_cons hltL]
    simp [List.append_assoc]

private theorem mapSpans_eq_map (cs : Array Char) (bounds : Array (Nat × Nat)) :
    Impl.mapSpansGo cs bounds 0 #[] bounds.size = bounds.map (Impl.mkSpan cs) := by
  apply Array.ext'
  simpa using mapSpansGo_eq cs bounds 0 #[] bounds.size (by omega)

private theorem findAllBoundsGo_head (prog : Array Impl.Inst) (input : Array Char)
    (startPos : Nat) (acc : Array (Nat × Nat)) (fuel : Nat) (hacc : 0 < acc.size) :
    (Impl.findAllBoundsGo prog input startPos acc fuel)[0]? = acc[0]? := by
  induction fuel generalizing startPos acc with
  | zero => rfl
  | succ f ih =>
    unfold Impl.findAllBoundsGo
    split
    · rfl
    · split
      · rfl
      · rw [ih _ _ (by simp), Array.getElem?_push_lt hacc]
        exact (Array.getElem?_eq_getElem hacc).symm

private def BoundsOk (n : Nat) (xs : Array (Nat × Nat)) : Prop :=
  (∀ i (hi : i < xs.size), xs[i].1 ≤ xs[i].2 ∧ xs[i].2 ≤ n) ∧
  (∀ i (hi : i + 1 < xs.size),
    (if xs[i].1 = xs[i].2 then xs[i].2 + 1 else xs[i].2) ≤ xs[i + 1].1)

private theorem findAllBoundsGo_spec (prog : Array Impl.Inst) (input : Array Char)
    (startPos : Nat) (acc : Array (Nat × Nat)) (fuel : Nat)
    (hok : BoundsOk input.size acc)
    (hlast : ∀ (hl : 0 < acc.size),
      (if acc[acc.size - 1].1 = acc[acc.size - 1].2 then acc[acc.size - 1].2 + 1
       else acc[acc.size - 1].2) ≤ startPos) :
    BoundsOk input.size (Impl.findAllBoundsGo prog input startPos acc fuel) := by
  induction fuel generalizing startPos acc with
  | zero => exact hok
  | succ f ih =>
    rw [Impl.findAllBoundsGo]
    split
    · exact hok
    · split
      · exact hok
      · next s e hf =>
        have ⟨hs, hse, he⟩ := findFirstBounds_spec prog input startPos s e hf
        dsimp only
        refine ih (if s == e then e + 1 else e) (acc.push (s, e)) ⟨?_, ?_⟩ ?_
        · intro i hi
          rw [Array.size_push] at hi
          by_cases hlt : i < acc.size
          · simpa [Array.getElem_push_lt hlt] using hok.1 i hlt
          · have heq : i = acc.size := by omega
            subst heq
            simpa using And.intro hse he
        · intro i hi
          rw [Array.size_push] at hi
          by_cases hlt : i + 1 < acc.size
          · simpa [Array.getElem_push_lt (by omega : i < acc.size),
              Array.getElem_push_lt hlt] using hok.2 i hlt
          · have heq : i = acc.size - 1 := by omega
            have hpos : 0 < acc.size := by omega
            have hi1 : i + 1 = acc.size := by omega
            have hprev := hlast hpos
            simp only [Array.getElem_push_lt (by omega : i < acc.size), hi1, Array.getElem_push_eq]
            subst heq
            exact Nat.le_trans hprev hs
        · intro _
          simp only [Array.size_push, Nat.add_sub_cancel, Array.getElem_push_eq]
          by_cases h : s = e <;> simp [h]

private theorem splitByGo_size (cs : Array Char) (bounds : Array (Nat × Nat))
    (i cursor : Nat) (acc : Array String) (fuel : Nat) :
    acc.size < (Impl.splitByGo cs bounds i cursor acc fuel).size := by
  induction fuel generalizing i cursor acc with
  | zero => simp [Impl.splitByGo]
  | succ f ih =>
    unfold Impl.splitByGo
    cases bounds[i]? with
    | none => simp
    | some p =>
      dsimp only
      have h := ih (i + 1) p.2 (acc.push (Impl.sliceChars cs cursor p.1))
      simp only [Array.size_push] at h
      omega

private theorem joinWithGo_eq (sep : String) (parts : Array String)
    (i : Nat) (acc : String) (fuel : Nat) (hi : i + fuel = parts.size) :
    Impl.joinWithGo sep parts i acc fuel = sep.intercalate (acc :: parts.toList.drop i) := by
  induction fuel generalizing i acc with
  | zero =>
    have hdrop : parts.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [hdrop]
    rfl
  | succ f ih =>
    have hlt : i < parts.size := by omega
    have hltL : i < parts.toList.length := by simpa using hlt
    unfold Impl.joinWithGo
    rw [Array.getElem?_eq_getElem hlt]
    dsimp only
    rw [List.drop_eq_getElem_cons hltL]
    exact ih (i + 1) (acc ++ sep ++ parts[i]) (by omega)

private theorem joinWith_eq_intercalate (sep : String) (parts : Array String) :
    Impl.joinWith sep parts = sep.intercalate parts.toList := by
  unfold Impl.joinWith
  cases h0 : parts[0]? with
  | none =>
    have hsz : parts.size = 0 := Nat.eq_zero_of_le_zero (getElem?_none_ge h0)
    have hl : parts.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz)
    rw [hl]
    rfl
  | some first =>
    have hpos : 0 < parts.size := getElem?_some_lt h0
    rw [Array.getElem?_eq_getElem hpos] at h0
    have hf : parts.toList[0]'(by simpa using hpos) = first := Option.some.inj h0
    have hl : parts.toList = first :: parts.toList.drop 1 := by
      simpa [hf] using (List.drop_eq_getElem_cons (l := parts.toList) (i := 0) (by simpa using hpos))
    dsimp only
    rw [joinWithGo_eq sep parts 1 first (parts.size - 1) (by omega)]
    rw [← hl]

theorem validate_iff_isFullMatch_ok (pattern haystack : String) :
    validate pattern = .ok () ↔ ∃ b, isFullMatch pattern haystack = .ok b := by
  unfold validate isFullMatch Impl.validate Impl.isFullMatch
  cases Impl.compilePattern pattern <;> simp

theorem validate_iff_isMatch_ok (pattern haystack : String) :
    validate pattern = .ok () ↔ ∃ b, isMatch pattern haystack = .ok b := by
  unfold validate isMatch Impl.validate Impl.isMatch
  cases Impl.compilePattern pattern <;> simp

theorem validate_iff_findFirst_ok (pattern haystack : String) :
    validate pattern = .ok () ↔ ∃ m, findFirst pattern haystack = .ok m := by
  unfold validate findFirst Impl.validate Impl.findFirst
  cases Impl.compilePattern pattern <;> simp

theorem validate_iff_findAll_ok (pattern haystack : String) :
    validate pattern = .ok () ↔ ∃ ms, findAll pattern haystack = .ok ms := by
  unfold validate findAll Impl.validate Impl.findAll
  cases Impl.compilePattern pattern <;> simp

theorem validate_iff_splitBy_ok (pattern haystack : String) :
    validate pattern = .ok () ↔ ∃ parts, splitBy pattern haystack = .ok parts := by
  unfold validate splitBy Impl.validate Impl.splitBy
  cases Impl.compilePattern pattern <;> simp

theorem validate_iff_replaceAll_ok (pattern haystack replacement : String) :
    validate pattern = .ok () ↔ ∃ out, replaceAll pattern haystack replacement = .ok out := by
  unfold validate replaceAll Impl.validate Impl.replaceAll
  cases Impl.compilePattern pattern <;> simp

theorem isMatch_iff_findFirst_isSome (pattern haystack : String) :
    isMatch pattern haystack = .ok true ↔ ∃ span, findFirst pattern haystack = .ok (some span) := by
  unfold isMatch findFirst Impl.isMatch Impl.findFirst
  cases Impl.compilePattern pattern with
  | error e => simp
  | ok prog =>
    dsimp only
    cases Impl.findFirstBounds prog haystack.toList.toArray 0 <;> simp

theorem findFirst_bounds (pattern haystack : String) (span : MatchSpan)
    (h : findFirst pattern haystack = .ok (some span)) :
    span.start ≤ span.stop ∧
      span.stop ≤ haystack.length ∧
      span.matched = String.ofList ((haystack.toList.drop span.start).take (span.stop - span.start)) := by
  unfold findFirst Impl.findFirst at h
  cases hc : Impl.compilePattern pattern with
  | error e => rw [hc] at h; cases h
  | ok prog =>
    rw [hc] at h
    dsimp only at h
    cases hf : Impl.findFirstBounds prog haystack.toList.toArray 0 with
    | none => rw [hf] at h; cases h
    | some p =>
      rcases p with ⟨s, e⟩
      rw [hf] at h
      injection h with hopt
      injection hopt with hspan
      subst hspan
      have ⟨_, hse, he⟩ := findFirstBounds_spec prog haystack.toList.toArray 0 s e hf
      have hlen : e ≤ haystack.length := by simpa [String.length_toList] using he
      exact ⟨hse, hlen, mkSpan_matched haystack s e⟩

theorem validate_iff_regexSyntax (pattern : String) :
    validate pattern = .ok () ↔
      ∃ e, RegexSyntax .expr pattern.toList e ∧ regexExpandedSize e ≤ maxExpandedNodes := by
  unfold validate Impl.validate
  constructor
  · intro h
    cases hc : Impl.compilePattern pattern with
    | error e => rw [hc] at h; cases h
    | ok prog => exact (compilePattern_sound hc).2.1
  · rintro ⟨e, hs, hsz⟩
    rcases compilePattern_complete hs hsz with ⟨prog, hc⟩
    rw [hc]

theorem entry_errors_eq_validate (pattern haystack replacement : String) (err : RegexError)
    (h : validate pattern = .error err) :
    isFullMatch pattern haystack = .error err ∧
      isMatch pattern haystack = .error err ∧
      findFirst pattern haystack = .error err ∧
      findAll pattern haystack = .error err ∧
      splitBy pattern haystack = .error err ∧
      replaceAll pattern haystack replacement = .error err := by
  unfold validate Impl.validate at h
  unfold isFullMatch isMatch findFirst findAll splitBy replaceAll
    Impl.isFullMatch Impl.isMatch Impl.findFirst Impl.findAll Impl.splitBy Impl.replaceAll
  cases hc : Impl.compilePattern pattern with
  | error e => rw [hc] at h; injection h with he; subst he; simp
  | ok prog => rw [hc] at h; cases h

theorem isFullMatch_iff (pattern haystack : String) (h : validate pattern = .ok ()) :
    isFullMatch pattern haystack = .ok true ↔ RegexSpanMatch pattern haystack 0 haystack.length := by
  unfold validate Impl.validate at h
  unfold isFullMatch Impl.isFullMatch
  cases hc : Impl.compilePattern pattern with
  | error e => rw [hc] at h; cases h
  | ok prog =>
    rcases compilePattern_sound hc with ⟨hwf, _, hreach⟩
    simp only [Except.ok.injEq]
    have hloop := fullMatchLoop_iff (input := haystack.toList.toArray) hwf 0 #[(0, 0)]
      (haystack.toList.toArray.size + 1) (Nat.zero_le _) rfl
      (fun i pc s hi => by
        cases i with
        | zero =>
          simp at hi
          rcases hi with ⟨rfl, rfl⟩
          exact ⟨hwf.1, rfl, 0, .refl 0 0 (Nat.zero_le _)⟩
        | succ _ => simp at hi)
      (fun pc hr => ⟨0, by simp, (canReach_eq_pos_iff.mp hr).2⟩)
    rw [hloop]
    simpa [String.length_toList] using hreach haystack 0 haystack.length

private theorem findFirstBounds_full {pattern haystack : String} {prog : Array Impl.Inst}
    (hc : Impl.compilePattern pattern = .ok prog) (fromPos : Nat) :
    let input := haystack.toList.toArray
    (∀ s e, Impl.findFirstBounds prog input fromPos = some (s, e) →
      LeftmostLongestFrom pattern haystack fromPos (Impl.mkSpan input (s, e))) ∧
    (Impl.findFirstBounds prog input fromPos = none →
      ∀ s e, fromPos ≤ s → ¬ RegexSpanMatch pattern haystack s e) := by
  rcases compilePattern_sound hc with ⟨hwf, _, hreach⟩
  let input := haystack.toList.toArray
  have hnfaIff : ∀ s e, NfaMatch prog input s e ↔ RegexSpanMatch pattern haystack s e := by
    intro s e
    constructor
    · intro hm; exact (hreach haystack s e).mp hm.2.2
    · intro hsm
      rcases hsm with ⟨se, hse, hmatch⟩
      have ⟨h1, h2⟩ := regexMatch_bounds haystack.toList se hmatch
      exact ⟨h1, by simpa [input, String.length_toList] using h2,
        (hreach haystack s e).mpr ⟨se, hse, hmatch⟩⟩
  by_cases hgt : fromPos > input.size
  · have hnone : Impl.findFirstBounds prog input fromPos = none := by
      simp [Impl.findFirstBounds, hgt]
    refine ⟨(fun _ _ h => by rw [hnone] at h; cases h), (fun _ s e hfs hsm => ?_)⟩
    have ⟨h1, h2, _⟩ := (hnfaIff s e).mpr hsm
    omega
  · have hle : fromPos ≤ input.size := Nat.le_of_not_gt hgt
    have hfb : Impl.findFirstBounds prog input fromPos =
        Impl.findFirstLoop prog input fromPos #[(0, fromPos)] none (input.size - fromPos + 1) := by
      simp [Impl.findFirstBounds, hgt]
    have hloop := findFirstLoop_full (input := input) hwf fromPos fromPos #[(0, fromPos)] none
      (input.size - fromPos + 1) (Nat.le_refl _) hle rfl
      (fun i j hij _ _ hi hj => by
        cases i with
        | zero => cases j with | zero => omega | succ _ => simp at hj
        | succ _ => simp at hi)
      (fun i pc s hi => by
        cases i with
        | zero =>
          simp at hi; rcases hi with ⟨rfl, rfl⟩
          exact ⟨hwf.1, Nat.le_refl _, Nat.le_refl _, 0, .refl 0 fromPos hle⟩
        | succ _ => simp at hi)
      (fun _ _ hb => by cases hb)
      (fun s e hfs hm he => by have := hm.1; omega)
      (fun s pc hfs hs hr => by
        have hseq : s = fromPos := by omega
        subst hseq
        exact Or.inr ⟨0, s, Nat.le_refl _, by simp, (canReach_eq_pos_iff.mp hr).2⟩)
    rw [← hfb] at hloop
    rcases hloop with ⟨hresWf, hresOpt⟩
    refine ⟨fun s e hf => ?_, fun hnone s e hfs hsm => ?_⟩
    · have ⟨hfs, hm⟩ := hresWf s e hf
      refine ⟨hfs, (hnfaIff s e).mp hm, hm.1,
        by simpa [Impl.mkSpan, input, String.length_toList] using hm.2.1,
        mkSpan_matched haystack s e, ?_, ?_⟩
      · intro s' e' hfs' hlt hsm
        rcases hresOpt s' e' hfs' ((hnfaIff s' e').mpr hsm) with ⟨b, hb, hbe⟩
        rw [hf] at hb; injection hb with heq; subst heq
        unfold BetterOrEq at hbe; simp only [Impl.mkSpan] at hlt; omega
      · intro e' hgt' hsm
        rcases hresOpt s e' hfs ((hnfaIff s e').mpr hsm) with ⟨b, hb, hbe⟩
        rw [hf] at hb; injection hb with heq; subst heq
        unfold BetterOrEq at hbe; simp only [Impl.mkSpan] at hgt'; omega
    · rcases hresOpt s e hfs ((hnfaIff s e).mpr hsm) with ⟨_, hb, _⟩
      rw [hnone] at hb; cases hb

private theorem leftmostLongestFrom_unique {pattern haystack : String} {fromPos : Nat}
    {sp1 sp2 : MatchSpan}
    (h1 : LeftmostLongestFrom pattern haystack fromPos sp1)
    (h2 : LeftmostLongestFrom pattern haystack fromPos sp2) : sp1 = sp2 := by
  rcases sp1 with ⟨m1, s1, e1⟩
  rcases sp2 with ⟨m2, s2, e2⟩
  rcases h1 with ⟨hf1, hm1, _, _, hstr1, hlt1, hgt1⟩
  rcases h2 with ⟨hf2, hm2, _, _, hstr2, hlt2, hgt2⟩
  dsimp only at hf1 hm1 hstr1 hlt1 hgt1 hf2 hm2 hstr2 hlt2 hgt2
  have hs : s1 = s2 := by
    by_cases hlt : s1 < s2
    · exact absurd hm1 (hlt2 s1 e1 hf1 hlt)
    · by_cases hgt : s2 < s1
      · exact absurd hm2 (hlt1 s2 e2 hf2 hgt)
      · omega
  subst hs
  have he : e1 = e2 := by
    by_cases hlt : e1 < e2
    · exact absurd hm2 (hgt1 e2 hlt)
    · by_cases hgt : e2 < e1
      · exact absurd hm1 (hgt2 e1 hgt)
      · omega
  subst he
  exact congrArg (MatchSpan.mk · s1 e1) (hstr1.trans hstr2.symm)

theorem findFirst_spec (pattern haystack : String) (h : validate pattern = .ok ())
    (sp : MatchSpan) :
    findFirst pattern haystack = .ok (some sp) ↔
      RegexSpanMatch pattern haystack sp.start sp.stop ∧
      sp.start ≤ sp.stop ∧
      sp.stop ≤ haystack.length ∧
      sp.matched = String.ofList ((haystack.toList.drop sp.start).take (sp.stop - sp.start)) ∧
      (∀ s' e', s' < sp.start → ¬ RegexSpanMatch pattern haystack s' e') ∧
      (∀ e', e' > sp.stop → ¬ RegexSpanMatch pattern haystack sp.start e') := by
  unfold validate Impl.validate at h
  unfold findFirst Impl.findFirst
  cases hc : Impl.compilePattern pattern with
  | error e => rw [hc] at h; cases h
  | ok prog =>
    have ⟨hsome, hnone⟩ := findFirstBounds_full (haystack := haystack) hc 0
    dsimp only at hsome hnone ⊢
    constructor
    · intro hok
      cases hf : Impl.findFirstBounds prog haystack.toList.toArray 0 with
      | none => rw [hf] at hok; cases hok
      | some b =>
        rcases b with ⟨s, e⟩
        rw [hf] at hok
        injection hok with hopt; injection hopt with hsp; subst hsp
        rcases hsome s e hf with ⟨_, h1, h2, h3, h4, h5, h6⟩
        exact ⟨h1, h2, h3, h4, fun s' e' hlt => h5 s' e' (Nat.zero_le _) hlt, h6⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      have hll : LeftmostLongestFrom pattern haystack 0 sp :=
        ⟨Nat.zero_le _, h1, h2, h3, h4, fun s' e' _ hlt => h5 s' e' hlt, h6⟩
      cases hf : Impl.findFirstBounds prog haystack.toList.toArray 0 with
      | none => exact absurd h1 (hnone hf sp.start sp.stop (Nat.zero_le _))
      | some b =>
        rcases b with ⟨s, e⟩
        have heq := leftmostLongestFrom_unique (hsome s e hf) hll
        simp [heq]

theorem isMatch_iff (pattern haystack : String) (h : validate pattern = .ok ()) :
    isMatch pattern haystack = .ok true ↔ ∃ s e, RegexSpanMatch pattern haystack s e := by
  rw [isMatch_iff_findFirst_isSome]
  constructor
  · rintro ⟨sp, hsp⟩
    exact ⟨sp.start, sp.stop, ((findFirst_spec pattern haystack h sp).mp hsp).1⟩
  · rintro ⟨s, e, hsm⟩
    have hminS : ∀ n, (∃ s' e', s' ≤ n ∧ RegexSpanMatch pattern haystack s' e') →
        ∃ s0, (∃ e0, RegexSpanMatch pattern haystack s0 e0) ∧
          ∀ s' e', s' < s0 → ¬ RegexSpanMatch pattern haystack s' e' := by
      intro n
      induction n with
      | zero =>
        rintro ⟨s', e', hs', h0⟩
        have : s' = 0 := by omega
        subst this
        exact ⟨0, ⟨e', h0⟩, fun _ _ hlt => by omega⟩
      | succ k ih =>
        rintro ⟨s', e', hs', h0⟩
        by_cases hex : ∃ a b, a ≤ k ∧ RegexSpanMatch pattern haystack a b
        · exact ih hex
        · have : s' = k + 1 := by
            by_cases he : s' = k + 1
            · exact he
            · exact absurd ⟨s', e', by omega, h0⟩ hex
          subst this
          exact ⟨k + 1, ⟨e', h0⟩, fun a b hlt hab => hex ⟨a, b, by omega, hab⟩⟩
    have hmaxE : ∀ s0 n, (∃ e', e' ≤ n ∧ RegexSpanMatch pattern haystack s0 e') →
        (∀ e', RegexSpanMatch pattern haystack s0 e' → e' ≤ n) →
        ∃ e0, RegexSpanMatch pattern haystack s0 e0 ∧
          ∀ e', e' > e0 → ¬ RegexSpanMatch pattern haystack s0 e' := by
      intro s0 n
      induction n with
      | zero =>
        rintro ⟨e', he', h0⟩ hbound
        have : e' = 0 := by omega
        subst this
        exact ⟨0, h0, fun a hgt ha => by have := hbound a ha; omega⟩
      | succ k ih =>
        rintro ⟨e', he', h0⟩ hbound
        by_cases htop : RegexSpanMatch pattern haystack s0 (k + 1)
        · exact ⟨k + 1, htop, fun a hgt ha => by have := hbound a ha; omega⟩
        · exact ih ⟨e', by by_cases he : e' = k + 1; exact absurd (he ▸ h0) htop; omega, h0⟩
            (fun a ha => by have := hbound a ha; by_cases hgt : a = k + 1; exact absurd (hgt ▸ ha) htop; omega)
    have hsmBounds : ∀ a b, RegexSpanMatch pattern haystack a b → a ≤ b ∧ b ≤ haystack.length := by
      rintro a b ⟨se, _, hm⟩
      simpa [String.length_toList] using regexMatch_bounds haystack.toList se hm
    rcases hminS s ⟨s, e, Nat.le_refl _, hsm⟩ with ⟨s0, ⟨e1, he1⟩, hnoLt⟩
    rcases hmaxE s0 haystack.length ⟨e1, (hsmBounds s0 e1 he1).2, he1⟩
      (fun a ha => (hsmBounds s0 a ha).2) with ⟨e0, he0, hnoGt⟩
    have ⟨hs0e0, he0len⟩ := hsmBounds s0 e0 he0
    let sp : MatchSpan := {
      matched := String.ofList ((haystack.toList.drop s0).take (e0 - s0))
      start := s0
      stop := e0
    }
    exact ⟨sp, (findFirst_spec pattern haystack h sp).mpr ⟨he0, hs0e0, he0len, rfl, hnoLt, hnoGt⟩⟩

theorem findAll_head_eq_findFirst (pattern haystack : String) (spans : Array MatchSpan)
    (h : findAll pattern haystack = .ok spans) :
    findFirst pattern haystack = .ok spans[0]? := by
  unfold findAll Impl.findAll at h
  unfold findFirst Impl.findFirst
  cases hc : Impl.compilePattern pattern with
  | error e => rw [hc] at h; cases h
  | ok prog =>
    rw [hc] at h
    dsimp only at h ⊢
    injection h with hspans
    subst hspans
    rw [mapSpans_eq_map haystack.toList.toArray, Array.getElem?_map]
    unfold Impl.findAllBounds Impl.findAllBoundsGo
    have hng : ¬(0 > haystack.toList.toArray.size) := Nat.not_lt.mpr (Nat.zero_le _)
    rw [ite_eq_right_iff.mpr (fun hgt => absurd hgt hng)]
    cases hf : Impl.findFirstBounds prog haystack.toList.toArray 0 with
    | none => rfl
    | some p =>
      dsimp only
      rw [findAllBoundsGo_head prog haystack.toList.toArray _ (#[].push (p.1, p.2))
        haystack.toList.toArray.size (by simp)]
      rfl

theorem findAll_bounds_and_order (pattern haystack : String) (spans : Array MatchSpan)
    (h : findAll pattern haystack = .ok spans) :
    (∀ i (hi : i < spans.size),
      spans[i].start ≤ spans[i].stop ∧
      spans[i].stop ≤ haystack.length ∧
      spans[i].matched =
        String.ofList ((haystack.toList.drop spans[i].start).take (spans[i].stop - spans[i].start))) ∧
    (∀ i (hi : i + 1 < spans.size),
      (if spans[i].start = spans[i].stop then spans[i].stop + 1 else spans[i].stop) ≤
        spans[i + 1].start) := by
  unfold findAll Impl.findAll at h
  cases hc : Impl.compilePattern pattern with
  | error e => rw [hc] at h; cases h
  | ok prog =>
    rw [hc] at h
    dsimp only at h
    injection h with hspans
    subst hspans
    rw [mapSpans_eq_map]
    unfold Impl.findAllBounds
    have ⟨hb, hord⟩ := findAllBoundsGo_spec prog haystack.toList.toArray 0 #[]
      (haystack.toList.toArray.size + 1)
      ⟨fun _ hi => by simp at hi, fun _ hi => by simp at hi⟩ (fun hl => by simp at hl)
    constructor
    · intro i hi
      rw [Array.size_map] at hi
      have ⟨hse, he⟩ := hb i hi
      have hlen : (Impl.findAllBoundsGo prog haystack.toList.toArray 0 #[]
          (haystack.toList.toArray.size + 1))[i].2 ≤ haystack.length := by
        simpa [String.length_toList] using he
      simp only [Array.getElem_map, Impl.mkSpan]
      exact ⟨hse, hlen, mkSpan_matched haystack _ _⟩
    · intro i hi
      rw [Array.size_map] at hi
      simpa only [Array.getElem_map, Impl.mkSpan] using hord i hi

private theorem findAllBoundsGo_full {pattern haystack : String} {prog : Array Impl.Inst}
    (hc : Impl.compilePattern pattern = .ok prog)
    (startPos : Nat) (acc : Array (Nat × Nat)) (fuel : Nat)
    (hfuel : haystack.toList.toArray.size + 1 ≤ startPos + fuel)
    (hacc : ∀ i (hi : i < acc.size),
      let fromPos :=
        if h0 : i = 0 then 0
        else
          let prev := acc[i - 1]'(Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.zero_lt_one) hi)
          if prev.1 = prev.2 then prev.2 + 1 else prev.2
      LeftmostLongestFrom pattern haystack fromPos (Impl.mkSpan haystack.toList.toArray acc[i]))
    (hstart : startPos =
      if h0 : acc.size = 0 then 0
      else
        let last := acc[acc.size - 1]'(Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.zero_lt_one)
        if last.1 = last.2 then last.2 + 1 else last.2) :
    FindAllSpec pattern haystack
      ((Impl.findAllBoundsGo prog haystack.toList.toArray startPos acc fuel).map
        (Impl.mkSpan haystack.toList.toArray)) := by
  let input := haystack.toList.toArray
  have hnoPastEnd : ∀ s e, input.size < s → ¬ RegexSpanMatch pattern haystack s e := by
    rintro s e hgt ⟨se, _, hm⟩
    have ⟨h1, h2⟩ := regexMatch_bounds haystack.toList se hm
    have hlen : input.size = haystack.toList.length := List.size_toArray
    omega
  induction fuel generalizing startPos acc with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [Impl.findAllBoundsGo, Array.size_map] at hi
      simpa [Impl.findAllBoundsGo, Impl.mkSpan] using hacc i hi
    · dsimp only
      intro s e hse
      have hsp0 : input.size < startPos := by dsimp only [input]; omega
      have hs' : startPos ≤ s := by
        simpa [hstart, Impl.findAllBoundsGo, Impl.mkSpan] using hse
      exact hnoPastEnd s e (by omega)
  | succ f ih =>
    unfold Impl.findAllBoundsGo
    by_cases hgt : startPos > input.size
    · simp only [show startPos > haystack.toList.toArray.size from hgt, ite_true]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [Array.size_map] at hi
        simpa [Impl.mkSpan] using hacc i hi
      · dsimp only
        intro s e hs
        have hs' : startPos ≤ s := by simpa [hstart, Impl.mkSpan] using hs
        exact hnoPastEnd s e (by omega)
    · simp only [show ¬(startPos > haystack.toList.toArray.size) from hgt, ite_false]
      have ⟨hsome, hnone⟩ := findFirstBounds_full (haystack := haystack) hc startPos
      cases hf : Impl.findFirstBounds prog haystack.toList.toArray startPos with
      | none =>
        refine ⟨fun i hi => ?_, ?_⟩
        · rw [Array.size_map] at hi
          simpa [Impl.mkSpan] using hacc i hi
        · dsimp only
          intro s e hs
          have hs' : startPos ≤ s := by simpa [hstart, Impl.mkSpan] using hs
          exact hnone hf s e hs'
      | some p =>
        rcases p with ⟨s, e⟩
        have hll := hsome s e hf
        have hstep : startPos < (if s == e then e + 1 else e) := by
          have h1 := hll.1
          have h2 := hll.2.2.1
          simp only [Impl.mkSpan] at h1 h2
          by_cases hse : s = e <;> simp [hse] <;> omega
        refine ih (if s == e then e + 1 else e) (acc.push (s, e)) (by omega) ?_ ?_
        · intro i hi
          rw [Array.size_push] at hi
          by_cases hlt : i < acc.size
          · have hprev := hacc i hlt
            by_cases h0 : i = 0
            · subst h0; simpa [Array.getElem_push_lt hlt] using hprev
            · simpa [h0, Array.getElem_push_lt hlt, Array.getElem_push_lt (by omega : i - 1 < acc.size)] using hprev
          · have heq : i = acc.size := by omega
            subst heq
            by_cases h0 : acc.size = 0
            · have hs0 : startPos = 0 := by simp [h0] at hstart; exact hstart
              have hpush0 : (acc.push (s, e))[0]'(by simp) = (s, e) := by
                have := Array.getElem_push_eq (xs := acc) (x := (s, e))
                simpa [h0] using this
              simpa [h0, hs0, hpush0] using hll
            · simpa [h0, hstart, Array.getElem_push_lt (by omega : acc.size - 1 < acc.size)] using hll
        · simp only [Array.size_push, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel, Array.getElem_push_eq]
          by_cases hse : s = e <;> simp [hse]

private theorem findAllSpec_unique {pattern haystack : String} {s1 s2 : Array MatchSpan}
    (h1 : FindAllSpec pattern haystack s1) (h2 : FindAllSpec pattern haystack s2) : s1 = s2 := by
  have hprefix : ∀ (i : Nat), s1[i]? = s2[i]? := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have hfromEq : (if h0 : i = 0 then 0 else
            let prev := (s1[i - 1]?.map fun p => if p.start = p.stop then p.stop + 1 else p.stop).getD 0
            prev) =
          (if h0 : i = 0 then 0 else
            let prev := (s2[i - 1]?.map fun p => if p.start = p.stop then p.stop + 1 else p.stop).getD 0
            prev) := by
        by_cases h0 : i = 0
        · simp [h0]
        · rw [ih (i - 1) (by omega)]
      by_cases hi1 : i < s1.size <;> by_cases hi2 : i < s2.size
      · have hl1 := h1.1 i hi1
        have hl2 := h2.1 i hi2
        have hfe : (if h0 : i = 0 then 0 else
              let prev := s1[i - 1]'(Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.zero_lt_one) hi1)
              if prev.start = prev.stop then prev.stop + 1 else prev.stop) =
            (if h0 : i = 0 then 0 else
              let prev := s2[i - 1]'(Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.zero_lt_one) hi2)
              if prev.start = prev.stop then prev.stop + 1 else prev.stop) := by
          by_cases h0 : i = 0
          · simp [h0]
          · simp only [h0, dite_false] at hfromEq ⊢
            rw [Array.getElem?_eq_getElem (by omega : i - 1 < s1.size),
              Array.getElem?_eq_getElem (by omega : i - 1 < s2.size)] at hfromEq
            exact hfromEq
        rw [hfe] at hl1
        rw [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2]
        exact congrArg some (leftmostLongestFrom_unique hl1 hl2)
      · have hle2 : s2.size ≤ i := Nat.le_of_not_lt hi2
        have hl1 := h1.1 s2.size (by omega)
        have hfe : (if h0 : s2.size = 0 then 0 else
              let prev := s1[s2.size - 1]'(by omega)
              if prev.start = prev.stop then prev.stop + 1 else prev.stop) =
            (if h0 : s2.size = 0 then 0 else
              let last := s2[s2.size - 1]'(Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.zero_lt_one)
              if last.start = last.stop then last.stop + 1 else last.stop) := by
          by_cases h0 : s2.size = 0
          · simp [h0]
          · have hprev := ih (s2.size - 1) (by omega)
            rw [Array.getElem?_eq_getElem (by omega : s2.size - 1 < s1.size),
              Array.getElem?_eq_getElem (by omega : s2.size - 1 < s2.size)] at hprev
            have hpeq := Option.some.inj hprev
            simp [h0, hpeq]
        rw [hfe] at hl1
        exact absurd hl1.2.1 (h2.2 _ _ hl1.1)
      · have hle1 : s1.size ≤ i := Nat.le_of_not_lt hi1
        have hl2 := h2.1 s1.size (by omega)
        have hfe : (if h0 : s1.size = 0 then 0 else
              let prev := s2[s1.size - 1]'(by omega)
              if prev.start = prev.stop then prev.stop + 1 else prev.stop) =
            (if h0 : s1.size = 0 then 0 else
              let last := s1[s1.size - 1]'(Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.zero_lt_one)
              if last.start = last.stop then last.stop + 1 else last.stop) := by
          by_cases h0 : s1.size = 0
          · simp [h0]
          · have hprev := ih (s1.size - 1) (by omega)
            rw [Array.getElem?_eq_getElem (by omega : s1.size - 1 < s1.size),
              Array.getElem?_eq_getElem (by omega : s1.size - 1 < s2.size)] at hprev
            have hpeq := Option.some.inj hprev
            simp [h0, hpeq]
        rw [hfe] at hl2
        exact absurd hl2.2.1 (h1.2 _ _ hl2.1)
      · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi1),
          Array.getElem?_eq_none (Nat.le_of_not_lt hi2)]
  exact Array.ext' (List.ext_getElem? (fun i => by simpa using hprefix i))

theorem findAll_spec (pattern haystack : String) (h : validate pattern = .ok ())
    (spans : Array MatchSpan) :
    findAll pattern haystack = .ok spans ↔ FindAllSpec pattern haystack spans := by
  unfold validate Impl.validate at h
  unfold findAll Impl.findAll
  cases hc : Impl.compilePattern pattern with
  | error e => rw [hc] at h; cases h
  | ok prog =>
    dsimp only
    rw [mapSpans_eq_map]
    have hactual : FindAllSpec pattern haystack
        ((Impl.findAllBounds prog haystack.toList.toArray).map
          (Impl.mkSpan haystack.toList.toArray)) :=
      findAllBoundsGo_full hc 0 #[] (haystack.toList.toArray.size + 1) (by omega)
        (fun _ hi => by simp at hi) (by simp)
    constructor
    · intro hok
      injection hok with heq
      subst heq
      exact hactual
    · intro hspec
      exact congrArg Except.ok (findAllSpec_unique hactual hspec)

private theorem splitByGo_full (haystack : String) (bounds : Array (Nat × Nat))
    (i cursor : Nat) (acc : Array String) (fuel : Nat)
    (hfuel : i + fuel = bounds.size)
    (haccSz : acc.size = i)
    (hcur : cursor = if i = 0 then 0 else (bounds[i - 1]?.map Prod.snd).getD 0)
    (hacc : ∀ k (hk : k < acc.size),
      let prevEnd := if k = 0 then 0 else (bounds[k - 1]?.map Prod.snd).getD 0
      let nextStart := (bounds[k]?.map Prod.fst).getD haystack.length
      acc[k] = String.ofList ((haystack.toList.drop prevEnd).take (nextStart - prevEnd))) :
    SplitBySpec haystack (bounds.map (Impl.mkSpan haystack.toList.toArray))
      (Impl.splitByGo haystack.toList.toArray bounds i cursor acc fuel) := by
  have hslice : ∀ a b, Impl.sliceChars haystack.toList.toArray a b =
      String.ofList ((haystack.toList.drop a).take (b - a)) := fun a b => by
    simpa [Impl.sliceChars] using sliceCharsGo_eq haystack.toList.toArray a (b - a) ""
  induction fuel generalizing i cursor acc with
  | zero =>
    have hieq : i = bounds.size := by omega
    subst hieq
    unfold Impl.splitByGo
    refine ⟨by simp [haccSz], fun k hk => ?_⟩
    simp only [Array.size_push, haccSz] at hk
    have hfst : MatchSpan.start ∘ Impl.mkSpan haystack.toList.toArray = Prod.fst := rfl
    have hsnd : MatchSpan.stop ∘ Impl.mkSpan haystack.toList.toArray = Prod.snd := rfl
    by_cases hlt : k < bounds.size
    · have hprev := hacc k (haccSz ▸ hlt)
      simp only [Array.getElem_push_lt (haccSz ▸ hlt), Array.getElem?_map, Option.map_map, hfst, hsnd]
      exact hprev
    · have hke : k = bounds.size := by omega
      subst hke
      simp only [← haccSz, Array.getElem_push_eq, Array.getElem?_map,
        Array.getElem?_eq_none (by omega : acc.size ≥ bounds.size), Option.map_none, Option.getD_none,
        Option.map_map, hsnd]
      rw [hslice, hcur]
      simp [String.length_toList, haccSz]
  | succ f ih =>
    have hlt : i < bounds.size := by omega
    unfold Impl.splitByGo
    rw [Array.getElem?_eq_getElem hlt]
    dsimp only
    refine ih (i + 1) bounds[i].2 (acc.push (Impl.sliceChars haystack.toList.toArray cursor bounds[i].1))
      (by omega) (by simp [haccSz]) (by simp [Array.getElem?_eq_getElem hlt]) (fun k hk => ?_)
    simp only [Array.size_push, haccSz] at hk
    by_cases hkl : k < i
    · simpa [Array.getElem_push_lt (haccSz ▸ hkl)] using hacc k (haccSz ▸ hkl)
    · have hke : k = i := by omega
      subst hke
      simp only [← haccSz, Array.getElem_push_eq, Array.getElem?_eq_getElem (haccSz ▸ hlt),
        Option.map_some, Option.getD_some]
      rw [hslice, hcur]
      simp [haccSz]

theorem splitBy_spec (pattern haystack : String) (spans : Array MatchSpan)
    (h : findAll pattern haystack = .ok spans) :
    ∃ parts, splitBy pattern haystack = .ok parts ∧ SplitBySpec haystack spans parts := by
  unfold findAll Impl.findAll at h
  unfold splitBy Impl.splitBy Impl.splitByProg
  cases hc : Impl.compilePattern pattern with
  | error e => rw [hc] at h; cases h
  | ok prog =>
    rw [hc] at h
    injection h with hspans
    subst hspans
    rw [mapSpans_eq_map]
    refine ⟨_, rfl, splitByGo_full haystack _ 0 0 #[] _ (by omega) rfl (by simp) (fun _ hk => by simp at hk)⟩

theorem splitBy_nonEmpty (pattern haystack : String) (parts : Array String)
    (h : splitBy pattern haystack = .ok parts) :
    0 < parts.size := by
  unfold splitBy Impl.splitBy at h
  cases hc : Impl.compilePattern pattern with
  | error e => rw [hc] at h; cases h
  | ok prog =>
    rw [hc] at h
    injection h with hparts
    subst hparts
    exact splitByGo_size _ _ 0 0 #[] _

theorem replaceAll_eq_intercalate_splitBy (pattern haystack replacement : String) :
    replaceAll pattern haystack replacement =
      (splitBy pattern haystack).map fun parts =>
        replacement.intercalate parts.toList := by
  unfold replaceAll splitBy Impl.replaceAll Impl.splitBy
  cases Impl.compilePattern pattern with
  | error e => rfl
  | ok prog =>
    simp only [Except.map, Except.ok.injEq]
    exact joinWith_eq_intercalate replacement _

private instance {α : Type} [DecidableEq α] : DecidableEq (Except RegexError α)
  | .error e1, .error e2 =>
    if h : e1 = e2 then isTrue (h ▸ rfl) else isFalse (fun he => by cases he; exact h rfl)
  | .ok a1, .ok a2 =>
    if h : a1 = a2 then isTrue (h ▸ rfl) else isFalse (fun he => by cases he; exact h rfl)
  | .error _, .ok _ => isFalse (fun he => by cases he)
  | .ok _, .error _ => isFalse (fun he => by cases he)

private theorem check_valid_syntax :
    isFullMatch "abc" "abc" = .ok true ∧
    isFullMatch "a.c" "axc" = .ok true ∧
    isFullMatch "a.c" "a\rc" = .ok true ∧
    isFullMatch "a.c" "a\nc" = .ok false ∧
    isFullMatch "\\n\\r\\t" "\n\r\t" = .ok true ∧
    isFullMatch "\\.\\*\\+\\?\\(\\)\\[\\]\\{\\}\\|\\^\\$\\\\" ".*+?()[]{}|^$\\" = .ok true ∧
    isFullMatch "]" "]" = .ok true ∧
    isFullMatch "[\\-]" "-" = .ok true ∧
    isFullMatch "[-]" "-" = .ok true ∧
    isFullMatch "[-a]" "-" = .ok true ∧
    isFullMatch "[-a]" "a" = .ok true ∧
    isFullMatch "[a-]" "-" = .ok true ∧
    isFullMatch "[a-]" "a" = .ok true ∧
    isFullMatch "[^-]" "x" = .ok true ∧
    isFullMatch "[^-]" "-" = .ok false ∧
    isFullMatch "[^-a]" "b" = .ok true ∧
    isFullMatch "[^-a]" "-" = .ok false ∧
    isFullMatch "[\\d-]+" "4-2" = .ok true ∧
    isFullMatch "[a-z][0-9][a-a]" "m7a" = .ok true ∧
    isFullMatch "[^a-z]" "Z" = .ok true ∧
    isFullMatch "[^a-z]" "k" = .ok false ∧
    isFullMatch "()" "" = .ok true ∧
    isFullMatch "(|)" "" = .ok true ∧
    isFullMatch "a|" "" = .ok true ∧
    isFullMatch "|a" "a" = .ok true ∧
    isFullMatch "(ab|cd)+" "abcdab" = .ok true ∧
    isFullMatch "ab?c" "ac" = .ok true ∧
    isFullMatch "ab?c" "abc" = .ok true ∧
    isFullMatch "ab?c" "abbc" = .ok false ∧
    isFullMatch "a{0}" "" = .ok true ∧
    isFullMatch "a{0,0}" "" = .ok true ∧
    isFullMatch "a{0}" "a" = .ok false ∧
    isFullMatch "a{3}" "aaa" = .ok true ∧
    isFullMatch "a{3}" "aa" = .ok false ∧
    isFullMatch "a{2,}" "a" = .ok false ∧
    isFullMatch "a{2,}" "aaaa" = .ok true ∧
    isFullMatch "a{1,3}" "" = .ok false ∧
    isFullMatch "a{1,3}" "aaa" = .ok true ∧
    isFullMatch "a{1,3}" "aaaa" = .ok false := by decide +kernel

private theorem check_ascii_shorthands :
    isFullMatch "\\d+" "0123456789" = .ok true ∧
    isFullMatch "\\d" "٣" = .ok false ∧
    isFullMatch "\\D" "٣" = .ok true ∧
    isFullMatch "\\w+" "azAZ09_" = .ok true ∧
    isFullMatch "\\w" "é" = .ok false ∧
    isFullMatch "\\W" "é" = .ok true ∧
    isFullMatch "\\s+" (String.ofList [' ', '\t', '\n', '\r', Char.ofNat 0x0B, Char.ofNat 0x0C]) = .ok true ∧
    isFullMatch "\\s" (String.ofList [Char.ofNat 0x00A0]) = .ok false ∧
    isFullMatch "\\s" "　" = .ok false ∧
    isFullMatch "\\S" (String.ofList [Char.ofNat 0x00A0]) = .ok true ∧
    isFullMatch "\\S" "　" = .ok true := by decide +kernel

private theorem check_anchors_and_leftmost_longest :
    isMatch "^abc" "abc" = .ok true ∧
    isMatch "^abc" "xabc" = .ok false ∧
    isMatch "^abc" "x\nabc" = .ok false ∧
    isMatch "abc$" "abc" = .ok true ∧
    isMatch "abc$" "abcx" = .ok false ∧
    isMatch "abc$" "abc\nx" = .ok false ∧
    isFullMatch "^$" "" = .ok true ∧
    findFirst "a|ab" "xxab" = .ok (some { matched := "ab", start := 2, stop := 4 }) ∧
    findFirst "ab|a" "xxab" = .ok (some { matched := "ab", start := 2, stop := 4 }) ∧
    findFirst "|a" "a" = .ok (some { matched := "a", start := 0, stop := 1 }) ∧
    findFirst "a|" "a" = .ok (some { matched := "a", start := 0, stop := 1 }) ∧
    findFirst "a.*c|b" "abxc" = .ok (some { matched := "abxc", start := 0, stop := 4 }) ∧
    findFirst "b|a.*c" "abxc" = .ok (some { matched := "abxc", start := 0, stop := 4 }) ∧
    findFirst "b" "éébc" = .ok (some { matched := "b", start := 2, stop := 3 }) ∧
    findAll "^" "ab" = .ok #[{ matched := "", start := 0, stop := 0 }] ∧
    findAll "$" "ab" = .ok #[{ matched := "", start := 2, stop := 2 }] := by
  decide +kernel

private theorem check_empty_matches_and_cycles :
    findAll "" "" = .ok #[{ matched := "", start := 0, stop := 0 }] ∧
    findAll "" "ab" = .ok #[
      { matched := "", start := 0, stop := 0 },
      { matched := "", start := 1, stop := 1 },
      { matched := "", start := 2, stop := 2 }
    ] ∧
    splitBy "" "ab" = .ok #["", "a", "b", ""] ∧
    replaceAll "" "ab" "-" = .ok "-a-b-" ∧
    findAll "a*" "" = .ok #[{ matched := "", start := 0, stop := 0 }] ∧
    findAll "a*" "ab" = .ok #[
      { matched := "a", start := 0, stop := 1 },
      { matched := "", start := 1, stop := 1 },
      { matched := "", start := 2, stop := 2 }
    ] ∧
    splitBy "a*" "ab" = .ok #["", "", "b", ""] ∧
    replaceAll "a*" "ab" ":" = .ok "::b:" ∧
    isFullMatch "(a*)*b" "aaaab" = .ok true ∧
    isFullMatch "(a*)*b" "aaaa" = .ok false ∧
    isFullMatch "()+" "" = .ok true ∧
    replaceAll "(\\d+)" "x12y3" "$1" = .ok "x$1y$1" := by decide +kernel

private theorem check_escape_class_group_errors :
    validate "\\" = .error .unexpectedEof ∧
    validate "abc\\" = .error .unexpectedEof ∧
    validate "[a\\" = .error .unexpectedEof ∧
    validate "[a-\\" = .error .unexpectedEof ∧
    validate "\\x" = .error (.invalidEscape 0) ∧
    validate "é\\x" = .error (.invalidEscape 1) ∧
    validate "a\\-" = .error (.invalidEscape 1) ∧
    validate "[\\x]" = .error (.invalidEscape 1) ∧
    validate "[a-\\q]" = .error (.invalidEscape 3) ∧
    validate "[" = .error (.unclosedClass 0) ∧
    validate "a[bc" = .error (.unclosedClass 1) ∧
    validate "[^" = .error (.unclosedClass 0) ∧
    validate "[a-" = .error (.unclosedClass 0) ∧
    validate "[\\d-" = .error (.unclosedClass 0) ∧
    validate "[]" = .error (.emptyClass 0) ∧
    validate "a[^]" = .error (.emptyClass 1) ∧
    validate "[z-a]" = .error (.invalidRange 1) ∧
    validate "a[9-0]" = .error (.invalidRange 2) ∧
    validate "[\\d-a]" = .error (.invalidClass 1) ∧
    validate "[a-\\w]" = .error (.invalidClass 3) ∧
    validate "(" = .error (.unclosedGroup 0) ∧
    validate "a(bc" = .error (.unclosedGroup 1) ∧
    validate "((a)" = .error (.unclosedGroup 0) ∧
    validate "((a" = .error (.unclosedGroup 1) ∧
    validate ")" = .error (.unmatchedCloseParen 0) ∧
    validate "a)b" = .error (.unmatchedCloseParen 1) ∧
    validate "(a))" = .error (.unmatchedCloseParen 3) := by decide +kernel

private theorem check_quantifier_errors :
    validate "*" = .error (.invalidQuantifier 0) ∧
    validate "+" = .error (.invalidQuantifier 0) ∧
    validate "?" = .error (.invalidQuantifier 0) ∧
    validate "{" = .error (.invalidQuantifier 0) ∧
    validate "}" = .error (.invalidQuantifier 0) ∧
    validate "a}" = .error (.invalidQuantifier 1) ∧
    validate "a{" = .error (.invalidQuantifier 1) ∧
    validate "a{}" = .error (.invalidQuantifier 1) ∧
    validate "a{2" = .error (.invalidQuantifier 1) ∧
    validate "a{2," = .error (.invalidQuantifier 1) ∧
    validate "a{2,3" = .error (.invalidQuantifier 1) ∧
    validate "a{,2}" = .error (.invalidQuantifier 1) ∧
    validate "a{3,2}" = .error (.invalidQuantifier 1) ∧
    validate "a{1001}" = .error (.invalidQuantifier 1) ∧
    validate "a{0,1001}" = .error (.invalidQuantifier 1) ∧
    validate "a**" = .error (.invalidQuantifier 2) ∧
    validate "a+?" = .error (.invalidQuantifier 2) ∧
    validate "a{1}{2}" = .error (.invalidQuantifier 4) ∧
    validate "^*" = .error (.invalidQuantifier 1) ∧
    validate "$+" = .error (.invalidQuantifier 1) ∧
    validate "|*" = .error (.invalidQuantifier 1) ∧
    validate "(*)" = .error (.invalidQuantifier 1) := by decide +kernel

private theorem check_pattern_too_large :
    validate "(a{1000}){1000}" = .error .patternTooLarge ∧
    validate "(a{100}){100}" = .error .patternTooLarge ∧
    validate "(a{1000}){0}" = .ok () ∧
    validate "()" = .ok () := by decide +kernel

end LeanSweProofs.Pure.RegExp
