import LeanSwe.Toml.Types
import LeanSweProofs.Toml.Model
import LeanSwe.Toml.Impl
import LeanSwe.NumParse.Types
import LeanSweProofs.NumParse.Model

/-!
Core invariants, error classification, well-formedness, and `ValidNumApi` for `LeanSwe/Toml`.

Combines parser error validity (`ParseErrOK`) and builder well-formedness (`EntriesWF`) into a
single `PostOK` monadic traversal.
-/

namespace LeanSwe.Toml.Proofs

open LeanSwe.Toml LeanSwe.Toml.Model LeanSwe.Toml.Impl LeanSwe.NumParse LeanSwe.NumParse.Model

@[simp] theorem isBareKeyCharImpl_eq (c : Char) : isBareKeyCharImpl c = isBareKeyChar c := rfl
@[simp] theorem isDisallowedControlImpl_eq (c : Char) : isDisallowedControlImpl c = isDisallowedControl c := rfl
@[simp] theorem validTomlDateImpl_eq (d : Std.Time.PlainDate) : validTomlDateImpl d = validTomlDate d := rfl
@[simp] theorem validTomlOffsetImpl_eq (o : Std.Time.TimeZone.Offset) : validTomlOffsetImpl o = validTomlOffset o := rfl
@[simp] theorem isValidBareKeyImpl_eq (s : String) : isValidBareKeyImpl s = isValidBareKey s := rfl
@[simp] theorem hexDigitUpperImpl_eq (n : Nat) : hexDigitUpperImpl n = hexDigitUpper n := rfl
@[simp] theorem escapeBasicCharImpl_eq (b : Bool) (c : Char) : escapeBasicCharImpl b c = escapeBasicChar b c := rfl
@[simp] theorem escapeBasicBodyImpl_eq (b : Bool) (s : String) : escapeBasicBodyImpl b s = escapeBasicBody b s := rfl
@[simp] theorem padNatZeroImpl_eq (w n : Nat) : padNatZeroImpl w n = padNatZero w n := rfl
@[simp] theorem lookupKeyListImpl_eq (k : String) : ∀ xs, lookupKeyListImpl k xs = lookupKeyList k xs
  | [] => rfl
  | (k', v) :: rest => by simp only [lookupKeyListImpl, lookupKeyList, lookupKeyListImpl_eq k rest]
@[simp] theorem lookupKeyImpl_eq (k : String) (t : TomlTable) : lookupKeyImpl k t = lookupKey k t :=
  lookupKeyListImpl_eq k t.toList

/-- Bundle of `NumParse` specification proofs assumed for a parametric `numApi : NumParseApi`. -/
structure ValidNumApi (numApi : NumParseApi) : Prop where
  /-- Errors returned by `numApi` carry non-empty diagnostic messages. -/
  onError : ∀ s : String,
    (∀ e, numApi.parseInt s = .error e → e.message ≠ "") ∧
    (∀ e, numApi.parseInt64 s = .error e → e.message ≠ "") ∧
    (∀ e, numApi.parseFloat s = .error e → e.message ≠ "")
  /-- `parseInt64` refines `parseInt64Model` with non-empty error messages. -/
  parseInt64 : ∀ s : String, allowedParseInt64 s (numApi.parseInt64 s)
  /-- `parseFloat` refines `parseFloatModel` up to `FloatBitMatch` with non-empty error messages. -/
  parseFloat : ∀ s : String,
    match numApi.parseFloat s, parseFloatModel s with
    | .ok actual, .ok expected => FloatBitMatch expected actual
    | .error e, .error expectedKind => e.kind = expectedKind ∧ e.message ≠ ""
    | _, _ => False
  /-- `formatInt` emits underscore-free decimal text that round-trips through `parseIntModel`, `parseInt`, and `parseInt64`. -/
  formatInt : ∀ n : Int,
    !(numApi.formatInt n).contains '_' ∧
    parseIntModel (numApi.formatInt n) = .ok n ∧
    numApi.parseInt (numApi.formatInt n) = .ok n ∧
    (if inInt64Range n then numApi.parseInt64 (numApi.formatInt n) = .ok (Int64.ofInt n)
     else match numApi.parseInt64 (numApi.formatInt n) with
       | .error e => e.kind = .overflow ∧ e.message ≠ ""
       | .ok _ => False)
  /-- `formatFloat` satisfies `FloatFormatSpec` and round-trips through `parseFloat`. -/
  formatFloat : ∀ x : Float,
    FloatFormatSpec x (numApi.formatFloat x) ∧
    match numApi.parseFloat (numApi.formatFloat x) with
    | .ok y => FloatBitMatch x y ∧ FloatEquiv x y
    | .error _ => False
  /-- `formatInt` emits canonical signed decimal characters (`'-'` or `'0'..'9'`). -/
  formatIntChars : ∀ n : Int, (numApi.formatInt n).toList.all (fun c => isAsciiDigit c || c == '-') = true

/-- `nonEmptyMsg` always returns a non-empty string. -/
@[simp] theorem nonEmptyMsg_nonEmpty (msg : String) : (!(nonEmptyMsg msg).isEmpty) = true := by
  unfold nonEmptyMsg; split
  · decide
  · rename_i h; simp [h]

/-- Errors built by `mkErr` always have non-empty messages. -/
@[simp] theorem mkErr_nonEmpty (kind : TomlErrorKind) (msg : String)
    (line : Option Nat := none) (col : Option Nat := none) (path : Option String := none) :
    (!(mkErr kind msg line col path).message.isEmpty) = true := nonEmptyMsg_nonEmpty msg

/-- Combined error invariant: non-empty diagnostic message and parser-only error kind. -/
def ParseErrOK (e : TomlError) : Prop :=
  !e.message.isEmpty = true ∧ e.kind ≠ .missingField ∧ e.kind ≠ .typeMismatch ∧ e.kind ≠ .decodeError

/-- Constructor lemma for `mkErr` satisfying `ParseErrOK`. -/
@[simp] theorem parseErrOK_mkErr {k : TomlErrorKind} {msg : String} {line col : Option Nat} {path : Option String}
    (hk1 : k ≠ .missingField := by decide) (hk2 : k ≠ .typeMismatch := by decide) (hk3 : k ≠ .decodeError := by decide) :
    ParseErrOK (mkErr k msg line col path) := ⟨nonEmptyMsg_nonEmpty msg, hk1, hk2, hk3⟩

/-- Unified total correctness predicate: `P` on `.ok`, `ParseErrOK` on `.error`. -/
def PostOK {α : Type} (P : α → Prop) : Except TomlError α → Prop
  | .ok a => P a
  | .error e => ParseErrOK e

private theorem postOK_bind {α β : Type} {P : α → Prop} {Q : β → Prop} {x : Except TomlError α} {f : α → Except TomlError β}
    (hx : PostOK P x) (hf : ∀ a, P a → PostOK Q (f a)) : PostOK Q (x >>= f) := by
  cases x with | error _ => exact hx | ok a => exact hf a hx

private theorem postOK_err {α : Type} {P : α → Prop} {x : Except TomlError α} (hx : PostOK P x) {e : TomlError} (h : x = .error e) : ParseErrOK e := by rw [h] at hx; exact hx
private theorem postOK_ok {α : Type} {P : α → Prop} {x : Except TomlError α} (hx : PostOK P x) {a : α} (h : x = .ok a) : P a := by rw [h] at hx; exact hx

/-- Check whether key `k` appears in builder association list `entries`. -/
def assocHasKey (k : String) : List (String × Node) → Bool
  | [] => false
  | (k', _) :: rest => k == k' || assocHasKey k rest

/-- Check that builder association list `entries` has pairwise distinct keys. -/
def entriesNoDup : List (String × Node) → Bool
  | [] => true
  | (k, _) :: rest => !assocHasKey k rest && entriesNoDup rest

mutual
  /-- Computable well-formedness check for a builder `Node`. -/
  def wellFormedNodeBool : Node → Bool
    | .leaf v => wellFormedValueBool v
    | .table _ entries => entriesNoDup entries && wellFormedNodeListBool entries
    | .aot elems => wellFormedAotBool elems
  /-- Computable well-formedness check for a list of `(String × Node)` entries. -/
  def wellFormedNodeListBool : List (String × Node) → Bool
    | [] => true
    | (_, n) :: rest => wellFormedNodeBool n && wellFormedNodeListBool rest
  /-- Computable well-formedness check for `[[aot]]` table element builders. -/
  def wellFormedAotBool : List (List (String × Node)) → Bool
    | [] => true
    | e :: rest => (entriesNoDup e && wellFormedNodeListBool e) && wellFormedAotBool rest
end

/-- Combined well-formedness invariant on a builder entry list (`entriesNoDup` and well-formed children). -/
def EntriesWF (entries : List (String × Node)) : Prop := entriesNoDup entries = true ∧ wellFormedNodeListBool entries = true

private theorem assocHasKey_eq_hasKeyList (k : String) (entries : List (String × Node)) :
    hasKeyList k (entriesToTomlList entries) = assocHasKey k entries := by
  induction entries with | nil => rfl | cons _ _ ih => simp [entriesToTomlList, hasKeyList, assocHasKey, ih]

private theorem entriesNoDup_implies_noDupKeys (entries : List (String × Node)) (h : entriesNoDup entries = true) :
    noDupKeysBool (entriesToTomlList entries) = true := by
  induction entries with
  | nil => rfl
  | cons _ tl ih =>
    simp only [entriesNoDup, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [entriesToTomlList, noDupKeysBool, Bool.and_eq_true, Bool.not_eq_true', assocHasKey_eq_hasKeyList]
    exact ⟨h.1, ih h.2⟩

mutual
  private theorem wellFormedNode_implies_value (n : Node) (h : wellFormedNodeBool n = true) :
      wellFormedValueBool (nodeToTomlValue n) = true := by
    cases n with
    | leaf v => simpa [wellFormedNodeBool, nodeToTomlValue] using h
    | table _ entries =>
      simp only [wellFormedNodeBool, nodeToTomlValue, wellFormedValueBool, Bool.and_eq_true] at h ⊢
      exact ⟨entriesNoDup_implies_noDupKeys entries h.1, wellFormedNodeList_implies_value entries h.2⟩
    | aot elems => simpa [wellFormedNodeBool, nodeToTomlValue, wellFormedValueBool] using wellFormedAot_implies_value elems h
  termination_by sizeOf n
  private theorem wellFormedNodeList_implies_value :
      (entries : List (String × Node)) → wellFormedNodeListBool entries = true →
      wellFormedValueBool.wellFormedTableListBool (entriesToTomlList entries) = true
    | [], _ => rfl
    | (_, n) :: tl, h => by
      simp only [wellFormedNodeListBool, entriesToTomlList, wellFormedValueBool.wellFormedTableListBool, Bool.and_eq_true] at h ⊢
      exact ⟨wellFormedNode_implies_value n h.1, wellFormedNodeList_implies_value tl h.2⟩
  termination_by entries => sizeOf entries
  private theorem wellFormedAot_implies_value :
      (elems : List (List (String × Node))) → wellFormedAotBool elems = true →
      wellFormedValueBool.wellFormedListBool (aotElemsToToml elems) = true
    | [], _ => rfl
    | e :: rest, h => by
      simp only [wellFormedAotBool, aotElemsToToml, wellFormedValueBool.wellFormedListBool, wellFormedValueBool, Bool.and_eq_true] at h ⊢
      exact ⟨⟨entriesNoDup_implies_noDupKeys e h.1.1, wellFormedNodeList_implies_value e h.1.2⟩, wellFormedAot_implies_value rest h.2⟩
  termination_by elems => sizeOf elems
end

/-- `EntriesWF entries` implies `WellFormedTable (entriesToTomlList entries).toArray`. -/
theorem entriesWF_implies_wellFormedTable (entries : List (String × Node)) (h : EntriesWF entries) :
    WellFormedTable (entriesToTomlList entries).toArray := by
  simp only [WellFormedTable, wellFormedTableBool, Bool.and_eq_true]
  exact ⟨entriesNoDup_implies_noDupKeys entries h.1, wellFormedNodeList_implies_value entries h.2⟩

private theorem assocHasKey_assocSetNode (k k' : String) (v : Node) (entries : List (String × Node)) :
    assocHasKey k (assocSetNode k' v entries) = (k == k' || assocHasKey k entries) := by
  induction entries with
  | nil => simp [assocSetNode, assocHasKey]
  | cons hd _ ih =>
    rcases hd with ⟨kh, _⟩; simp only [assocSetNode]
    by_cases heq : (k' == kh) = true
    · have hk := eq_of_beq heq; subst hk; simp [assocHasKey]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, assocHasKey, ih]; cases (k == kh) <;> cases (k == k') <;> simp

private theorem entriesNoDup_assocSetNode (k : String) (v : Node) (entries : List (String × Node))
    (h : entriesNoDup entries = true) : entriesNoDup (assocSetNode k v entries) = true := by
  induction entries with
  | nil => simp [assocSetNode, entriesNoDup, assocHasKey]
  | cons hd tl ih =>
    rcases hd with ⟨kh, _⟩; simp only [entriesNoDup, Bool.and_eq_true, Bool.not_eq_true'] at h; simp only [assocSetNode]
    by_cases heq : (k == kh) = true
    · simpa [heq, entriesNoDup] using h
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, entriesNoDup, Bool.and_eq_true, Bool.not_eq_true', assocHasKey_assocSetNode, Bool.or_eq_false_iff]
      have hne : (kh == k) = false := by
        cases hkh : (kh == k)
        · rfl
        · have hk := eq_of_beq hkh; subst hk; simp at heq
      exact ⟨⟨hne, h.1⟩, ih h.2⟩

private theorem wellFormedNodeListBool_assocSetNode (k : String) (v : Node) (entries : List (String × Node))
    (hent : wellFormedNodeListBool entries = true) (hv : wellFormedNodeBool v = true) :
    wellFormedNodeListBool (assocSetNode k v entries) = true := by
  induction entries with
  | nil => simp [assocSetNode, wellFormedNodeListBool, hv]
  | cons _ _ ih =>
    simp only [wellFormedNodeListBool, Bool.and_eq_true] at hent
    simp only [assocSetNode]; split <;> simp [wellFormedNodeListBool, hv, hent.1, hent.2, ih hent.2]

private theorem entriesWF_assocSetNode (k : String) (v : Node) (entries : List (String × Node))
    (hent : EntriesWF entries) (hv : wellFormedNodeBool v = true) : EntriesWF (assocSetNode k v entries) :=
  ⟨entriesNoDup_assocSetNode k v entries hent.1, wellFormedNodeListBool_assocSetNode k v entries hent.2 hv⟩

private theorem assocLookupNode_wellFormed (k : String) (entries : List (String × Node)) (n : Node)
    (hent : wellFormedNodeListBool entries = true) (hl : assocLookupNode k entries = some n) : wellFormedNodeBool n = true := by
  induction entries with
  | nil => simp [assocLookupNode] at hl
  | cons _ _ ih =>
    simp only [wellFormedNodeListBool, Bool.and_eq_true] at hent; simp only [assocLookupNode] at hl
    split at hl
    · cases hl; exact hent.1
    · exact ih hent.2 hl

private theorem assocHasKey_inlineListToNodes (k' : String) (l : List (String × TomlValue)) :
    assocHasKey k' (inlineListToNodes l) = hasKeyList k' l := by
  induction l with | nil => rfl | cons _ _ ih => simp [inlineListToNodes, assocHasKey, hasKeyList, ih]

mutual
  private theorem wellFormedValue_implies_inlineNode :
      (v : TomlValue) → wellFormedValueBool v = true → wellFormedNodeBool (valueToInlineNode v) = true
    | .table t, hv => by
      simp only [wellFormedValueBool, Bool.and_eq_true] at hv
      have hent := wellFormedTableList_implies_inlineNodes t.toList hv.1 hv.2
      simp only [valueToInlineNode, wellFormedNodeBool, Bool.and_eq_true]; exact hent
    | .string _, hv | .int _, hv | .float _, hv | .bool _, hv
    | .offsetDateTime _, hv | .localDateTime _, hv | .localDate _, hv
    | .localTime _, hv | .array _, hv => by simpa [valueToInlineNode, wellFormedNodeBool] using hv
  termination_by v => sizeOf v
  decreasing_by exact Nat.lt_trans (sizeOf_toList_lt_array t) (by simp +arith)
  private theorem wellFormedTableList_implies_inlineNodes :
      (entries : List (String × TomlValue)) → noDupKeysBool entries = true →
      wellFormedValueBool.wellFormedTableListBool entries = true → EntriesWF (inlineListToNodes entries)
    | [], _, _ => ⟨rfl, rfl⟩
    | (_, v) :: tl, hnd, hwf => by
      simp only [noDupKeysBool, wellFormedValueBool.wellFormedTableListBool, Bool.and_eq_true, Bool.not_eq_true'] at hnd hwf
      have hrest := wellFormedTableList_implies_inlineNodes tl hnd.2 hwf.2
      simp only [inlineListToNodes, EntriesWF, entriesNoDup, wellFormedNodeListBool, Bool.and_eq_true, Bool.not_eq_true', assocHasKey_inlineListToNodes]
      exact ⟨⟨hnd.1, hrest.1⟩, ⟨wellFormedValue_implies_inlineNode v hwf.1, hrest.2⟩⟩
  termination_by entries => sizeOf entries
end

private theorem wellFormedListBool_reverse (xs : List TomlValue) (h : wellFormedValueBool.wellFormedListBool xs = true) :
    wellFormedValueBool.wellFormedListBool xs.reverse = true := by
  have happ : ∀ l1 l2 : List TomlValue, wellFormedValueBool.wellFormedListBool l1 = true →
      wellFormedValueBool.wellFormedListBool l2 = true → wellFormedValueBool.wellFormedListBool (l1 ++ l2) = true := by
    intro l1 l2 h1 h2; induction l1 with
    | nil => exact h2
    | cons _ _ ih =>
      simp only [wellFormedValueBool.wellFormedListBool, Bool.and_eq_true] at h1
      simp only [List.cons_append, wellFormedValueBool.wellFormedListBool, Bool.and_eq_true]; exact ⟨h1.1, ih h1.2⟩
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [wellFormedValueBool.wellFormedListBool, Bool.and_eq_true] at h
    simp only [List.reverse_cons]; exact happ tl.reverse [x] (ih h.2) (by simp [wellFormedValueBool.wellFormedListBool, h.1])

private theorem wellFormedAotBool_append_empty (l : List (List (String × Node))) (h : wellFormedAotBool l = true) :
    wellFormedAotBool (l ++ [[]]) = true := by
  induction l with
  | nil => simp [wellFormedAotBool, entriesNoDup, wellFormedNodeListBool]
  | cons _ _ ih => simp only [List.cons_append, wellFormedAotBool, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih h.2⟩

private theorem normalizeCharsAux_post (line col : Nat) (acc cs : List Char) :
    PostOK (fun _ => True) (normalizeCharsAux line col acc cs) := by
  fun_induction normalizeCharsAux line col acc cs <;>
    first | trivial | exact parseErrOK_mkErr | assumption

private theorem normalizeChars_post (line col : Nat) (cs : List Char) : PostOK (fun _ => True) (normalizeChars line col cs) :=
  normalizeCharsAux_post line col [] cs

private theorem parseUnicodeHex_post (count : Nat) (cs : List Char) : PostOK (fun _ => True) (parseUnicodeHex count cs) := by
  unfold parseUnicodeHex; cases takeHexDigits count 0 cs with
  | none => exact parseErrOK_mkErr
  | some _ => dsimp only; split <;> first | exact parseErrOK_mkErr | trivial

private theorem parseBasicEscape_post (cs : List Char) : PostOK (fun _ => True) (parseBasicEscape cs) := by
  unfold parseBasicEscape; split <;> first | trivial | exact parseUnicodeHex_post _ _ | exact parseErrOK_mkErr

private theorem parseBasicStringBodyFuel_post (fuel : Nat) (acc cs : List Char) : PostOK (fun _ => True) (parseBasicStringBodyFuel fuel acc cs) := by
  fun_induction parseBasicStringBodyFuel fuel acc cs with
  | case1 | case2 | case3 => exact parseErrOK_mkErr
  | case4 => trivial
  | case5 _ _ _ ih => exact postOK_bind (parseBasicEscape_post _) fun ⟨ch, afterEsc⟩ _ => ih ch afterEsc
  | case6 _ _ _ _ _ _ _ ih => exact ih

private theorem parseLiteralStringBody_post (acc cs : List Char) : PostOK (fun _ => True) (parseLiteralStringBody acc cs) := by
  fun_induction parseLiteralStringBody acc cs with
  | case1 | case2 => exact parseErrOK_mkErr | case3 => trivial | case4 _ _ _ _ _ ih => exact ih

private theorem parseMultilineBasicBodyFuel_post (fuel : Nat) (acc cs : List Char) : PostOK (fun _ => True) (parseMultilineBasicBodyFuel fuel acc cs) := by
  fun_induction parseMultilineBasicBodyFuel fuel acc cs <;>
    first | exact parseErrOK_mkErr | trivial | assumption | exact postOK_err (parseBasicEscape_post _) ‹parseBasicEscape _ = .error _›

private theorem parseMultilineLiteralBodyFuel_post (fuel : Nat) (acc cs : List Char) : PostOK (fun _ => True) (parseMultilineLiteralBodyFuel fuel acc cs) := by
  fun_induction parseMultilineLiteralBodyFuel fuel acc cs <;> first | exact parseErrOK_mkErr | trivial | assumption

private theorem parseKeySegment_post (cs : List Char) : PostOK (fun _ => True) (parseKeySegment cs) := by
  unfold parseKeySegment; split <;> first | exact parseErrOK_mkErr | exact parseBasicStringBodyFuel_post _ _ _ | exact parseLiteralStringBody_post _ _ | (dsimp only; split <;> first | exact parseErrOK_mkErr | trivial)

private theorem parseDottedKeyFuel_post (fuel : Nat) (cs : List Char) : PostOK (fun _ => True) (parseDottedKeyFuel fuel cs) := by
  induction fuel generalizing cs with
  | zero => exact parseErrOK_mkErr
  | succ _ ih =>
    unfold parseDottedKeyFuel; refine postOK_bind (parseKeySegment_post _) fun _ _ => ?_
    dsimp only; split <;> first | (exact postOK_bind (ih _) fun _ _ => trivial) | trivial

private theorem parseDatePart_post (cs : List Char) : PostOK (fun p => validTomlDate p.1 = true) (parseDatePart cs) := by
  unfold parseDatePart; repeat (first | assumption | exact parseErrOK_mkErr | split)

private theorem parseTimePart_post (cs : List Char) : PostOK (fun p => validTomlTime p.1 = true) (parseTimePart cs) := by
  unfold parseTimePart; iterate 5 (split <;> try exact parseErrOK_mkErr)
  rename_i hss; split <;> (try dsimp only; try split) <;> first
    | exact parseErrOK_mkErr
    | (show validTomlTime _ = true; simp only [validTomlTime, Std.Time.Second.Ordinal.ofNat, Std.Time.Internal.Bounded.LE.ofNat]; exact decide_eq_true_eq.mpr (Int.ofNat_le.mpr hss))

private theorem parseOffsetPart_post (cs : List Char) : PostOK (fun o => validTomlOffset o = true) (parseOffsetPart cs) := by
  unfold parseOffsetPart; split
  · show validTomlOffset _ = true; decide
  · show validTomlOffset _ = true; decide
  · iterate 2 (split <;> try exact parseErrOK_mkErr)
    dsimp only; split
    · generalize Std.Time.TimeZone.Offset.ofSeconds _ = off; by_cases hv : validTomlOffset off = true <;> simp [hv, PostOK]
    · exact parseErrOK_mkErr
  · exact parseErrOK_mkErr

private theorem parseDateTimeChars_post (cs : List Char) (res : Except TomlError TomlValue) (h : parseDateTimeChars cs = some res) :
    PostOK (fun v => wellFormedValueBool v = true) res := by
  unfold parseDateTimeChars at h
  by_cases hdp : hasDatePrefix cs = true
  · simp only [hdp, ↓reduceIte] at h; have hdate := parseDatePart_post cs
    cases hd : parseDatePart cs with
    | error _ => rw [hd] at h hdate; cases h; exact hdate
    | ok drem =>
      rcases drem with ⟨d, _ | ⟨_, timeCs⟩⟩ <;> rw [hd] at h hdate
      · cases h; exact hdate
      · have hd_ok : validTomlDate d = true := hdate
        dsimp only at h; split at h <;> try (cases h; exact parseErrOK_mkErr)
        have htime := parseTimePart_post timeCs
        cases ht : parseTimePart timeCs with
        | error _ => rw [ht] at h htime; cases h; exact htime
        | ok trem =>
          rcases trem with ⟨tm, _ | ⟨oc, orest⟩⟩ <;> rw [ht] at h htime
          · have ht_ok : validTomlTime tm = true := htime
            cases h; simp [PostOK, wellFormedValueBool, validTomlDateTime, hd_ok, ht_ok]
          · have ht_ok : validTomlTime tm = true := htime
            dsimp only at h; have hoff := parseOffsetPart_post (oc :: orest)
            cases ho : parseOffsetPart (oc :: orest) with
            | error _ => rw [ho] at h hoff; cases h; exact hoff
            | ok off =>
              rw [ho] at h hoff; cases h; have ho_ok : validTomlOffset off = true := hoff
              simp [PostOK, wellFormedValueBool, validTomlOffsetDateTime, validTomlDateTime, hd_ok, ht_ok, ho_ok]
  · simp only [hdp, Bool.false_eq_true, ↓reduceIte] at h; split at h
    · have htime := parseTimePart_post cs
      cases ht : parseTimePart cs with
      | error _ => rw [ht] at h htime; cases h; exact htime
      | ok trem => rcases trem with ⟨_, _ | _⟩ <;> rw [ht] at h htime <;> cases h <;> first | exact htime | exact parseErrOK_mkErr
    · split at h <;> cases h; exact parseErrOK_mkErr

private theorem mapNumParseErr_err_ok (ne : NumParseError) : ParseErrOK (mapNumParseErr ne) := by
  unfold mapNumParseErr; cases ne.kind <;> exact parseErrOK_mkErr

private theorem classifyScalarChars_post (numApi : CharNumApi) (cs : List Char) :
    PostOK (fun v => wellFormedValueBool v = true) (classifyScalarChars numApi cs) := by
  unfold classifyScalarChars; split <;> first | exact parseErrOK_mkErr | rfl | (
    cases hdt : parseDateTimeChars cs with
    | some res => exact parseDateTimeChars_post cs res hdt
    | none =>
      dsimp only; split
      · cases numApi.parseFloatChars cs with | ok _ => rfl | error ne => exact mapNumParseErr_err_ok ne
      · split
        · exact parseErrOK_mkErr
        · cases numApi.parseInt64Chars cs with | ok _ => rfl | error ne => exact mapNumParseErr_err_ok ne)

private theorem insertDottedEntries_post (fullPath : List String) (entries : List (String × Node)) (relPath : List String)
    (newNode : Node) (hent : EntriesWF entries) (hnew : wellFormedNodeBool newNode = true) :
    PostOK EntriesWF (insertDottedEntries fullPath entries relPath newNode) := by
  induction relPath generalizing entries with
  | nil => exact parseErrOK_mkErr
  | cons k rest ih =>
    cases rest <;> unfold insertDottedEntries <;> cases hl : assocLookupNode k entries
    · exact entriesWF_assocSetNode k newNode entries hent hnew
    · rename_i n; cases n with | table kind _ => cases kind <;> exact parseErrOK_mkErr | leaf v => cases v <;> exact parseErrOK_mkErr | aot _ => exact parseErrOK_mkErr
    · exact postOK_bind (ih [] ⟨rfl, rfl⟩) fun sub hw => entriesWF_assocSetNode k (.table .dotted sub) entries hent (by simp [wellFormedNodeBool, hw.1, hw.2])
    · rename_i n; cases n with
      | leaf v => cases v <;> exact parseErrOK_mkErr
      | aot _ => exact parseErrOK_mkErr
      | table kind sub =>
        have hwl := assocLookupNode_wellFormed k entries _ hent.2 hl; simp only [wellFormedNodeBool, Bool.and_eq_true] at hwl
        cases kind with
        | explicit | inline => exact parseErrOK_mkErr
        | subtableImplicit | dotted => exact postOK_bind (ih sub hwl) fun nextSub hw => entriesWF_assocSetNode k (.table .dotted nextSub) entries hent (by simp [wellFormedNodeBool, hw.1, hw.2])

private theorem parseValArrInline_post (numApi : CharNumApi) (fuel : Nat) :
    (∀ cs, PostOK (fun p => wellFormedValueBool p.1 = true) (parseValueFuel numApi fuel cs)) ∧
    (∀ cs revAcc, wellFormedValueBool.wellFormedListBool revAcc = true → PostOK (fun p => wellFormedValueBool p.1 = true) (parseArrayFuel numApi fuel cs revAcc)) ∧
    (∀ cs entries, EntriesWF entries → PostOK (fun p => wellFormedValueBool p.1 = true) (parseInlineTableFuel numApi fuel cs entries)) := by
  induction fuel with
  | zero => exact ⟨fun _ => parseErrOK_mkErr, fun _ _ _ => parseErrOK_mkErr, fun _ _ _ => parseErrOK_mkErr⟩
  | succ _ ih =>
    rcases ih with ⟨ihVal, ihArr, ihInl⟩; refine ⟨?_, ?_, ?_⟩
    · intro cs; unfold parseValueFuel; split
      · exact postOK_bind (parseMultilineBasicBodyFuel_post _ _ _) fun _ _ => rfl
      · exact postOK_bind (parseBasicStringBodyFuel_post _ _ _) fun _ _ => rfl
      · exact postOK_bind (parseMultilineLiteralBodyFuel_post _ _ _) fun _ _ => rfl
      · exact postOK_bind (parseLiteralStringBody_post _ _) fun _ _ => rfl
      · exact ihArr _ [] rfl
      · split <;> first | (show wellFormedValueBool (.table #[]) = true; decide) | exact ihInl _ [] ⟨rfl, rfl⟩
      · exact postOK_bind (classifyScalarChars_post numApi _) fun _ hv => hv
    · intro cs revAcc hacc; unfold parseArrayFuel; split
      · exact wellFormedListBool_reverse revAcc hacc
      · exact parseErrOK_mkErr
      · refine postOK_bind (ihVal _) fun ⟨v1, _⟩ hv1 => ?_
        have hnext : wellFormedValueBool.wellFormedListBool (v1 :: revAcc) = true := by simp [wellFormedValueBool.wellFormedListBool, hv1, hacc]
        dsimp only; split <;> first | exact ihArr _ (v1 :: revAcc) hnext | exact wellFormedListBool_reverse (v1 :: revAcc) hnext | exact parseErrOK_mkErr
    · intro cs entries hent; unfold parseInlineTableFuel; dsimp only
      refine postOK_bind (parseDottedKeyFuel_post _ _) fun ⟨relPath, _⟩ _ => ?_; dsimp only; split
      · refine postOK_bind (ihVal _) fun ⟨v1, _⟩ hv1 => ?_
        refine postOK_bind (insertDottedEntries_post relPath entries relPath _ hent (wellFormedValue_implies_inlineNode v1 hv1)) fun nextEntries hnext => ?_
        dsimp only; split
        · split <;> first | exact parseErrOK_mkErr | exact ihInl _ nextEntries hnext
        · simpa [PostOK, wellFormedTable_iff_value, WellFormedValue] using entriesWF_implies_wellFormedTable nextEntries hnext
        · exact parseErrOK_mkErr
      · exact parseErrOK_mkErr

private theorem mapLastAot_post (f : List (String × Node) → Except TomlError (List (String × Node)))
    (hf : ∀ x, EntriesWF x → PostOK EntriesWF (f x)) (elems : List (List (String × Node))) (hw : wellFormedAotBool elems = true) :
    PostOK (fun next => wellFormedAotBool next = true) (mapLastAot f elems) := by
  induction elems with
  | nil => exact parseErrOK_mkErr
  | cons hd tl ih =>
    cases tl <;> unfold mapLastAot
    · have hhd : EntriesWF hd := by simp only [wellFormedAotBool, Bool.and_eq_true] at hw; exact hw.1
      exact postOK_bind (hf hd hhd) fun u hu => by simp [PostOK, wellFormedAotBool, hu.1, hu.2]
    · rename_i hd2 tl2; unfold wellFormedAotBool at hw; have hparts := Bool.and_eq_true_iff.mp hw
      exact postOK_bind (ih hparts.2) fun u hu => Bool.and_eq_true_iff.mpr ⟨hparts.1, hu⟩

private theorem applyHeaderLeaf_post (mode : HeaderMode) (fullPath : List String) (entries : List (String × Node)) (k : String) (hent : EntriesWF entries) :
    PostOK EntriesWF (applyHeaderLeaf mode fullPath entries k) := by
  unfold applyHeaderLeaf; cases mode <;> cases hl : assocLookupNode k entries
  · exact entriesWF_assocSetNode k (.table .explicit []) entries hent (by simp [wellFormedNodeBool, entriesNoDup, wellFormedNodeListBool])
  · rename_i n; have hwl := assocLookupNode_wellFormed k entries _ hent.2 hl
    cases n with
    | leaf v => cases v <;> exact parseErrOK_mkErr | aot _ => exact parseErrOK_mkErr
    | table kind sub =>
      simp only [wellFormedNodeBool, Bool.and_eq_true] at hwl
      cases kind with
      | subtableImplicit => exact entriesWF_assocSetNode k (.table .explicit sub) entries hent (by simp [wellFormedNodeBool, hwl.1, hwl.2])
      | explicit | dotted | inline => exact parseErrOK_mkErr
  · exact entriesWF_assocSetNode k (.aot [[]]) entries hent (by simp [wellFormedNodeBool, wellFormedAotBool, entriesNoDup, wellFormedNodeListBool])
  · rename_i n; have hwl := assocLookupNode_wellFormed k entries _ hent.2 hl
    cases n with
    | leaf v => cases v <;> exact parseErrOK_mkErr | table kind _ => cases kind <;> exact parseErrOK_mkErr
    | aot elems => exact entriesWF_assocSetNode k (.aot (elems ++ [[]])) entries hent (by simp [wellFormedNodeBool, wellFormedAotBool_append_empty elems hwl])

private theorem applyHeader_post (mode : HeaderMode) (fullPath : List String) (entries : List (String × Node)) (path : List String) (hent : EntriesWF entries) :
    PostOK EntriesWF (applyHeader mode fullPath entries path) := by
  induction path generalizing entries with
  | nil => cases mode <;> exact parseErrOK_mkErr
  | cons k rest ih =>
    cases rest with
    | nil => exact applyHeaderLeaf_post mode fullPath entries k hent
    | cons _ _ =>
      unfold applyHeader; cases hl : assocLookupNode k entries with
      | none => exact postOK_bind (ih [] ⟨rfl, rfl⟩) fun sub hw => entriesWF_assocSetNode k (.table .subtableImplicit sub) entries hent (by simp [wellFormedNodeBool, hw.1, hw.2])
      | some n =>
        have hwl := assocLookupNode_wellFormed k entries _ hent.2 hl
        cases n with
        | leaf v => cases v <;> exact parseErrOK_mkErr
        | table kind sub =>
          simp only [wellFormedNodeBool, Bool.and_eq_true] at hwl
          cases kind with
          | inline => exact parseErrOK_mkErr
          | explicit | subtableImplicit | dotted => exact postOK_bind (ih sub hwl) fun nextSub hw => entriesWF_assocSetNode k (.table _ nextSub) entries hent (by simp [wellFormedNodeBool, hw.1, hw.2])
        | aot elems => exact postOK_bind (mapLastAot_post _ ih elems hwl) fun nextElems hw => entriesWF_assocSetNode k (.aot nextElems) entries hent (by simp [wellFormedNodeBool, hw])

private theorem insertAtActivePath_post (fullPath : List String) (entries : List (String × Node)) (activePath relPath : List String)
    (valNode : Node) (hent : EntriesWF entries) (hval : wellFormedNodeBool valNode = true) :
    PostOK EntriesWF (insertAtActivePath fullPath entries activePath relPath valNode) := by
  induction activePath generalizing entries with
  | nil => exact insertDottedEntries_post fullPath entries relPath valNode hent hval
  | cons k _ ih =>
    unfold insertAtActivePath; cases hl : assocLookupNode k entries with
    | none => exact parseErrOK_mkErr
    | some n =>
      have hwl := assocLookupNode_wellFormed k entries _ hent.2 hl
      cases n with
      | leaf _ => exact parseErrOK_mkErr
      | table kind sub =>
        simp only [wellFormedNodeBool, Bool.and_eq_true] at hwl
        exact postOK_bind (ih sub hwl) fun nextSub hw => entriesWF_assocSetNode k (.table kind nextSub) entries hent (by simp [wellFormedNodeBool, hw.1, hw.2])
      | aot elems => exact postOK_bind (mapLastAot_post _ ih elems hwl) fun nextElems hw => entriesWF_assocSetNode k (.aot nextElems) entries hent (by simp [wellFormedNodeBool, hw])

private theorem consumeStatementEnd_post (cs : List Char) : PostOK (fun _ => True) (consumeStatementEnd cs) := by
  unfold consumeStatementEnd; split <;> first | trivial | exact parseErrOK_mkErr

private theorem parseDocumentFuel_post (numApi : CharNumApi) (fuel : Nat) (cs : List Char) (activePath : List String)
    (root : List (String × Node)) (hroot : EntriesWF root) : PostOK EntriesWF (parseDocumentFuel numApi fuel cs activePath root) := by
  induction fuel generalizing cs activePath root with
  | zero => unfold parseDocumentFuel; split <;> first | exact hroot | exact parseErrOK_mkErr
  | succ _ ih =>
    unfold parseDocumentFuel; split
    · exact hroot
    · refine postOK_bind (parseDottedKeyFuel_post _ _) fun ⟨path, _⟩ _ => ?_; dsimp only; split <;> try exact parseErrOK_mkErr
      exact postOK_bind (consumeStatementEnd_post _) fun _ _ => postOK_bind (applyHeader_post .aot path root path hroot) (ih _ path)
    · refine postOK_bind (parseDottedKeyFuel_post _ _) fun ⟨path, _⟩ _ => ?_; dsimp only; split <;> try exact parseErrOK_mkErr
      exact postOK_bind (consumeStatementEnd_post _) fun _ _ => postOK_bind (applyHeader_post .table path root path hroot) (ih _ path)
    · refine postOK_bind (parseDottedKeyFuel_post _ _) fun ⟨relPath, _⟩ _ => ?_; dsimp only; split <;> try exact parseErrOK_mkErr
      refine postOK_bind ((parseValArrInline_post numApi _).1 _) fun ⟨val, _⟩ hval => postOK_bind (consumeStatementEnd_post _) fun _ _ => ?_
      exact postOK_bind (insertAtActivePath_post (activePath ++ relPath) root activePath relPath (valueToInlineNode val) hroot (wellFormedValue_implies_inlineNode val hval)) (ih _ activePath)

private theorem parseCharsWithNum_post (api : CharNumApi) (cs : List Char) : PostOK WellFormedTable (parseCharsWithNum api cs) :=
  postOK_bind (normalizeChars_post 1 1 cs) fun norm _ =>
    postOK_bind (parseDocumentFuel_post api (norm.length + 1) norm [] [] ⟨rfl, rfl⟩) fun root hroot => entriesWF_implies_wellFormedTable root hroot

/-- Master error invariant: every error from `parseCharsWithNum` satisfies `ParseErrOK`. -/
theorem parseCharsWithNum_err_ok (api : CharNumApi) (cs : List Char) {e : TomlError} (h : parseCharsWithNum api cs = .error e) : ParseErrOK e :=
  postOK_err (parseCharsWithNum_post api cs) h

/-- Every error from `parseWithNum` satisfies `ParseErrOK`. -/
theorem parseWithNum_err_ok (numApi : NumParseApi) (s : String) {e : TomlError} (h : parseWithNum numApi s = .error e) : ParseErrOK e :=
  parseCharsWithNum_err_ok (toCharNumApi numApi) s.toList h

/-- Every `TomlTable` parsed by `parseWithNum` satisfies `Model.WellFormedTable`. -/
theorem parseWithNum_wellFormed (numApi : NumParseApi) (s : String) (t : TomlTable) (h : parseWithNum numApi s = .ok t) : WellFormedTable t :=
  postOK_ok (parseCharsWithNum_post (toCharNumApi numApi) s.toList) h

end LeanSwe.Toml.Proofs
