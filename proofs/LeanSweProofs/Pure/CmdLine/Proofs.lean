import LeanSwe.Pure.CmdLine.Interface

namespace LeanSweProofs.Pure.CmdLine

open LeanSwe.Pure.CmdLine

/-- Whitespace characters (`' '`, `'\t'`, `'\n'`, `'\r'`) rejected in command and long option names. -/
def IsAsciiWs (c : Char) : Prop :=
  c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r'

/-- Valid command or subcommand token name. -/
def ValidCommandName (s : String) : Prop :=
  ∃ c cs, s.toList = c :: cs ∧ c ≠ '-' ∧
    ∀ ch ∈ s.toList, ch.toNat ≠ 0 ∧ ¬ IsAsciiWs ch

/-- Valid long option flag name (without the leading `--`) for `kind`. -/
def ValidLongName (kind : ValueKind) (l : String) : Prop :=
  ∃ c cs, l.toList = c :: cs ∧ c ≠ '-' ∧
    l ≠ "help" ∧ l ≠ "version" ∧
    (kind = .bool → ∀ suffix, l ≠ "no-" ++ suffix) ∧
    ∀ ch ∈ l.toList, ch.toNat ≠ 0 ∧ ch ≠ '=' ∧ ¬ IsAsciiWs ch

/-- Valid single-character ASCII short flag in byte range `0x21`..`0x7E`, excluding `'-'` and `'='`, without the leading `-`. -/
def ValidShortChar (c : Char) : Prop :=
  0x21 ≤ c.toNat ∧ c.toNat ≤ 0x7E ∧ c ≠ '-' ∧ c ≠ '='

/-- Valid environment variable fallback name. -/
def ValidEnvVar (k : String) : Prop :=
  k ≠ "" ∧ ∀ ch ∈ k.toList, ch.toNat ≠ 0 ∧ ch ≠ '='

/-- Valid schema value kind (choices must be non-empty, contain no empty string, and be distinct). -/
def ValidValueKind : ValueKind → Prop
  | .choice opts => opts ≠ [] ∧ "" ∉ opts ∧ opts.Nodup
  | _ => True

/-- Lowercase ASCII uppercase letters `A`..`Z`, leaving all other scalar values unchanged. -/
def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 0x20) else c

/-- Map `asciiLowerChar` across every character of `s`. -/
def asciiLower (s : String) : String :=
  String.ofList (s.toList.map asciiLowerChar)

/-- Non-empty sequence of ASCII decimal digits. -/
def ParsesNat (s : String) : Prop :=
  s.toList ≠ [] ∧ ∀ c ∈ s.toList, '0' ≤ c ∧ c ≤ '9'

/-- Optional leading `-` followed by a non-empty sequence of ASCII decimal digits. -/
def ParsesInt (s : String) : Prop :=
  ParsesNat s ∨ ∃ rest, s.toList = '-' :: rest ∧ rest ≠ [] ∧ ∀ c ∈ rest, '0' ≤ c ∧ c ≤ '9'

/-- Recognized ASCII case-insensitive boolean literal. -/
def ParsesBool (s : String) : Prop :=
  asciiLower s ∈ ["true", "1", "yes", "on", "false", "0", "no", "off"]

/-- Raw string validity predicate corresponding to `ValueKind`. -/
def ValidRawValue : ValueKind → String → Prop
  | .string, _ => True
  | .bool, s => ParsesBool s
  | .nat, s => ParsesNat s
  | .int, s => ParsesInt s
  | .choice opts, s => s ∈ opts

/-- Well-formedness predicate for an individual option specification. -/
def ValidOpt (opt : OptSpec) : Prop :=
  opt.name ≠ "" ∧
  (opt.long.isSome = true ∨ opt.short.isSome = true) ∧
  (∀ l, opt.long = some l → ValidLongName opt.kind l) ∧
  (∀ c, opt.short = some c → ValidShortChar c) ∧
  ValidValueKind opt.kind ∧
  ¬ (opt.required = true ∧ opt.default.isSome = true) ∧
  ¬ (opt.repeatable = true ∧ opt.default.isSome = true) ∧
  (∀ d, opt.default = some d → ValidRawValue opt.kind d) ∧
  (∀ k, opt.envVar = some k → ValidEnvVar k)

/-- Well-formedness predicate for an individual positional argument specification. -/
def ValidArg (arg : ArgSpec) : Prop :=
  arg.name ≠ "" ∧
  ValidValueKind arg.kind ∧
  ¬ ((arg.required = true ∨ arg.variadic = true) ∧ arg.default.isSome = true) ∧
  (∀ d, arg.default = some d → ValidRawValue arg.kind d)

/-- Well-formedness and ordering predicate for a command's positional arguments. -/
def ValidArgs (args : List ArgSpec) : Prop :=
  (args.map ArgSpec.name).Nodup ∧
  (∀ a ∈ args, ValidArg a) ∧
  args.Pairwise fun a b => a.variadic = false ∧ (a.required = false → b.required = false)

/-- Visibility and uniqueness predicate across inherited ancestor options and a node's own options. -/
def ValidVisibleOpts (shortHelp hasVersion : Bool) (visible : List OptSpec) : Prop :=
  (∀ o ∈ visible, ValidOpt o) ∧
  (visible.map OptSpec.name).Nodup ∧
  (visible.filterMap OptSpec.long).Nodup ∧
  (∀ b ∈ visible, b.kind = .bool → ∀ l, b.long = some l →
    ∀ o ∈ visible, o.long ≠ some ("no-" ++ l)) ∧
  (visible.filterMap OptSpec.short).Nodup ∧
  (shortHelp = true → ∀ o ∈ visible, o.short ≠ some 'h') ∧
  (hasVersion = true → ∀ o ∈ visible, o.short ≠ some 'V') ∧
  (visible.filterMap OptSpec.envVar).Nodup

/-- Effective version string for a command inheriting `parentVersion`. -/
def effectiveVersion (parentVersion nodeVersion : Option String) : Option String :=
  match nodeVersion with
  | some v => some v
  | none => parentVersion

/-- Recursive well-formedness predicate for a command node under inherited ancestor options and version. -/
inductive ValidCommandNode : List OptSpec → Option String → CommandSpec → Prop where
  | mk (inherited : List OptSpec) (effVer : Option String) (node : CommandSpec)
      (hname : ValidCommandName node.name)
      (hopts : ValidVisibleOpts node.shortHelp (node.shortVersion && effVer.isSome) (inherited ++ node.options))
      (hparent : node.subcommands ≠ [] →
        node.args = [] ∧
        (node.subcommands.map CommandSpec.name).Nodup)
      (hargs : ValidArgs node.args)
      (hsubs : ∀ sub ∈ node.subcommands,
        ValidCommandNode (inherited ++ node.options) (effectiveVersion effVer sub.version) sub) :
      ValidCommandNode inherited effVer node

/-- Complete schema validity predicate for a root `CommandSpec`. -/
def ValidSpec (spec : CommandSpec) : Prop :=
  ValidCommandNode [] spec.version spec

private theorem isAsciiWs_iff (c : Char) : Impl.isAsciiWs c = true ↔ IsAsciiWs c := by
  simp [Impl.isAsciiWs, IsAsciiWs, or_assoc]

private theorem allChars_iff (p : Char → Bool) (cs : List Char) :
    Impl.allChars p cs = true ↔ ∀ c ∈ cs, p c = true := by
  induction cs with
  | nil => simp [Impl.allChars]
  | cons c rest ih =>
    unfold Impl.allChars
    cases hp : p c <;> simp [ih, hp]

private theorem validCommandName_iff (s : String) :
    Impl.validCommandName s = true ↔ ValidCommandName s := by
  unfold Impl.validCommandName ValidCommandName
  cases h : s.toList with
  | nil => simp
  | cons c cs =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, allChars_iff, Impl.isNameChar,
      Bool.not_eq_true', Bool.eq_false_iff, isAsciiWs_iff]
    constructor
    · intro ⟨hne, hall⟩
      exact ⟨c, cs, rfl, hne, hall⟩
    · rintro ⟨c', cs', heq, hne, hall⟩
      cases heq
      exact ⟨hne, hall⟩

private theorem strList_beq_iff (xs ys : List String) : (xs == ys) = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact iff_of_true rfl rfl
    | cons _ _ => exact iff_of_false (fun h => Bool.noConfusion h) (fun h => nomatch h)
  | cons x xr ih =>
    cases ys with
    | nil => exact iff_of_false (fun h => Bool.noConfusion h) (fun h => nomatch h)
    | cons y yr =>
      change (x == y && xr == yr) = true ↔ x :: xr = y :: yr
      simp [ih]

private theorem valueKind_beq_iff (a b : ValueKind) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;>
    first
    | exact iff_of_true rfl rfl
    | exact iff_of_false (fun h => Bool.noConfusion h) (fun h => ValueKind.noConfusion h)
    | (rename_i xs ys; change (xs == ys) = true ↔ _; rw [strList_beq_iff]; simp)

private instance : LawfulBEq ValueKind where
  eq_of_beq h := (valueKind_beq_iff _ _).mp h
  rfl := (valueKind_beq_iff _ _).mpr rfl

private theorem optValue_beq_iff (a b : OptValue) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;>
    first
    | exact iff_of_false Bool.noConfusion OptValue.noConfusion
    | (rename_i x y; change (x == y) = true ↔ _; simp)

private instance : LawfulBEq OptValue where
  eq_of_beq h := (optValue_beq_iff _ _).mp h
  rfl := (optValue_beq_iff _ _).mpr rfl

private theorem startsWithNoDash_iff (l : String) :
    Impl.startsWithNoDash l.toList = true ↔ ∃ suffix, l = "no-" ++ suffix := by
  have go : ∀ cs : List Char,
      Impl.startsWithNoDash cs = true ↔ ∃ r, cs = 'n' :: 'o' :: '-' :: r := by
    intro cs
    cases cs with
    | nil => exact Iff.intro (fun h => by cases h) (fun ⟨_, h⟩ => by injection h)
    | cons c0 r0 =>
      cases r0 with
      | nil => exact Iff.intro (fun h => by simp [Impl.startsWithNoDash] at h) (fun ⟨_, h⟩ => by have h' := congrArg List.length h; simp at h')
      | cons c1 r1 =>
        cases r1 with
        | nil => exact Iff.intro (fun h => by simp [Impl.startsWithNoDash] at h) (fun ⟨_, h⟩ => by have h' := congrArg List.length h; simp at h')
        | cons c2 r2 =>
          by_cases h : c0 = 'n' ∧ c1 = 'o' ∧ c2 = '-'
          · rcases h with ⟨rfl, rfl, rfl⟩
            exact Iff.intro (fun _ => ⟨r2, rfl⟩) (fun _ => rfl)
          · have hne : ∀ r', c0 :: c1 :: c2 :: r2 ≠ 'n' :: 'o' :: '-' :: r' := by
              intro r' heq; cases heq; exact h ⟨rfl, rfl, rfl⟩
            have hf : Impl.startsWithNoDash (c0 :: c1 :: c2 :: r2) = false := by
              unfold Impl.startsWithNoDash
              split
              · rename_i r' heq; exact False.elim (hne r' heq)
              · rfl
            rw [hf]
            exact Iff.intro (fun hc => by cases hc) (fun h => by obtain ⟨r', hr'⟩ := h; exact False.elim (hne r' hr'))
  rw [go l.toList]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨String.ofList r, String.toList_inj.mp ?_⟩
    rw [hr, String.toList_append, String.toList_ofList]
    simp
  · rintro ⟨s, rfl⟩
    exact ⟨s.toList, by rw [String.toList_append]; simp⟩

private theorem validLongName_iff (kind : ValueKind) (l : String) :
    Impl.validLongName kind l = true ↔ ValidLongName kind l := by
  unfold Impl.validLongName ValidLongName
  cases h : l.toList with
  | nil => simp
  | cons c cs =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
      Bool.eq_false_iff, allChars_iff, Impl.isLongChar, Impl.isNameChar, isAsciiWs_iff]
    have hnd := startsWithNoDash_iff l
    rw [h] at hnd
    constructor
    · rintro ⟨⟨⟨⟨hne, hhelp⟩, hver⟩, hbool⟩, hall⟩
      refine ⟨c, cs, rfl, hne, hhelp, hver, ?_, ?_⟩
      · intro hk suffix heq
        rcases hbool with hkn | hsn
        · exact hkn hk
        · exact hsn (hnd.mpr ⟨suffix, heq⟩)
      · intro ch hch
        obtain ⟨⟨h1, h2⟩, h3⟩ := hall ch hch
        exact ⟨h1, h3, h2⟩
    · rintro ⟨c', cs', heq, hne, hhelp, hver, hbool, hall⟩
      cases heq
      refine ⟨⟨⟨⟨hne, hhelp⟩, hver⟩, ?_⟩, ?_⟩
      · by_cases hk : kind = .bool
        · right
          intro hsn
          obtain ⟨suffix, hsuf⟩ := hnd.mp hsn
          exact hbool hk suffix hsuf
        · left
          cases kind <;> simp_all
      · intro ch hch
        obtain ⟨h1, h3, h2⟩ := hall ch hch
        exact ⟨⟨h1, h2⟩, h3⟩

private theorem validShortChar_iff (c : Char) :
    Impl.validShortChar c = true ↔ ValidShortChar c := by
  simp [Impl.validShortChar, ValidShortChar, and_assoc]

private theorem validEnvVar_iff (k : String) :
    Impl.validEnvVar k = true ↔ ValidEnvVar k := by
  unfold Impl.validEnvVar ValidEnvVar
  cases h : k.toList with
  | nil =>
    have hk : k = "" := String.toList_inj.mp h
    simp [hk]
  | cons c cs =>
    have hk : k ≠ "" := by
      intro heq
      have := congrArg String.toList heq
      rw [h] at this
      simp at this
    simp [hk, allChars_iff, Impl.isEnvChar]

private theorem containsStr_iff (target : String) (xs : List String) :
    Impl.containsStr target xs = true ↔ target ∈ xs := by
  induction xs with
  | nil => simp [Impl.containsStr]
  | cons x rest ih =>
    unfold Impl.containsStr
    by_cases h : x = target
    · subst h; simp
    · have hne : target ≠ x := Ne.symm h
      simp [h, hne, ih]

private theorem validChoiceList_iff (xs : List String) :
    Impl.validChoiceList xs = true ↔ ("" ∉ xs ∧ xs.Nodup) := by
  induction xs with
  | nil => simp [Impl.validChoiceList]
  | cons x rest ih =>
    unfold Impl.validChoiceList
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ih,
      List.mem_cons, not_or, List.nodup_cons]
    constructor
    · rintro ⟨⟨he, hc⟩, hne, hnd⟩
      refine ⟨⟨fun h => he (String.isEmpty_iff.mpr h.symm), hne⟩,
        fun hm => hc ((containsStr_iff x rest).mpr hm), hnd⟩
    · rintro ⟨⟨he, hne⟩, hc, hnd⟩
      refine ⟨⟨fun h => he (String.isEmpty_iff.mp h).symm,
        fun hm => hc ((containsStr_iff x rest).mp hm)⟩, hne, hnd⟩

private theorem validValueKind_iff (k : ValueKind) :
    Impl.validValueKind k = true ↔ ValidValueKind k := by
  cases k with
  | choice opts =>
    cases opts with
    | nil => simp [Impl.validValueKind, ValidValueKind]
    | cons x rest =>
      simpa [Impl.validValueKind, ValidValueKind] using validChoiceList_iff (x :: rest)
  | _ => simp [Impl.validValueKind, ValidValueKind]

private theorem asciiLowerChar_eq (c : Char) :
    Impl.asciiLowerChar c = asciiLowerChar c := by
  unfold Impl.asciiLowerChar asciiLowerChar
  by_cases h : 'A' ≤ c ∧ c ≤ 'Z'
  · simp [h]
  · simp [h]

private theorem asciiLowerGo_eq (cs acc : List Char) :
    Impl.asciiLowerGo cs acc = acc.reverse ++ cs.map asciiLowerChar := by
  induction cs generalizing acc with
  | nil => simp [Impl.asciiLowerGo]
  | cons c rest ih =>
    simp [Impl.asciiLowerGo, ih, asciiLowerChar_eq]

private theorem parseBoolStr_isSome_iff (s : String) :
    (Impl.parseBoolStr s).isSome = true ↔ ParsesBool s := by
  unfold Impl.parseBoolStr ParsesBool asciiLower
  rw [asciiLowerGo_eq, List.reverse_nil, List.nil_append]
  have hmem : ∀ (cs : List Char) (lit : String),
      String.ofList cs = lit ↔ cs = lit.toList := by
    intro cs lit
    constructor
    · intro h; rw [← h, String.toList_ofList]
    · intro h; rw [h, String.ofList_toList]
  simp only [List.mem_cons, List.not_mem_nil, or_false, hmem]
  have l1 : "true".toList = ['t', 'r', 'u', 'e'] := rfl
  have l2 : "1".toList = ['1'] := rfl
  have l3 : "yes".toList = ['y', 'e', 's'] := rfl
  have l4 : "on".toList = ['o', 'n'] := rfl
  have l5 : "false".toList = ['f', 'a', 'l', 's', 'e'] := rfl
  have l6 : "0".toList = ['0'] := rfl
  have l7 : "no".toList = ['n', 'o'] := rfl
  have l8 : "off".toList = ['o', 'f', 'f'] := rfl
  rw [l1, l2, l3, l4, l5, l6, l7, l8]
  split <;> simp_all

private theorem parseNatDigits_isSome_iff (cs : List Char) (acc : Nat) :
    (Impl.parseNatDigits cs acc).isSome = true ↔ ∀ c ∈ cs, '0' ≤ c ∧ c ≤ '9' := by
  induction cs generalizing acc with
  | nil => simp [Impl.parseNatDigits]
  | cons c rest ih =>
    unfold Impl.parseNatDigits
    by_cases h : '0' ≤ c ∧ c ≤ '9'
    · simp [h, ih]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, h, ↓reduceIte, Option.isSome_none,
        Bool.false_eq_true, false_iff]
      intro hall
      exact h (hall c (List.mem_cons_self ..))

private theorem parseNatChars_isSome_iff (cs : List Char) :
    (Impl.parseNatChars cs).isSome = true ↔ (cs ≠ [] ∧ ∀ c ∈ cs, '0' ≤ c ∧ c ≤ '9') := by
  cases cs with
  | nil => simp [Impl.parseNatChars]
  | cons c rest =>
    unfold Impl.parseNatChars
    by_cases h : '0' ≤ c ∧ c ≤ '9'
    · simp [h, parseNatDigits_isSome_iff]
    · simp [h]

private theorem parseIntChars_isSome_iff (s : String) :
    (Impl.parseIntChars s.toList).isSome = true ↔ ParsesInt s := by
  unfold ParsesInt ParsesNat
  cases h : s.toList with
  | nil => simp [Impl.parseIntChars]
  | cons c rest =>
    cases c with
    | mk val isVal =>
      by_cases hdash : Char.mk val isVal = '-'
      · rw [hdash]
        have hnotdig : ¬ ('0' ≤ '-' ∧ '-' ≤ '9') := by decide
        have hiff := parseNatChars_isSome_iff rest
        cases hnat : Impl.parseNatChars rest with
        | none =>
          rw [hnat] at hiff
          simp only [Impl.parseIntChars, hnat, Option.isSome_none, Bool.false_eq_true, false_iff]
          rintro (⟨_, hall⟩ | ⟨r, hr, hne, hall⟩)
          · exact hnotdig (hall '-' (List.mem_cons_self ..))
          · cases hr
            exact Bool.noConfusion (hiff.mpr ⟨hne, hall⟩)
        | some n =>
          have ⟨hne, hall⟩ := hiff.mp (by simp [hnat])
          simp only [Impl.parseIntChars, hnat, Option.isSome_some, true_iff]
          exact Or.inr ⟨rest, rfl, hne, hall⟩
      · have heqInt : Impl.parseIntChars (Char.mk val isVal :: rest) =
            match Impl.parseNatChars (Char.mk val isVal :: rest) with
            | some n => some (Int.ofNat n)
            | none => none := by
          unfold Impl.parseIntChars
          split
          · rename_i heq; cases heq
          · rename_i r heq; cases heq; exact False.elim (hdash rfl)
          · rfl
        rw [heqInt]
        have hiff := parseNatChars_isSome_iff (Char.mk val isVal :: rest)
        cases hnat : Impl.parseNatChars (Char.mk val isVal :: rest) with
        | none =>
          rw [hnat] at hiff
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          rintro (hn | ⟨r, hr, _⟩)
          · exact Bool.noConfusion (hiff.mpr hn)
          · cases hr; exact hdash rfl
        | some n =>
          simp only [Option.isSome_some, true_iff]
          exact Or.inl (hiff.mp (by simp [hnat]))

private theorem parseValue_isSome_iff (kind : ValueKind) (raw : String) :
    (Impl.parseValue kind raw).isSome = true ↔ ValidRawValue kind raw := by
  cases kind with
  | string => simp [Impl.parseValue, ValidRawValue]
  | bool =>
    have h := parseBoolStr_isSome_iff raw
    unfold Impl.parseValue ValidRawValue
    cases hb : Impl.parseBoolStr raw <;> simp_all
  | nat =>
    have h := parseNatChars_isSome_iff raw.toList
    unfold Impl.parseValue ValidRawValue ParsesNat
    cases hn : Impl.parseNatChars raw.toList <;> simp_all
  | int =>
    have h := parseIntChars_isSome_iff raw
    unfold Impl.parseValue ValidRawValue
    cases hi : Impl.parseIntChars raw.toList <;> simp_all
  | choice opts =>
    unfold Impl.parseValue ValidRawValue
    by_cases h : Impl.containsStr raw opts = true
    · simp [h, (containsStr_iff raw opts).mp h]
    · have hnot : raw ∉ opts := fun hm => h ((containsStr_iff raw opts).mpr hm)
      simp [h, hnot]

private theorem validOpt_iff (opt : OptSpec) : Impl.validOpt opt = true ↔ ValidOpt opt := by
  unfold Impl.validOpt ValidOpt
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    validValueKind_iff]
  have hname : opt.name.isEmpty ≠ true ↔ opt.name ≠ "" :=
    not_congr String.isEmpty_iff
  have hlong : (match opt.long with | none => true | some l => Impl.validLongName opt.kind l) = true ↔
      ∀ l, opt.long = some l → ValidLongName opt.kind l := by
    cases opt.long <;> simp [validLongName_iff]
  have hshort : (match opt.short with | none => true | some c => Impl.validShortChar c) = true ↔
      ∀ c, opt.short = some c → ValidShortChar c := by
    cases opt.short <;> simp [validShortChar_iff]
  have hdef : (match opt.default with | none => true | some d => (Impl.parseValue opt.kind d).isSome) = true ↔
      ∀ d, opt.default = some d → ValidRawValue opt.kind d := by
    cases opt.default <;> simp [parseValue_isSome_iff]
  have henv : (match opt.envVar with | none => true | some k => Impl.validEnvVar k) = true ↔
      ∀ k, opt.envVar = some k → ValidEnvVar k := by
    cases opt.envVar <;> simp [validEnvVar_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    exact ⟨hname.mp h1, h2, hlong.mp h3, hshort.mp h4, h5,
      fun ⟨a, b⟩ => h6 (by simp [a, b]), fun ⟨a, b⟩ => h7 (by simp [a, b]),
      hdef.mp h8, henv.mp h9⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hname.mpr h1, h2⟩, hlong.mpr h3⟩, hshort.mpr h4⟩, h5⟩,
      fun hab => h6 (Bool.and_eq_true_iff.mp hab)⟩,
      fun hab => h7 (Bool.and_eq_true_iff.mp hab)⟩,
      hdef.mpr h8⟩, henv.mpr h9⟩

private theorem allValidOpts_iff (opts : List OptSpec) :
    Impl.allValidOpts opts = true ↔ ∀ o ∈ opts, ValidOpt o := by
  induction opts with
  | nil => simp [Impl.allValidOpts]
  | cons o rest ih => simp [Impl.allValidOpts, validOpt_iff, ih]

private theorem hasOptName_iff (t : String) (opts : List OptSpec) :
    Impl.hasOptName t opts = true ↔ t ∈ opts.map OptSpec.name := by
  induction opts with
  | nil => simp [Impl.hasOptName]
  | cons o rest ih =>
    unfold Impl.hasOptName
    by_cases h : o.name = t
    · subst h; simp
    · simp [h, Ne.symm h, ih]

private theorem optNamesDistinct_iff (opts : List OptSpec) :
    Impl.optNamesDistinct opts = true ↔ (opts.map OptSpec.name).Nodup := by
  induction opts with
  | nil => simp [Impl.optNamesDistinct]
  | cons o rest ih =>
    simp only [Impl.optNamesDistinct, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      List.map_cons, List.nodup_cons, ne_eq, hasOptName_iff, ih]

private theorem hasLongEq_iff (t : String) (opts : List OptSpec) :
    Impl.hasLongEq t opts = true ↔ t ∈ opts.filterMap OptSpec.long := by
  induction opts with
  | nil => simp [Impl.hasLongEq]
  | cons o rest ih =>
    unfold Impl.hasLongEq
    cases hl : o.long with
    | none => simp [hl, ih]
    | some l =>
      by_cases h : l = t
      · subst h; simp [hl]
      · simp [hl, h, Ne.symm h, ih]

private theorem optLongsDistinct_iff (opts : List OptSpec) :
    Impl.optLongsDistinct opts = true ↔ (opts.filterMap OptSpec.long).Nodup := by
  induction opts with
  | nil => simp [Impl.optLongsDistinct]
  | cons o rest ih =>
    cases hl : o.long with
    | none => simp [Impl.optLongsDistinct, hl, ih]
    | some l =>
      rw [Impl.optLongsDistinct, hl, List.filterMap_cons, hl, List.nodup_cons]
      simp only [Bool.and_eq_true, Bool.not_eq_true', ih]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun hm => ?_, h2⟩
        rw [(hasLongEq_iff l rest).mpr hm] at h1
        cases h1
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        cases hh : Impl.hasLongEq l rest
        · rfl
        · exact False.elim (h1 ((hasLongEq_iff l rest).mp hh))

private theorem noNegBoolCollisions_iff (all xs : List OptSpec) :
    Impl.noNegBoolCollisions all xs = true ↔
      ∀ b ∈ xs, b.kind = .bool → ∀ l, b.long = some l → ∀ o ∈ all, o.long ≠ some ("no-" ++ l) := by
  induction xs with
  | nil => simp [Impl.noNegBoolCollisions]
  | cons b rest ih =>
    unfold Impl.noNegBoolCollisions
    cases hk : b.kind <;> cases hl : b.long <;> simp only [hk, hl, ih, List.mem_cons, forall_eq_or_imp,
      reduceCtorEq, false_implies, true_and, implies_true, Bool.and_eq_true, Bool.not_eq_true']
    rename_i l
    constructor
    · rintro ⟨hneg, hrest⟩
      refine ⟨fun _ l' hl' o ho hol => ?_, hrest⟩
      cases hl'
      have htrue := (hasLongEq_iff ("no-" ++ l) all).mpr (List.mem_filterMap.mpr ⟨o, ho, hol⟩)
      rw [htrue] at hneg
      cases hneg
    · rintro ⟨hhead, hrest⟩
      refine ⟨?_, hrest⟩
      cases hh : Impl.hasLongEq ("no-" ++ l) all with
      | false => rfl
      | true =>
        obtain ⟨o, ho, hol⟩ := List.mem_filterMap.mp ((hasLongEq_iff ("no-" ++ l) all).mp hh)
        exact False.elim (hhead trivial l rfl o ho hol)

private theorem hasShortEq_iff (t : Char) (opts : List OptSpec) :
    Impl.hasShortEq t opts = true ↔ t ∈ opts.filterMap OptSpec.short := by
  induction opts with
  | nil => simp [Impl.hasShortEq]
  | cons o rest ih =>
    unfold Impl.hasShortEq
    cases hs : o.short with
    | none => simp [hs, ih]
    | some c =>
      by_cases h : c = t
      · subst h; simp [hs]
      · simp [hs, h, Ne.symm h, ih]

private theorem optShortsDistinct_iff (opts : List OptSpec) :
    Impl.optShortsDistinct opts = true ↔ (opts.filterMap OptSpec.short).Nodup := by
  induction opts with
  | nil => simp [Impl.optShortsDistinct]
  | cons o rest ih =>
    cases hs : o.short with
    | none => simp [Impl.optShortsDistinct, hs, ih]
    | some c =>
      rw [Impl.optShortsDistinct, hs, List.filterMap_cons, hs, List.nodup_cons]
      simp only [Bool.and_eq_true, Bool.not_eq_true', ih]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun hm => ?_, h2⟩
        rw [(hasShortEq_iff c rest).mpr hm] at h1
        cases h1
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        cases hh : Impl.hasShortEq c rest
        · rfl
        · exact False.elim (h1 ((hasShortEq_iff c rest).mp hh))

private theorem optReservedShortsOk_iff (sh hv : Bool) (opts : List OptSpec) :
    Impl.optReservedShortsOk sh hv opts = true ↔
      (sh = true → ∀ o ∈ opts, o.short ≠ some 'h') ∧
      (hv = true → ∀ o ∈ opts, o.short ≠ some 'V') := by
  induction opts with
  | nil => simp [Impl.optReservedShortsOk]
  | cons o rest ih =>
    simp only [Impl.optReservedShortsOk, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, ih, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨fun hs => ⟨fun ho => h1 ⟨hs, beq_iff_eq.mpr ho⟩, h3 hs⟩,
        fun hvt => ⟨fun ho => h2 ⟨hvt, beq_iff_eq.mpr ho⟩, h4 hvt⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun ⟨hs, ho⟩ => (h1 hs).1 (beq_iff_eq.mp ho),
        fun ⟨hvt, ho⟩ => (h2 hvt).1 (beq_iff_eq.mp ho)⟩,
        fun hs => (h1 hs).2, fun hvt => (h2 hvt).2⟩

private theorem hasEnvEq_iff (t : String) (opts : List OptSpec) :
    Impl.hasEnvEq t opts = true ↔ t ∈ opts.filterMap OptSpec.envVar := by
  induction opts with
  | nil => simp [Impl.hasEnvEq]
  | cons o rest ih =>
    unfold Impl.hasEnvEq
    cases he : o.envVar with
    | none => simp [he, ih]
    | some k =>
      by_cases h : k = t
      · subst h; simp [he]
      · simp [he, h, Ne.symm h, ih]

private theorem optEnvVarsDistinct_iff (opts : List OptSpec) :
    Impl.optEnvVarsDistinct opts = true ↔ (opts.filterMap OptSpec.envVar).Nodup := by
  induction opts with
  | nil => simp [Impl.optEnvVarsDistinct]
  | cons o rest ih =>
    cases he : o.envVar with
    | none => simp [Impl.optEnvVarsDistinct, he, ih]
    | some k =>
      rw [Impl.optEnvVarsDistinct, he, List.filterMap_cons, he, List.nodup_cons]
      simp only [Bool.and_eq_true, Bool.not_eq_true', ih]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun hm => ?_, h2⟩
        rw [(hasEnvEq_iff k rest).mpr hm] at h1
        cases h1
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        cases hh : Impl.hasEnvEq k rest
        · rfl
        · exact False.elim (h1 ((hasEnvEq_iff k rest).mp hh))

private theorem hasSubName_iff (t : String) (subs : List CommandSpec) :
    Impl.hasSubName t subs = true ↔ t ∈ subs.map CommandSpec.name := by
  induction subs with
  | nil => simp [Impl.hasSubName]
  | cons s rest ih =>
    unfold Impl.hasSubName
    by_cases h : s.name = t
    · subst h; simp
    · simp [h, Ne.symm h, ih]

private theorem subNamesDistinct_iff (subs : List CommandSpec) :
    Impl.subNamesDistinct subs = true ↔ (subs.map CommandSpec.name).Nodup := by
  induction subs with
  | nil => simp [Impl.subNamesDistinct]
  | cons s rest ih =>
    simp only [Impl.subNamesDistinct, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      List.map_cons, List.nodup_cons, ne_eq, hasSubName_iff, ih]

private theorem validArg_iff (arg : ArgSpec) : Impl.validArg arg = true ↔ ValidArg arg := by
  unfold Impl.validArg ValidArg
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, validValueKind_iff]
  have hname : ¬ arg.name.isEmpty = true ↔ arg.name ≠ "" :=
    not_congr String.isEmpty_iff
  have hdef : (match arg.default with | none => true | some d => (Impl.parseValue arg.kind d).isSome) = true ↔
      ∀ d, arg.default = some d → ValidRawValue arg.kind d := by
    cases arg.default <;> simp [parseValue_isSome_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨hname.mp h1, h2, h3, hdef.mp h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨hname.mpr h1, h2⟩, h3⟩, hdef.mpr h4⟩

private theorem hasArgName_iff (t : String) (args : List ArgSpec) :
    Impl.hasArgName t args = true ↔ t ∈ args.map ArgSpec.name := by
  induction args with
  | nil => simp [Impl.hasArgName]
  | cons a rest ih =>
    unfold Impl.hasArgName
    by_cases h : a.name = t
    · subst h; simp
    · simp [h, Ne.symm h, ih]

private theorem argNamesDistinct_iff (args : List ArgSpec) :
    Impl.argNamesDistinct args = true ↔ (args.map ArgSpec.name).Nodup := by
  induction args with
  | nil => simp [Impl.argNamesDistinct]
  | cons a rest ih =>
    simp only [Impl.argNamesDistinct, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      List.map_cons, List.nodup_cons, ne_eq, hasArgName_iff, ih]

private theorem validArgOrder_iff (sawOpt sawVar : Bool) (args : List ArgSpec) :
    Impl.validArgOrder sawOpt sawVar args = true ↔
      (sawVar = true → args = []) ∧
      (sawOpt = true → ∀ a ∈ args, a.required = false) ∧
      (∀ a ∈ args, ValidArg a) ∧
      args.Pairwise fun a b => a.variadic = false ∧ (a.required = false → b.required = false) := by
  induction args generalizing sawOpt sawVar with
  | nil => simp [Impl.validArgOrder]
  | cons a rest ih =>
    unfold Impl.validArgOrder
    simp only [Bool.and_eq_true, Bool.not_eq_true', validArg_iff, ih,
      List.mem_cons, forall_eq_or_imp, List.pairwise_cons]
    constructor
    · rintro ⟨⟨⟨hv, ho⟩, ha⟩, hrVar, hrOpt, hrVal, hrPair⟩
      refine ⟨(fun h => by rw [h] at hv; cases hv), ?_, ⟨ha, hrVal⟩, ?_, hrPair⟩
      · intro hso
        have hareq : a.required = false := by
          cases h : a.required
          · rfl
          · simp [h, hso] at ho
        exact ⟨hareq, hrOpt (by simp [hso])⟩
      · intro b hb
        refine ⟨?_, ?_⟩
        · cases h : a.variadic
          · rfl
          · have hempty := hrVar (by simp [h])
            rw [hempty] at hb
            cases hb
        · intro hareq
          exact hrOpt (by simp [hareq]) b hb
    · rintro ⟨hv, ho, ⟨ha, hrVal⟩, hpair, hrPair⟩
      refine ⟨⟨⟨?_, ?_⟩, ha⟩, ?_, ?_, hrVal, hrPair⟩
      · cases h : sawVar
        · rfl
        · cases hv h
      · cases hr : a.required
        · simp
        · cases hso : sawOpt
          · simp
          · have hreqF := (ho hso).1
            rw [hr] at hreqF
            cases hreqF
      · intro hsv
        cases rest with
        | nil => rfl
        | cons b bs =>
          simp only [Bool.or_eq_true] at hsv
          rcases hsv with h1 | h2
          · cases hv h1
          · have hvf := (hpair b (List.mem_cons_self ..)).1
            rw [h2] at hvf
            cases hvf
      · intro hso b hb
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hso
        rcases hso with h1 | h2
        · exact (ho h1).2 b hb
        · exact (hpair b hb).2 h2

private theorem effectiveVersion_eq (p n : Option String) :
    Impl.effectiveVersion p n = effectiveVersion p n := by
  cases n <;> rfl

private theorem validNode_iff (inherited : List OptSpec) (effVer : Option String)
    (node : CommandSpec) :
    Impl.validNode inherited effVer node = true ↔
      ValidCommandName node.name ∧
      ValidVisibleOpts node.shortHelp (node.shortVersion && effVer.isSome) (inherited ++ node.options) ∧
      (node.subcommands ≠ [] →
        node.args = [] ∧
        (node.subcommands.map CommandSpec.name).Nodup) ∧
      ValidArgs node.args := by
  unfold Impl.validNode ValidVisibleOpts ValidArgs
  have hvarg := validArgOrder_iff false false node.args
  simp only [Bool.false_eq_true, false_implies, true_and] at hvarg
  simp only [Bool.and_eq_true, validCommandName_iff, allValidOpts_iff, optNamesDistinct_iff,
    optLongsDistinct_iff, noNegBoolCollisions_iff, optShortsDistinct_iff,
    optReservedShortsOk_iff, optEnvVarsDistinct_iff, argNamesDistinct_iff, hvarg]
  have hsub : (if node.subcommands.isEmpty = true then true
      else node.args.isEmpty && Impl.subNamesDistinct node.subcommands) = true ↔
      (node.subcommands ≠ [] →
        node.args = [] ∧
        (node.subcommands.map CommandSpec.name).Nodup) := by
    cases hs : node.subcommands <;>
      simp [subNamesDistinct_iff, List.isEmpty_iff]
  rw [hsub]
  exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7, h8⟩, h9⟩, h10⟩, h11⟩, h12, h13⟩ =>
      ⟨h1, ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, ⟨h11, h12, h13⟩⟩,
    fun ⟨h1, ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, ⟨h11, h12, h13⟩⟩ =>
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7, h8⟩, h9⟩, h10⟩, h11⟩, h12, h13⟩⟩

private theorem validateTree_iff (inherited : List OptSpec) (effVer : Option String)
    (node : CommandSpec) :
    Impl.validateTree inherited effVer node = true ↔
      ValidCommandNode inherited effVer node := by
  match node with
  | .mk name version shortHelp shortVersion options args subcommands =>
    unfold Impl.validateTree
    simp only [Bool.and_eq_true, validNode_iff, validateSubcommands_iff]
    constructor
    · rintro ⟨⟨hname, hopts, hparent, hargs⟩, hsubs⟩
      exact ValidCommandNode.mk _ _ _ hname hopts hparent hargs hsubs
    · rintro ⟨_, _, _, hname, hopts, hparent, hargs, hsubs⟩
      exact ⟨⟨hname, hopts, hparent, hargs⟩, hsubs⟩
where
  validateSubcommands_iff (visible : List OptSpec) (effVer : Option String)
      (subs : List CommandSpec) :
      Impl.validateTree.validateSubcommands visible effVer subs = true ↔
        ∀ sub ∈ subs, ValidCommandNode visible (effectiveVersion effVer sub.version) sub := by
    match subs with
    | [] => simp [Impl.validateTree.validateSubcommands]
    | sub :: rest =>
      unfold Impl.validateTree.validateSubcommands
      simp only [Bool.and_eq_true, validateTree_iff, validateSubcommands_iff,
        effectiveVersion_eq, List.mem_cons, forall_eq_or_imp]

/-- `validateSpec spec` succeeds if and only if `spec` satisfies `ValidSpec`. -/
theorem validateSpec_iff_validSpec (spec : CommandSpec) :
    validateSpec spec = .ok () ↔ ValidSpec spec := by
  change Impl.validateSpec spec = .ok () ↔ ValidSpec spec
  unfold Impl.validateSpec ValidSpec
  have h := validateTree_iff [] spec.version spec
  cases hs : Impl.validateTree [] spec.version spec <;> simp_all

/-- `validateSpec` rejects every schema that does not satisfy `ValidSpec` with `CmdLineError.invalidSpec`. -/
theorem validateSpec_rejects_invalidSpec (spec : CommandSpec) (h : ¬ ValidSpec spec) :
    validateSpec spec = .error .invalidSpec := by
  change Impl.validateSpec spec = .error .invalidSpec
  unfold Impl.validateSpec
  cases hs : Impl.validateTree [] spec.version spec
  · rfl
  · exact False.elim (h ((validateTree_iff [] spec.version spec).mp hs))

/-- `parse` rejects every schema that does not satisfy `ValidSpec` with `CmdLineError.invalidSpec`. -/
theorem parse_rejects_invalidSpec (spec : CommandSpec) (args : List String)
    (env : List (String × String)) (h : ¬ ValidSpec spec) :
    parse spec args env = .error .invalidSpec := by
  change Impl.parse spec args env = .error .invalidSpec
  unfold Impl.parse
  rw [show Impl.validateSpec spec = .error .invalidSpec from validateSpec_rejects_invalidSpec spec h]

/-- `renderArgs` rejects every schema that does not satisfy `ValidSpec` with `CmdLineError.invalidSpec`. -/
theorem renderArgs_rejects_invalidSpec (spec : CommandSpec) (cmd : ParsedCmd)
    (h : ¬ ValidSpec spec) :
    renderArgs spec cmd = .error .invalidSpec := by
  change Impl.renderArgs spec cmd = .error .invalidSpec
  unfold Impl.renderArgs
  rw [show Impl.validateSpec spec = .error .invalidSpec from validateSpec_rejects_invalidSpec spec h]

private theorem digitChar_isDigit (d : Nat) (hd : d < 10) :
    '0' ≤ Impl.digitChar d ∧ Impl.digitChar d ≤ '9' := by
  match d, hd with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => decide

private theorem digitChar_val (d : Nat) (hd : d < 10) :
    (Impl.digitChar d).toNat - 0x30 = d := by
  match d, hd with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl

private theorem formatNatAux_eq_append (n : Nat) (acc : List Char) :
    Impl.formatNatAux n acc = Impl.formatNatAux n [] ++ acc := by
  unfold Impl.formatNatAux
  by_cases h : n < 10
  · simp [h]
  · simp only [h, ↓reduceDIte]
    rw [formatNatAux_eq_append (n / 10) (Impl.digitChar (n % 10) :: acc),
      formatNatAux_eq_append (n / 10) [Impl.digitChar (n % 10)]]
    simp [List.append_assoc]
termination_by n

private theorem formatNatAux_head_digit (n : Nat) :
    ∃ c rest, Impl.formatNatAux n [] = c :: rest ∧ '0' ≤ c ∧ c ≤ '9' := by
  unfold Impl.formatNatAux
  by_cases h : n < 10
  · simp only [h, ↓reduceDIte]
    exact ⟨Impl.digitChar n, [], rfl, digitChar_isDigit n h⟩
  · simp only [h, ↓reduceDIte]
    rw [formatNatAux_eq_append]
    obtain ⟨c, rest, heq, hdig⟩ := formatNatAux_head_digit (n / 10)
    exact ⟨c, rest ++ [Impl.digitChar (n % 10)], by rw [heq]; rfl, hdig⟩
termination_by n

private theorem parseNatDigits_append (xs ys : List Char) (acc : Nat) :
    Impl.parseNatDigits (xs ++ ys) acc =
      match Impl.parseNatDigits xs acc with
      | some n => Impl.parseNatDigits ys n
      | none => none := by
  induction xs generalizing acc with
  | nil => simp [Impl.parseNatDigits]
  | cons c rest ih =>
    simp only [List.cons_append]
    rw [Impl.parseNatDigits.eq_def, Impl.parseNatDigits.eq_def]
    by_cases h : '0' ≤ c ∧ c ≤ '9'
    · simp only [Bool.and_eq_true, decide_eq_true_eq, h, and_self, ↓reduceIte]
      exact ih (acc * 10 + (c.toNat - 0x30))
    · simp only [Bool.and_eq_true, decide_eq_true_eq, h, ↓reduceIte]

private theorem parseNatDigits_formatNatAux (n acc : Nat) :
    Impl.parseNatDigits (Impl.formatNatAux n []) acc =
      some (acc * 10 ^ (Impl.formatNatAux n []).length + n) := by
  unfold Impl.formatNatAux
  by_cases h : n < 10
  · simp only [h, ↓reduceDIte]
    have hd := digitChar_isDigit n h
    simp [Impl.parseNatDigits, hd, digitChar_val n h]
  · simp only [h, ↓reduceDIte]
    have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
    have ih := parseNatDigits_formatNatAux (n / 10) acc
    rw [formatNatAux_eq_append, parseNatDigits_append, ih]
    have hm : n % 10 < 10 := Nat.mod_lt n (by omega)
    have hd := digitChar_isDigit (n % 10) hm
    simp only [Impl.parseNatDigits, Bool.and_eq_true, decide_eq_true_eq, hd, and_self, ↓reduceIte,
      digitChar_val (n % 10) hm, List.length_append, List.length_singleton, Nat.pow_succ,
      Option.some.injEq]
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
termination_by n

private theorem parseNatChars_formatNat (n : Nat) :
    Impl.parseNatChars (Impl.formatNatAux n []) = some n := by
  obtain ⟨c, rest, heq, hdig⟩ := formatNatAux_head_digit n
  have h := parseNatDigits_formatNatAux n 0
  rw [heq] at h ⊢
  simp only [Impl.parseNatDigits, Bool.and_eq_true, decide_eq_true_eq, hdig, and_self, ↓reduceIte,
    Nat.zero_mul, Nat.zero_add] at h
  simp [Impl.parseNatChars, hdig, h]

private theorem parseIntChars_formatInt (i : Int) :
    Impl.parseIntChars (Impl.formatInt i).toList = some i := by
  cases i with
  | ofNat n =>
    unfold Impl.formatInt
    rw [String.toList_ofList]
    obtain ⟨c, rest, heq, hdig⟩ := formatNatAux_head_digit n
    have hne : c ≠ '-' := by
      intro hc
      subst hc
      exact (by decide : ¬ ('0' ≤ '-' ∧ '-' ≤ '9')) hdig
    have hnat := parseNatChars_formatNat n
    rw [heq] at hnat ⊢
    have hstep : Impl.parseIntChars (c :: rest) =
        match Impl.parseNatChars (c :: rest) with
        | some m => some (Int.ofNat m)
        | none => none := by
      unfold Impl.parseIntChars
      split
      · rename_i hr; cases hr
      · rename_i r hr; cases hr; exact False.elim (hne rfl)
      · rfl
    rw [hstep, hnat]
  | negSucc k =>
    unfold Impl.formatInt
    rw [String.toList_ofList]
    simp only [Impl.parseIntChars, parseNatChars_formatNat]
    rfl

private theorem parseValue_formatValue (kind : ValueKind) (v : OptValue)
    (hkind : kind ≠ .bool) (hmatch : Impl.valueMatchesKind kind v = true) :
    Impl.parseValue kind (Impl.formatValue v) = some v := by
  cases kind <;> cases v <;> simp_all [Impl.valueMatchesKind, Impl.parseValue, Impl.formatValue,
    parseNatChars_formatNat, parseIntChars_formatInt]

private theorem parseValue_matchesKind (kind : ValueKind) (raw : String) (v : OptValue)
    (h : Impl.parseValue kind raw = some v) :
    Impl.valueMatchesKind kind v = true := by
  cases kind with
  | string => simp [Impl.parseValue] at h; subst h; rfl
  | bool =>
    unfold Impl.parseValue at h
    cases hb : Impl.parseBoolStr raw <;> simp [hb] at h
    subst h; rfl
  | nat =>
    unfold Impl.parseValue at h
    cases hn : Impl.parseNatChars raw.toList <;> simp [hn] at h
    subst h; rfl
  | int =>
    unfold Impl.parseValue at h
    cases hi : Impl.parseIntChars raw.toList <;> simp [hi] at h
    subst h; rfl
  | choice opts =>
    unfold Impl.parseValue at h
    by_cases hc : Impl.containsStr raw opts = true
    · simp [hc] at h; subst h; exact hc
    · simp [hc] at h

private theorem splitLongEq_none_of_no_eq (cs acc : List Char) (h : ∀ c ∈ cs, c ≠ '=') :
    Impl.splitLongEq cs acc = none := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c rest ih =>
    have hc : c ≠ '=' := h c (List.mem_cons_self ..)
    have hstep : Impl.splitLongEq (c :: rest) acc = Impl.splitLongEq rest (c :: acc) := by
      cases heqc : (c == '=') with
      | true => exact False.elim (hc (beq_iff_eq.mp heqc))
      | false =>
        cases c with
        | mk val isVal =>
          simp only [Impl.splitLongEq]
    rw [hstep]
    exact ih (c :: acc) fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem findByLong_unique (opts : List OptSpec) (opt : OptSpec) (l : String)
    (hmem : opt ∈ opts) (hlong : opt.long = some l)
    (hnodup : (opts.filterMap OptSpec.long).Nodup) :
    Impl.findByLong l opts = some opt := by
  induction opts with
  | nil => cases hmem
  | cons o rest ih =>
    unfold Impl.findByLong
    cases hmem with
    | head => simp [hlong]
    | tail _ htail =>
      cases hol : o.long with
      | none =>
        rw [ite_eq_right_iff.mpr (by intro h; cases h)]
        exact ih htail (by simpa [hol] using hnodup)
      | some l' =>
        rw [List.filterMap_cons, hol] at hnodup
        simp only [List.nodup_cons] at hnodup
        have hne : l' ≠ l := by
          intro heq
          subst heq
          exact hnodup.1 (List.mem_filterMap.mpr ⟨opt, htail, hlong⟩)
        rw [ite_eq_right_iff.mpr (fun h => False.elim (by rw [beq_iff_eq] at h; cases h; exact hne rfl))]
        exact ih htail hnodup.2

private theorem findByLong_none_of_forall (opts : List OptSpec) (key : String)
    (h : ∀ o ∈ opts, o.long ≠ some key) :
    Impl.findByLong key opts = none := by
  induction opts with
  | nil => rfl
  | cons o rest ih =>
    have ho : o.long ≠ some key := h o (List.mem_cons_self ..)
    simp [Impl.findByLong, ho, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem findNegBool_unique (opts : List OptSpec) (opt : OptSpec) (l : String)
    (hmem : opt ∈ opts) (hkind : opt.kind = .bool) (hrep : opt.repeatable = false)
    (hlong : opt.long = some l) (hnodup : (opts.filterMap OptSpec.long).Nodup) :
    Impl.findNegBool ("no-" ++ l) opts = some opt := by
  induction opts with
  | nil => cases hmem
  | cons o rest ih =>
    unfold Impl.findNegBool
    cases hmem with
    | head => simp [hkind, hrep, hlong]
    | tail _ htail =>
      cases hol : o.long with
      | none =>
        have hr := ih htail (by simpa [hol] using hnodup)
        by_cases hbr : o.kind = .bool ∧ o.repeatable = false
        · rw [ite_eq_left_iff.mpr (by intro hn; exact False.elim (hn (by simp [hbr.1, hbr.2])))]
          exact hr
        · rw [ite_eq_right_iff.mpr (fun h => by simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h; exact False.elim (hbr h))]
          exact hr
      | some l' =>
        rw [List.filterMap_cons, hol] at hnodup
        simp only [List.nodup_cons] at hnodup
        have hne : l' ≠ l := by
          intro heq
          subst heq
          exact hnodup.1 (List.mem_filterMap.mpr ⟨opt, htail, hlong⟩)
        have hneNo : "no-" ++ l' ≠ "no-" ++ l := by
          intro heq
          have htl := congrArg String.toList heq
          simp only [String.toList_append, List.append_cancel_left_eq] at htl
          exact hne (String.toList_inj.mp htl)
        have hr := ih htail hnodup.2
        by_cases hbr : o.kind = .bool ∧ o.repeatable = false
        · simp [hbr.1, hbr.2, hneNo, hr]
        · have hf : (o.kind == .bool && !o.repeatable) = false := by simp_all
          simp [hf, hr]

private theorem findByShort_unique (opts : List OptSpec) (opt : OptSpec) (c : Char)
    (hmem : opt ∈ opts) (hshort : opt.short = some c)
    (hnodup : (opts.filterMap OptSpec.short).Nodup) :
    Impl.findByShort c opts = some opt := by
  induction opts with
  | nil => cases hmem
  | cons o rest ih =>
    unfold Impl.findByShort
    cases hmem with
    | head => simp [hshort]
    | tail _ htail =>
      cases hos : o.short with
      | none =>
        rw [ite_eq_right_iff.mpr (by intro h; cases h)]
        exact ih htail (by simpa [hos] using hnodup)
      | some c' =>
        rw [List.filterMap_cons, hos] at hnodup
        simp only [List.nodup_cons] at hnodup
        have hne : c' ≠ c := by
          intro heq
          subst heq
          exact hnodup.1 (List.mem_filterMap.mpr ⟨opt, htail, hshort⟩)
        rw [ite_eq_right_iff.mpr (fun h => False.elim (by rw [beq_iff_eq] at h; cases h; exact hne rfl))]
        exact ih htail hnodup.2

private theorem findSubcommand_some (name : String) (subs : List CommandSpec) (sub : CommandSpec)
    (h : Impl.findSubcommand name subs = some sub) :
    sub ∈ subs ∧ sub.name = name := by
  induction subs with
  | nil => simp [Impl.findSubcommand] at h
  | cons s rest ih =>
    unfold Impl.findSubcommand at h
    by_cases hs : s.name = name
    · simp [hs] at h; subst h; exact ⟨List.mem_cons_self .., hs⟩
    · simp [hs] at h
      obtain ⟨hm, hn⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hn⟩

private theorem findByLong_some (key : String) (opts : List OptSpec) (opt : OptSpec)
    (h : Impl.findByLong key opts = some opt) :
    opt ∈ opts ∧ opt.long = some key := by
  induction opts with
  | nil => simp [Impl.findByLong] at h
  | cons o rest ih =>
    unfold Impl.findByLong at h
    by_cases ho : o.long = some key
    · simp [ho] at h; subst h; exact ⟨List.mem_cons_self .., ho⟩
    · simp [ho] at h
      obtain ⟨hm, hl⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hl⟩

private theorem findNegBool_some (key : String) (opts : List OptSpec) (opt : OptSpec)
    (h : Impl.findNegBool key opts = some opt) :
    opt ∈ opts ∧ opt.kind = .bool ∧ opt.repeatable = false ∧ opt.long.isSome = true := by
  induction opts with
  | nil => simp [Impl.findNegBool] at h
  | cons o rest ih =>
    unfold Impl.findNegBool at h
    by_cases hbr : o.kind = .bool ∧ o.repeatable = false
    · simp only [hbr.1, hbr.2, beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte] at h
      cases hol : o.long with
      | none =>
        simp only [hol] at h
        obtain ⟨hm, hk, hr, hl⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hm, hk, hr, hl⟩
      | some l =>
        simp only [hol] at h
        by_cases heq : "no-" ++ l = key
        · simp [heq] at h; subst h; exact ⟨List.mem_cons_self .., hbr.1, hbr.2, by simp [hol]⟩
        · simp [heq] at h
          obtain ⟨hm, hk, hr, hl⟩ := ih h
          exact ⟨List.mem_cons_of_mem _ hm, hk, hr, hl⟩
    · have hf : (o.kind == .bool && !o.repeatable) = false := by simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hm, hk, hr, hl⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hk, hr, hl⟩

private theorem findByShort_some (c : Char) (opts : List OptSpec) (opt : OptSpec)
    (h : Impl.findByShort c opts = some opt) :
    opt ∈ opts ∧ opt.short = some c := by
  induction opts with
  | nil => simp [Impl.findByShort] at h
  | cons o rest ih =>
    unfold Impl.findByShort at h
    by_cases ho : o.short = some c
    · simp [ho] at h; subst h; exact ⟨List.mem_cons_self .., ho⟩
    · simp [ho] at h
      obtain ⟨hm, hs⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hs⟩

private theorem lookupRecorded_append (k : String) (xs ys : List (String × List OptValue)) :
    Impl.lookupRecorded k (xs ++ ys) =
      match Impl.lookupRecorded k xs with
      | some vs => some vs
      | none => Impl.lookupRecorded k ys := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', vs⟩
    simp only [List.cons_append]
    rw [Impl.lookupRecorded.eq_def, Impl.lookupRecorded.eq_def]
    dsimp only
    by_cases h : k' = k
    · simp [h]
    · have hne : ¬ (k' == k) = true := by rw [beq_iff_eq]; exact h
      rw [ite_eq_right_iff.mpr (fun ht => False.elim (hne ht)),
          ite_eq_right_iff.mpr (fun ht => False.elim (hne ht))]
      exact ih

private theorem lookupRecorded_reverse_none (k : String) (acc : List (String × List OptValue))
    (h : Impl.lookupRecorded k acc = none) :
    Impl.lookupRecorded k acc.reverse = none := by
  induction acc with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k', vs⟩
    unfold Impl.lookupRecorded at h
    by_cases he : k' = k
    · simp [he] at h
    · simp only [he, beq_iff_eq, ↓reduceIte] at h
      simp [List.reverse_cons, lookupRecorded_append, ih h, Impl.lookupRecorded, he]

private theorem lookupRecorded_recordOptGo (name k : String) (val : OptValue)
    (xs acc : List (String × List OptValue))
    (hacc : Impl.lookupRecorded name acc = none) :
    Impl.lookupRecorded k (Impl.recordOptGo name val xs acc) =
      if k = name then
        some (val :: (Impl.lookupRecorded name xs).getD [])
      else
        match Impl.lookupRecorded k acc.reverse with
        | some vs => some vs
        | none => Impl.lookupRecorded k xs := by
  induction xs generalizing acc with
  | nil =>
    simp only [Impl.recordOptGo, List.reverse_cons, lookupRecorded_append, Impl.lookupRecorded,
      Option.getD_none]
    by_cases hk : k = name
    · subst hk
      simp [lookupRecorded_reverse_none k acc hacc]
    · have hne : name ≠ k := Ne.symm hk
      cases Impl.lookupRecorded k acc.reverse <;> simp [hk, hne]
  | cons p rest ih =>
    rcases p with ⟨k', vs⟩
    by_cases hkn : k' = name
    · subst hkn
      have hrev := lookupRecorded_reverse_none k' acc hacc
      have hstep : Impl.recordOptGo k' val ((k', vs) :: rest) acc = acc.reverse ++ (k', val :: vs) :: rest := by
        simp [Impl.recordOptGo]
      rw [hstep, lookupRecorded_append]
      by_cases hk : k = k'
      · subst hk
        simp [hrev, Impl.lookupRecorded]
      · simp only [hk, ↓reduceIte]
        cases hlook : Impl.lookupRecorded k acc.reverse with
        | some prev => rfl
        | none => simp [Impl.lookupRecorded, Ne.symm hk]
    · have hacc' : Impl.lookupRecorded name ((k', vs) :: acc) = none := by
        simp [Impl.lookupRecorded, hkn, hacc]
      have hstep : Impl.recordOptGo name val ((k', vs) :: rest) acc =
          Impl.recordOptGo name val rest ((k', vs) :: acc) := by
        simp [Impl.recordOptGo, hkn]
      rw [hstep, ih ((k', vs) :: acc) hacc']
      by_cases hk : k = name
      · subst hk
        simp [Impl.lookupRecorded, hkn]
      · simp only [hk, ↓reduceIte, List.reverse_cons, lookupRecorded_append, Impl.lookupRecorded]
        cases Impl.lookupRecorded k acc.reverse with
        | some prev => rfl
        | none => by_cases hkk' : k' = k <;> simp [hkk']

private theorem lookupRecorded_recordOpt (name k : String) (val : OptValue)
    (recorded : List (String × List OptValue)) :
    Impl.lookupRecorded k (Impl.recordOpt name val recorded) =
      if k = name then
        some (val :: (Impl.lookupRecorded name recorded).getD [])
      else
        Impl.lookupRecorded k recorded := by
  simpa [Impl.recordOpt, Impl.lookupRecorded] using
    lookupRecorded_recordOptGo name k val recorded [] rfl

private theorem resolveOptions_acc (visible : List OptSpec)
    (recorded : List (String × List OptValue)) (env : List (String × String))
    (acc : List (String × List OptValue)) :
    Impl.resolveOptions visible recorded env acc =
      (Impl.resolveOptions visible recorded env []).map (acc.reverse ++ ·) := by
  induction visible generalizing acc with
  | nil => simp [Impl.resolveOptions, Except.map]
  | cons opt rest ih =>
    unfold Impl.resolveOptions
    cases hrec : Impl.lookupRecorded opt.name recorded with
    | some vsRev =>
      simp only []
      rw [ih ((opt.name, vsRev.reverse) :: acc), ih [(opt.name, vsRev.reverse)]]
      cases Impl.resolveOptions rest recorded env [] <;> simp [Except.map, List.append_assoc]
    | none =>
      cases hoptEnv : opt.envVar with
      | none =>
        simp only [Impl.resolveOptFallback]
        cases hd : opt.default with
        | some d =>
          dsimp only
          cases hp : Impl.parseValue opt.kind d with
          | none => rfl
          | some v =>
            dsimp only
            rw [ih ((opt.name, [v]) :: acc), ih [(opt.name, [v])]]
            cases Impl.resolveOptions rest recorded env [] <;> simp [Except.map, List.append_assoc]
        | none =>
          by_cases hreq : opt.required = true
          · simp [hreq, Except.map]
          · have hreqF : opt.required = false := Bool.eq_false_iff.mpr hreq
            by_cases hb : opt.kind = .bool ∧ opt.repeatable = false
            · simp only [hreqF, hb.1, hb.2, beq_self_eq_true, Bool.not_false, Bool.and_self,
                Bool.false_eq_true, ↓reduceIte]
              rw [ih ((opt.name, [.bool false]) :: acc), ih [(opt.name, [.bool false])]]
              cases Impl.resolveOptions rest recorded env [] <;> simp [Except.map, List.append_assoc]
            · have hf : (opt.kind == .bool && !opt.repeatable) = false := Bool.eq_false_iff.mpr fun h => by
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
                exact hb h
              simp only [hreqF, hf, Bool.false_eq_true, ↓reduceIte]
              exact ih acc
      | some ek =>
        have hfall : (match Impl.resolveOptFallback opt acc with
            | .ok nextAcc => Impl.resolveOptions rest recorded env nextAcc
            | .error e => .error e) =
            Except.map (fun x => acc.reverse ++ x) (match Impl.resolveOptFallback opt [] with
            | .ok nextAcc => Impl.resolveOptions rest recorded env nextAcc
            | .error e => .error e) := by
          unfold Impl.resolveOptFallback
          cases hd : opt.default with
          | some d =>
            dsimp only
            cases hp : Impl.parseValue opt.kind d with
            | none => rfl
            | some v =>
              dsimp only
              rw [ih ((opt.name, [v]) :: acc), ih [(opt.name, [v])]]
              cases Impl.resolveOptions rest recorded env [] <;> simp [Except.map, List.append_assoc]
          | none =>
            by_cases hreq : opt.required = true
            · simp [hreq, Except.map]
            · have hreqF : opt.required = false := Bool.eq_false_iff.mpr hreq
              by_cases hb : opt.kind = .bool ∧ opt.repeatable = false
              · simp only [hreqF, hb.1, hb.2, beq_self_eq_true, Bool.not_false, Bool.and_self,
                  Bool.false_eq_true, ↓reduceIte]
                rw [ih ((opt.name, [.bool false]) :: acc), ih [(opt.name, [.bool false])]]
                cases Impl.resolveOptions rest recorded env [] <;> simp [Except.map, List.append_assoc]
              · have hf : (opt.kind == .bool && !opt.repeatable) = false := Bool.eq_false_iff.mpr fun h => by
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
                  exact hb h
                simp only [hreqF, hf, Bool.false_eq_true, ↓reduceIte]
                exact ih acc
        dsimp +zetaHave only
        cases hl : Impl.lookupEnv ek env with
        | none => exact hfall
        | some ev =>
          by_cases hemp : ev.isEmpty = true
          · simp only [hemp, ↓reduceIte]; exact hfall
          · have hempF : ev.isEmpty = false := Bool.eq_false_iff.mpr hemp
            simp only [hempF, Bool.false_eq_true, ↓reduceIte]
            by_cases hrb : opt.kind = .bool ∧ opt.repeatable = true
            · simp only [hrb.1, hrb.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
              cases hp : Impl.parseValue .bool ev with
              | none => rfl
              | some v =>
                cases v with
                | bool b =>
                  cases b with
                  | false => rfl
                  | true =>
                    dsimp only
                    rw [ih ((opt.name, [.bool true]) :: acc), ih [(opt.name, [.bool true])]]
                    cases Impl.resolveOptions rest recorded env [] <;> simp [Except.map, List.append_assoc]
                | _ => rfl
            · have hrbf : (opt.kind == .bool && opt.repeatable) = false := Bool.eq_false_iff.mpr fun h => by
                simp only [Bool.and_eq_true, beq_iff_eq] at h
                exact hrb h
              simp only [hrbf, Bool.false_eq_true, ↓reduceIte]
              cases hp : Impl.parseValue opt.kind ev with
              | none => rfl
              | some v =>
                dsimp only
                rw [ih ((opt.name, [v]) :: acc), ih [(opt.name, [v])]]
                cases Impl.resolveOptions rest recorded env [] <;> simp [Except.map, List.append_assoc]

private theorem parsePosList_acc (argName : String) (kind : ValueKind)
    (xs : List String) (acc : List OptValue) :
    Impl.parsePosList argName kind xs acc =
      (Impl.parsePosList argName kind xs []).map (acc.reverse ++ ·) := by
  induction xs generalizing acc with
  | nil => simp [Impl.parsePosList, Except.map]
  | cons raw rest ih =>
    unfold Impl.parsePosList
    cases Impl.parseValue kind raw with
    | none => rfl
    | some v =>
      simp only []
      rw [ih (v :: acc), ih [v]]
      cases Impl.parsePosList argName kind rest [] <;> simp [Except.map, List.append_assoc]

private theorem resolveArgs_acc (specs : List ArgSpec) (pos : List String)
    (acc : List (String × List OptValue)) :
    Impl.resolveArgs specs pos acc =
      (Impl.resolveArgs specs pos []).map (acc.reverse ++ ·) := by
  induction specs generalizing pos acc with
  | nil =>
    cases pos <;> simp [Impl.resolveArgs, Except.map]
  | cons arg rest ih =>
    unfold Impl.resolveArgs
    by_cases hv : arg.variadic = true
    · simp only [hv, ↓reduceIte]
      cases pos with
      | nil =>
        by_cases hr : arg.required = true
        · simp [hr, Except.map]
        · simp only [hr, Bool.false_eq_true, ↓reduceIte]
          exact ih [] acc
      | cons p ps =>
        cases Impl.parsePosList arg.name arg.kind (p :: ps) [] with
        | error e => rfl
        | ok vals =>
          simp only []
          rw [ih [] ((arg.name, vals) :: acc), ih [] [(arg.name, vals)]]
          cases Impl.resolveArgs rest [] [] <;> simp [Except.map, List.append_assoc]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      cases pos with
      | cons raw more =>
        simp only []
        cases hp : Impl.parseValue arg.kind raw with
        | none => rfl
        | some v =>
          simp only []
          rw [ih more ((arg.name, [v]) :: acc), ih more [(arg.name, [v])]]
          cases Impl.resolveArgs rest more [] <;> simp [Except.map, List.append_assoc]
      | nil =>
        simp only []
        cases hd : arg.default with
        | some d =>
          simp only []
          cases hp : Impl.parseValue arg.kind d with
          | none => rfl
          | some v =>
            simp only []
            rw [ih [] ((arg.name, [v]) :: acc), ih [] [(arg.name, [v])]]
            cases Impl.resolveArgs rest [] [] <;> simp [Except.map, List.append_assoc]
        | none =>
          by_cases hr : arg.required = true
          · simp [hr, Except.map]
          · simp only [hr, Bool.false_eq_true, ↓reduceIte]
            exact ih [] acc

private theorem pushRepeatableBool_acc (optName flag : String)
    (vals : List OptValue) (acc : List String) :
    Impl.pushRepeatableBool optName flag vals acc =
      (Impl.pushRepeatableBool optName flag vals []).map (· ++ acc) := by
  induction vals generalizing acc with
  | nil => simp [Impl.pushRepeatableBool, Except.map]
  | cons v rest ih =>
    cases v with
    | bool b =>
      cases b with
      | true =>
        simp only [Impl.pushRepeatableBool]
        rw [ih (flag :: acc), ih [flag]]
        cases Impl.pushRepeatableBool optName flag rest [] <;> simp [Except.map, List.append_assoc]
      | false => rfl
    | _ => rfl

private theorem pushNonBoolOptVals_acc (optName flag : String) (kind : ValueKind)
    (vals : List OptValue) (acc : List String) :
    Impl.pushNonBoolOptVals optName flag kind vals acc =
      (Impl.pushNonBoolOptVals optName flag kind vals []).map (· ++ acc) := by
  induction vals generalizing acc with
  | nil => simp [Impl.pushNonBoolOptVals, Except.map]
  | cons v rest ih =>
    unfold Impl.pushNonBoolOptVals
    by_cases hm : Impl.valueMatchesKind kind v = true
    · simp only [hm, ↓reduceIte]
      rw [ih (Impl.formatValue v :: flag :: acc), ih [Impl.formatValue v, flag]]
      cases Impl.pushNonBoolOptVals optName flag kind rest [] <;> simp [Except.map, List.append_assoc]
    · simp [hm, Except.map]

private theorem renderOptions_acc (visible : List OptSpec)
    (entries : List (String × List OptValue)) (acc : List String) :
    Impl.renderOptions visible entries acc =
      (Impl.renderOptions visible entries []).map (acc.reverse ++ ·) := by
  induction visible generalizing entries acc with
  | nil =>
    cases entries <;> simp [Impl.renderOptions, Except.map]
  | cons opt rest ih =>
    unfold Impl.renderOptions
    cases entries with
    | nil =>
      by_cases hreq : (opt.required || opt.default.isSome || (opt.kind == .bool && !opt.repeatable)) = true
      · simp [hreq, Except.map]
      · simp only [hreq, Bool.false_eq_true, ↓reduceIte]; exact ih [] acc
    | cons e restE =>
      rcases e with ⟨k, vals⟩
      dsimp only
      by_cases hpres : (k == opt.name) = true
      · simp only [hpres, ↓reduceIte]
        cases vals with
        | nil => rfl
        | cons v vs =>
          dsimp only
          by_cases hdup : (!opt.repeatable && !vs.isEmpty) = true
          · rw [hdup]; rfl
          · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
            by_cases hk : opt.kind = .bool
            · simp only [hk, beq_self_eq_true, ↓reduceIte]
              by_cases hr : opt.repeatable = true
              · simp only [hr, ↓reduceIte]
                rw [pushRepeatableBool_acc opt.name (Impl.flagToken opt) (v :: vs) acc]
                cases Impl.pushRepeatableBool opt.name (Impl.flagToken opt) (v :: vs) [] with
                | error err => rfl
                | ok pushed =>
                  simp only [Except.map]
                  rw [ih restE (pushed ++ acc), ih restE pushed]
                  cases Impl.renderOptions rest restE [] <;>
                    simp [Except.map, List.reverse_append, List.append_assoc]
              · simp only [hr, Bool.false_eq_true, ↓reduceIte]
                cases v with
                | bool b =>
                  cases b with
                  | true =>
                    rw [ih restE (Impl.flagToken opt :: acc), ih restE [Impl.flagToken opt]]
                    cases Impl.renderOptions rest restE [] <;> simp [Except.map, List.append_assoc]
                  | false =>
                    by_cases hneg : (opt.required || Impl.defaultIsBoolTrue opt) = true
                    · simp only [hneg, ↓reduceIte]
                      cases opt.long with
                      | none => rfl
                      | some l =>
                        dsimp only
                        rw [ih restE (("--no-" ++ l) :: acc), ih restE ["--no-" ++ l]]
                        cases Impl.renderOptions rest restE [] <;> simp [Except.map, List.append_assoc]
                    · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
                      exact ih restE acc
                | _ => rfl
            · have hkf : (opt.kind == .bool) = false := beq_eq_false_iff_ne.mpr hk
              simp only [hkf, Bool.false_eq_true, ↓reduceIte]
              rw [pushNonBoolOptVals_acc opt.name (Impl.flagToken opt) opt.kind (v :: vs) acc]
              cases Impl.pushNonBoolOptVals opt.name (Impl.flagToken opt) opt.kind (v :: vs) [] with
              | error err => rfl
              | ok pushed =>
                simp only [Except.map]
                rw [ih restE (pushed ++ acc), ih restE pushed]
                cases Impl.renderOptions rest restE [] <;>
                  simp [Except.map, List.reverse_append, List.append_assoc]
      · simp only [hpres]
        by_cases hreq : (opt.required || opt.default.isSome || (opt.kind == .bool && !opt.repeatable)) = true
        · simp [hreq, Except.map]
        · simp only [hreq, Bool.false_eq_true, ↓reduceIte]; exact ih ((k, vals) :: restE) acc

private theorem pushArgVals_acc (argName : String) (kind : ValueKind)
    (vals : List OptValue) (acc : List String) :
    Impl.pushArgVals argName kind vals acc =
      (Impl.pushArgVals argName kind vals []).map (· ++ acc) := by
  induction vals generalizing acc with
  | nil => simp [Impl.pushArgVals, Except.map]
  | cons v rest ih =>
    unfold Impl.pushArgVals
    by_cases hm : Impl.valueMatchesKind kind v = true
    · simp only [hm, ↓reduceIte]
      rw [ih (Impl.formatValue v :: acc), ih [Impl.formatValue v]]
      cases Impl.pushArgVals argName kind rest [] <;> simp [Except.map, List.append_assoc]
    · simp [hm, Except.map]

private theorem renderPosArgs_acc (specs : List ArgSpec)
    (entries : List (String × List OptValue)) (omitted? : Option String) (acc : List String) :
    Impl.renderPosArgs specs entries omitted? acc =
      (Impl.renderPosArgs specs entries omitted? []).map (acc.reverse ++ ·) := by
  induction specs generalizing entries omitted? acc with
  | nil =>
    cases entries <;> simp [Impl.renderPosArgs, Except.map]
  | cons arg rest ih =>
    unfold Impl.renderPosArgs
    cases entries with
    | nil =>
      by_cases hreq : (arg.required || arg.default.isSome) = true
      · simp [hreq, Except.map]
      · simp only [hreq, Bool.false_eq_true, ↓reduceIte]; exact ih [] _ acc
    | cons e restE =>
      rcases e with ⟨k, vals⟩
      dsimp only
      by_cases hpres : (k == arg.name) = true
      · simp only [hpres, ↓reduceIte]
        cases vals with
        | nil => rfl
        | cons v vs =>
          by_cases hlen : (!arg.variadic && (v :: vs).length != 1) = true
          · rw [hlen]; rfl
          · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
            cases omitted? with
            | some m =>
              cases hd : arg.default with
              | none => rfl
              | some d =>
                cases hp : Impl.parseValue arg.kind d with
                | none => simp [hp, Except.map]
                | some dv =>
                  cases hok : (!arg.variadic && (v :: vs) == [dv]) with
                  | true => simp only [hp, hok, ↓reduceIte]; exact ih restE (some m) acc
                  | false => simp only [hp, hok, Bool.false_eq_true, ↓reduceIte]; rfl
            | none =>
              rw [pushArgVals_acc arg.name arg.kind (v :: vs) acc]
              cases Impl.pushArgVals arg.name arg.kind (v :: vs) [] with
              | error err => rfl
              | ok pushed =>
                simp only [Except.map]
                rw [ih restE none (pushed ++ acc), ih restE none pushed]
                cases Impl.renderPosArgs rest restE none [] <;>
                  simp [Except.map, List.reverse_append, List.append_assoc]
      · simp only [hpres]
        by_cases hreq : (arg.required || arg.default.isSome) = true
        · simp [hreq, Except.map]
        · simp only [hreq, Bool.false_eq_true, ↓reduceIte]; exact ih ((k, vals) :: restE) _ acc

private theorem renderPosArgs_some_omitted_nil (specs : List ArgSpec)
    (entries : List (String × List OptValue)) (m : String) (toks : List String)
    (h : Impl.renderPosArgs specs entries (some m) [] = .ok toks) :
    toks = [] := by
  induction specs generalizing entries with
  | nil =>
    cases entries with
    | nil => simp [Impl.renderPosArgs] at h; exact h
    | cons _ _ => simp [Impl.renderPosArgs] at h
  | cons arg rest ih =>
    unfold Impl.renderPosArgs at h
    cases entries with
    | nil =>
      by_cases hreq : (arg.required || arg.default.isSome) = true
      · simp [hreq] at h
      · simp only [hreq, Bool.false_eq_true, ↓reduceIte] at h; exact ih [] h
    | cons e restE =>
      rcases e with ⟨k, vals⟩
      dsimp only at h
      by_cases hpres : (k == arg.name) = true
      · simp only [hpres, ↓reduceIte] at h
        cases vals with
        | nil => simp at h
        | cons v vs =>
          by_cases hlen : (!arg.variadic && (v :: vs).length != 1) = true
          · rw [hlen] at h; cases h
          · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
            cases hd : arg.default with
            | none => simp [hd] at h
            | some d =>
              simp only [hd] at h
              cases hp : Impl.parseValue arg.kind d with
              | none => simp [hp] at h
              | some dv =>
                simp only [hp] at h
                cases hok : (!arg.variadic && (v :: vs) == [dv]) with
                | true => simp only [hok, ↓reduceIte] at h; exact ih restE h
                | false => simp only [hok, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [hpres] at h
        by_cases hreq : (arg.required || arg.default.isSome) = true
        · simp [hreq] at h
        · simp only [hreq, Bool.false_eq_true, ↓reduceIte] at h; exact ih ((k, vals) :: restE) h

private def walkEffectiveVersion (path : List String) (effVer : Option String)
    (node : CommandSpec) : Option String :=
  match path with
  | [] => effVer
  | seg :: rest =>
    match Impl.findSubcommand seg node.subcommands with
    | none => effVer
    | some sub => walkEffectiveVersion rest (effectiveVersion effVer sub.version) sub

private theorem walkSubcommands_valid (path : List String) (inherited : List OptSpec)
    (effVer : Option String) (node : CommandSpec)
    (leafInh : List OptSpec) (leaf : CommandSpec)
    (hval : ValidCommandNode inherited effVer node)
    (hwalk : Impl.walkSubcommands path inherited node = .ok (leafInh, leaf)) :
    ValidCommandNode leafInh (walkEffectiveVersion path effVer node) leaf ∧ leaf.subcommands = [] := by
  induction path generalizing inherited effVer node with
  | nil =>
    unfold Impl.walkSubcommands at hwalk
    cases hs : node.subcommands with
    | nil =>
      simp only [hs, List.isEmpty_nil, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hwalk
      rcases hwalk with ⟨rfl, rfl⟩
      exact ⟨hval, hs⟩
    | cons _ _ => simp [hs] at hwalk
  | cons seg rest ih =>
    unfold Impl.walkSubcommands at hwalk
    unfold walkEffectiveVersion
    cases hfind : Impl.findSubcommand seg node.subcommands with
    | none => simp [hfind] at hwalk
    | some sub =>
      simp only [hfind] at hwalk ⊢
      obtain ⟨hmem, _⟩ := findSubcommand_some seg node.subcommands sub hfind
      cases hval with
      | mk _ _ _ _ _ _ _ hsubs =>
        exact ih (inherited ++ node.options) (effectiveVersion effVer sub.version) sub
          (hsubs sub hmem) hwalk

private theorem scan_walkSubcommands (path tail : List String) (inherited : List OptSpec)
    (effVer : Option String) (node : CommandSpec) (pathRev : List String)
    (leafInh : List OptSpec) (leaf : CommandSpec)
    (env : List (String × String))
    (hval : ValidCommandNode inherited effVer node)
    (hwalk : Impl.walkSubcommands path inherited node = .ok (leafInh, leaf)) :
    Impl.scan (path ++ tail) node inherited effVer pathRev false [] [] env =
      Impl.scan tail leaf leafInh (walkEffectiveVersion path effVer node)
        (path.reverse ++ pathRev) false [] [] env := by
  induction path generalizing inherited effVer node pathRev with
  | nil =>
    unfold Impl.walkSubcommands at hwalk
    cases hs : node.subcommands <;> simp [hs] at hwalk
    rcases hwalk with ⟨rfl, rfl⟩
    rfl
  | cons seg rest ih =>
    unfold Impl.walkSubcommands at hwalk
    unfold walkEffectiveVersion
    cases hfind : Impl.findSubcommand seg node.subcommands with
    | none => simp [hfind] at hwalk
    | some sub =>
      simp only [hfind] at hwalk ⊢
      obtain ⟨hmem, hnameEq⟩ := findSubcommand_some seg node.subcommands sub hfind
      cases hval with
      | mk _ _ _ _ _ _ _ hsubs =>
        have hsubVal := hsubs sub hmem
        have hsubNonEmpty : node.subcommands.isEmpty = false := by
          cases hs : node.subcommands
          · rw [hs] at hmem; cases hmem
          · rfl
        cases hsubVal with
        | mk _ _ _ hsubName _ _ _ _ =>
          obtain ⟨c, cs, hcs, hneDash, _⟩ := hsubName
          rw [hnameEq] at hcs
          simp only [List.cons_append]
          rw [Impl.scan.eq_def]
          simp only [Bool.false_eq_true, ↓reduceIte, hcs, hsubNonEmpty, hfind]
          split
          · rename_i heq; cases heq; exact False.elim (hneDash rfl)
          · rename_i _ heq; cases heq; exact False.elim (hneDash rfl)
          · rename_i _ _ _ heq; cases heq; exact False.elim (hneDash rfl)
          · rw [effectiveVersion_eq, ih (inherited ++ node.options)
              (effectiveVersion effVer sub.version) sub (seg :: pathRev) (hsubs sub hmem) hwalk]
            simp [List.reverse_cons, List.append_assoc]

private theorem scan_boolFlag_step (leaf : CommandSpec) (leafInh : List OptSpec)
    (leafVer : Option String) (pathRev : List String)
    (opt : OptSpec) (tail : List String) (recorded : List (String × List OptValue))
    (env : List (String × String))
    (hvis : ValidVisibleOpts leaf.shortHelp (leaf.shortVersion && leafVer.isSome) (leafInh ++ leaf.options))
    (hmem : opt ∈ leafInh ++ leaf.options)
    (hkind : opt.kind = .bool)
    (hdup : opt.repeatable = false → Impl.lookupRecorded opt.name recorded = none) :
    Impl.scan (Impl.flagToken opt :: tail) leaf leafInh leafVer pathRev false recorded [] env =
      Impl.scan tail leaf leafInh leafVer pathRev false
        (Impl.recordOpt opt.name (.bool true) recorded) [] env := by
  obtain ⟨hallValid, _, hlongNodup, _, hshortNodup, hresH, hresV, _⟩ := hvis
  have hopt := hallValid opt hmem
  obtain ⟨_, hls, hlongValid, hshortValid, _, _, _, _, _⟩ := hopt
  have hdupF : (!opt.repeatable && (Impl.lookupRecorded opt.name recorded).isSome) = false := by
    cases hr : opt.repeatable
    · simp [hdup hr]
    · simp
  unfold Impl.flagToken
  cases hl : opt.long with
  | some l =>
    obtain ⟨c, cs, hcs, _, hhelp, hver, _, hchars⟩ := hlongValid l hl
    have hsplit : Impl.splitLongEq l.toList [] = none :=
      splitLongEq_none_of_no_eq l.toList [] fun ch hch => (hchars ch hch).2.1
    have hfind := findByLong_unique (leafInh ++ leaf.options) opt l hmem hl hlongNodup
    have htok : ("--" ++ l).toList = '-' :: '-' :: l.toList := by
      rw [String.toList_append]; rfl
    rw [Impl.scan.eq_def]
    simp only [Bool.false_eq_true, ↓reduceIte, htok]
    cases hcs_eq : l.toList with
    | nil => rw [hcs] at hcs_eq; cases hcs_eq
    | cons _ _ =>
      simp only
      rw [← hcs_eq]
      simp [hsplit, String.ofList_toList, hhelp, hver, hfind, hdupF, hkind]
  | none =>
    cases hs : opt.short with
    | none => simp [hl, hs] at hls
    | some c =>
      obtain ⟨_, _, hneDash, _⟩ := hshortValid c hs
      have hneH : ¬ (c = 'h' ∧ leaf.shortHelp = true) := by
        rintro ⟨rfl, hsh⟩
        exact hresH hsh opt hmem hs
      have hneV : (c == 'V') = false ∨ (if leaf.shortVersion = true then leafVer else none) = none := by
        cases hc : (c == 'V')
        · exact Or.inl rfl
        · right
          have hceq : c = 'V' := beq_iff_eq.mp hc
          subst hceq
          cases hsvb : leaf.shortVersion
          · rfl
          · cases hlv : leafVer
            · rfl
            · exact False.elim (hresV (by simp [hsvb, hlv]) opt hmem hs)
      have hfind := findByShort_unique (leafInh ++ leaf.options) opt c hmem hs hshortNodup
      have htok : ("-" ++ String.singleton c).toList = ['-', c] := by
        rw [String.toList_append, String.toList_singleton]; rfl
      have hnotH : (c == 'h' && leaf.shortHelp) = false := by simp_all
      rw [Impl.scan.eq_def]
      simp only [Bool.false_eq_true, ↓reduceIte, htok]
      split
      · rename_i heq; cases heq; exact False.elim (hneDash rfl)
      · rename_i _ heq; cases heq; exact False.elim (hneDash rfl)
      · rename_i c' cs' heq
        cases heq
        rcases hneV with hv | hv <;>
          simp [Impl.scanShortBundle, hnotH, hv, hfind, hdupF, hkind]
      · rename_i h1 h2 h3
        exact False.elim (h3 c [] rfl)

private theorem scan_negBoolFlag_step (leaf : CommandSpec) (leafInh : List OptSpec)
    (leafVer : Option String) (pathRev : List String)
    (opt : OptSpec) (l : String) (tail : List String)
    (recorded : List (String × List OptValue)) (env : List (String × String))
    (hvis : ValidVisibleOpts leaf.shortHelp (leaf.shortVersion && leafVer.isSome) (leafInh ++ leaf.options))
    (hmem : opt ∈ leafInh ++ leaf.options)
    (hkind : opt.kind = .bool) (hrep : opt.repeatable = false) (hlong : opt.long = some l)
    (hnone : Impl.lookupRecorded opt.name recorded = none) :
    Impl.scan (("--no-" ++ l) :: tail) leaf leafInh leafVer pathRev false recorded [] env =
      Impl.scan tail leaf leafInh leafVer pathRev false
        (Impl.recordOpt opt.name (.bool false) recorded) [] env := by
  obtain ⟨hallValid, _, hlongNodup, hnoNeg, _, _, _, _⟩ := hvis
  have hopt := hallValid opt hmem
  obtain ⟨_, _, hlongValid, _, _, _, _, _, _⟩ := hopt
  obtain ⟨_, _, _, _, _, _, _, hchars⟩ := hlongValid l hlong
  have hsplit : Impl.splitLongEq ('n' :: 'o' :: '-' :: l.toList) [] = none := by
    apply splitLongEq_none_of_no_eq
    intro ch hch
    simp only [List.mem_cons] at hch
    rcases hch with rfl | rfl | rfl | hlmem
    · decide
    · decide
    · decide
    · exact (hchars ch hlmem).2.1
  have hkey : String.ofList ('n' :: 'o' :: '-' :: l.toList) = "no-" ++ l := by
    apply String.toList_inj.mp
    rw [String.toList_ofList, String.toList_append]
    rfl
  have hhelp : "no-" ++ l ≠ "help" := by
    intro h
    have := congrArg String.toList h
    rw [String.toList_append] at this
    simp at this
  have hver : "no-" ++ l ≠ "version" := by
    intro h
    have := congrArg String.toList h
    rw [String.toList_append] at this
    simp at this
  have hnoLong : Impl.findByLong ("no-" ++ l) (leafInh ++ leaf.options) = none :=
    findByLong_none_of_forall _ _ (hnoNeg opt hmem hkind l hlong)
  have hneg := findNegBool_unique (leafInh ++ leaf.options) opt l hmem hkind hrep hlong hlongNodup
  have htok : ("--no-" ++ l).toList = '-' :: '-' :: 'n' :: 'o' :: '-' :: l.toList := by
    rw [String.toList_append]; rfl
  rw [Impl.scan.eq_def]
  simp [htok, hsplit, hkey, hhelp, hver, hnoLong, hneg, hnone]

private theorem scan_nonBoolFlag_step (leaf : CommandSpec) (leafInh : List OptSpec)
    (leafVer : Option String) (pathRev : List String)
    (opt : OptSpec) (v : OptValue) (tail : List String)
    (recorded : List (String × List OptValue)) (env : List (String × String))
    (hvis : ValidVisibleOpts leaf.shortHelp (leaf.shortVersion && leafVer.isSome) (leafInh ++ leaf.options))
    (hmem : opt ∈ leafInh ++ leaf.options)
    (hkind : opt.kind ≠ .bool)
    (hmatch : Impl.valueMatchesKind opt.kind v = true)
    (hdup : opt.repeatable = false → Impl.lookupRecorded opt.name recorded = none) :
    Impl.scan (Impl.flagToken opt :: Impl.formatValue v :: tail) leaf leafInh leafVer pathRev false
        recorded [] env =
      Impl.scan tail leaf leafInh leafVer pathRev false
        (Impl.recordOpt opt.name v recorded) [] env := by
  obtain ⟨hallValid, _, hlongNodup, _, hshortNodup, hresH, hresV, _⟩ := hvis
  have hopt := hallValid opt hmem
  obtain ⟨_, hls, hlongValid, hshortValid, _, _, _, _, _⟩ := hopt
  have hdupF : (!opt.repeatable && (Impl.lookupRecorded opt.name recorded).isSome) = false := by
    cases hr : opt.repeatable
    · simp [hdup hr]
    · simp
  have hkf : (opt.kind == .bool) = false := beq_eq_false_iff_ne.mpr hkind
  have hparse := parseValue_formatValue opt.kind v hkind hmatch
  unfold Impl.flagToken
  cases hl : opt.long with
  | some l =>
    obtain ⟨c, cs, hcs, _, hhelp, hver, _, hchars⟩ := hlongValid l hl
    have hsplit : Impl.splitLongEq l.toList [] = none :=
      splitLongEq_none_of_no_eq l.toList [] fun ch hch => (hchars ch hch).2.1
    have hfind := findByLong_unique (leafInh ++ leaf.options) opt l hmem hl hlongNodup
    have htok : ("--" ++ l).toList = '-' :: '-' :: l.toList := by
      rw [String.toList_append]; rfl
    rw [Impl.scan.eq_def]
    simp only [Bool.false_eq_true, ↓reduceIte, htok]
    cases hcs_eq : l.toList with
    | nil => rw [hcs] at hcs_eq; cases hcs_eq
    | cons _ _ =>
      simp only
      rw [← hcs_eq]
      simp [hsplit, String.ofList_toList, hhelp, hver, hfind, hdupF, hkf, hparse]
  | none =>
    cases hs : opt.short with
    | none => simp [hl, hs] at hls
    | some c =>
      obtain ⟨_, _, hneDash, _⟩ := hshortValid c hs
      have hneH : ¬ (c = 'h' ∧ leaf.shortHelp = true) := by
        rintro ⟨rfl, hsh⟩
        exact hresH hsh opt hmem hs
      have hneV : (c == 'V') = false ∨ (if leaf.shortVersion = true then leafVer else none) = none := by
        cases hc : (c == 'V')
        · exact Or.inl rfl
        · right
          have hceq : c = 'V' := beq_iff_eq.mp hc
          subst hceq
          cases hsvb : leaf.shortVersion
          · rfl
          · cases hlv : leafVer
            · rfl
            · exact False.elim (hresV (by simp [hsvb, hlv]) opt hmem hs)
      have hfind := findByShort_unique (leafInh ++ leaf.options) opt c hmem hs hshortNodup
      have htok : ("-" ++ String.singleton c).toList = ['-', c] := by
        rw [String.toList_append, String.toList_singleton]; rfl
      have hnotH : (c == 'h' && leaf.shortHelp) = false := by simp_all
      rw [Impl.scan.eq_def]
      simp only [Bool.false_eq_true, ↓reduceIte, htok]
      split
      · rename_i heq; cases heq; exact False.elim (hneDash rfl)
      · rename_i _ heq; cases heq; exact False.elim (hneDash rfl)
      · rename_i c' cs' heq
        cases heq
        rcases hneV with hv | hv <;>
          simp [Impl.scanShortBundle, hnotH, hv, hfind, hdupF, hkf, hparse]
      · rename_i h1 h2 h3
        exact False.elim (h3 c [] rfl)

private theorem scan_pushRepeatableBool (leaf : CommandSpec) (leafInh : List OptSpec)
    (leafVer : Option String) (pathRev : List String)
    (opt : OptSpec) (vals : List OptValue) (pushed tail : List String)
    (recorded : List (String × List OptValue)) (env : List (String × String))
    (hvis : ValidVisibleOpts leaf.shortHelp (leaf.shortVersion && leafVer.isSome) (leafInh ++ leaf.options))
    (hmem : opt ∈ leafInh ++ leaf.options)
    (hkind : opt.kind = .bool) (hrep : opt.repeatable = true)
    (hpush : Impl.pushRepeatableBool opt.name (Impl.flagToken opt) vals [] = .ok pushed) :
    ∃ recorded',
      Impl.scan (pushed.reverse ++ tail) leaf leafInh leafVer pathRev false recorded [] env =
        Impl.scan tail leaf leafInh leafVer pathRev false recorded' [] env ∧
      (vals ≠ [] → Impl.lookupRecorded opt.name recorded' =
        some (vals.reverse ++ (Impl.lookupRecorded opt.name recorded).getD [])) ∧
      ∀ k, k ≠ opt.name → Impl.lookupRecorded k recorded' = Impl.lookupRecorded k recorded := by
  induction vals generalizing pushed recorded with
  | nil =>
    simp [Impl.pushRepeatableBool] at hpush
    subst hpush
    exact ⟨recorded, rfl, fun h => False.elim (h rfl), fun _ _ => rfl⟩
  | cons v rest ih =>
    cases v with
    | bool b =>
      cases b with
      | false => simp [Impl.pushRepeatableBool] at hpush
      | true =>
        unfold Impl.pushRepeatableBool at hpush
        rw [pushRepeatableBool_acc] at hpush
        cases hr : Impl.pushRepeatableBool opt.name (Impl.flagToken opt) rest [] with
        | error e => simp [hr, Except.map] at hpush
        | ok pushedRest =>
          simp only [hr, Except.map, Except.ok.injEq] at hpush
          subst hpush
          simp only [List.reverse_append, List.reverse_singleton,
            List.cons_append]
          rw [scan_boolFlag_step leaf leafInh leafVer pathRev opt _ recorded env hvis hmem hkind
            (fun h => by rw [hrep] at h; cases h)]
          cases rest with
          | nil =>
            simp [Impl.pushRepeatableBool] at hr
            subst hr
            refine ⟨Impl.recordOpt opt.name (.bool true) recorded, rfl, ?_, ?_⟩
            · intro _
              rw [lookupRecorded_recordOpt]
              simp
            · intro k hne
              rw [lookupRecorded_recordOpt]
              simp [hne]
          | cons v2 vs2 =>
            obtain ⟨recorded', hscan, hself, hother⟩ :=
              ih pushedRest (Impl.recordOpt opt.name (.bool true) recorded) hr
            refine ⟨recorded', hscan, ?_, ?_⟩
            · intro _
              rw [hself (by simp), lookupRecorded_recordOpt]
              simp [List.append_assoc]
            · intro k hne
              rw [hother k hne, lookupRecorded_recordOpt]
              simp [hne]
    | _ => simp [Impl.pushRepeatableBool] at hpush

private theorem scan_pushNonBoolOptVals (leaf : CommandSpec) (leafInh : List OptSpec)
    (leafVer : Option String) (pathRev : List String)
    (opt : OptSpec) (vals : List OptValue) (pushed tail : List String)
    (recorded : List (String × List OptValue)) (env : List (String × String))
    (hvis : ValidVisibleOpts leaf.shortHelp (leaf.shortVersion && leafVer.isSome) (leafInh ++ leaf.options))
    (hmem : opt ∈ leafInh ++ leaf.options)
    (hkind : opt.kind ≠ .bool)
    (hdup : opt.repeatable = false → vals.length ≤ 1 ∧ Impl.lookupRecorded opt.name recorded = none)
    (hpush : Impl.pushNonBoolOptVals opt.name (Impl.flagToken opt) opt.kind vals [] = .ok pushed) :
    ∃ recorded',
      Impl.scan (pushed.reverse ++ tail) leaf leafInh leafVer pathRev false recorded [] env =
        Impl.scan tail leaf leafInh leafVer pathRev false recorded' [] env ∧
      (vals ≠ [] → Impl.lookupRecorded opt.name recorded' =
        some (vals.reverse ++ (Impl.lookupRecorded opt.name recorded).getD [])) ∧
      ∀ k, k ≠ opt.name → Impl.lookupRecorded k recorded' = Impl.lookupRecorded k recorded := by
  induction vals generalizing pushed recorded with
  | nil =>
    simp [Impl.pushNonBoolOptVals] at hpush
    subst hpush
    exact ⟨recorded, rfl, fun h => False.elim (h rfl), fun _ _ => rfl⟩
  | cons v rest ih =>
    unfold Impl.pushNonBoolOptVals at hpush
    by_cases hm : Impl.valueMatchesKind opt.kind v = true
    · simp only [hm, ↓reduceIte] at hpush
      rw [pushNonBoolOptVals_acc] at hpush
      cases hr : Impl.pushNonBoolOptVals opt.name (Impl.flagToken opt) opt.kind rest [] with
      | error e => simp [hr, Except.map] at hpush
      | ok pushedRest =>
        simp only [hr, Except.map, Except.ok.injEq] at hpush
        subst hpush
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.append_assoc, List.cons_append]
        rw [scan_nonBoolFlag_step leaf leafInh leafVer pathRev opt v _ recorded env hvis hmem hkind
          hm (fun h => (hdup h).2)]
        cases rest with
        | nil =>
          simp [Impl.pushNonBoolOptVals] at hr
          subst hr
          refine ⟨Impl.recordOpt opt.name v recorded, rfl, ?_, ?_⟩
          · intro _
            rw [lookupRecorded_recordOpt]
            simp
          · intro k hne
            rw [lookupRecorded_recordOpt]
            simp [hne]
        | cons v2 vs2 =>
          have hrepTrue : opt.repeatable = true := by
            cases hrf : opt.repeatable
            · have := (hdup hrf).1
              simp at this
            · rfl
          obtain ⟨recorded', hscan, hself, hother⟩ :=
            ih pushedRest (Impl.recordOpt opt.name v recorded)
              (fun h => by rw [hrepTrue] at h; cases h) hr
          refine ⟨recorded', hscan, ?_, ?_⟩
          · intro _
            rw [hself (by simp), lookupRecorded_recordOpt]
            simp [List.append_assoc]
          · intro k hne
            rw [hother k hne, lookupRecorded_recordOpt]
            simp [hne]
    · simp [hm] at hpush

private theorem scan_renderOptions (leaf : CommandSpec) (leafInh : List OptSpec)
    (leafVer : Option String) (pathRev : List String)
    (remVisible : List OptSpec) (entries : List (String × List OptValue))
    (optToks tail : List String) (recorded : List (String × List OptValue))
    (hvis : ValidVisibleOpts leaf.shortHelp (leaf.shortVersion && leafVer.isSome) (leafInh ++ leaf.options))
    (hsub : ∀ o ∈ remVisible, o ∈ leafInh ++ leaf.options)
    (hnodup : (remVisible.map OptSpec.name).Nodup)
    (hfresh : ∀ o ∈ remVisible, Impl.lookupRecorded o.name recorded = none)
    (hrender : Impl.renderOptions remVisible entries [] = .ok optToks) :
    ∃ recorded',
      Impl.scan (optToks ++ tail) leaf leafInh leafVer pathRev false recorded [] [] =
        Impl.scan tail leaf leafInh leafVer pathRev false recorded' [] [] ∧
      Impl.resolveOptions remVisible recorded' [] [] = .ok entries ∧
      ∀ k, k ∉ remVisible.map OptSpec.name →
        Impl.lookupRecorded k recorded' = Impl.lookupRecorded k recorded := by
  induction remVisible generalizing entries optToks recorded with
  | nil =>
    cases entries with
    | nil =>
      simp [Impl.renderOptions] at hrender
      subst hrender
      exact ⟨recorded, rfl, rfl, fun _ _ => rfl⟩
    | cons _ _ => simp [Impl.renderOptions] at hrender
  | cons opt rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hoptMem : opt ∈ leafInh ++ leaf.options := hsub opt (List.mem_cons_self ..)
    have hrestSub : ∀ o ∈ rest, o ∈ leafInh ++ leaf.options := fun o ho =>
      hsub o (List.mem_cons_of_mem _ ho)
    have hoptFresh : Impl.lookupRecorded opt.name recorded = none :=
      hfresh opt (List.mem_cons_self ..)
    unfold Impl.renderOptions at hrender
    cases entries with
    | cons e restE =>
      rcases e with ⟨k, vals⟩
      dsimp only at hrender
      by_cases hpres : (k == opt.name) = true
      · simp only [hpres, ↓reduceIte] at hrender
        simp only [beq_iff_eq] at hpres
        subst hpres
        cases vals with
        | nil => simp at hrender
        | cons v vs =>
          dsimp only at hrender
          by_cases hdup : (!opt.repeatable && !vs.isEmpty) = true
          · rw [hdup] at hrender; cases hrender
          · simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hrender
            have hvsNilOfNonRep : opt.repeatable = false → vs = [] := by
              intro hrf
              rw [hrf] at hdup
              cases vs with
              | nil => rfl
              | cons _ _ => exact False.elim (hdup rfl)
            have hlenLe : opt.repeatable = false → (v :: vs).length ≤ 1 := by
              intro hrf
              rw [hvsNilOfNonRep hrf]
              exact Nat.le_refl 1
            by_cases hk : opt.kind = .bool
            · simp only [hk, beq_self_eq_true, ↓reduceIte] at hrender
              by_cases hr : opt.repeatable = true
              · simp only [hr, ↓reduceIte] at hrender
                cases hp : Impl.pushRepeatableBool opt.name (Impl.flagToken opt) (v :: vs) [] with
                | error err => simp [hp] at hrender
                | ok pushed =>
                  simp only [hp] at hrender
                  rw [renderOptions_acc] at hrender
                  cases hrr : Impl.renderOptions rest restE [] with
                  | error err => simp [hrr, Except.map] at hrender
                  | ok restToks =>
                    simp only [hrr, Except.map, Except.ok.injEq] at hrender
                    subst hrender
                    rw [List.append_assoc]
                    obtain ⟨rec1, hscan1, hself1, hother1⟩ :=
                      scan_pushRepeatableBool leaf leafInh leafVer pathRev opt (v :: vs) pushed
                        (restToks ++ tail) recorded [] hvis hoptMem hk hr hp
                    rw [hscan1]
                    have hrestFresh : ∀ o ∈ rest, Impl.lookupRecorded o.name rec1 = none := by
                      intro o ho
                      have hne : o.name ≠ opt.name := fun he =>
                        hnodup.1 (he ▸ List.mem_map.mpr ⟨o, ho, rfl⟩)
                      rw [hother1 o.name hne]
                      exact hfresh o (List.mem_cons_of_mem _ ho)
                    obtain ⟨rec2, hscan2, hres2, hother2⟩ :=
                      ih restE restToks rec1 hrestSub hnodup.2 hrestFresh hrr
                    refine ⟨rec2, hscan2, ?_, ?_⟩
                    · unfold Impl.resolveOptions
                      rw [hother2 opt.name hnodup.1, hself1 (by simp), hoptFresh]
                      simp only [Option.getD_none, List.append_nil, List.reverse_reverse]
                      rw [resolveOptions_acc, hres2]
                      rfl
                    · intro name hnot
                      simp only [List.map_cons, List.mem_cons, not_or] at hnot
                      rw [hother2 name hnot.2, hother1 name hnot.1]
              · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hrender
                have hrf : opt.repeatable = false := Bool.eq_false_iff.mpr hr
                have hvsNil : vs = [] := hvsNilOfNonRep hrf
                subst hvsNil
                cases v with
                | bool b =>
                  cases b with
                  | true =>
                    rw [renderOptions_acc] at hrender
                    cases hrr : Impl.renderOptions rest restE [] with
                    | error err => simp [hrr, Except.map] at hrender
                    | ok restToks =>
                      simp only [hrr, Except.map, Except.ok.injEq] at hrender
                      subst hrender
                      simp only [List.reverse_singleton, List.cons_append]
                      rw [scan_boolFlag_step leaf leafInh leafVer pathRev opt _ recorded [] hvis
                        hoptMem hk (fun _ => hoptFresh)]
                      let rec1 := Impl.recordOpt opt.name (.bool true) recorded
                      have hrestFresh : ∀ o ∈ rest, Impl.lookupRecorded o.name rec1 = none := by
                        intro o ho
                        have hne : o.name ≠ opt.name := fun he =>
                          hnodup.1 (he ▸ List.mem_map.mpr ⟨o, ho, rfl⟩)
                        simp [rec1, lookupRecorded_recordOpt, hne, hfresh o (List.mem_cons_of_mem _ ho)]
                      obtain ⟨rec2, hscan2, hres2, hother2⟩ :=
                        ih restE restToks rec1 hrestSub hnodup.2 hrestFresh hrr
                      refine ⟨rec2, hscan2, ?_, ?_⟩
                      · unfold Impl.resolveOptions
                        rw [hother2 opt.name hnodup.1]
                        simp only [rec1, lookupRecorded_recordOpt, ↓reduceIte, hoptFresh,
                          Option.getD_none, List.reverse_singleton]
                        rw [resolveOptions_acc, hres2]
                        rfl
                      · intro name hnot
                        simp only [List.map_cons, List.mem_cons, not_or] at hnot
                        rw [hother2 name hnot.2]
                        simp [rec1, lookupRecorded_recordOpt, hnot.1]
                  | false =>
                    by_cases hneg : (opt.required || Impl.defaultIsBoolTrue opt) = true
                    · simp only [hneg, ↓reduceIte] at hrender
                      cases hl : opt.long with
                      | none => simp [hl] at hrender
                      | some l =>
                        simp only [hl] at hrender
                        rw [renderOptions_acc] at hrender
                        cases hrr : Impl.renderOptions rest restE [] with
                        | error err => simp [hrr, Except.map] at hrender
                        | ok restToks =>
                          simp only [hrr, Except.map, Except.ok.injEq] at hrender
                          subst hrender
                          simp only [List.reverse_singleton,
                            List.cons_append]
                          rw [scan_negBoolFlag_step leaf leafInh leafVer pathRev opt l _ recorded
                            [] hvis hoptMem hk hrf hl hoptFresh]
                          let rec1 := Impl.recordOpt opt.name (.bool false) recorded
                          have hrestFresh : ∀ o ∈ rest, Impl.lookupRecorded o.name rec1 = none := by
                            intro o ho
                            have hne : o.name ≠ opt.name := fun he =>
                              hnodup.1 (he ▸ List.mem_map.mpr ⟨o, ho, rfl⟩)
                            simp [rec1, lookupRecorded_recordOpt, hne, hfresh o (List.mem_cons_of_mem _ ho)]
                          obtain ⟨rec2, hscan2, hres2, hother2⟩ :=
                            ih restE restToks rec1 hrestSub hnodup.2 hrestFresh hrr
                          refine ⟨rec2, hscan2, ?_, ?_⟩
                          · unfold Impl.resolveOptions
                            rw [hother2 opt.name hnodup.1]
                            simp only [rec1, lookupRecorded_recordOpt, ↓reduceIte, hoptFresh,
                              Option.getD_none, List.reverse_singleton]
                            rw [resolveOptions_acc, hres2]
                            rfl
                          · intro name hnot
                            simp only [List.map_cons, List.mem_cons, not_or] at hnot
                            rw [hother2 name hnot.2]
                            simp [rec1, lookupRecorded_recordOpt, hnot.1]
                    · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hrender
                      have hnotReq : opt.required = false := by simp_all
                      have hnotDefTrue : Impl.defaultIsBoolTrue opt = false := by simp_all
                      obtain ⟨rec2, hscan2, hres2, hother2⟩ :=
                        ih restE optToks recorded hrestSub hnodup.2
                          (fun o ho => hfresh o (List.mem_cons_of_mem _ ho)) hrender
                      refine ⟨rec2, hscan2, ?_, ?_⟩
                      · rw [Impl.resolveOptions.eq_def]; dsimp only; rw [hother2 opt.name hnodup.1, hoptFresh]
                        cases hev : opt.envVar <;> simp only [Impl.lookupEnv, Impl.resolveOptFallback]
                        · cases hd : opt.default with
                          | none =>
                            simp only [hnotReq, hk, hrf, beq_self_eq_true, Bool.not_false,
                              Bool.and_self, Bool.false_eq_true, ↓reduceIte]
                            rw [resolveOptions_acc, hres2]; rfl
                          | some d =>
                            have hraw := (hvis.1 opt hoptMem).2.2.2.2.2.2.2.1 d hd
                            have hsome := (parseValue_isSome_iff opt.kind d).mpr hraw
                            rw [hk] at hsome ⊢
                            cases hp : Impl.parseValue .bool d with
                            | none => rw [hp] at hsome; cases hsome
                            | some dv =>
                              cases dv with
                              | bool db =>
                                cases db with
                                | true => simp [Impl.defaultIsBoolTrue, hd, hp] at hnotDefTrue
                                | false => simp only [hp]; rw [resolveOptions_acc, hres2]; rfl
                              | _ => have hm := parseValue_matchesKind .bool d _ hp; cases hm
                        · cases hd : opt.default with
                          | none =>
                            simp only [hnotReq, hk, hrf, beq_self_eq_true, Bool.not_false,
                              Bool.and_self, Bool.false_eq_true, ↓reduceIte]
                            rw [resolveOptions_acc, hres2]; rfl
                          | some d =>
                            have hraw := (hvis.1 opt hoptMem).2.2.2.2.2.2.2.1 d hd
                            have hsome := (parseValue_isSome_iff opt.kind d).mpr hraw
                            rw [hk] at hsome ⊢
                            cases hp : Impl.parseValue .bool d with
                            | none => rw [hp] at hsome; cases hsome
                            | some dv =>
                              cases dv with
                              | bool db =>
                                cases db with
                                | true => simp [Impl.defaultIsBoolTrue, hd, hp] at hnotDefTrue
                                | false => simp only [hp]; rw [resolveOptions_acc, hres2]; rfl
                              | _ => have hm := parseValue_matchesKind .bool d _ hp; cases hm
                      · intro name hnot
                        simp only [List.map_cons, List.mem_cons, not_or] at hnot
                        exact hother2 name hnot.2
                | _ => simp at hrender
            · have hkf : (opt.kind == .bool) = false := beq_eq_false_iff_ne.mpr hk
              simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hrender
              cases hp : Impl.pushNonBoolOptVals opt.name (Impl.flagToken opt) opt.kind (v :: vs) [] with
              | error err => simp [hp] at hrender
              | ok pushed =>
                simp only [hp] at hrender
                rw [renderOptions_acc] at hrender
                cases hrr : Impl.renderOptions rest restE [] with
                | error err => simp [hrr, Except.map] at hrender
                | ok restToks =>
                  simp only [hrr, Except.map, Except.ok.injEq] at hrender
                  subst hrender
                  rw [List.append_assoc]
                  obtain ⟨rec1, hscan1, hself1, hother1⟩ :=
                    scan_pushNonBoolOptVals leaf leafInh leafVer pathRev opt (v :: vs) pushed
                      (restToks ++ tail) recorded [] hvis hoptMem hk
                      (fun hrf => ⟨hlenLe hrf, hoptFresh⟩) hp
                  rw [hscan1]
                  have hrestFresh : ∀ o ∈ rest, Impl.lookupRecorded o.name rec1 = none := by
                    intro o ho
                    have hne : o.name ≠ opt.name := fun he =>
                      hnodup.1 (he ▸ List.mem_map.mpr ⟨o, ho, rfl⟩)
                    rw [hother1 o.name hne]
                    exact hfresh o (List.mem_cons_of_mem _ ho)
                  obtain ⟨rec2, hscan2, hres2, hother2⟩ :=
                    ih restE restToks rec1 hrestSub hnodup.2 hrestFresh hrr
                  refine ⟨rec2, hscan2, ?_, ?_⟩
                  · unfold Impl.resolveOptions
                    rw [hother2 opt.name hnodup.1, hself1 (by simp), hoptFresh]
                    simp only [Option.getD_none, List.append_nil, List.reverse_reverse]
                    rw [resolveOptions_acc, hres2]
                    rfl
                  · intro name hnot
                    simp only [List.map_cons, List.mem_cons, not_or] at hnot
                    rw [hother2 name hnot.2, hother1 name hnot.1]
      · simp only [hpres] at hrender
        cases hreq : (opt.required || opt.default.isSome || (opt.kind == .bool && !opt.repeatable))
        · rw [hreq] at hrender
          have hnotReq : opt.required = false := by simp_all
          have hdefNone : opt.default = none := by cases hd : opt.default <;> simp_all
          have hnotBool : (opt.kind == .bool && !opt.repeatable) = false := by simp_all
          obtain ⟨rec2, hscan2, hres2, hother2⟩ :=
            ih ((k, vals) :: restE) optToks recorded hrestSub hnodup.2
              (fun o ho => hfresh o (List.mem_cons_of_mem _ ho)) hrender
          refine ⟨rec2, hscan2, ?_, ?_⟩
          · rw [Impl.resolveOptions.eq_def]; dsimp only; rw [hother2 opt.name hnodup.1, hoptFresh]
            cases hev : opt.envVar <;>
              simp [Impl.lookupEnv, Impl.resolveOptFallback, hdefNone, hnotReq, hnotBool, hres2]
          · intro name hnot
            simp only [List.map_cons, List.mem_cons, not_or] at hnot
            exact hother2 name hnot.2
        · rw [hreq] at hrender; cases hrender
    | nil =>
      cases hreq : (opt.required || opt.default.isSome || (opt.kind == .bool && !opt.repeatable))
      · rw [hreq] at hrender
        have hnotReq : opt.required = false := by simp_all
        have hdefNone : opt.default = none := by cases hd : opt.default <;> simp_all
        have hnotBool : (opt.kind == .bool && !opt.repeatable) = false := by simp_all
        obtain ⟨rec2, hscan2, hres2, hother2⟩ :=
          ih [] optToks recorded hrestSub hnodup.2
            (fun o ho => hfresh o (List.mem_cons_of_mem _ ho)) hrender
        refine ⟨rec2, hscan2, ?_, ?_⟩
        · rw [Impl.resolveOptions.eq_def]; dsimp only; rw [hother2 opt.name hnodup.1, hoptFresh]
          cases hev : opt.envVar <;>
            simp [Impl.lookupEnv, Impl.resolveOptFallback, hdefNone, hnotReq, hnotBool, hres2]
        · intro name hnot
          simp only [List.map_cons, List.mem_cons, not_or] at hnot
          exact hother2 name hnot.2
      · rw [hreq] at hrender; cases hrender

private theorem scan_afterDD_leaf (toks : List String) (leaf : CommandSpec)
    (leafInh : List OptSpec) (leafVer : Option String) (pathRev : List String)
    (recorded : List (String × List OptValue)) (posRev : List String)
    (env : List (String × String)) (hleaf : leaf.subcommands = []) :
    Impl.scan toks leaf leafInh leafVer pathRev true recorded posRev env =
      Impl.scan [] leaf leafInh leafVer pathRev true recorded (toks.reverse ++ posRev) env := by
  induction toks generalizing posRev with
  | nil => rfl
  | cons tok rest ih =>
    rw [Impl.scan.eq_def]
    simp only [↓reduceIte, hleaf, List.isEmpty_nil]
    rw [ih (tok :: posRev)]
    simp [List.reverse_cons, List.append_assoc]

private theorem scan_noDash_leaf (toks : List String) (leaf : CommandSpec)
    (leafInh : List OptSpec) (leafVer : Option String) (pathRev : List String)
    (recorded : List (String × List OptValue)) (posRev : List String)
    (env : List (String × String)) (hleaf : leaf.subcommands = [])
    (hnodash : Impl.anyStartsWithDash toks = false) :
    Impl.scan toks leaf leafInh leafVer pathRev false recorded posRev env =
      Impl.scan [] leaf leafInh leafVer pathRev false recorded (toks.reverse ++ posRev) env := by
  induction toks generalizing posRev with
  | nil => rfl
  | cons tok rest ih =>
    unfold Impl.anyStartsWithDash at hnodash
    cases htl : tok.toList with
    | nil =>
      rw [htl] at hnodash
      rw [Impl.scan.eq_def]
      simp only [Bool.false_eq_true, ↓reduceIte, htl, hleaf, List.isEmpty_nil]
      rw [ih (tok :: posRev) hnodash]
      simp [List.reverse_cons, List.append_assoc]
    | cons c cs =>
      rw [htl] at hnodash
      have hc : c ≠ '-' := by
        intro heq
        subst heq
        simp at hnodash
      have hrest : Impl.anyStartsWithDash rest = false := by
        split at hnodash
        · rename_i _ heq; cases heq; exact False.elim (hc rfl)
        · exact hnodash
      rw [Impl.scan.eq_def]
      simp only [Bool.false_eq_true, ↓reduceIte, htl, hleaf, List.isEmpty_nil]
      split
      · rename_i heq; cases heq; exact False.elim (hc rfl)
      · rename_i _ heq; cases heq; exact False.elim (hc rfl)
      · rename_i _ _ _ heq; cases heq; exact False.elim (hc rfl)
      · rw [ih (tok :: posRev) hrest]
        simp [List.reverse_cons, List.append_assoc]

private theorem parsePosList_pushArgVals (argName : String) (kind : ValueKind)
    (vals : List OptValue) (pushed : List String)
    (hpush : Impl.pushArgVals argName kind vals [] = .ok pushed) :
    Impl.parsePosList argName kind pushed.reverse [] = .ok vals := by
  induction vals generalizing pushed with
  | nil =>
    simp [Impl.pushArgVals] at hpush
    subst hpush
    rfl
  | cons v rest ih =>
    unfold Impl.pushArgVals at hpush
    by_cases hm : Impl.valueMatchesKind kind v = true
    · simp only [hm, ↓reduceIte] at hpush
      rw [pushArgVals_acc] at hpush
      cases hr : Impl.pushArgVals argName kind rest [] with
      | error e => simp [hr, Except.map] at hpush
      | ok pushedRest =>
        simp only [hr, Except.map, Except.ok.injEq] at hpush
        subst hpush
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
        have hparse : Impl.parseValue kind (Impl.formatValue v) = some v := by
          cases kind <;> cases v <;> try (simp [Impl.valueMatchesKind] at hm)
          · rfl
          · rename_i b; cases b <;> rfl
          · exact parseValue_formatValue .nat _ (fun h => nomatch h) rfl
          · exact parseValue_formatValue .int _ (fun h => nomatch h) rfl
          · exact parseValue_formatValue (.choice _) _ (fun h => nomatch h) hm
        rw [Impl.parsePosList.eq_def]
        dsimp only
        rw [show Impl.parseValue kind (Impl.formatValue v) = some v from hparse]
        dsimp only
        rw [parsePosList_acc, ih pushedRest hr]
        rfl
    · simp [hm] at hpush

private theorem resolveArgs_renderPosArgs (specs : List ArgSpec)
    (entries : List (String × List OptValue)) (omitted? : Option String) (posToks : List String)
    (hargs : ValidArgs specs)
    (hrender : Impl.renderPosArgs specs entries omitted? [] = .ok posToks) :
    Impl.resolveArgs specs posToks [] = .ok entries := by
  induction specs generalizing entries omitted? posToks with
  | nil =>
    cases entries with
    | nil =>
      simp [Impl.renderPosArgs] at hrender
      subst hrender
      rfl
    | cons _ _ => simp [Impl.renderPosArgs] at hrender
  | cons arg rest ih =>
    obtain ⟨hnodup, hallValid, hpair⟩ := hargs
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.mem_cons, forall_eq_or_imp] at hallValid
    simp only [List.pairwise_cons] at hpair
    have hrestArgs : ValidArgs rest := ⟨hnodup.2, hallValid.2, hpair.2⟩
    have handleAbsent (es : List (String × List OptValue))
        (hrender' : Impl.renderPosArgs rest es
          (match (generalizing := false) omitted? with | some m => some m | none => some arg.name) [] = .ok posToks)
        (hreq : (arg.required || arg.default.isSome) = false) :
        Impl.resolveArgs (arg :: rest) posToks [] = .ok es := by
      clear hrender
      have hnotReq : arg.required = false := by simp_all
      have hdefNone : arg.default = none := by cases hd : arg.default <;> simp_all
      let mVal := match omitted? with | some m => m | none => arg.name
      have hrender'' : Impl.renderPosArgs rest es (some mVal) [] = .ok posToks := by
        cases omitted? <;> exact hrender'
      have hnil := renderPosArgs_some_omitted_nil rest es mVal posToks hrender''
      subst hnil
      unfold Impl.resolveArgs
      cases arg.variadic <;> simp [hnotReq, hdefNone, ih es (some mVal) [] hrestArgs hrender'']
    unfold Impl.renderPosArgs at hrender
    cases entries with
    | nil =>
      by_cases hreq : (arg.required || arg.default.isSome) = true
      · rw [hreq] at hrender; cases hrender
      · have hreqF : (arg.required || arg.default.isSome) = false := Bool.eq_false_iff.mpr hreq
        simp only [hreqF, Bool.false_eq_true, ↓reduceIte] at hrender
        exact handleAbsent [] hrender hreqF
    | cons e restE =>
      rcases e with ⟨k, vals⟩
      dsimp only at hrender
      by_cases hpres : (k == arg.name) = true
      · simp only [hpres, ↓reduceIte] at hrender
        simp only [beq_iff_eq] at hpres
        subst hpres
        cases vals with
        | nil => simp at hrender
        | cons v vs =>
          dsimp only at hrender
          by_cases hlen : (!arg.variadic && (v :: vs).length != 1) = true
          · rw [hlen] at hrender; cases hrender
          · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hrender
            cases omitted? with
            | some m =>
              cases hd : arg.default with
              | none => simp [hd] at hrender
              | some d =>
                simp only [hd] at hrender
                cases hp : Impl.parseValue arg.kind d with
                | none => rw [hp] at hrender; cases hrender
                | some dv =>
                  simp only [hp] at hrender
                  by_cases hok : (!arg.variadic && (v :: vs) == [dv]) = true
                  · simp only [hok, ↓reduceIte] at hrender
                    have hnv : arg.variadic = false := by simp_all
                    have hveq : v :: vs = [dv] := by simp_all
                    have hnil := renderPosArgs_some_omitted_nil rest restE m posToks hrender
                    subst hnil
                    rw [hveq]
                    unfold Impl.resolveArgs
                    simp only [hnv, Bool.false_eq_true, ↓reduceIte, hd, hp]
                    rw [resolveArgs_acc, ih restE (some m) [] hrestArgs hrender]
                    rfl
                  · rw [Bool.eq_false_iff.mpr hok] at hrender; cases hrender
            | none =>
              cases hp : Impl.pushArgVals arg.name arg.kind (v :: vs) [] with
              | error err => simp [hp] at hrender
              | ok pushed =>
                simp only [hp] at hrender
                rw [renderPosArgs_acc] at hrender
                cases hrr : Impl.renderPosArgs rest restE none [] with
                | error err => simp [hrr, Except.map] at hrender
                | ok restToks =>
                  simp only [hrr, Except.map, Except.ok.injEq] at hrender
                  subst hrender
                  by_cases hv : arg.variadic = true
                  · have hrestNil : rest = [] := by
                      cases rest with
                      | nil => rfl
                      | cons b _ =>
                        have := (hpair.1 b (by simp)).1
                        rw [hv] at this
                        cases this
                    subst hrestNil
                    cases restE with
                    | cons _ _ => simp [Impl.renderPosArgs] at hrr
                    | nil =>
                      simp [Impl.renderPosArgs] at hrr
                      subst hrr
                      simp only [List.append_nil]
                      have hne : pushed.reverse ≠ [] := by
                        unfold Impl.pushArgVals at hp
                        split at hp
                        · rw [pushArgVals_acc] at hp
                          cases hr2 : Impl.pushArgVals arg.name arg.kind vs [] <;> simp [hr2, Except.map] at hp
                          subst hp
                          simp
                        · simp at hp
                      unfold Impl.resolveArgs
                      simp only [hv, ↓reduceIte]
                      cases hpr : pushed.reverse with
                      | nil => exact False.elim (hne hpr)
                      | cons p ps =>
                        have hpp := parsePosList_pushArgVals arg.name arg.kind (v :: vs) pushed hp
                        rw [hpr] at hpp
                        simp [hpp, Impl.resolveArgs]
                  · have hnv : arg.variadic = false := Bool.eq_false_iff.mpr hv
                    have hvsNil : vs = [] := by
                      rw [hnv] at hlen
                      cases vs with
                      | nil => rfl
                      | cons _ _ => exact False.elim (hlen rfl)
                    subst hvsNil
                    unfold Impl.pushArgVals at hp
                    by_cases hm : Impl.valueMatchesKind arg.kind v = true
                    · simp only [hm, ↓reduceIte, Impl.pushArgVals, Except.ok.injEq] at hp
                      subst hp
                      have hparse : Impl.parseValue arg.kind (Impl.formatValue v) = some v := by
                        cases hk : arg.kind <;> cases v <;> simp_all [Impl.valueMatchesKind]
                        · rfl
                        · rename_i b; cases b <;> rfl
                        · exact parseValue_formatValue .nat _ (by decide) rfl
                        · exact parseValue_formatValue .int _ (by decide) rfl
                        · exact parseValue_formatValue (.choice _) _ (fun h => nomatch h) hm
                      simp only [List.reverse_singleton, List.singleton_append]
                      unfold Impl.resolveArgs
                      simp only [hnv, Bool.false_eq_true, ↓reduceIte, hparse]
                      rw [resolveArgs_acc, ih restE none restToks hrestArgs hrr]
                      rfl
                    · simp [hm] at hp
      · simp only [hpres] at hrender
        by_cases hreq : (arg.required || arg.default.isSome) = true
        · rw [hreq] at hrender; cases hrender
        · have hreqF : (arg.required || arg.default.isSome) = false := Bool.eq_false_iff.mpr hreq
          simp only [hreqF, Bool.false_eq_true, ↓reduceIte] at hrender
          exact handleAbsent ((k, vals) :: restE) hrender hreqF

/-- Every token list produced by `renderArgs` parses back to the exact same `ParsedCmd` with an empty environment. -/
theorem parse_renderArgs (spec : CommandSpec) (cmd : ParsedCmd) (toks : List String)
    (h : renderArgs spec cmd = .ok toks) :
    parse spec toks [] = .ok (.parsed cmd) := by
  change Impl.renderArgs spec cmd = .ok toks at h
  change Impl.parse spec toks [] = .ok (.parsed cmd)
  unfold Impl.renderArgs at h
  cases hval : Impl.validateSpec spec with
  | error e => simp [hval] at h
  | ok u =>
    cases u
    simp only [hval] at h
    have hspecValid : ValidSpec spec := (validateSpec_iff_validSpec spec).mp hval
    cases hwalk : Impl.walkSubcommands cmd.subcommandPath [] spec with
    | error e => simp [hwalk] at h
    | ok res =>
      rcases res with ⟨leafInh, leaf⟩
      simp only [hwalk] at h
      let leafVer := walkEffectiveVersion cmd.subcommandPath spec.version spec
      obtain ⟨hleafValid, hleafSub⟩ :=
        walkSubcommands_valid cmd.subcommandPath [] spec.version spec leafInh leaf
          hspecValid hwalk
      cases hro : Impl.renderOptions (leafInh ++ leaf.options) cmd.options [] with
      | error e => simp [hro] at h
      | ok optToks =>
        simp only [hro] at h
        cases hra : Impl.renderPosArgs leaf.args cmd.args none [] with
        | error e => simp [hra] at h
        | ok posToks =>
          simp only [hra, Except.ok.injEq] at h
          subst h
          cases hleafValid with
          | mk _ _ _ _ hvis _ hargs _ =>
            unfold Impl.parse
            simp only [hval, List.append_assoc]
            rw [scan_walkSubcommands cmd.subcommandPath _ [] spec.version spec [] leafInh
              leaf [] hspecValid hwalk]
            obtain ⟨rec', hscanOpt, hresOpt, _⟩ :=
              scan_renderOptions leaf leafInh leafVer (cmd.subcommandPath.reverse ++ [])
                (leafInh ++ leaf.options) cmd.options optToks
                ((if Impl.anyStartsWithDash posToks = true then ["--"] else []) ++ posToks)
                [] hvis (fun _ hm => hm) hvis.2.1 (fun _ _ => rfl) hro
            rw [hscanOpt]
            have hresArgs := resolveArgs_renderPosArgs leaf.args cmd.args none posToks hargs hra
            by_cases hdash : Impl.anyStartsWithDash posToks = true
            · simp only [hdash, ↓reduceIte, List.singleton_append]
              have hstepDD : Impl.scan ("--" :: posToks) leaf leafInh leafVer
                  (cmd.subcommandPath.reverse ++ []) false rec' [] [] =
                  Impl.scan posToks leaf leafInh leafVer
                    (cmd.subcommandPath.reverse ++ []) true rec' [] [] := rfl
              rw [hstepDD, scan_afterDD_leaf posToks leaf leafInh leafVer _ rec' [] [] hleafSub]
              simp [Impl.scan, hleafSub, hresOpt, hresArgs]
            · have hdashF : Impl.anyStartsWithDash posToks = false := Bool.eq_false_iff.mpr hdash
              simp only [hdashF, Bool.false_eq_true, ↓reduceIte, List.nil_append]
              rw [scan_noDash_leaf posToks leaf leafInh leafVer _ rec' [] [] hleafSub hdashF]
              simp [Impl.scan, hleafSub, hresOpt, hresArgs]

private def RecordedValid (visible : List OptSpec)
    (recorded : List (String × List OptValue)) : Prop :=
  ∀ opt ∈ visible, ∀ vsRev, Impl.lookupRecorded opt.name recorded = some vsRev →
    vsRev ≠ [] ∧
    (opt.repeatable = false → vsRev.length = 1) ∧
    (∀ v ∈ vsRev, Impl.valueMatchesKind opt.kind v = true) ∧
    (opt.kind = .bool → opt.repeatable = true → ∀ v ∈ vsRev, v = .bool true) ∧
    (opt.kind = .bool → opt.repeatable = false → opt.long = none → ∀ v ∈ vsRev, v = .bool true)

private theorem recordedValid_record (visible : List OptSpec)
    (recorded : List (String × List OptValue)) (opt : OptSpec) (v : OptValue)
    (hnodup : (visible.map OptSpec.name).Nodup)
    (hinv : RecordedValid visible recorded)
    (hmem : opt ∈ visible)
    (hdup : opt.repeatable = false → Impl.lookupRecorded opt.name recorded = none)
    (hmatch : Impl.valueMatchesKind opt.kind v = true)
    (hrepBool : opt.kind = .bool → opt.repeatable = true → v = .bool true)
    (hshortBool : opt.kind = .bool → opt.repeatable = false → opt.long = none → v = .bool true) :
    RecordedValid visible (Impl.recordOpt opt.name v recorded) := by
  intro o ho vsRev hget
  rw [lookupRecorded_recordOpt] at hget
  by_cases heq : o.name = opt.name
  · have hsame : o = opt := by
      clear hget hinv hdup hmatch hrepBool hshortBool
      induction visible with
      | nil => cases ho
      | cons x xs ih =>
        simp only [List.map_cons, List.nodup_cons] at hnodup
        cases ho with
        | head =>
          cases hmem with
          | head => rfl
          | tail _ hm => exact False.elim (hnodup.1 (heq ▸ List.mem_map.mpr ⟨opt, hm, rfl⟩))
        | tail _ ho' =>
          cases hmem with
          | head => exact False.elim (hnodup.1 (heq.symm ▸ List.mem_map.mpr ⟨o, ho', rfl⟩))
          | tail _ hm => exact ih hnodup.2 hm ho'
    subst hsame
    simp only [↓reduceIte, Option.some.injEq] at hget
    subst hget
    cases hprev : Impl.lookupRecorded o.name recorded with
    | none =>
      simp only [Option.getD_none, ne_eq, reduceCtorEq, not_false_eq_true, List.length_singleton,
        implies_true, List.mem_singleton, forall_eq, true_and]
      exact ⟨hmatch, hrepBool, hshortBool⟩
    | some prev =>
      obtain ⟨_, _, hpm, hprb, hpsb⟩ := hinv o ho prev hprev
      have hrepT : o.repeatable = true := by
        cases hr : o.repeatable
        · rw [hdup hr] at hprev; cases hprev
        · rfl
      refine ⟨by simp, ⟨(fun h => by rw [hrepT] at h; cases h), ?_, ?_, ?_⟩⟩
      · intro x hx
        cases hx with
        | head => exact hmatch
        | tail _ ht => exact hpm x ht
      · intro hk hr x hx
        cases hx with
        | head => exact hrepBool hk hr
        | tail _ ht => exact hprb hk hr x ht
      · intro hk hr
        rw [hrepT] at hr; cases hr
  · simp only [heq, ↓reduceIte] at hget
    exact hinv o ho vsRev hget

private theorem recordedValid_extend (inherited nodeOpts subOpts : List OptSpec)
    (recorded : List (String × List OptValue))
    (hkeys : ∀ k vs, Impl.lookupRecorded k recorded = some vs →
      k ∈ (inherited ++ nodeOpts).map OptSpec.name)
    (hnodup : ((inherited ++ nodeOpts ++ subOpts).map OptSpec.name).Nodup)
    (hinv : RecordedValid (inherited ++ nodeOpts) recorded) :
    RecordedValid (inherited ++ nodeOpts ++ subOpts) recorded := by
  intro o ho vsRev hget
  have hkin := hkeys o.name vsRev hget
  have hoin : o ∈ inherited ++ nodeOpts := by
    rw [List.mem_append] at ho
    rcases ho with h1 | h2
    · exact h1
    · rw [List.map_append, List.nodup_append] at hnodup
      exact False.elim (hnodup.2.2 o.name hkin o.name (List.mem_map.mpr ⟨o, h2, rfl⟩) rfl)
  exact hinv o hoin vsRev hget

private theorem scanShortBundle_inv (chars : List Char) (nextTok? : Option String)
    (shortHelp : Bool) (effVer : Option String) (visible : List OptSpec)
    (recorded recorded' : List (String × List OptValue)) (consumed : Bool)
    (hnodup : (visible.map OptSpec.name).Nodup)
    (hinv : RecordedValid visible recorded)
    (hkeys : ∀ k vs, Impl.lookupRecorded k recorded = some vs → k ∈ visible.map OptSpec.name)
    (h : Impl.scanShortBundle chars nextTok? shortHelp effVer visible recorded =
      .ok (.cont consumed recorded')) :
    RecordedValid visible recorded' ∧
    ∀ k vs, Impl.lookupRecorded k recorded' = some vs → k ∈ visible.map OptSpec.name := by
  induction chars generalizing recorded with
  | nil =>
    simp [Impl.scanShortBundle] at h
    rcases h with ⟨_, rfl⟩
    exact ⟨hinv, hkeys⟩
  | cons c rest ih =>
    unfold Impl.scanShortBundle at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · cases hf : Impl.findByShort c visible with
        | none => simp [hf] at h
        | some opt =>
          simp only [hf] at h
          obtain ⟨hmem, _⟩ := findByShort_some c visible opt hf
          by_cases hdup : (!opt.repeatable && (Impl.lookupRecorded opt.name recorded).isSome) = true
          · simp [hdup] at h
          · simp only [hdup, Bool.false_eq_true, ↓reduceIte] at h
            have hdupH : opt.repeatable = false → Impl.lookupRecorded opt.name recorded = none := by
              intro hrf
              cases hg : Impl.lookupRecorded opt.name recorded <;> simp_all
            by_cases hk : opt.kind = .bool
            · simp only [hk, beq_self_eq_true, ↓reduceIte] at h
              apply ih (Impl.recordOpt opt.name (.bool true) recorded)
              · exact recordedValid_record visible recorded opt (.bool true) hnodup hinv hmem hdupH
                  (by rw [hk]; rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
              · intro k vs hget
                rw [lookupRecorded_recordOpt] at hget
                by_cases he : k = opt.name
                · subst he; exact List.mem_map.mpr ⟨opt, hmem, rfl⟩
                · simp only [he, ↓reduceIte] at hget; exact hkeys k vs hget
              · exact h
            · have hkf : (opt.kind == .bool) = false := beq_eq_false_iff_ne.mpr hk
              simp only [hkf, Bool.false_eq_true, ↓reduceIte] at h
              have finish : ∀ raw v, Impl.parseValue opt.kind raw = some v →
                  recorded' = Impl.recordOpt opt.name v recorded →
                  RecordedValid visible recorded' ∧
                  ∀ k vs, Impl.lookupRecorded k recorded' = some vs → k ∈ visible.map OptSpec.name := by
                intro raw v hp heq
                subst heq
                refine ⟨recordedValid_record visible recorded opt v hnodup hinv hmem hdupH
                  (parseValue_matchesKind opt.kind raw v hp)
                  (fun h1 => False.elim (hk h1)) (fun h1 => False.elim (hk h1)), ?_⟩
                intro k vs hget
                rw [lookupRecorded_recordOpt] at hget
                by_cases he : k = opt.name
                · subst he; exact List.mem_map.mpr ⟨opt, hmem, rfl⟩
                · simp only [he, ↓reduceIte] at hget; exact hkeys k vs hget
              cases rest with
              | cons c1 r1 =>
                dsimp only at h
                cases hp : Impl.parseValue opt.kind (String.ofList (c1 :: r1)) with
                | none => rw [hp] at h; cases h
                | some v =>
                  simp only [hp, Except.ok.injEq, Impl.ShortOutcome.cont.injEq] at h
                  exact finish _ v hp h.2.symm
              | nil =>
                cases nextTok? with
                | none => simp at h
                | some raw =>
                  dsimp only at h
                  cases hp : Impl.parseValue opt.kind raw with
                  | none => rw [hp] at h; cases h
                  | some v =>
                    simp only [hp, Except.ok.injEq, Impl.ShortOutcome.cont.injEq] at h
                    exact finish raw v hp h.2.symm

private def WalkState (root : CommandSpec) (path : List String)
    (curInh : List OptSpec) (cur : CommandSpec) : Prop :=
  ∀ tail, Impl.walkSubcommands (path ++ tail) [] root =
    Impl.walkSubcommands tail curInh cur

private theorem pushRepeatableBool_ok (optName flag : String) (vals : List OptValue)
    (h : ∀ v ∈ vals, v = .bool true) :
    ∃ out, Impl.pushRepeatableBool optName flag vals [] = .ok out := by
  induction vals with
  | nil => exact ⟨[], rfl⟩
  | cons v rest ih =>
    have hv : v = .bool true := h v (List.mem_cons_self ..)
    subst hv
    obtain ⟨out, hout⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨out ++ [flag], ?_⟩
    rw [Impl.pushRepeatableBool, pushRepeatableBool_acc, hout]
    rfl

private theorem pushNonBoolOptVals_ok (optName flag : String) (kind : ValueKind)
    (vals : List OptValue) (h : ∀ v ∈ vals, Impl.valueMatchesKind kind v = true) :
    ∃ out, Impl.pushNonBoolOptVals optName flag kind vals [] = .ok out := by
  induction vals with
  | nil => exact ⟨[], rfl⟩
  | cons v rest ih =>
    have hv := h v (List.mem_cons_self ..)
    obtain ⟨out, hout⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨out ++ [Impl.formatValue v, flag], ?_⟩
    rw [Impl.pushNonBoolOptVals]
    simp only [hv, ↓reduceIte]
    rw [pushNonBoolOptVals_acc, hout]
    rfl

private theorem pushArgVals_ok (argName : String) (kind : ValueKind)
    (vals : List OptValue) (h : ∀ v ∈ vals, Impl.valueMatchesKind kind v = true) :
    ∃ out, Impl.pushArgVals argName kind vals [] = .ok out := by
  induction vals with
  | nil => exact ⟨[], rfl⟩
  | cons v rest ih =>
    have hv := h v (List.mem_cons_self ..)
    obtain ⟨out, hout⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨out ++ [Impl.formatValue v], ?_⟩
    rw [Impl.pushArgVals]
    simp only [hv, ↓reduceIte]
    rw [pushArgVals_acc, hout]
    rfl

private theorem resolveOptions_cons_none_nilEnv (opt : OptSpec) (rest : List OptSpec)
    (recorded : List (String × List OptValue))
    (hrec : Impl.lookupRecorded opt.name recorded = none) :
    Impl.resolveOptions (opt :: rest) recorded [] [] =
      match Impl.resolveOptFallback opt [] with
      | .ok nextAcc => Impl.resolveOptions rest recorded [] nextAcc
      | .error e => .error e := by
  rw [Impl.resolveOptions.eq_def]
  simp only [hrec]
  cases opt.envVar <;> rfl

private theorem renderOptions_of_resolveOptions (remVisible : List OptSpec)
    (recorded : List (String × List OptValue)) (entries : List (String × List OptValue))
    (hvalid : ∀ o ∈ remVisible, ValidOpt o)
    (hnodup : (remVisible.map OptSpec.name).Nodup)
    (hinv : RecordedValid remVisible recorded)
    (hres : Impl.resolveOptions remVisible recorded [] [] = .ok entries) :
    ∃ toks, Impl.renderOptions remVisible entries [] = .ok toks := by
  induction remVisible generalizing entries with
  | nil =>
    simp [Impl.resolveOptions] at hres
    subst hres
    exact ⟨[], rfl⟩
  | cons opt rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hoptValid := hvalid opt (List.mem_cons_self ..)
    have hrestValid : ∀ o ∈ rest, ValidOpt o := fun o ho => hvalid o (List.mem_cons_of_mem _ ho)
    have hrestInv : RecordedValid rest recorded := fun o ho => hinv o (List.mem_cons_of_mem _ ho)
    have hheadNe : ∀ restE, Impl.resolveOptions rest recorded [] [] = .ok restE →
        (match restE with | (k, _) :: _ => k == opt.name | [] => false) = false := by
      intro restE hrr
      cases restE with
      | nil => rfl
      | cons e _ =>
        rcases e with ⟨k, _⟩
        have hkin : k ∈ rest.map OptSpec.name := by
          clear hnodup hres hvalid hinv hoptValid hrestValid hrestInv ih
          induction rest generalizing k with
          | nil => simp [Impl.resolveOptions] at hrr
          | cons r rs ihr =>
            cases hlr : Impl.lookupRecorded r.name recorded with
            | some vsRev =>
              rw [Impl.resolveOptions.eq_def] at hrr
              simp only [hlr] at hrr
              rw [resolveOptions_acc] at hrr
              cases h2 : Impl.resolveOptions rs recorded [] [] with
              | error _ => simp [h2, Except.map] at hrr
              | ok _ =>
                simp only [h2, Except.map, List.reverse_singleton, List.singleton_append,
                  Except.ok.injEq, List.cons.injEq, Prod.mk.injEq] at hrr
                exact hrr.1.1 ▸ List.mem_cons_self ..
            | none =>
              rw [resolveOptions_cons_none_nilEnv r rs recorded hlr] at hrr
              unfold Impl.resolveOptFallback at hrr
              cases hd : r.default with
              | some d =>
                cases hp : Impl.parseValue r.kind d with
                | none => simp only [hd, hp] at hrr; cases hrr
                | some dv =>
                  simp only [hd, hp] at hrr
                  rw [resolveOptions_acc] at hrr
                  cases h2 : Impl.resolveOptions rs recorded [] [] with
                  | error _ => simp [h2, Except.map] at hrr
                  | ok _ =>
                    simp only [h2, Except.map, List.reverse_singleton, List.singleton_append,
                      Except.ok.injEq, List.cons.injEq, Prod.mk.injEq] at hrr
                    exact hrr.1.1 ▸ List.mem_cons_self ..
              | none =>
                simp only [hd] at hrr
                by_cases hreq : r.required = true
                · simp [hreq] at hrr
                · have hreqF : r.required = false := Bool.eq_false_iff.mpr hreq
                  by_cases hb : r.kind = .bool ∧ r.repeatable = false
                  · simp only [hreqF, hb.1, hb.2, beq_self_eq_true, Bool.not_false, Bool.and_self,
                      Bool.false_eq_true, ↓reduceIte] at hrr
                    rw [resolveOptions_acc] at hrr
                    cases h2 : Impl.resolveOptions rs recorded [] [] with
                    | error _ => simp [h2, Except.map] at hrr
                    | ok _ =>
                      simp only [h2, Except.map, List.reverse_singleton, List.singleton_append,
                        Except.ok.injEq, List.cons.injEq, Prod.mk.injEq] at hrr
                      exact hrr.1.1 ▸ List.mem_cons_self ..
                  · have hf : (r.kind == .bool && !r.repeatable) = false := Bool.eq_false_iff.mpr fun h => by
                      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
                      exact hb h
                    simp only [hreqF, hf, Bool.false_eq_true, ↓reduceIte] at hrr
                    exact List.mem_cons_of_mem _ (ihr k hrr)
        exact beq_eq_false_iff_ne.mpr fun he => hnodup.1 (he ▸ hkin)
    cases hrec : Impl.lookupRecorded opt.name recorded with
    | some vsRev =>
      rw [Impl.resolveOptions.eq_def] at hres
      simp only [hrec] at hres
      rw [resolveOptions_acc] at hres
      cases hrr : Impl.resolveOptions rest recorded [] [] with
      | error e => simp [hrr, Except.map] at hres
      | ok restE =>
        simp only [hrr, Except.map, List.reverse_singleton, List.singleton_append,
          Except.ok.injEq] at hres
        subst hres
        obtain ⟨restToks, hrt⟩ := ih restE hrestValid hnodup.2 hrestInv hrr
        obtain ⟨hne, hlen, hmatch, hrepBool, hshortBool⟩ := hinv opt (List.mem_cons_self ..) vsRev hrec
        have hrevNe : vsRev.reverse ≠ [] := by simp [hne]
        unfold Impl.renderOptions
        simp only [beq_self_eq_true, ↓reduceIte]
        cases hrv : vsRev.reverse with
        | nil => exact False.elim (hrevNe hrv)
        | cons v vs =>
          have hdupF : (!opt.repeatable && !vs.isEmpty) = false := by
            cases hr : opt.repeatable
            · have hlen1 : (v :: vs).length = 1 := by rw [← hrv]; simp [hlen hr]
              cases vs with
              | nil => rfl
              | cons _ _ => simp at hlen1
            · simp
          simp only [hdupF, Bool.false_eq_true, ↓reduceIte]
          by_cases hk : opt.kind = .bool
          · simp only [hk, beq_self_eq_true, ↓reduceIte]
            by_cases hr : opt.repeatable = true
            · simp only [hr, ↓reduceIte]
              obtain ⟨pushed, hp⟩ := pushRepeatableBool_ok opt.name (Impl.flagToken opt)
                vsRev.reverse fun x hx => hrepBool hk hr x (List.mem_reverse.mp hx)
              rw [hrv] at hp
              rw [hp]
              dsimp only
              rw [renderOptions_acc, hrt]
              exact ⟨pushed.reverse ++ restToks, rfl⟩
            · have hrf : opt.repeatable = false := Bool.eq_false_iff.mpr hr
              simp only [hrf, Bool.false_eq_true, ↓reduceIte]
              have hlen1 : (v :: vs).length = 1 := by rw [← hrv]; simp [hlen hrf]
              cases vs with
              | cons _ _ => simp at hlen1
              | nil =>
                have hvm : Impl.valueMatchesKind .bool v = true :=
                  hk ▸ hmatch v (List.mem_reverse.mp (by simp [hrv]))
                cases v with
                | bool b =>
                  cases b with
                  | true =>
                    rw [renderOptions_acc, hrt]
                    exact ⟨[Impl.flagToken opt] ++ restToks, rfl⟩
                  | false =>
                    by_cases hneg : (opt.required || Impl.defaultIsBoolTrue opt) = true
                    · simp only [hneg, ↓reduceIte]
                      cases hl : opt.long with
                      | some l =>
                        dsimp only
                        rw [renderOptions_acc, hrt]
                        exact ⟨["--no-" ++ l] ++ restToks, rfl⟩
                      | none =>
                        have ht := hshortBool hk hrf hl (.bool false)
                          (List.mem_reverse.mp (by simp [hrv]))
                        cases ht
                    · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨restToks, hrt⟩
                | _ => simp [Impl.valueMatchesKind] at hvm
          · have hkf : (opt.kind == .bool) = false := beq_eq_false_iff_ne.mpr hk
            simp only [hkf, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨pushed, hp⟩ := pushNonBoolOptVals_ok opt.name (Impl.flagToken opt) opt.kind
              vsRev.reverse fun x hx => hmatch x (List.mem_reverse.mp hx)
            rw [hrv] at hp
            rw [hp]
            dsimp only
            rw [renderOptions_acc, hrt]
            exact ⟨pushed.reverse ++ restToks, rfl⟩
    | none =>
      rw [resolveOptions_cons_none_nilEnv opt rest recorded hrec] at hres
      unfold Impl.resolveOptFallback at hres
      cases hd : opt.default with
      | some d =>
        simp only [hd] at hres
        cases hp : Impl.parseValue opt.kind d with
        | none => rw [hp] at hres; cases hres
        | some dv =>
          simp only [hp] at hres
          rw [resolveOptions_acc] at hres
          cases hrr : Impl.resolveOptions rest recorded [] [] with
          | error e => simp [hrr, Except.map] at hres
          | ok restE =>
            simp only [hrr, Except.map, List.reverse_singleton, List.singleton_append,
              Except.ok.injEq] at hres
            subst hres
            obtain ⟨restToks, hrt⟩ := ih restE hrestValid hnodup.2 hrestInv hrr
            have hnotReq : opt.required = false := by
              cases hr : opt.required
              · rfl
              · exact False.elim (hoptValid.2.2.2.2.2.1 ⟨hr, by simp [hd]⟩)
            have hnotRep : opt.repeatable = false := by
              cases hr : opt.repeatable
              · rfl
              · exact False.elim (hoptValid.2.2.2.2.2.2.1 ⟨hr, by simp [hd]⟩)
            have hvm := parseValue_matchesKind opt.kind d dv hp
            unfold Impl.renderOptions
            simp only [beq_self_eq_true, ↓reduceIte, List.isEmpty_nil, Bool.not_true,
              Bool.and_false, Bool.false_eq_true]
            by_cases hk : opt.kind = .bool
            · simp only [hk, beq_self_eq_true, hnotRep, Bool.false_eq_true, ↓reduceIte]
              rw [hk] at hvm hp
              cases dv with
              | bool b =>
                cases b with
                | true =>
                  rw [renderOptions_acc, hrt]
                  exact ⟨[Impl.flagToken opt] ++ restToks, rfl⟩
                | false =>
                  have hdt : Impl.defaultIsBoolTrue opt = false := by
                    simp [Impl.defaultIsBoolTrue, hd, hp]
                  simp only [hnotReq, hdt, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨restToks, hrt⟩
              | _ => simp [Impl.valueMatchesKind] at hvm
            · have hkf : (opt.kind == .bool) = false := beq_eq_false_iff_ne.mpr hk
              simp only [hkf, Bool.false_eq_true, ↓reduceIte, Impl.pushNonBoolOptVals, hvm]
              rw [renderOptions_acc, hrt]
              exact ⟨[Impl.flagToken opt, Impl.formatValue dv] ++ restToks, rfl⟩
      | none =>
        simp only [hd] at hres
        by_cases hreq : opt.required = true
        · simp [hreq] at hres
        · have hreqF : opt.required = false := Bool.eq_false_iff.mpr hreq
          by_cases hb : opt.kind = .bool ∧ opt.repeatable = false
          · simp only [hreqF, hb.1, hb.2, beq_self_eq_true, Bool.not_false, Bool.and_self,
              Bool.false_eq_true, ↓reduceIte] at hres
            rw [resolveOptions_acc] at hres
            cases hrr : Impl.resolveOptions rest recorded [] [] with
            | error e => simp [hrr, Except.map] at hres
            | ok restE =>
              simp only [hrr, Except.map, List.reverse_singleton, List.singleton_append,
                Except.ok.injEq] at hres
              subst hres
              obtain ⟨restToks, hrt⟩ := ih restE hrestValid hnodup.2 hrestInv hrr
              unfold Impl.renderOptions
              simp [hb.1, hb.2, hreqF, Impl.defaultIsBoolTrue, hd, hrt]
          · have hf : (opt.kind == .bool && !opt.repeatable) = false := Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
              exact hb h
            simp only [hreqF, hf, Bool.false_eq_true, ↓reduceIte] at hres
            obtain ⟨restToks, hrt⟩ := ih entries hrestValid hnodup.2 hrestInv hres
            have hne := hheadNe entries hres
            cases entries with
            | nil => exact ⟨restToks, by rw [Impl.renderOptions.eq_def]; simpa [hreqF, hd, hf] using hrt⟩
            | cons e restE => exact ⟨restToks, by rw [Impl.renderOptions.eq_def]; dsimp only at hne; simpa [hne, hreqF, hd, hf] using hrt⟩

private theorem parsePosList_matchesKind (argName : String) (kind : ValueKind)
    (xs : List String) (vals : List OptValue)
    (h : Impl.parsePosList argName kind xs [] = .ok vals) :
    ∀ v ∈ vals, Impl.valueMatchesKind kind v = true := by
  induction xs generalizing vals with
  | nil =>
    simp [Impl.parsePosList] at h
    subst h
    intro v hv; cases hv
  | cons raw rest ih =>
    unfold Impl.parsePosList at h
    cases hp : Impl.parseValue kind raw with
    | none => simp [hp] at h
    | some v0 =>
      simp only [hp] at h
      rw [parsePosList_acc] at h
      cases hr : Impl.parsePosList argName kind rest [] with
      | error e => simp [hr, Except.map] at h
      | ok vs =>
        simp only [hr, Except.map, List.reverse_singleton, List.singleton_append,
          Except.ok.injEq] at h
        subst h
        intro v hv
        cases hv with
        | head => exact parseValue_matchesKind kind raw v0 hp
        | tail _ ht => exact ih vs hr v ht

private theorem parsePosList_ne_nil (argName : String) (kind : ValueKind)
    (x : String) (xs : List String) (vals : List OptValue)
    (h : Impl.parsePosList argName kind (x :: xs) [] = .ok vals) :
    vals ≠ [] := by
  unfold Impl.parsePosList at h
  cases hp : Impl.parseValue kind x with
  | none => simp [hp] at h
  | some v0 =>
    simp only [hp] at h
    rw [parsePosList_acc] at h
    cases hr : Impl.parsePosList argName kind xs [] with
    | error e => simp [hr, Except.map] at h
    | ok vs =>
      simp only [hr, Except.map, List.reverse_singleton, List.singleton_append, Except.ok.injEq] at h
      subst h
      simp

private theorem resolveArgs_head_ne (argName : String) (rest : List ArgSpec)
    (pos : List String) (restE : List (String × List OptValue))
    (hnot : argName ∉ rest.map ArgSpec.name)
    (hres : Impl.resolveArgs rest pos [] = .ok restE) :
    (match restE with | (k, _) :: _ => k == argName | [] => false) = false := by
  cases restE with
  | nil => rfl
  | cons e _ =>
    rcases e with ⟨k, _⟩
    have hkin : k ∈ rest.map ArgSpec.name := by
      clear hnot
      induction rest generalizing pos with
      | nil => cases pos <;> simp [Impl.resolveArgs] at hres
      | cons r rs ihr =>
        unfold Impl.resolveArgs at hres
        by_cases hv : r.variadic = true
        · simp only [hv, ↓reduceIte] at hres
          cases pos with
          | nil =>
            by_cases hr : r.required = true
            · simp [hr] at hres
            · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hres
              exact List.mem_cons_of_mem _ (ihr [] hres)
          | cons p ps =>
            cases hp : Impl.parsePosList r.name r.kind (p :: ps) [] <;> simp [hp] at hres
            rw [resolveArgs_acc] at hres
            cases h2 : Impl.resolveArgs rs [] [] <;> simp [h2, Except.map] at hres
            rcases hres with ⟨⟨rfl, _⟩, _⟩; exact List.mem_cons_self ..
        · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hres
          cases pos with
          | cons p ps =>
            cases hp : Impl.parseValue r.kind p <;> simp [hp] at hres
            rw [resolveArgs_acc] at hres
            cases h2 : Impl.resolveArgs rs ps [] <;> simp [h2, Except.map] at hres
            rcases hres with ⟨⟨rfl, _⟩, _⟩; exact List.mem_cons_self ..
          | nil =>
            cases hd : r.default with
            | some d =>
              simp only [hd] at hres
              cases hp : Impl.parseValue r.kind d <;> simp [hp] at hres
              rw [resolveArgs_acc] at hres
              cases h2 : Impl.resolveArgs rs [] [] <;> simp [h2, Except.map] at hres
              rcases hres with ⟨⟨rfl, _⟩, _⟩; exact List.mem_cons_self ..
            | none =>
              simp only [hd] at hres
              by_cases hr : r.required = true
              · simp [hr] at hres
              · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hres
                exact List.mem_cons_of_mem _ (ihr [] hres)
    exact beq_eq_false_iff_ne.mpr fun he => hnot (he ▸ hkin)

private theorem renderPosArgs_of_resolveArgs (specs : List ArgSpec) (pos : List String)
    (entries : List (String × List OptValue)) (omitted? : Option String)
    (hargs : ValidArgs specs)
    (hom : omitted?.isSome = true → pos = [])
    (hres : Impl.resolveArgs specs pos [] = .ok entries) :
    ∃ toks, Impl.renderPosArgs specs entries omitted? [] = .ok toks := by
  induction specs generalizing pos entries omitted? with
  | nil =>
    cases pos with
    | nil =>
      simp [Impl.resolveArgs] at hres
      subst hres
      exact ⟨[], rfl⟩
    | cons _ _ => simp [Impl.resolveArgs] at hres
  | cons arg rest ih =>
    obtain ⟨hnodup, hallValid, hpair⟩ := hargs
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.mem_cons, forall_eq_or_imp] at hallValid
    simp only [List.pairwise_cons] at hpair
    have hrestArgs : ValidArgs rest := ⟨hnodup.2, hallValid.2, hpair.2⟩
    unfold Impl.resolveArgs at hres
    by_cases hv : arg.variadic = true
    · simp only [hv, ↓reduceIte] at hres
      cases pos with
      | nil =>
        cases hreq_b : arg.required with
        | true => simp [hreq_b] at hres
        | false =>
          simp only [hreq_b, Bool.false_eq_true, ↓reduceIte] at hres
          have hdefNone : arg.default = none := by
            cases hd : arg.default
            · rfl
            · exact False.elim (hallValid.1.2.2.1 ⟨Or.inr hv, by simp [hd]⟩)
          have hne := resolveArgs_head_ne arg.name rest [] entries hnodup.1 hres
          let nextOm := match omitted? with | some m => some m | none => some arg.name
          obtain ⟨restToks, hrt⟩ := ih [] entries nextOm hrestArgs (fun _ => rfl) hres
          cases entries with
          | nil =>
            exact ⟨restToks, by
              rw [Impl.renderPosArgs.eq_def]
              simp only [hreq_b, hdefNone, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
              exact hrt⟩
          | cons e restE =>
            exact ⟨restToks, by
              rw [Impl.renderPosArgs.eq_def]
              dsimp only at hne
              simp only [hne, hreq_b, hdefNone, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
              exact hrt⟩
      | cons p ps =>
        have homNone : omitted? = none := by
          cases ho : omitted?
          · rfl
          · have := hom (by simp [ho]); cases this
        subst homNone
        cases hp : Impl.parsePosList arg.name arg.kind (p :: ps) [] with
        | error e => simp [hp] at hres
        | ok vals =>
          simp only [hp] at hres
          rw [resolveArgs_acc] at hres
          cases hrr : Impl.resolveArgs rest [] [] with
          | error e => simp [hrr, Except.map] at hres
          | ok restE =>
            simp only [hrr, Except.map, List.reverse_singleton, List.singleton_append,
              Except.ok.injEq] at hres
            subst hres
            obtain ⟨restToks, hrt⟩ := ih [] restE none hrestArgs (by simp) hrr
            obtain ⟨pushed, hpush⟩ := pushArgVals_ok arg.name arg.kind vals
              (parsePosList_matchesKind arg.name arg.kind (p :: ps) vals hp)
            have hne := parsePosList_ne_nil arg.name arg.kind p ps vals hp
            unfold Impl.renderPosArgs
            cases hvs : vals with
            | nil => exact False.elim (hne hvs)
            | cons vh vt =>
              rw [hvs] at hpush
              dsimp +zetaHave only
              simp only [beq_self_eq_true, ↓reduceIte, hv, Bool.not_true, Bool.false_and,
                Bool.false_eq_true, hpush]
              rw [renderPosArgs_acc, hrt]
              exact ⟨pushed.reverse ++ restToks, rfl⟩
    · have hnv : arg.variadic = false := Bool.eq_false_iff.mpr hv
      simp only [hnv, Bool.false_eq_true, ↓reduceIte] at hres
      cases pos with
      | cons raw more =>
        have homNone : omitted? = none := by
          cases ho : omitted?
          · rfl
          · have := hom (by simp [ho]); cases this
        subst homNone
        cases hp : Impl.parseValue arg.kind raw with
        | none => simp [hp] at hres
        | some v =>
          simp only [hp] at hres
          rw [resolveArgs_acc] at hres
          cases hrr : Impl.resolveArgs rest more [] with
          | error e => simp [hrr, Except.map] at hres
          | ok restE =>
            simp only [hrr, Except.map, List.reverse_singleton, List.singleton_append,
              Except.ok.injEq] at hres
            subst hres
            obtain ⟨restToks, hrt⟩ := ih more restE none hrestArgs (by simp) hrr
            have hvm := parseValue_matchesKind arg.kind raw v hp
            unfold Impl.renderPosArgs
            simp only [beq_self_eq_true, ↓reduceIte, hnv, List.length_singleton, bne_self_eq_false,
              Bool.and_false, Bool.false_eq_true, Impl.pushArgVals, hvm]
            rw [renderPosArgs_acc, hrt]
            exact ⟨[Impl.formatValue v] ++ restToks, rfl⟩
      | nil =>
        cases hd : arg.default with
        | some d =>
          simp only [hd] at hres
          cases hp : Impl.parseValue arg.kind d with
          | none => simp [hp] at hres
          | some dv =>
            simp only [hp] at hres
            rw [resolveArgs_acc] at hres
            cases hrr : Impl.resolveArgs rest [] [] with
            | error e => simp [hrr, Except.map] at hres
            | ok restE =>
              simp only [hrr, Except.map, List.reverse_singleton, List.singleton_append,
                Except.ok.injEq] at hres
              subst hres
              obtain ⟨restToks, hrt⟩ := ih [] restE omitted? hrestArgs (fun _ => rfl) hrr
              have hvm := parseValue_matchesKind arg.kind d dv hp
              unfold Impl.renderPosArgs
              cases omitted? with
              | some m =>
                simp [hnv, hd, hp, hrt]
              | none =>
                simp only [beq_self_eq_true, ↓reduceIte, hnv, List.length_singleton,
                  bne_self_eq_false, Bool.and_false, Bool.false_eq_true, Impl.pushArgVals, hvm]
                rw [renderPosArgs_acc, hrt]
                exact ⟨[Impl.formatValue dv] ++ restToks, rfl⟩
        | none =>
          simp only [hd] at hres
          cases hreq_b : arg.required with
          | true => simp [hreq_b] at hres
          | false =>
            simp only [hreq_b, Bool.false_eq_true, ↓reduceIte] at hres
            have hne := resolveArgs_head_ne arg.name rest [] entries hnodup.1 hres
            let nextOm := match omitted? with | some m => some m | none => some arg.name
            obtain ⟨restToks, hrt⟩ := ih [] entries nextOm hrestArgs (fun _ => rfl) hres
            cases entries with
            | nil =>
              exact ⟨restToks, by
                rw [Impl.renderPosArgs.eq_def]
                simp only [hreq_b, hd, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                exact hrt⟩
            | cons e restE =>
              exact ⟨restToks, by
                rw [Impl.renderPosArgs.eq_def]
                dsimp only at hne
                simp only [hne, hreq_b, hd, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                exact hrt⟩

private theorem renderArgs_of_scan (root : CommandSpec) (hroot : Impl.validateSpec root = .ok ())
    (args : List String) (node : CommandSpec) (inherited : List OptSpec)
    (effVer : Option String) (pathRev : List String) (afterDD : Bool)
    (recorded : List (String × List OptValue)) (posRev : List String) (cmd : ParsedCmd)
    (hnode : ValidCommandNode inherited effVer node)
    (hwalk : WalkState root pathRev.reverse inherited node)
    (hinv : RecordedValid (inherited ++ node.options) recorded)
    (hkeys : ∀ k vs, Impl.lookupRecorded k recorded = some vs →
      k ∈ (inherited ++ node.options).map OptSpec.name)
    (hscan : Impl.scan args node inherited effVer pathRev afterDD recorded posRev [] =
      .ok (.parsed cmd)) :
    ∃ toks, Impl.renderArgs root cmd = .ok toks := by
  match args with
  | [] =>
    unfold Impl.scan at hscan
    cases hs : node.subcommands with
    | cons _ _ => simp [hs] at hscan
    | nil =>
      simp only [hs, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hscan
      cases hro : Impl.resolveOptions (inherited ++ node.options) recorded [] [] with
      | error e => simp [hro] at hscan
      | ok resOpts =>
        simp only [hro] at hscan
        cases hra : Impl.resolveArgs node.args posRev.reverse [] with
        | error e => simp [hra] at hscan
        | ok resArgs =>
          simp only [hra, Except.ok.injEq, ParseResult.parsed.injEq] at hscan
          subst hscan
          cases hnode with
          | mk _ _ _ _ hvis _ hargs _ =>
            obtain ⟨optToks, hot⟩ :=
              renderOptions_of_resolveOptions (inherited ++ node.options) recorded resOpts
                hvis.1 hvis.2.1 hinv hro
            obtain ⟨posToks, hpt⟩ :=
              renderPosArgs_of_resolveArgs node.args posRev.reverse resArgs none hargs (by simp) hra
            have hwf := hwalk []
            simp only [List.append_nil, Impl.walkSubcommands, hs, List.isEmpty_nil, ↓reduceIte] at hwf
            unfold Impl.renderArgs
            simp [hroot, hwf, hot, hpt]
  | tok :: rest =>
    cases hnode with
    | mk _ _ _ hname hvis hparent hargs hsubs =>
      have hnode' := ValidCommandNode.mk inherited effVer node hname hvis hparent hargs hsubs
      have stepRec : ∀ (nextArgs : List String) (opt : OptSpec) (v : OptValue),
          nextArgs.length ≤ rest.length →
          opt ∈ inherited ++ node.options →
          (opt.repeatable = false → Impl.lookupRecorded opt.name recorded = none) →
          Impl.valueMatchesKind opt.kind v = true →
          (opt.kind = .bool → opt.repeatable = true → v = .bool true) →
          (opt.kind = .bool → opt.repeatable = false → opt.long = none → v = .bool true) →
          Impl.scan nextArgs node inherited effVer pathRev false
            (Impl.recordOpt opt.name v recorded) posRev [] = .ok (.parsed cmd) →
          ∃ toks, Impl.renderArgs root cmd = .ok toks := by
        intro nextArgs opt v _ hmem hdup hvm hrb hsb hsc
        exact renderArgs_of_scan root hroot nextArgs node inherited effVer pathRev false
          (Impl.recordOpt opt.name v recorded) posRev cmd hnode' hwalk
          (recordedValid_record _ recorded opt v hvis.2.1 hinv hmem hdup hvm hrb hsb)
          (fun k vs hg => by
            rw [lookupRecorded_recordOpt] at hg
            by_cases he : k = opt.name
            · subst he; exact List.mem_map.mpr ⟨opt, hmem, rfl⟩
            · simp only [he, ↓reduceIte] at hg; exact hkeys k vs hg)
          hsc
      unfold Impl.scan at hscan
      by_cases hdd : afterDD = true
      · simp only [hdd, ↓reduceIte] at hscan
        cases hs : node.subcommands with
        | cons _ _ => simp [hs] at hscan
        | nil =>
          simp only [hs, List.isEmpty_nil, ↓reduceIte] at hscan
          exact renderArgs_of_scan root hroot rest node inherited effVer pathRev true recorded
            (tok :: posRev) cmd hnode' hwalk hinv hkeys hscan
      · have hddF : afterDD = false := Bool.eq_false_iff.mpr hdd
        simp only [hddF, Bool.false_eq_true, ↓reduceIte] at hscan
        split at hscan
        · exact renderArgs_of_scan root hroot rest node inherited effVer pathRev true recorded
            posRev cmd hnode' hwalk hinv hkeys hscan
        · rename_i body _ _
          cases hsp : Impl.splitLongEq body [] with
          | some kv =>
            rcases kv with ⟨key, val⟩
            simp only [hsp] at hscan
            by_cases kh : key = "help"
            · simp [kh] at hscan
            · by_cases kvv : key = "version"
              · cases effVer <;> simp [kvv] at hscan
              · simp only [kh, kvv, beq_iff_eq, ↓reduceIte] at hscan
                cases hf : Impl.findByLong key (inherited ++ node.options) with
                | none =>
                  simp only [hf] at hscan
                  cases hnb : Impl.findNegBool key (inherited ++ node.options) <;>
                    (rw [hnb] at hscan; cases hscan)
                | some opt =>
                  simp only [hf] at hscan
                  obtain ⟨hmem, hl⟩ := findByLong_some key _ opt hf
                  by_cases hrb : (opt.kind == .bool && opt.repeatable) = true
                  · simp [hrb] at hscan
                  · simp only [hrb, Bool.false_eq_true, ↓reduceIte] at hscan
                    by_cases hdup : (!opt.repeatable && (Impl.lookupRecorded opt.name recorded).isSome) = true
                    · simp [hdup] at hscan
                    · simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hscan
                      cases hp : Impl.parseValue opt.kind val with
                      | none => rw [hp] at hscan; cases hscan
                      | some v =>
                        simp only [hp] at hscan
                        exact stepRec rest opt v (Nat.le_refl _) hmem
                          (fun hrf => by cases hg : Impl.lookupRecorded opt.name recorded <;> simp_all)
                          (parseValue_matchesKind opt.kind val v hp)
                          (fun hk hr => by simp [hk, hr] at hrb)
                          (fun _ _ hln => by rw [hl] at hln; cases hln)
                          hscan
          | none =>
            simp only [hsp] at hscan
            by_cases kh : String.ofList body = "help"
            · simp [kh] at hscan
            · by_cases kvv : String.ofList body = "version"
              · cases effVer <;> simp [kvv] at hscan
              · simp only [kh, kvv, beq_iff_eq, ↓reduceIte] at hscan
                cases hf : Impl.findByLong (String.ofList body) (inherited ++ node.options) with
                | some opt =>
                  simp only [hf] at hscan
                  obtain ⟨hmem, _⟩ := findByLong_some _ _ opt hf
                  by_cases hdup : (!opt.repeatable && (Impl.lookupRecorded opt.name recorded).isSome) = true
                  · simp [hdup] at hscan
                  · simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hscan
                    have hdupH : opt.repeatable = false → Impl.lookupRecorded opt.name recorded = none := by
                      intro hrf
                      cases hg : Impl.lookupRecorded opt.name recorded <;> simp_all
                    by_cases hk : opt.kind = .bool
                    · simp only [hk, ↓reduceIte] at hscan
                      exact stepRec rest opt (.bool true) (Nat.le_refl _) hmem hdupH
                        (by rw [hk]; rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) hscan
                    · rw [ite_eq_right_iff.mpr (fun ht => False.elim (hk ht))] at hscan
                      cases rest with
                      | nil => simp at hscan
                      | cons raw more =>
                        dsimp only at hscan
                        cases hp : Impl.parseValue opt.kind raw with
                        | none => rw [hp] at hscan; cases hscan
                        | some v =>
                          simp only [hp] at hscan
                          exact renderArgs_of_scan root hroot more node inherited effVer pathRev false
                            (Impl.recordOpt opt.name v recorded) posRev cmd hnode' hwalk
                            (recordedValid_record _ recorded opt v hvis.2.1 hinv hmem hdupH
                              (parseValue_matchesKind opt.kind raw v hp)
                              (fun h => False.elim (hk h)) (fun h => False.elim (hk h)))
                            (fun k vs hg => by
                              rw [lookupRecorded_recordOpt] at hg
                              by_cases he : k = opt.name
                              · subst he; exact List.mem_map.mpr ⟨opt, hmem, rfl⟩
                              · simp only [he, ↓reduceIte] at hg; exact hkeys k vs hg)
                            hscan
                | none =>
                  simp only [hf] at hscan
                  cases hn : Impl.findNegBool (String.ofList body) (inherited ++ node.options) with
                  | none => simp [hn] at hscan
                  | some opt =>
                    simp only [hn] at hscan
                    obtain ⟨hmem, hk, hr, hls⟩ := findNegBool_some _ _ opt hn
                    by_cases hdup : (Impl.lookupRecorded opt.name recorded).isSome = true
                    · simp [hdup] at hscan
                    · simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hscan
                      exact stepRec rest opt (.bool false) (Nat.le_refl _) hmem
                        (fun _ => by cases hg : Impl.lookupRecorded opt.name recorded <;> simp_all)
                        (by rw [hk]; rfl)
                        (fun _ hrt => by rw [hr] at hrt; cases hrt)
                        (fun _ _ hln => by simp [hln] at hls)
                        hscan
        · rename_i c cs _ _ _
          cases hsb : Impl.scanShortBundle (c :: cs) rest.head? node.shortHelp
              (if node.shortVersion = true then effVer else none) (inherited ++ node.options) recorded with
          | error e => simp [hsb] at hscan
          | ok out =>
            simp only [hsb] at hscan
            cases out with
            | help => simp at hscan
            | version _ => simp at hscan
            | cont consumed recorded' =>
              obtain ⟨hinv', hkeys'⟩ := scanShortBundle_inv (c :: cs) rest.head? node.shortHelp _
                (inherited ++ node.options) recorded recorded' consumed hvis.2.1 hinv hkeys hsb
              cases consumed with
              | false =>
                exact renderArgs_of_scan root hroot rest node inherited effVer pathRev false
                  recorded' posRev cmd hnode' hwalk hinv' hkeys' hscan
              | true =>
                cases rest with
                | nil => simp at hscan
                | cons _ more =>
                  exact renderArgs_of_scan root hroot more node inherited effVer pathRev false
                    recorded' posRev cmd hnode' hwalk hinv' hkeys' hscan
        · by_cases hempty : node.subcommands.isEmpty = true
          · simp only [hempty, ↓reduceIte] at hscan
            exact renderArgs_of_scan root hroot rest node inherited effVer pathRev false recorded
              (tok :: posRev) cmd hnode' hwalk hinv hkeys hscan
          · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hscan
            cases hf : Impl.findSubcommand tok node.subcommands with
            | none => simp [hf] at hscan
            | some sub =>
              simp only [hf] at hscan
              obtain ⟨hmem, _⟩ := findSubcommand_some tok node.subcommands sub hf
              have hsubValid := hsubs sub hmem
              cases hsubValid with
              | mk _ _ _ _ hsubVis _ _ _ =>
                have hwalk' : WalkState root (tok :: pathRev).reverse (inherited ++ node.options)
                    sub := by
                  intro tail
                  simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
                  rw [hwalk (tok :: tail)]
                  simp [Impl.walkSubcommands, hf]
                have hinv' := recordedValid_extend inherited node.options sub.options recorded hkeys
                  hsubVis.2.1 hinv
                have hkeys' : ∀ k vs, Impl.lookupRecorded k recorded = some vs →
                    k ∈ (inherited ++ node.options ++ sub.options).map OptSpec.name := by
                  intro k vs hg
                  rw [List.map_append]
                  exact List.mem_append_left _ (hkeys k vs hg)
                exact renderArgs_of_scan root hroot rest sub (inherited ++ node.options)
                  (Impl.effectiveVersion effVer sub.version) (tok :: pathRev) false recorded posRev
                  cmd (effectiveVersion_eq effVer sub.version ▸ hsubs sub hmem) hwalk' hinv' hkeys'
                  hscan
termination_by args.length

/-- Every `ParsedCmd` produced by `parse spec args []` renders back cleanly and parses to itself. -/
theorem renderArgs_of_parse (spec : CommandSpec) (args : List String) (cmd : ParsedCmd)
    (h : parse spec args [] = .ok (.parsed cmd)) :
    ∃ toks, renderArgs spec cmd = .ok toks ∧ parse spec toks [] = .ok (.parsed cmd) := by
  change Impl.parse spec args [] = .ok (.parsed cmd) at h
  unfold Impl.parse at h
  cases hval : Impl.validateSpec spec with
  | error e => simp [hval] at h
  | ok u =>
    cases u
    simp only [hval] at h
    have hspecValid : ValidSpec spec := (validateSpec_iff_validSpec spec).mp hval
    obtain ⟨toks, htoks⟩ := renderArgs_of_scan spec hval args spec [] spec.version [] false [] []
      cmd hspecValid (fun _ => rfl) (fun _ _ _ hg => by cases hg) (fun _ _ hg => by cases hg) h
    exact ⟨toks, htoks, parse_renderArgs spec cmd toks htoks⟩

/-- Boolean decoding relation for ASCII case-insensitive boolean literals. -/
def DecodeBool (s : String) (b : Bool) : Prop :=
  (b = true ∧ asciiLower s ∈ ["true", "1", "yes", "on"]) ∨
  (b = false ∧ asciiLower s ∈ ["false", "0", "no", "off"])

/-- Unsigned base-10 decoding relation over non-empty ASCII decimal digit strings. -/
def DecodeNat (s : String) (n : Nat) : Prop :=
  ParsesNat s ∧ s.toList.foldl (fun acc c => acc * 10 + (c.toNat - 0x30)) 0 = n

/-- Canonical unsigned base-10 formatting relation (no leading zeros except for `"0"`). -/
def FormatNat (n : Nat) (s : String) : Prop :=
  DecodeNat s n ∧ ∃ c cs, s.toList = c :: cs ∧ (n = 0 → cs = []) ∧ (n ≠ 0 → c ≠ '0')

/-- Signed base-10 decoding relation accepting an optional leading `-`. -/
def DecodeInt (s : String) (i : Int) : Prop :=
  (∃ n, DecodeNat s n ∧ i = Int.ofNat n) ∨
  (∃ rest n, s.toList = '-' :: rest ∧ DecodeNat (String.ofList rest) n ∧ i = -(Int.ofNat n))

/-- Canonical signed base-10 formatting relation. -/
def FormatInt : Int → String → Prop
  | .ofNat n, s => FormatNat n s
  | .negSucc k, s => ∃ digits, FormatNat (k + 1) digits ∧ s = "-" ++ digits

/-- Typed decoding relation from a raw token string under `ValueKind`. -/
def DecodeValue : ValueKind → String → OptValue → Prop
  | .string, s, v => v = .string s
  | .bool, s, v => ∃ b, DecodeBool s b ∧ v = .bool b
  | .nat, s, v => ∃ n, DecodeNat s n ∧ v = .nat n
  | .int, s, v => ∃ i, DecodeInt s i ∧ v = .int i
  | .choice opts, s, v => s ∈ opts ∧ v = .choice s

/-- Canonical formatting relation from a typed `OptValue` to its rendered token text. -/
def FormatValue : OptValue → String → Prop
  | .string s, out => out = s
  | .bool true, out => out = "true"
  | .bool false, out => out = "false"
  | .nat n, out => FormatNat n out
  | .int i, out => FormatInt i out
  | .choice s, out => out = s

/-- Typing relation ensuring an `OptValue` conforms to `ValueKind`. -/
def ValueHasKind : ValueKind → OptValue → Prop
  | .string, .string _ => True
  | .bool, .bool _ => True
  | .nat, .nat _ => True
  | .int, .int _ => True
  | .choice opts, .choice s => s ∈ opts
  | _, _ => False

/-- Functional map from option name to CLI values recorded in left-to-right occurrence order. -/
abbrev RecordedOpts := String → List OptValue

/-- Append one parsed value for `name`, keeping all other options unchanged. -/
def recordOptValue (recorded : RecordedOpts) (name : String) (v : OptValue) : RecordedOpts :=
  fun k => if k = name then recorded k ++ [v] else recorded k

/-- First matching environment binding for `opt.envVar` when non-empty; a leading empty binding shadows later entries. -/
def effectiveEnv (opt : OptSpec) (env : List (String × String)) : Option String :=
  match opt.envVar with
  | none => none
  | some k =>
    match env.lookup k with
    | some v => if v = "" then none else some v
    | none => none

/-- Predicate identifying the unique non-repeatable `.bool` option negated by `--<key>`. -/
def IsNegBoolOpt (visible : List OptSpec) (key : String) (opt : OptSpec) : Prop :=
  opt ∈ visible ∧ opt.kind = .bool ∧ opt.repeatable = false ∧ ∃ l, opt.long = some l ∧ key = "no-" ++ l

/-- Predicate matching tokens treated as non-option tokens before `--` (`""`, `"-"`, or not starting with `'-'`). -/
def IsPositionalToken (tok : String) : Prop :=
  tok = "" ∨ tok = "-" ∨ ∃ c cs, tok.toList = c :: cs ∧ c ≠ '-'

/-- Outcome of scanning the flag characters of a short option bundle `-<chars>`. -/
inductive ShortBundleOutcome where
  /-- Enabled `-h` requested help. -/
  | help
  /-- Enabled `-V` requested version with effective version string `v`. -/
  | version (v : String)
  /-- Bundle completed with updated recordings and whether the following argv token was consumed. -/
  | cont (consumedNext : Bool) (recorded : RecordedOpts)

/-- Declarative left-to-right semantics for scanning a short option bundle `-<chars>`. -/
inductive ShortBundleSpec (nextTok? : Option String) (shortHelp : Bool)
    (shortVer : Option String) (visible : List OptSpec) :
    List Char → RecordedOpts → Except CmdLineError ShortBundleOutcome → Prop where
  | nil (recorded) :
      ShortBundleSpec nextTok? shortHelp shortVer visible [] recorded (.ok (.cont false recorded))
  | help (rest recorded) (hh : shortHelp = true) :
      ShortBundleSpec nextTok? shortHelp shortVer visible ('h' :: rest) recorded (.ok .help)
  | version (rest recorded v) (hv : shortVer = some v) :
      ShortBundleSpec nextTok? shortHelp shortVer visible ('V' :: rest) recorded (.ok (.version v))
  | unknown (c rest recorded)
      (nh : ¬ (c = 'h' ∧ shortHelp = true))
      (nv : ¬ (c = 'V' ∧ shortVer.isSome = true))
      (hnone : ∀ o ∈ visible, o.short ≠ some c) :
      ShortBundleSpec nextTok? shortHelp shortVer visible (c :: rest) recorded
        (.error (.unknownOption ("-" ++ String.singleton c)))
  | duplicate (c rest recorded opt)
      (hopt : opt ∈ visible ∧ opt.short = some c)
      (hnonrep : opt.repeatable = false)
      (hdup : recorded opt.name ≠ []) :
      ShortBundleSpec nextTok? shortHelp shortVer visible (c :: rest) recorded
        (.error (.duplicateOption opt.name))
  | boolFlag (c rest recorded opt out)
      (hopt : opt ∈ visible ∧ opt.short = some c)
      (hok : opt.repeatable = true ∨ recorded opt.name = [])
      (hbool : opt.kind = .bool)
      (hrest : ShortBundleSpec nextTok? shortHelp shortVer visible rest
        (recordOptValue recorded opt.name (.bool true)) out) :
      ShortBundleSpec nextTok? shortHelp shortVer visible (c :: rest) recorded out
  | attachedVal (c r rs recorded opt v)
      (hopt : opt ∈ visible ∧ opt.short = some c)
      (hok : opt.repeatable = true ∨ recorded opt.name = [])
      (hkind : opt.kind ≠ .bool)
      (hval : DecodeValue opt.kind (String.ofList (r :: rs)) v) :
      ShortBundleSpec nextTok? shortHelp shortVer visible (c :: r :: rs) recorded
        (.ok (.cont false (recordOptValue recorded opt.name v)))
  | attachedInvalid (c r rs recorded opt)
      (hopt : opt ∈ visible ∧ opt.short = some c)
      (hok : opt.repeatable = true ∨ recorded opt.name = [])
      (hkind : opt.kind ≠ .bool)
      (hbad : ∀ v, ¬ DecodeValue opt.kind (String.ofList (r :: rs)) v) :
      ShortBundleSpec nextTok? shortHelp shortVer visible (c :: r :: rs) recorded
        (.error (.invalidValue opt.name (String.ofList (r :: rs))))
  | missingVal (c recorded opt)
      (hopt : opt ∈ visible ∧ opt.short = some c)
      (hok : opt.repeatable = true ∨ recorded opt.name = [])
      (hkind : opt.kind ≠ .bool)
      (hnext : nextTok? = none) :
      ShortBundleSpec nextTok? shortHelp shortVer visible [c] recorded
        (.error (.missingOptionValue opt.name))
  | nextVal (c recorded opt raw v)
      (hopt : opt ∈ visible ∧ opt.short = some c)
      (hok : opt.repeatable = true ∨ recorded opt.name = [])
      (hkind : opt.kind ≠ .bool)
      (hnext : nextTok? = some raw)
      (hval : DecodeValue opt.kind raw v) :
      ShortBundleSpec nextTok? shortHelp shortVer visible [c] recorded
        (.ok (.cont true (recordOptValue recorded opt.name v)))
  | nextInvalid (c recorded opt raw)
      (hopt : opt ∈ visible ∧ opt.short = some c)
      (hok : opt.repeatable = true ∨ recorded opt.name = [])
      (hkind : opt.kind ≠ .bool)
      (hnext : nextTok? = some raw)
      (hbad : ∀ v, ¬ DecodeValue opt.kind raw v) :
      ShortBundleSpec nextTok? shortHelp shortVer visible [c] recorded
        (.error (.invalidValue opt.name raw))

/-- Declarative resolution of one option using CLI precedence over non-empty `env`, `default`, `required`, and unset optional non-repeatable `.bool` fallback. -/
inductive ResolveOptSpec (opt : OptSpec) (recorded : RecordedOpts) (env : List (String × String)) :
    Except CmdLineError (Option (List OptValue)) → Prop where
  | fromCli (hne : recorded opt.name ≠ []) :
      ResolveOptSpec opt recorded env (.ok (some (recorded opt.name)))
  | fromEnvRepeatableBool (hcli : recorded opt.name = []) (raw : String)
      (henv : effectiveEnv opt env = some raw)
      (hrepBool : opt.kind = .bool ∧ opt.repeatable = true)
      (htrue : DecodeBool raw true) :
      ResolveOptSpec opt recorded env (.ok (some [.bool true]))
  | fromEnvRepeatableBoolInvalid (hcli : recorded opt.name = []) (raw : String)
      (henv : effectiveEnv opt env = some raw)
      (hrepBool : opt.kind = .bool ∧ opt.repeatable = true)
      (hnotTrue : ¬ DecodeBool raw true) :
      ResolveOptSpec opt recorded env (.error (.invalidValue opt.name raw))
  | fromEnv (hcli : recorded opt.name = []) (raw : String) (v : OptValue)
      (henv : effectiveEnv opt env = some raw)
      (hnotRepBool : ¬ (opt.kind = .bool ∧ opt.repeatable = true))
      (hval : DecodeValue opt.kind raw v) :
      ResolveOptSpec opt recorded env (.ok (some [v]))
  | fromEnvInvalid (hcli : recorded opt.name = []) (raw : String)
      (henv : effectiveEnv opt env = some raw)
      (hnotRepBool : ¬ (opt.kind = .bool ∧ opt.repeatable = true))
      (hbad : ∀ v, ¬ DecodeValue opt.kind raw v) :
      ResolveOptSpec opt recorded env (.error (.invalidValue opt.name raw))
  | fromDefault (hcli : recorded opt.name = []) (henv : effectiveEnv opt env = none)
      (d : String) (v : OptValue)
      (hdef : opt.default = some d)
      (hval : DecodeValue opt.kind d v) :
      ResolveOptSpec opt recorded env (.ok (some [v]))
  | missing (hcli : recorded opt.name = []) (henv : effectiveEnv opt env = none)
      (hdef : opt.default = none) (hreq : opt.required = true) :
      ResolveOptSpec opt recorded env (.error (.missingOption opt.name))
  | defaultFalseBool (hcli : recorded opt.name = []) (henv : effectiveEnv opt env = none)
      (hdef : opt.default = none) (hreq : opt.required = false)
      (hbool : opt.kind = .bool ∧ opt.repeatable = false) :
      ResolveOptSpec opt recorded env (.ok (some [.bool false]))
  | omitted (hcli : recorded opt.name = []) (henv : effectiveEnv opt env = none)
      (hdef : opt.default = none) (hreq : opt.required = false)
      (hnotBool : ¬ (opt.kind = .bool ∧ opt.repeatable = false)) :
      ResolveOptSpec opt recorded env (.ok none)

/-- Declarative resolution of visible options in declaration order, failing on the first error. -/
inductive ResolveOptionsSpec (recorded : RecordedOpts) (env : List (String × String)) :
    List OptSpec → Except CmdLineError (List (String × List OptValue)) → Prop where
  | nil : ResolveOptionsSpec recorded env [] (.ok [])
  | err (opt rest e) :
      ResolveOptSpec opt recorded env (.error e) →
      ResolveOptionsSpec recorded env (opt :: rest) (.error e)
  | skip (opt rest out) :
      ResolveOptSpec opt recorded env (.ok none) →
      ResolveOptionsSpec recorded env rest out →
      ResolveOptionsSpec recorded env (opt :: rest) out
  | emit (opt rest vals restOut) :
      ResolveOptSpec opt recorded env (.ok (some vals)) →
      ResolveOptionsSpec recorded env rest restOut →
      ResolveOptionsSpec recorded env (opt :: rest) (restOut.map ((opt.name, vals) :: ·))

/-- Left-to-right decoding of positional tokens for a single variadic argument. -/
inductive DecodePosList (argName : String) (kind : ValueKind) :
    List String → Except CmdLineError (List OptValue) → Prop where
  | nil : DecodePosList argName kind [] (.ok [])
  | consOk (raw rest v restOut) :
      DecodeValue kind raw v →
      DecodePosList argName kind rest restOut →
      DecodePosList argName kind (raw :: rest) (restOut.map (v :: ·))
  | consErr (raw rest) :
      (∀ v, ¬ DecodeValue kind raw v) →
      DecodePosList argName kind (raw :: rest) (.error (.invalidValue argName raw))

/-- Declarative resolution of positional arguments in declaration order against `positionals`. -/
inductive ResolveArgsSpec :
    List ArgSpec → List String → Except CmdLineError (List (String × List OptValue)) → Prop where
  | nilOk : ResolveArgsSpec [] [] (.ok [])
  | nilExtra (tok rest) : ResolveArgsSpec [] (tok :: rest) (.error (.unexpectedArgument tok))
  | variadicMissing (arg rest) :
      arg.variadic = true → arg.required = true →
      ResolveArgsSpec (arg :: rest) [] (.error (.missingArgument arg.name))
  | variadicOmitted (arg rest) :
      arg.variadic = true → arg.required = false →
      ResolveArgsSpec (arg :: rest) [] (.ok [])
  | variadicSome (arg rest t ts valsOut) :
      arg.variadic = true →
      DecodePosList arg.name arg.kind (t :: ts) valsOut →
      ResolveArgsSpec (arg :: rest) (t :: ts) (valsOut.map fun vals => [(arg.name, vals)])
  | singleOk (arg rest raw more v restOut) :
      arg.variadic = false →
      DecodeValue arg.kind raw v →
      ResolveArgsSpec rest more restOut →
      ResolveArgsSpec (arg :: rest) (raw :: more) (restOut.map ((arg.name, [v]) :: ·))
  | singleErr (arg rest raw more) :
      arg.variadic = false →
      (∀ v, ¬ DecodeValue arg.kind raw v) →
      ResolveArgsSpec (arg :: rest) (raw :: more) (.error (.invalidValue arg.name raw))
  | singleDefault (arg rest d v restOut) :
      arg.variadic = false →
      arg.default = some d →
      DecodeValue arg.kind d v →
      ResolveArgsSpec rest [] restOut →
      ResolveArgsSpec (arg :: rest) [] (restOut.map ((arg.name, [v]) :: ·))
  | singleMissing (arg rest) :
      arg.variadic = false →
      arg.default = none →
      arg.required = true →
      ResolveArgsSpec (arg :: rest) [] (.error (.missingArgument arg.name))
  | singleOmitted (arg rest out) :
      arg.variadic = false →
      arg.default = none →
      arg.required = false →
      ResolveArgsSpec rest [] out →
      ResolveArgsSpec (arg :: rest) [] out

/-- Declarative left-to-right scanning and resolution semantics for a validated command node. -/
inductive ScanSpec (env : List (String × String)) :
    CommandSpec → List OptSpec → Option String → List String → Bool →
    RecordedOpts → List String → List String → Except CmdLineError ParseResult → Prop where
  | endMissingSub (node inherited effVer path afterDD recorded pos)
      (hparent : node.subcommands ≠ []) :
      ScanSpec env node inherited effVer path afterDD recorded pos []
        (.error (.missingArgument node.name))
  | endOptsErr (node inherited effVer path afterDD recorded pos e)
      (hleaf : node.subcommands = [])
      (hopts : ResolveOptionsSpec recorded env (inherited ++ node.options) (.error e)) :
      ScanSpec env node inherited effVer path afterDD recorded pos [] (.error e)
  | endArgsErr (node inherited effVer path afterDD recorded pos resolvedOpts e)
      (hleaf : node.subcommands = [])
      (hopts : ResolveOptionsSpec recorded env (inherited ++ node.options) (.ok resolvedOpts))
      (hargs : ResolveArgsSpec node.args pos (.error e)) :
      ScanSpec env node inherited effVer path afterDD recorded pos [] (.error e)
  | endOk (node inherited effVer path afterDD recorded pos resolvedOpts resolvedArgs)
      (hleaf : node.subcommands = [])
      (hopts : ResolveOptionsSpec recorded env (inherited ++ node.options) (.ok resolvedOpts))
      (hargs : ResolveArgsSpec node.args pos (.ok resolvedArgs)) :
      ScanSpec env node inherited effVer path afterDD recorded pos []
        (.ok (.parsed { subcommandPath := path, options := resolvedOpts, args := resolvedArgs }))
  | afterDDLeaf (node inherited effVer path recorded pos tok rest out)
      (hleaf : node.subcommands = [])
      (hrest : ScanSpec env node inherited effVer path true recorded (pos ++ [tok]) rest out) :
      ScanSpec env node inherited effVer path true recorded pos (tok :: rest) out
  | afterDDParent (node inherited effVer path recorded pos tok rest)
      (hparent : node.subcommands ≠ []) :
      ScanSpec env node inherited effVer path true recorded pos (tok :: rest)
        (.error (.unexpectedArgument tok))
  | doubleDash (node inherited effVer path recorded pos rest out)
      (hrest : ScanSpec env node inherited effVer path true recorded pos rest out) :
      ScanSpec env node inherited effVer path false recorded pos ("--" :: rest) out
  | longEqHelp (node inherited effVer path recorded pos val rest) :
      ScanSpec env node inherited effVer path false recorded pos (("--help=" ++ val) :: rest)
        (.error (.unexpectedOptionValue "help"))
  | longEqVersionErr (node inherited effVer path recorded pos val rest)
      (hver : effVer.isSome = true) :
      ScanSpec env node inherited effVer path false recorded pos (("--version=" ++ val) :: rest)
        (.error (.unexpectedOptionValue "version"))
  | longEqVersionUnknown (node inherited path recorded pos val rest) :
      ScanSpec env node inherited none path false recorded pos (("--version=" ++ val) :: rest)
        (.error (.unknownOption ("--version=" ++ val)))
  | longEqRepBool (node inherited effVer path recorded pos key val rest opt)
      (hnoeq : '=' ∉ key.toList)
      (hopt : opt ∈ inherited ++ node.options ∧ opt.long = some key)
      (hbool : opt.kind = .bool) (hrep : opt.repeatable = true) :
      ScanSpec env node inherited effVer path false recorded pos (("--" ++ key ++ "=" ++ val) :: rest)
        (.error (.unexpectedOptionValue opt.name))
  | longEqDup (node inherited effVer path recorded pos key val rest opt)
      (hnoeq : '=' ∉ key.toList)
      (hopt : opt ∈ inherited ++ node.options ∧ opt.long = some key)
      (hnonrep : opt.repeatable = false) (hdup : recorded opt.name ≠ []) :
      ScanSpec env node inherited effVer path false recorded pos (("--" ++ key ++ "=" ++ val) :: rest)
        (.error (.duplicateOption opt.name))
  | longEqOk (node inherited effVer path recorded pos key val rest opt v out)
      (hnoeq : '=' ∉ key.toList)
      (hopt : opt ∈ inherited ++ node.options ∧ opt.long = some key)
      (hnotRepBool : ¬ (opt.kind = .bool ∧ opt.repeatable = true))
      (hok : opt.repeatable = true ∨ recorded opt.name = [])
      (hval : DecodeValue opt.kind val v)
      (hrest : ScanSpec env node inherited effVer path false
        (recordOptValue recorded opt.name v) pos rest out) :
      ScanSpec env node inherited effVer path false recorded pos (("--" ++ key ++ "=" ++ val) :: rest) out
  | longEqInvalid (node inherited effVer path recorded pos key val rest opt)
      (hnoeq : '=' ∉ key.toList)
      (hopt : opt ∈ inherited ++ node.options ∧ opt.long = some key)
      (hnotRepBool : ¬ (opt.kind = .bool ∧ opt.repeatable = true))
      (hok : opt.repeatable = true ∨ recorded opt.name = [])
      (hbad : ∀ v, ¬ DecodeValue opt.kind val v) :
      ScanSpec env node inherited effVer path false recorded pos (("--" ++ key ++ "=" ++ val) :: rest)
        (.error (.invalidValue opt.name val))
  | longEqNegBool (node inherited effVer path recorded pos key val rest opt)
      (hnoeq : '=' ∉ key.toList)
      (hneg : IsNegBoolOpt (inherited ++ node.options) key opt) :
      ScanSpec env node inherited effVer path false recorded pos (("--" ++ key ++ "=" ++ val) :: rest)
        (.error (.unexpectedOptionValue opt.name))
  | longEqUnknown (node inherited effVer path recorded pos key val rest)
      (hnoeq : '=' ∉ key.toList)
      (nh : key ≠ "help") (nv : key ≠ "version")
      (hnoLong : ∀ o ∈ inherited ++ node.options, o.long ≠ some key)
      (hnoNeg : ∀ o, ¬ IsNegBoolOpt (inherited ++ node.options) key o) :
      ScanSpec env node inherited effVer path false recorded pos (("--" ++ key ++ "=" ++ val) :: rest)
        (.error (.unknownOption ("--" ++ key ++ "=" ++ val)))
  | longHelp (node inherited effVer path recorded pos rest) :
      ScanSpec env node inherited effVer path false recorded pos ("--help" :: rest)
        (.ok (.help path))
  | longVersion (node inherited v path recorded pos rest) :
      ScanSpec env node inherited (some v) path false recorded pos ("--version" :: rest)
        (.ok (.version path v))
  | longVersionUnknown (node inherited path recorded pos rest) :
      ScanSpec env node inherited none path false recorded pos ("--version" :: rest)
        (.error (.unknownOption "--version"))
  | longDup (node inherited effVer path recorded pos key rest opt)
      (hnoeq : '=' ∉ key.toList)
      (hopt : opt ∈ inherited ++ node.options ∧ opt.long = some key)
      (hnonrep : opt.repeatable = false) (hdup : recorded opt.name ≠ []) :
      ScanSpec env node inherited effVer path false recorded pos (("--" ++ key) :: rest)
        (.error (.duplicateOption opt.name))
  | longBool (node inherited effVer path recorded pos key rest opt out)
      (hnoeq : '=' ∉ key.toList)
      (hopt : opt ∈ inherited ++ node.options ∧ opt.long = some key)
      (hok : opt.repeatable = true ∨ recorded opt.name = [])
      (hbool : opt.kind = .bool)
      (hrest : ScanSpec env node inherited effVer path false
        (recordOptValue recorded opt.name (.bool true)) pos rest out) :
      ScanSpec env node inherited effVer path false recorded pos (("--" ++ key) :: rest) out
  | longMissingVal (node inherited effVer path recorded pos key opt)
      (hnoeq : '=' ∉ key.toList)
      (hopt : opt ∈ inherited ++ node.options ∧ opt.long = some key)
      (hok : opt.repeatable = true ∨ recorded opt.name = [])
      (hkind : opt.kind ≠ .bool) :
      ScanSpec env node inherited effVer path false recorded pos ["--" ++ key]
        (.error (.missingOptionValue opt.name))
  | longValOk (node inherited effVer path recorded pos key raw more opt v out)
      (hnoeq : '=' ∉ key.toList)
      (hopt : opt ∈ inherited ++ node.options ∧ opt.long = some key)
      (hok : opt.repeatable = true ∨ recorded opt.name = [])
      (hkind : opt.kind ≠ .bool)
      (hval : DecodeValue opt.kind raw v)
      (hrest : ScanSpec env node inherited effVer path false
        (recordOptValue recorded opt.name v) pos more out) :
      ScanSpec env node inherited effVer path false recorded pos (("--" ++ key) :: raw :: more) out
  | longValInvalid (node inherited effVer path recorded pos key raw more opt)
      (hnoeq : '=' ∉ key.toList)
      (hopt : opt ∈ inherited ++ node.options ∧ opt.long = some key)
      (hok : opt.repeatable = true ∨ recorded opt.name = [])
      (hkind : opt.kind ≠ .bool)
      (hbad : ∀ v, ¬ DecodeValue opt.kind raw v) :
      ScanSpec env node inherited effVer path false recorded pos (("--" ++ key) :: raw :: more)
        (.error (.invalidValue opt.name raw))
  | longNegDup (node inherited effVer path recorded pos key rest opt)
      (hnoeq : '=' ∉ key.toList)
      (hneg : IsNegBoolOpt (inherited ++ node.options) key opt)
      (hdup : recorded opt.name ≠ []) :
      ScanSpec env node inherited effVer path false recorded pos (("--" ++ key) :: rest)
        (.error (.duplicateOption opt.name))
  | longNegOk (node inherited effVer path recorded pos key rest opt out)
      (hnoeq : '=' ∉ key.toList)
      (hneg : IsNegBoolOpt (inherited ++ node.options) key opt)
      (hfresh : recorded opt.name = [])
      (hrest : ScanSpec env node inherited effVer path false
        (recordOptValue recorded opt.name (.bool false)) pos rest out) :
      ScanSpec env node inherited effVer path false recorded pos (("--" ++ key) :: rest) out
  | longUnknown (node inherited effVer path recorded pos key rest)
      (hne : key ≠ "") (hnoeq : '=' ∉ key.toList)
      (nh : key ≠ "help") (nv : key ≠ "version")
      (hnoLong : ∀ o ∈ inherited ++ node.options, o.long ≠ some key)
      (hnoNeg : ∀ o, ¬ IsNegBoolOpt (inherited ++ node.options) key o) :
      ScanSpec env node inherited effVer path false recorded pos (("--" ++ key) :: rest)
        (.error (.unknownOption ("--" ++ key)))
  | shortErr (node inherited effVer path recorded pos tok c cs rest e)
      (htok : tok.toList = '-' :: c :: cs) (hne : c ≠ '-')
      (hsb : ShortBundleSpec rest.head? node.shortHelp (if node.shortVersion then effVer else none)
        (inherited ++ node.options) (c :: cs) recorded (.error e)) :
      ScanSpec env node inherited effVer path false recorded pos (tok :: rest) (.error e)
  | shortHelp (node inherited effVer path recorded pos tok c cs rest)
      (htok : tok.toList = '-' :: c :: cs) (hne : c ≠ '-')
      (hsb : ShortBundleSpec rest.head? node.shortHelp (if node.shortVersion then effVer else none)
        (inherited ++ node.options) (c :: cs) recorded (.ok .help)) :
      ScanSpec env node inherited effVer path false recorded pos (tok :: rest) (.ok (.help path))
  | shortVersion (node inherited effVer path recorded pos tok c cs rest v)
      (htok : tok.toList = '-' :: c :: cs) (hne : c ≠ '-')
      (hsb : ShortBundleSpec rest.head? node.shortHelp (if node.shortVersion then effVer else none)
        (inherited ++ node.options) (c :: cs) recorded (.ok (.version v))) :
      ScanSpec env node inherited effVer path false recorded pos (tok :: rest) (.ok (.version path v))
  | shortContSame (node inherited effVer path recorded pos tok c cs rest recorded' out)
      (htok : tok.toList = '-' :: c :: cs) (hne : c ≠ '-')
      (hsb : ShortBundleSpec rest.head? node.shortHelp (if node.shortVersion then effVer else none)
        (inherited ++ node.options) (c :: cs) recorded (.ok (.cont false recorded')))
      (hrest : ScanSpec env node inherited effVer path false recorded' pos rest out) :
      ScanSpec env node inherited effVer path false recorded pos (tok :: rest) out
  | shortContNext (node inherited effVer path recorded pos tok c cs nextTok more recorded' out)
      (htok : tok.toList = '-' :: c :: cs) (hne : c ≠ '-')
      (hsb : ShortBundleSpec (some nextTok) node.shortHelp (if node.shortVersion then effVer else none)
        (inherited ++ node.options) (c :: cs) recorded (.ok (.cont true recorded')))
      (hrest : ScanSpec env node inherited effVer path false recorded' pos more out) :
      ScanSpec env node inherited effVer path false recorded pos (tok :: nextTok :: more) out
  | posLeaf (node inherited effVer path recorded pos tok rest out)
      (hpos : IsPositionalToken tok) (hleaf : node.subcommands = [])
      (hrest : ScanSpec env node inherited effVer path false recorded (pos ++ [tok]) rest out) :
      ScanSpec env node inherited effVer path false recorded pos (tok :: rest) out
  | subcommand (node inherited effVer path recorded pos tok rest sub out)
      (hpos : IsPositionalToken tok) (hparent : node.subcommands ≠ [])
      (hsub : sub ∈ node.subcommands ∧ sub.name = tok)
      (hrest : ScanSpec env sub (inherited ++ node.options) (effectiveVersion effVer sub.version)
        (path ++ [tok]) false recorded pos rest out) :
      ScanSpec env node inherited effVer path false recorded pos (tok :: rest) out
  | unknownSubcommand (node inherited effVer path recorded pos tok rest)
      (hpos : IsPositionalToken tok) (hparent : node.subcommands ≠ [])
      (hnone : ∀ sub ∈ node.subcommands, sub.name ≠ tok) :
      ScanSpec env node inherited effVer path false recorded pos (tok :: rest)
        (.error (.unknownSubcommand tok))

/-- Complete declarative specification of `parse spec args env`. -/
inductive ParseSpec (spec : CommandSpec) (args : List String) (env : List (String × String)) :
    Except CmdLineError ParseResult → Prop where
  | invalid (h : ¬ ValidSpec spec) :
      ParseSpec spec args env (.error .invalidSpec)
  | valid (h : ValidSpec spec) (out : Except CmdLineError ParseResult)
      (hscan : ScanSpec env spec [] spec.version [] false (fun _ => []) [] args out) :
      ParseSpec spec args env out

/-- Canonical flag token for `opt`, preferring `--<long>` over `-<short>`. -/
def CanonicalFlag (opt : OptSpec) (tok : String) : Prop :=
  (∃ l, opt.long = some l ∧ tok = "--" ++ l) ∨
  (opt.long = none ∧ ∃ c, opt.short = some c ∧ tok = "-" ++ String.singleton c)

/-- Predicate stating that `opt` declares a truthy boolean default string. -/
def DefaultIsTrue (opt : OptSpec) : Prop :=
  ∃ d, opt.default = some d ∧ DecodeBool d true

/-- Predicate identifying visible options that must appear in `ParsedCmd.options`. -/
def OptEntryRequired (opt : OptSpec) : Prop :=
  opt.required = true ∨ opt.default.isSome = true ∨ (opt.kind = .bool ∧ opt.repeatable = false)

/-- Declarative subcommand path traversal ending at a leaf command with accumulated inherited options. -/
inductive WalkSubcommandsSpec :
    List String → List OptSpec → CommandSpec → Except CmdLineError (List OptSpec × CommandSpec) → Prop where
  | leaf (inherited node) (hleaf : node.subcommands = []) :
      WalkSubcommandsSpec [] inherited node (.ok (inherited, node))
  | missingSub (inherited node) (hparent : node.subcommands ≠ []) :
      WalkSubcommandsSpec [] inherited node (.error (.missingArgument node.name))
  | step (seg rest inherited node sub out)
      (hsub : sub ∈ node.subcommands ∧ sub.name = seg)
      (hrest : WalkSubcommandsSpec rest (inherited ++ node.options) sub out) :
      WalkSubcommandsSpec (seg :: rest) inherited node out
  | unknownSub (seg rest inherited node)
      (hnone : ∀ sub ∈ node.subcommands, sub.name ≠ seg) :
      WalkSubcommandsSpec (seg :: rest) inherited node (.error (.unknownSubcommand seg))

/-- Left-to-right type check and canonical formatting for a list of option or argument values. -/
inductive FormatTypedVals (name : String) (kind : ValueKind) :
    List OptValue → Except CmdLineError (List String) → Prop where
  | nil : FormatTypedVals name kind [] (.ok [])
  | consOk (v rest s restOut) :
      ValueHasKind kind v →
      FormatValue v s →
      FormatTypedVals name kind rest restOut →
      FormatTypedVals name kind (v :: rest) (restOut.map (s :: ·))
  | consErr (v rest s) :
      ¬ ValueHasKind kind v →
      FormatValue v s →
      FormatTypedVals name kind (v :: rest) (.error (.invalidValue name s))

/-- Declarative canonical rendering of a single present option entry. -/
inductive RenderOptValsSpec (opt : OptSpec) :
    List OptValue → Except CmdLineError (List String) → Prop where
  | empty : RenderOptValsSpec opt [] (.error (.missingOption opt.name))
  | duplicate (v1 v2 vs) (hnonrep : opt.repeatable = false) :
      RenderOptValsSpec opt (v1 :: v2 :: vs) (.error (.duplicateOption opt.name))
  | repBoolOk (vals flag) (hbool : opt.kind = .bool) (hrep : opt.repeatable = true)
      (hne : vals ≠ []) (hall : ∀ v ∈ vals, v = .bool true) (hflag : CanonicalFlag opt flag) :
      RenderOptValsSpec opt vals (.ok (vals.map fun _ => flag))
  | repBoolErr (pre bad suf s) (hbool : opt.kind = .bool) (hrep : opt.repeatable = true)
      (hall : ∀ v ∈ pre, v = .bool true) (hbad : bad ≠ .bool true) (hfmt : FormatValue bad s) :
      RenderOptValsSpec opt (pre ++ bad :: suf) (.error (.invalidValue opt.name s))
  | boolTrue (flag) (hbool : opt.kind = .bool) (hnonrep : opt.repeatable = false)
      (hflag : CanonicalFlag opt flag) :
      RenderOptValsSpec opt [.bool true] (.ok [flag])
  | boolFalseNeg (l) (hbool : opt.kind = .bool) (hnonrep : opt.repeatable = false)
      (hneed : opt.required = true ∨ DefaultIsTrue opt) (hlong : opt.long = some l) :
      RenderOptValsSpec opt [.bool false] (.ok ["--no-" ++ l])
  | boolFalseNoLong (hbool : opt.kind = .bool) (hnonrep : opt.repeatable = false)
      (hneed : opt.required = true ∨ DefaultIsTrue opt) (hlong : opt.long = none) :
      RenderOptValsSpec opt [.bool false] (.error (.invalidValue opt.name "false"))
  | boolFalseOmit (hbool : opt.kind = .bool) (hnonrep : opt.repeatable = false)
      (hreq : opt.required = false) (hdef : ¬ DefaultIsTrue opt) :
      RenderOptValsSpec opt [.bool false] (.ok [])
  | boolBadType (v s) (hbool : opt.kind = .bool) (hnonrep : opt.repeatable = false)
      (hnotBool : ∀ b, v ≠ .bool b) (hfmt : FormatValue v s) :
      RenderOptValsSpec opt [v] (.error (.invalidValue opt.name s))
  | nonBool (vals flag rawOut) (hkind : opt.kind ≠ .bool) (hne : vals ≠ [])
      (hcard : opt.repeatable = true ∨ vals.length = 1) (hflag : CanonicalFlag opt flag)
      (hfmt : FormatTypedVals opt.name opt.kind vals rawOut) :
      RenderOptValsSpec opt vals (rawOut.map (List.flatMap fun s => [flag, s]))

/-- Declarative canonical rendering of `ParsedCmd.options` aligned with visible declaration order. -/
inductive RenderOptionsSpec :
    List OptSpec → List (String × List OptValue) → Except CmdLineError (List String) → Prop where
  | nilOk : RenderOptionsSpec [] [] (.ok [])
  | nilUnknown (k vals rest) : RenderOptionsSpec [] ((k, vals) :: rest) (.error (.unknownOption k))
  | presentErr (opt restV vals restE e) :
      RenderOptValsSpec opt vals (.error e) →
      RenderOptionsSpec (opt :: restV) ((opt.name, vals) :: restE) (.error e)
  | presentOk (opt restV vals restE toks restOut) :
      RenderOptValsSpec opt vals (.ok toks) →
      RenderOptionsSpec restV restE restOut →
      RenderOptionsSpec (opt :: restV) ((opt.name, vals) :: restE) (restOut.map (toks ++ ·))
  | absentErr (opt restV entries) :
      (∀ vals restE, entries ≠ (opt.name, vals) :: restE) →
      OptEntryRequired opt →
      RenderOptionsSpec (opt :: restV) entries (.error (.missingOption opt.name))
  | absentSkip (opt restV entries out) :
      (∀ vals restE, entries ≠ (opt.name, vals) :: restE) →
      ¬ OptEntryRequired opt →
      RenderOptionsSpec restV entries out →
      RenderOptionsSpec (opt :: restV) entries out

/-- Declarative canonical rendering of `ParsedCmd.args` tracking the first omitted optional argument. -/
inductive RenderPosArgsSpec :
    List ArgSpec → List (String × List OptValue) → Option String → Except CmdLineError (List String) → Prop where
  | nilOk (omitted?) : RenderPosArgsSpec [] [] omitted? (.ok [])
  | nilExtra (k vals rest omitted?) :
      RenderPosArgsSpec [] ((k, vals) :: rest) omitted? (.error (.unexpectedArgument k))
  | presentEmpty (arg restS restE omitted?) :
      RenderPosArgsSpec (arg :: restS) ((arg.name, []) :: restE) omitted?
        (.error (.missingArgument arg.name))
  | presentMultiNonVar (arg restS v1 v2 vs restE omitted?) :
      arg.variadic = false →
      RenderPosArgsSpec (arg :: restS) ((arg.name, v1 :: v2 :: vs) :: restE) omitted?
        (.error (.unexpectedArgument arg.name))
  | presentAfterOmitDefault (arg restS d dv restE missingName out) :
      arg.variadic = false → arg.default = some d → DecodeValue arg.kind d dv →
      RenderPosArgsSpec restS restE (some missingName) out →
      RenderPosArgsSpec (arg :: restS) ((arg.name, [dv]) :: restE) (some missingName) out
  | presentAfterOmitErr (arg restS vals restE missingName) :
      vals ≠ [] → (arg.variadic = true ∨ vals.length = 1) →
      ¬ (arg.variadic = false ∧ ∃ d dv, arg.default = some d ∧ DecodeValue arg.kind d dv ∧ vals = [dv]) →
      RenderPosArgsSpec (arg :: restS) ((arg.name, vals) :: restE) (some missingName)
        (.error (.missingArgument missingName))
  | presentErr (arg restS vals restE e) :
      vals ≠ [] → (arg.variadic = true ∨ vals.length = 1) →
      FormatTypedVals arg.name arg.kind vals (.error e) →
      RenderPosArgsSpec (arg :: restS) ((arg.name, vals) :: restE) none (.error e)
  | presentOk (arg restS vals restE toks restOut) :
      vals ≠ [] → (arg.variadic = true ∨ vals.length = 1) →
      FormatTypedVals arg.name arg.kind vals (.ok toks) →
      RenderPosArgsSpec restS restE none restOut →
      RenderPosArgsSpec (arg :: restS) ((arg.name, vals) :: restE) none (restOut.map (toks ++ ·))
  | absentErr (arg restS entries omitted?) :
      (∀ vals restE, entries ≠ (arg.name, vals) :: restE) →
      (arg.required = true ∨ arg.default.isSome = true) →
      RenderPosArgsSpec (arg :: restS) entries omitted? (.error (.missingArgument arg.name))
  | absentSkip (arg restS entries omitted? out) :
      (∀ vals restE, entries ≠ (arg.name, vals) :: restE) →
      arg.required = false → arg.default = none →
      RenderPosArgsSpec restS entries (omitted?.or (some arg.name)) out →
      RenderPosArgsSpec (arg :: restS) entries omitted? out

/-- Return whether `s` begins with `'-'`. -/
def startsWithDash (s : String) : Bool :=
  s.toList.head? == some '-'

/-- Complete declarative specification of `renderArgs spec cmd`. -/
inductive RenderSpec (spec : CommandSpec) (cmd : ParsedCmd) :
    Except CmdLineError (List String) → Prop where
  | invalid (h : ¬ ValidSpec spec) :
      RenderSpec spec cmd (.error .invalidSpec)
  | walkErr (h : ValidSpec spec) (e : CmdLineError)
      (hwalk : WalkSubcommandsSpec cmd.subcommandPath [] spec (.error e)) :
      RenderSpec spec cmd (.error e)
  | optsErr (h : ValidSpec spec) (inherited : List OptSpec) (leaf : CommandSpec) (e : CmdLineError)
      (hwalk : WalkSubcommandsSpec cmd.subcommandPath [] spec (.ok (inherited, leaf)))
      (hopts : RenderOptionsSpec (inherited ++ leaf.options) cmd.options (.error e)) :
      RenderSpec spec cmd (.error e)
  | argsErr (h : ValidSpec spec) (inherited : List OptSpec) (leaf : CommandSpec)
      (optToks : List String) (e : CmdLineError)
      (hwalk : WalkSubcommandsSpec cmd.subcommandPath [] spec (.ok (inherited, leaf)))
      (hopts : RenderOptionsSpec (inherited ++ leaf.options) cmd.options (.ok optToks))
      (hargs : RenderPosArgsSpec leaf.args cmd.args none (.error e)) :
      RenderSpec spec cmd (.error e)
  | ok (h : ValidSpec spec) (inherited : List OptSpec) (leaf : CommandSpec)
      (optToks posToks : List String)
      (hwalk : WalkSubcommandsSpec cmd.subcommandPath [] spec (.ok (inherited, leaf)))
      (hopts : RenderOptionsSpec (inherited ++ leaf.options) cmd.options (.ok optToks))
      (hargs : RenderPosArgsSpec leaf.args cmd.args none (.ok posToks)) :
      RenderSpec spec cmd (.ok (cmd.subcommandPath ++ optToks ++
        (if posToks.any startsWithDash then ["--"] else []) ++ posToks))

private theorem parseBoolStr_eq_some_iff (s : String) (b : Bool) :
    Impl.parseBoolStr s = some b ↔ DecodeBool s b := by
  unfold Impl.parseBoolStr DecodeBool asciiLower
  rw [asciiLowerGo_eq, List.reverse_nil, List.nil_append]
  have hmem : ∀ (cs : List Char) (lit : String),
      String.ofList cs = lit ↔ cs = lit.toList := by
    intro cs lit
    exact ⟨fun h => by rw [← h, String.toList_ofList], fun h => by rw [h, String.ofList_toList]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, hmem]
  have l1 : "true".toList = ['t', 'r', 'u', 'e'] := rfl
  have l2 : "1".toList = ['1'] := rfl
  have l3 : "yes".toList = ['y', 'e', 's'] := rfl
  have l4 : "on".toList = ['o', 'n'] := rfl
  have l5 : "false".toList = ['f', 'a', 'l', 's', 'e'] := rfl
  have l6 : "0".toList = ['0'] := rfl
  have l7 : "no".toList = ['n', 'o'] := rfl
  have l8 : "off".toList = ['o', 'f', 'f'] := rfl
  rw [l1, l2, l3, l4, l5, l6, l7, l8]
  generalize s.toList.map asciiLowerChar = xs
  split <;> cases b <;> simp_all

private theorem parseNatDigits_eq_some_iff (cs : List Char) (acc n : Nat) :
    Impl.parseNatDigits cs acc = some n ↔
      (∀ c ∈ cs, '0' ≤ c ∧ c ≤ '9') ∧
      cs.foldl (fun a c => a * 10 + (c.toNat - 0x30)) acc = n := by
  induction cs generalizing acc with
  | nil => simp [Impl.parseNatDigits]
  | cons c rest ih =>
    unfold Impl.parseNatDigits
    by_cases h : '0' ≤ c ∧ c ≤ '9'
    · simp [h, ih]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, h, ↓reduceIte, reduceCtorEq,
        List.mem_cons, forall_eq_or_imp, false_iff]
      rintro ⟨⟨hc, _⟩, _⟩
      exact hc

private theorem parseNatChars_eq_some_iff (cs : List Char) (n : Nat) :
    Impl.parseNatChars cs = some n ↔
      cs ≠ [] ∧ (∀ c ∈ cs, '0' ≤ c ∧ c ≤ '9') ∧
      cs.foldl (fun a c => a * 10 + (c.toNat - 0x30)) 0 = n := by
  cases cs with
  | nil => simp [Impl.parseNatChars]
  | cons c rest =>
    unfold Impl.parseNatChars
    by_cases h : '0' ≤ c ∧ c ≤ '9'
    · simp [h, parseNatDigits_eq_some_iff]
    · simp [h]

private theorem parseIntChars_eq_some_iff (s : String) (i : Int) :
    Impl.parseIntChars s.toList = some i ↔ DecodeInt s i := by
  unfold DecodeInt DecodeNat ParsesNat
  cases h : s.toList with
  | nil => simp [Impl.parseIntChars]
  | cons c rest =>
    by_cases hdash : c = '-'
    · subst hdash
      have hnotdig : ¬ ('0' ≤ '-' ∧ '-' ≤ '9') := by decide
      simp only [Impl.parseIntChars, String.toList_ofList]
      cases hnat : Impl.parseNatChars rest with
      | none =>
        simp only [reduceCtorEq, false_iff, not_or]
        constructor
        · rintro ⟨n, ⟨⟨_, hall⟩, _⟩, _⟩
          exact hnotdig (hall '-' (List.mem_cons_self ..))
        · rintro ⟨r, n, hr, hpn, _⟩
          cases hr
          have := (parseNatChars_eq_some_iff rest n).mpr ⟨hpn.1.1, hpn.1.2, hpn.2⟩
          rw [hnat] at this
          cases this
      | some n =>
        obtain ⟨hne, hall, hfold⟩ := (parseNatChars_eq_some_iff rest n).mp hnat
        simp only [Option.some.injEq]
        constructor
        · rintro rfl
          exact Or.inr ⟨rest, n, rfl, ⟨⟨hne, hall⟩, hfold⟩, rfl⟩
        · rintro (⟨_, ⟨⟨_, ha⟩, _⟩, _⟩ | ⟨r, m, hr, hpn, rfl⟩)
          · exact False.elim (hnotdig (ha '-' (List.mem_cons_self ..)))
          · cases hr
            have hm := (parseNatChars_eq_some_iff rest m).mpr ⟨hpn.1.1, hpn.1.2, hpn.2⟩
            rw [hnat, Option.some.injEq] at hm
            rw [hm]
    · have heqInt : Impl.parseIntChars (c :: rest) =
          match Impl.parseNatChars (c :: rest) with
          | some n => some (Int.ofNat n)
          | none => none := by
        unfold Impl.parseIntChars
        split
        · rename_i heq; cases heq
        · rename_i r heq; cases heq; exact False.elim (hdash rfl)
        · rfl
      rw [heqInt]
      cases hnat : Impl.parseNatChars (c :: rest) with
      | none =>
        simp only [reduceCtorEq, false_iff, not_or]
        constructor
        · rintro ⟨n, ⟨⟨hne, hall⟩, hfold⟩, _⟩
          have := (parseNatChars_eq_some_iff (c :: rest) n).mpr ⟨hne, hall, hfold⟩
          rw [hnat] at this
          cases this
        · rintro ⟨r, _, hr, _⟩
          cases hr
          exact hdash rfl
      | some n =>
        obtain ⟨hne, hall, hfold⟩ := (parseNatChars_eq_some_iff (c :: rest) n).mp hnat
        simp only [Option.some.injEq]
        constructor
        · rintro rfl
          exact Or.inl ⟨n, ⟨⟨hne, hall⟩, hfold⟩, rfl⟩
        · rintro (⟨m, ⟨⟨_, ha⟩, hf⟩, rfl⟩ | ⟨r, _, hr, _⟩)
          · have hm := (parseNatChars_eq_some_iff (c :: rest) m).mpr ⟨hne, ha, hf⟩
            rw [hnat, Option.some.injEq] at hm
            rw [hm]
          · cases hr
            exact False.elim (hdash rfl)

private theorem parseValue_eq_some_iff (kind : ValueKind) (raw : String) (v : OptValue) :
    Impl.parseValue kind raw = some v ↔ DecodeValue kind raw v := by
  cases kind with
  | string =>
    simp [Impl.parseValue, DecodeValue, eq_comm]
  | bool =>
    unfold Impl.parseValue DecodeValue
    cases hb : Impl.parseBoolStr raw with
    | none =>
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro b hdb _
      have := (parseBoolStr_eq_some_iff raw b).mpr hdb
      rw [hb] at this
      cases this
    | some b =>
      have hdb := (parseBoolStr_eq_some_iff raw b).mp hb
      constructor
      · intro h; cases h; exact ⟨b, hdb, rfl⟩
      · rintro ⟨b', hdb', rfl⟩
        have heq := (parseBoolStr_eq_some_iff raw b').mpr hdb'
        rw [hb, Option.some.injEq] at heq
        rw [heq]
  | nat =>
    unfold Impl.parseValue DecodeValue DecodeNat ParsesNat
    cases hn : Impl.parseNatChars raw.toList with
    | none =>
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro n ⟨⟨hne, hall⟩, hfold⟩ _
      have := (parseNatChars_eq_some_iff raw.toList n).mpr ⟨hne, hall, hfold⟩
      rw [hn] at this
      cases this
    | some n =>
      obtain ⟨hne, hall, hfold⟩ := (parseNatChars_eq_some_iff raw.toList n).mp hn
      constructor
      · intro h; cases h; exact ⟨n, ⟨⟨hne, hall⟩, hfold⟩, rfl⟩
      · rintro ⟨m, ⟨⟨hm1, hm2⟩, hm3⟩, rfl⟩
        have heq := (parseNatChars_eq_some_iff raw.toList m).mpr ⟨hm1, hm2, hm3⟩
        rw [hn, Option.some.injEq] at heq
        rw [heq]
  | int =>
    unfold Impl.parseValue DecodeValue
    cases hi : Impl.parseIntChars raw.toList with
    | none =>
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro i hdi _
      have := (parseIntChars_eq_some_iff raw i).mpr hdi
      rw [hi] at this
      cases this
    | some i =>
      have hdi := (parseIntChars_eq_some_iff raw i).mp hi
      constructor
      · intro h; cases h; exact ⟨i, hdi, rfl⟩
      · rintro ⟨j, hdj, rfl⟩
        have heq := (parseIntChars_eq_some_iff raw j).mpr hdj
        rw [hi, Option.some.injEq] at heq
        rw [heq]
  | choice opts =>
    unfold Impl.parseValue DecodeValue
    by_cases hc : Impl.containsStr raw opts = true
    · simp [hc, (containsStr_iff raw opts).mp hc, eq_comm]
    · have hnot : raw ∉ opts := fun hm => hc ((containsStr_iff raw opts).mpr hm)
      simp [hc, hnot]

private theorem parseValue_eq_none_iff (kind : ValueKind) (raw : String) :
    Impl.parseValue kind raw = none ↔ ∀ v, ¬ DecodeValue kind raw v := by
  cases hp : Impl.parseValue kind raw with
  | none =>
    simp only [true_iff]
    intro v hdv
    have := (parseValue_eq_some_iff kind raw v).mpr hdv
    rw [hp] at this
    cases this
  | some v =>
    simp only [reduceCtorEq, false_iff]
    intro hall
    exact hall v ((parseValue_eq_some_iff kind raw v).mp hp)

private theorem formatNatAux_allDigits (n : Nat) :
    ∀ c ∈ Impl.formatNatAux n [], '0' ≤ c ∧ c ≤ '9' := by
  unfold Impl.formatNatAux
  by_cases h : n < 10
  · simp [h, digitChar_isDigit n h]
  · simp only [h, ↓reduceDIte]
    rw [formatNatAux_eq_append]
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact formatNatAux_allDigits (n / 10) c h1
    · simp only [List.mem_singleton] at h2
      subst h2
      exact digitChar_isDigit (n % 10) (Nat.mod_lt n (by omega))
termination_by n

private theorem formatNatAux_head_ne_zero (n : Nat) (hn : n ≠ 0) :
    ∀ c cs, Impl.formatNatAux n [] = c :: cs → c ≠ '0' := by
  unfold Impl.formatNatAux
  by_cases h : n < 10
  · simp only [h, ↓reduceDIte]
    intro c cs heq
    cases heq
    match n, h, hn with
    | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _
    | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _ => decide
  · simp only [h, ↓reduceDIte]
    rw [formatNatAux_eq_append]
    obtain ⟨c0, r0, heq0, _⟩ := formatNatAux_head_digit (n / 10)
    have hne0 := formatNatAux_head_ne_zero (n / 10) (by omega) c0 r0 heq0
    intro c cs heq
    rw [heq0] at heq
    cases heq
    exact hne0
termination_by n

private theorem digits_foldl_ge (cs : List Char) (acc : Nat) :
    acc * 10 ^ cs.length ≤ cs.foldl (fun a c => a * 10 + (c.toNat - 0x30)) acc := by
  induction cs generalizing acc with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    have h := ih (acc * 10 + (c.toNat - 0x30))
    have hmul : acc * 10 * 10 ^ rest.length ≤ (acc * 10 + (c.toNat - 0x30)) * 10 ^ rest.length :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    rw [← Nat.mul_assoc, Nat.mul_right_comm]
    exact Nat.le_trans hmul h

private theorem char_eq_digitChar (c : Char) (hdig : '0' ≤ c ∧ c ≤ '9') :
    c = Impl.digitChar (c.toNat - 0x30) := by
  unfold Impl.digitChar Char.ofNat
  have hlo : 0x30 ≤ c.toNat := hdig.1
  have hhi : c.toNat ≤ 0x39 := hdig.2
  have hv : Nat.isValidChar (c.toNat - 0x30 + 0x30) := Or.inl (by omega)
  simp only [hv, ↓reduceDIte]
  exact Char.ext (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
    change c.toNat = c.toNat - 0x30 + 0x30
    omega)))

private theorem formatNatAux_unique (n : Nat) (cs : List Char)
    (hall : ∀ c ∈ cs, '0' ≤ c ∧ c ≤ '9')
    (hfold : cs.foldl (fun a c => a * 10 + (c.toNat - 0x30)) 0 = n)
    (c : Char) (rest : List Char) (hcs : cs = c :: rest)
    (hzero : n = 0 → rest = []) (hnz : n ≠ 0 → c ≠ '0') :
    Impl.formatNatAux n [] = cs := by
  by_cases hlt : n < 10
  · rw [Impl.formatNatAux, dite_eq_left_iff.mpr (fun h => absurd hlt h)]
    by_cases hz : n = 0
    · subst hz
      have hr : rest = [] := hzero rfl
      subst hcs hr
      have hc := hall c (List.mem_cons_self ..)
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add] at hfold
      rw [← hfold, ← char_eq_digitChar c hc]
    · have hr : rest = [] := by
        cases hrest : rest with
        | nil => rfl
        | cons r rs =>
          subst hcs hrest
          have hc := hall c (List.mem_cons_self ..)
          have hne : c.toNat ≠ 0x30 := fun h => hnz hz (Char.ext (UInt32.eq_of_toBitVec_eq
            (BitVec.eq_of_toNat_eq h)))
          have hge1 : 1 ≤ c.toNat - 0x30 := by
            have : 0x30 ≤ c.toNat := hc.1
            omega
          simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add] at hfold
          have hlb := digits_foldl_ge rs ((c.toNat - 0x30) * 10 + (r.toNat - 0x30))
          have hpow : 1 ≤ 10 ^ rs.length := Nat.one_le_pow _ _ (by decide)
          have : 10 ≤ ((c.toNat - 0x30) * 10 + (r.toNat - 0x30)) * 10 ^ rs.length :=
            Nat.le_trans (by omega) (Nat.mul_le_mul_left _ hpow)
          omega
      subst hcs hr
      have hc := hall c (List.mem_cons_self ..)
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add] at hfold
      rw [← hfold, ← char_eq_digitChar c hc]
  · rw [Impl.formatNatAux, dite_eq_right_iff.mpr (fun h => absurd h hlt), formatNatAux_eq_append]
    have ⟨init, d, hinit⟩ : ∃ init d, cs = init ++ [d] := by
      cases hrev : cs.reverse with
      | nil =>
        have := congrArg List.length hrev
        simp [hcs] at this
      | cons d rinit =>
        refine ⟨rinit.reverse, d, ?_⟩
        have := congrArg List.reverse hrev
        simpa using this
    subst hinit
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hfold
    have hd : '0' ≤ d ∧ d ≤ '9' := hall d (List.mem_append_right _ (List.mem_singleton_self _))
    have hdVal : d.toNat - 0x30 < 10 := by
      have h1 : 0x30 ≤ d.toNat := hd.1
      have h2 : d.toNat ≤ 0x39 := hd.2
      omega
    have hdiv : init.foldl (fun a c => a * 10 + (c.toNat - 0x30)) 0 = n / 10 := by omega
    have hmod : d.toNat - 0x30 = n % 10 := by omega
    cases init with
    | nil =>
      simp at hdiv
      omega
    | cons c0 r0 =>
      simp only [List.cons_append, List.cons.injEq] at hcs
      obtain ⟨rfl, _⟩ := hcs
      have hrec := formatNatAux_unique (n / 10) (c0 :: r0)
        (fun x hx => hall x (List.mem_append_left _ hx))
        hdiv c0 r0 rfl (fun hz => by omega) (fun _ => hnz (by omega))
      rw [hrec, ← hmod, ← char_eq_digitChar d hd]
termination_by n

private theorem formatNat_iff (n : Nat) (s : String) :
    String.ofList (Impl.formatNatAux n []) = s ↔ FormatNat n s := by
  constructor
  · rintro rfl
    obtain ⟨c, cs, heq, _⟩ := formatNatAux_head_digit n
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, c, cs, by rw [String.toList_ofList, heq], ?_, ?_⟩
    · rw [String.toList_ofList, heq]; simp
    · rw [String.toList_ofList]; exact formatNatAux_allDigits n
    · rw [String.toList_ofList]
      have h := parseNatDigits_formatNatAux n 0
      simp only [Nat.zero_mul, Nat.zero_add] at h
      exact ((parseNatDigits_eq_some_iff (Impl.formatNatAux n []) 0 n).mp h).2
    · intro hz
      subst hz
      simp [Impl.formatNatAux] at heq
      exact heq.2
    · intro hnz
      exact formatNatAux_head_ne_zero n hnz c cs heq
  · rintro ⟨⟨⟨_, hall⟩, hfold⟩, c, cs, hcs, hzero, hnz⟩
    apply String.toList_inj.mp
    rw [String.toList_ofList]
    exact formatNatAux_unique n s.toList hall hfold c cs hcs hzero hnz

private theorem formatValue_iff (v : OptValue) (s : String) :
    Impl.formatValue v = s ↔ FormatValue v s := by
  cases v with
  | string _ | choice _ => simp [Impl.formatValue, FormatValue, eq_comm]
  | bool b => cases b <;> simp [Impl.formatValue, FormatValue, eq_comm]
  | nat n => exact formatNat_iff n s
  | int i =>
    cases i with
    | ofNat n => exact formatNat_iff n s
    | negSucc k =>
      unfold Impl.formatValue Impl.formatInt FormatValue FormatInt
      constructor
      · rintro rfl
        refine ⟨String.ofList (Impl.formatNatAux (k + 1) []), (formatNat_iff _ _).mp rfl, ?_⟩
        apply String.toList_inj.mp
        simp [String.toList_append]
      · rintro ⟨digits, hfmt, rfl⟩
        rw [← (formatNat_iff (k + 1) digits).mpr hfmt]
        apply String.toList_inj.mp
        simp [String.toList_append]

private theorem valueMatchesKind_iff (kind : ValueKind) (v : OptValue) :
    Impl.valueMatchesKind kind v = true ↔ ValueHasKind kind v := by
  cases kind <;> cases v <;> simp [Impl.valueMatchesKind, ValueHasKind, containsStr_iff]

private theorem splitLongEq_eq_some_iff (body keyRev : List Char) (key val : String)
    (hrev : '=' ∉ keyRev) :
    Impl.splitLongEq body keyRev = some (key, val) ↔
      ∃ pre suf, body = pre ++ '=' :: suf ∧ '=' ∉ pre ∧
        key = String.ofList (keyRev.reverse ++ pre) ∧ val = String.ofList suf := by
  induction body generalizing keyRev with
  | nil => simp [Impl.splitLongEq]
  | cons c rest ih =>
    by_cases heq : c = '='
    · subst heq
      simp only [Impl.splitLongEq, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨[], rest, rfl, by simp, by simp, rfl⟩
      · rintro ⟨pre, suf, hbody, hno, hk, hv⟩
        cases pre with
        | nil => cases hbody; simp [hk, hv]
        | cons p ps => cases hbody; exact False.elim (hno (List.mem_cons_self ..))
    · have hstep : Impl.splitLongEq (c :: rest) keyRev = Impl.splitLongEq rest (c :: keyRev) := by
        rw [Impl.splitLongEq.eq_def]
        split
        · rename_i h; cases h
        · rename_i r h; cases h; exact False.elim (heq rfl)
        · rename_i h; cases h; rfl
      rw [hstep, ih (c :: keyRev) (by simp [Ne.symm heq, hrev])]
      constructor
      · rintro ⟨pre, suf, rfl, hno, hk, hv⟩
        refine ⟨c :: pre, suf, rfl, by simp [Ne.symm heq, hno], ?_, hv⟩
        simpa [List.append_assoc] using hk
      · rintro ⟨pre, suf, hbody, hno, hk, hv⟩
        cases pre with
        | nil => cases hbody; exact False.elim (heq rfl)
        | cons p ps =>
          cases hbody
          refine ⟨ps, suf, rfl, fun hm => hno (List.mem_cons_of_mem _ hm), ?_, hv⟩
          simpa [List.append_assoc] using hk

private theorem splitLongEq_nil_some_iff (body : List Char) (key val : String) :
    Impl.splitLongEq body [] = some (key, val) ↔
      body = key.toList ++ '=' :: val.toList ∧ '=' ∉ key.toList := by
  rw [splitLongEq_eq_some_iff body [] key val (by simp)]
  constructor
  · rintro ⟨pre, suf, rfl, hno, rfl, rfl⟩
    simp [hno]
  · rintro ⟨rfl, hno⟩
    exact ⟨key.toList, val.toList, rfl, hno, by simp, by simp⟩

private theorem splitLongEq_nil_none_iff (body : List Char) :
    Impl.splitLongEq body [] = none ↔ '=' ∉ body := by
  constructor
  · intro hnone hmem
    obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hmem
    have recFirst : ∀ xs : List Char, '=' ∈ xs → ∃ p s, xs = p ++ '=' :: s ∧ '=' ∉ p := by
      intro xs hm
      induction xs with
      | nil => cases hm
      | cons x xr ih =>
        by_cases hx : x = '='
        · subst hx; exact ⟨[], xr, rfl, by simp⟩
        · rcases List.mem_cons.mp hm with rfl | hmr
          · exact False.elim (hx rfl)
          · obtain ⟨p, s, rfl, hnp⟩ := ih hmr
            exact ⟨x :: p, s, rfl, by simp [Ne.symm hx, hnp]⟩
    obtain ⟨p, s, hps, hnp⟩ := recFirst (pre ++ '=' :: suf) hmem
    have hsome := (splitLongEq_nil_some_iff (pre ++ '=' :: suf) (String.ofList p) (String.ofList s)).mpr
      ⟨by simpa using hps, by simpa using hnp⟩
    rw [hnone] at hsome
    cases hsome
  · exact fun hno => splitLongEq_none_of_no_eq body [] fun c hc he => hno (he ▸ hc)

private theorem findNegBool_some_full (key : String) (opts : List OptSpec) (opt : OptSpec)
    (h : Impl.findNegBool key opts = some opt) :
    IsNegBoolOpt opts key opt := by
  induction opts with
  | nil => simp [Impl.findNegBool] at h
  | cons o rest ih =>
    unfold Impl.findNegBool at h
    by_cases hbr : o.kind = .bool ∧ o.repeatable = false
    · simp only [hbr.1, hbr.2, beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte] at h
      cases hol : o.long with
      | none =>
        simp only [hol] at h
        obtain ⟨hm, hk, hr, l, hl, hkey⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hm, hk, hr, l, hl, hkey⟩
      | some l =>
        simp only [hol] at h
        by_cases heq : "no-" ++ l = key
        · simp [heq] at h
          subst h
          exact ⟨List.mem_cons_self .., hbr.1, hbr.2, l, hol, heq.symm⟩
        · simp [heq] at h
          obtain ⟨hm, hk, hr, l', hl', hkey⟩ := ih h
          exact ⟨List.mem_cons_of_mem _ hm, hk, hr, l', hl', hkey⟩
    · have hf : (o.kind == .bool && !o.repeatable) = false := by simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hm, hk, hr, l, hl, hkey⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hk, hr, l, hl, hkey⟩

private theorem findNegBool_none_iff (key : String) (opts : List OptSpec) :
    Impl.findNegBool key opts = none ↔ ∀ o, ¬ IsNegBoolOpt opts key o := by
  induction opts with
  | nil => simp [Impl.findNegBool, IsNegBoolOpt]
  | cons o rest ih =>
    constructor
    · intro h x hx
      rcases hx with ⟨hmem, hk, hr, l, hl, rfl⟩
      cases hmem with
      | head => simp [Impl.findNegBool, hk, hr, hl] at h
      | tail _ hmem =>
        unfold Impl.findNegBool at h
        by_cases hbr : o.kind = .bool ∧ o.repeatable = false
        · simp only [hbr.1, hbr.2, beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte] at h
          cases hol : o.long with
          | none =>
            simp only [hol] at h
            exact (ih.mp h) x ⟨hmem, hk, hr, l, hl, rfl⟩
          | some l' =>
            simp only [hol] at h
            by_cases heq : "no-" ++ l' = "no-" ++ l
            · simp [heq] at h
            · simp [heq] at h
              exact (ih.mp h) x ⟨hmem, hk, hr, l, hl, rfl⟩
        · have hf : (o.kind == .bool && !o.repeatable) = false := by simp_all
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
          exact (ih.mp h) x ⟨hmem, hk, hr, l, hl, rfl⟩
    · intro hall
      unfold Impl.findNegBool
      have hrest : Impl.findNegBool key rest = none :=
        ih.mpr fun x ⟨hm, hk, hr, l, hl, hkey⟩ => hall x ⟨List.mem_cons_of_mem _ hm, hk, hr, l, hl, hkey⟩
      by_cases hbr : o.kind = .bool ∧ o.repeatable = false
      · simp only [hbr.1, hbr.2, beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]
        cases hol : o.long with
        | none => exact hrest
        | some l =>
          by_cases heq : "no-" ++ l = key
          · exact False.elim (hall o ⟨List.mem_cons_self .., hbr.1, hbr.2, l, hol, heq.symm⟩)
          · simp [heq, hrest]
      · have hf : (o.kind == .bool && !o.repeatable) = false := by simp_all
        simp [hf, hrest]

private theorem findByShort_none_iff (c : Char) (opts : List OptSpec) :
    Impl.findByShort c opts = none ↔ ∀ o ∈ opts, o.short ≠ some c := by
  induction opts with
  | nil => simp [Impl.findByShort]
  | cons o rest ih =>
    unfold Impl.findByShort
    by_cases h : o.short = some c
    · simp [h]
    · simp [h, ih]

private theorem findSubcommand_unique (subs : List CommandSpec) (sub : CommandSpec) (name : String)
    (hmem : sub ∈ subs) (hname : sub.name = name)
    (hnodup : (subs.map CommandSpec.name).Nodup) :
    Impl.findSubcommand name subs = some sub := by
  induction subs with
  | nil => cases hmem
  | cons s rest ih =>
    unfold Impl.findSubcommand
    cases hmem with
    | head => simp [hname]
    | tail _ htail =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      have hne : s.name ≠ name := by
        intro heq
        subst heq
        exact hnodup.1 (List.mem_map.mpr ⟨sub, htail, hname⟩)
      simp [hne, ih htail hnodup.2]

private theorem findSubcommand_none_iff (name : String) (subs : List CommandSpec) :
    Impl.findSubcommand name subs = none ↔ ∀ s ∈ subs, s.name ≠ name := by
  induction subs with
  | nil => simp [Impl.findSubcommand]
  | cons s rest ih =>
    unfold Impl.findSubcommand
    by_cases h : s.name = name
    · simp [h]
    · simp [h, ih]

private theorem lookupEnv_eq_lookup (k : String) (env : List (String × String)) :
    Impl.lookupEnv k env = env.lookup k := by
  induction env with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k', v⟩
    unfold Impl.lookupEnv List.lookup
    by_cases h : k' = k
    · subst h; simp
    · simp [h, beq_eq_false_iff_ne.mpr (Ne.symm h), ih]

private def RecEq (recorded : RecordedOpts) (implRec : List (String × List OptValue)) : Prop :=
  (∀ k, recorded k = match Impl.lookupRecorded k implRec with | some vsRev => vsRev.reverse | none => []) ∧
  (∀ k vs, Impl.lookupRecorded k implRec = some vs → vs ≠ [])

private theorem recEq_record (recorded : RecordedOpts) (implRec : List (String × List OptValue))
    (name : String) (v : OptValue) (h : RecEq recorded implRec) :
    RecEq (recordOptValue recorded name v) (Impl.recordOpt name v implRec) := by
  constructor
  · intro k
    unfold recordOptValue
    rw [lookupRecorded_recordOpt, h.1 k]
    by_cases hk : k = name
    · subst hk
      cases Impl.lookupRecorded k implRec <;> simp
    · simp [hk]
  · intro k vs hget
    rw [lookupRecorded_recordOpt] at hget
    by_cases hk : k = name
    · simp [hk] at hget
      subst hget
      simp
    · simp [hk] at hget
      exact h.2 k vs hget

private theorem recEq_none_iff (recorded : RecordedOpts) (implRec : List (String × List OptValue))
    (k : String) (h : RecEq recorded implRec) :
    Impl.lookupRecorded k implRec = none ↔ recorded k = [] := by
  rw [h.1 k]
  cases hg : Impl.lookupRecorded k implRec with
  | none => simp
  | some vs =>
    simp only [reduceCtorEq, false_iff]
    intro hrev
    exact h.2 k vs hg (List.reverse_eq_nil_iff.mp hrev)

private def ShortOutRel : ShortBundleOutcome → Impl.ShortOutcome → Prop
  | .help, .help => True
  | .version v1, .version v2 => v1 = v2
  | .cont c1 r1, .cont c2 r2 => c1 = c2 ∧ RecEq r1 r2
  | _, _ => False

private def ShortResRel : Except CmdLineError ShortBundleOutcome → Except CmdLineError Impl.ShortOutcome → Prop
  | .error e1, .error e2 => e1 = e2
  | .ok o1, .ok o2 => ShortOutRel o1 o2
  | _, _ => False

private theorem scanShortBundle_nonReserved (c : Char) (rest : List Char)
    (nextTok? : Option String) (shortHelp : Bool) (shortVer : Option String)
    (visible : List OptSpec) (implRec : List (String × List OptValue))
    (nh : ¬ (c = 'h' ∧ shortHelp = true)) (nv : ¬ (c = 'V' ∧ shortVer.isSome = true)) :
    Impl.scanShortBundle (c :: rest) nextTok? shortHelp shortVer visible implRec =
      match Impl.findByShort c visible with
      | none => .error (.unknownOption ("-" ++ String.singleton c))
      | some opt =>
        if !opt.repeatable && (Impl.lookupRecorded opt.name implRec).isSome then
          .error (.duplicateOption opt.name)
        else if opt.kind == .bool then
          Impl.scanShortBundle rest nextTok? shortHelp shortVer visible
            (Impl.recordOpt opt.name (.bool true) implRec)
        else
          match rest with
          | _ :: _ =>
            let raw := String.ofList rest
            match Impl.parseValue opt.kind raw with
            | none => .error (.invalidValue opt.name raw)
            | some v => .ok (.cont false (Impl.recordOpt opt.name v implRec))
          | [] =>
            match nextTok? with
            | none => .error (.missingOptionValue opt.name)
            | some raw =>
              match Impl.parseValue opt.kind raw with
              | none => .error (.invalidValue opt.name raw)
              | some v => .ok (.cont true (Impl.recordOpt opt.name v implRec)) := by
  rw [Impl.scanShortBundle.eq_def]
  have hhf : (c == 'h' && shortHelp) = false := by simp_all
  simp only [hhf, Bool.false_eq_true, ↓reduceIte]
  cases hc : (c == 'V') with
  | false => rfl
  | true =>
    cases hsv : shortVer with
    | none => rfl
    | some _ => exact False.elim (nv ⟨beq_iff_eq.mp hc, by simp [hsv]⟩)

private theorem scanShortBundle_to_spec (chars : List Char) (nextTok? : Option String)
    (shortHelp : Bool) (shortVer : Option String) (visible : List OptSpec)
    (recorded : RecordedOpts) (implRec : List (String × List OptValue))
    (hrec : RecEq recorded implRec) :
    ∃ out, ShortBundleSpec nextTok? shortHelp shortVer visible chars recorded out ∧
      ShortResRel out (Impl.scanShortBundle chars nextTok? shortHelp shortVer visible implRec) := by
  induction chars generalizing recorded implRec with
  | nil =>
    exact ⟨.ok (.cont false recorded), .nil recorded, rfl, hrec⟩
  | cons c rest ih =>
    by_cases hh : c = 'h' ∧ shortHelp = true
    · rcases hh with ⟨rfl, rfl⟩
      exact ⟨.ok .help, .help rest recorded rfl, by simp [Impl.scanShortBundle, ShortResRel, ShortOutRel]⟩
    · by_cases hv : c = 'V' ∧ shortVer.isSome = true
      · rcases hv with ⟨rfl, hvis⟩
        cases hsv : shortVer with
        | none => simp [hsv] at hvis
        | some v => exact ⟨.ok (.version v), .version rest recorded v rfl, by simp [Impl.scanShortBundle, ShortResRel, ShortOutRel]⟩
      · rw [scanShortBundle_nonReserved c rest nextTok? shortHelp shortVer visible implRec hh hv]
        cases hf : Impl.findByShort c visible with
        | none =>
          exact ⟨.error (.unknownOption ("-" ++ String.singleton c)),
            .unknown c rest recorded hh hv ((findByShort_none_iff c visible).mp hf), rfl⟩
        | some opt =>
          have hopt := findByShort_some c visible opt hf
          cases hlr : Impl.lookupRecorded opt.name implRec with
          | some vs =>
            have hne : recorded opt.name ≠ [] := fun he => by
              rw [(recEq_none_iff recorded implRec opt.name hrec).mpr he] at hlr
              cases hlr
            cases hrep : opt.repeatable with
            | false =>
              exact ⟨.error (.duplicateOption opt.name),
                .duplicate c rest recorded opt hopt hrep hne, by simp [hrep, hlr, ShortResRel]⟩
            | true =>
              simp only [hrep, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              by_cases hbool : opt.kind = .bool
              · simp only [hbool, beq_self_eq_true, ↓reduceIte]
                obtain ⟨out, hout, hrel⟩ := ih (recordOptValue recorded opt.name (.bool true))
                  (Impl.recordOpt opt.name (.bool true) implRec)
                  (recEq_record recorded implRec opt.name (.bool true) hrec)
                exact ⟨out, .boolFlag c rest recorded opt out hopt (Or.inl hrep) hbool hout, hrel⟩
              · have hbf : (opt.kind == .bool) = false := beq_eq_false_iff_ne.mpr hbool
                simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                cases rest with
                | cons r rs =>
                  cases hp : Impl.parseValue opt.kind (String.ofList (r :: rs)) with
                  | none =>
                    exact ⟨.error (.invalidValue opt.name (String.ofList (r :: rs))),
                      .attachedInvalid c r rs recorded opt hopt (Or.inl hrep) hbool
                        ((parseValue_eq_none_iff _ _).mp hp), rfl⟩
                  | some v =>
                    exact ⟨.ok (.cont false (recordOptValue recorded opt.name v)),
                      .attachedVal c r rs recorded opt v hopt (Or.inl hrep) hbool
                        ((parseValue_eq_some_iff _ _ _).mp hp),
                      rfl, recEq_record recorded implRec opt.name v hrec⟩
                | nil =>
                  cases nextTok? with
                  | none =>
                    exact ⟨.error (.missingOptionValue opt.name),
                      .missingVal c recorded opt hopt (Or.inl hrep) hbool rfl, rfl⟩
                  | some raw =>
                    cases hp : Impl.parseValue opt.kind raw with
                    | none =>
                      exact ⟨.error (.invalidValue opt.name raw),
                        .nextInvalid c recorded opt raw hopt (Or.inl hrep) hbool rfl
                          ((parseValue_eq_none_iff _ _).mp hp), by simp [hp, ShortResRel]⟩
                    | some v =>
                      exact ⟨.ok (.cont true (recordOptValue recorded opt.name v)),
                        .nextVal c recorded opt raw v hopt (Or.inl hrep) hbool rfl
                          ((parseValue_eq_some_iff _ _ _).mp hp),
                        by simp only [hp, ShortResRel, ShortOutRel]; exact ⟨trivial, recEq_record recorded implRec opt.name v hrec⟩⟩
          | none =>
            have hfresh : recorded opt.name = [] := (recEq_none_iff recorded implRec opt.name hrec).mp hlr
            simp only [hlr, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            by_cases hbool : opt.kind = .bool
            · simp only [hbool, beq_self_eq_true, ↓reduceIte]
              obtain ⟨out, hout, hrel⟩ := ih (recordOptValue recorded opt.name (.bool true))
                (Impl.recordOpt opt.name (.bool true) implRec)
                (recEq_record recorded implRec opt.name (.bool true) hrec)
              exact ⟨out, .boolFlag c rest recorded opt out hopt (Or.inr hfresh) hbool hout, hrel⟩
            · have hbf : (opt.kind == .bool) = false := beq_eq_false_iff_ne.mpr hbool
              simp only [hbf, Bool.false_eq_true, ↓reduceIte]
              cases rest with
              | cons r rs =>
                cases hp : Impl.parseValue opt.kind (String.ofList (r :: rs)) with
                | none =>
                  exact ⟨.error (.invalidValue opt.name (String.ofList (r :: rs))),
                    .attachedInvalid c r rs recorded opt hopt (Or.inr hfresh) hbool
                      ((parseValue_eq_none_iff _ _).mp hp), rfl⟩
                | some v =>
                  exact ⟨.ok (.cont false (recordOptValue recorded opt.name v)),
                    .attachedVal c r rs recorded opt v hopt (Or.inr hfresh) hbool
                      ((parseValue_eq_some_iff _ _ _).mp hp),
                    rfl, recEq_record recorded implRec opt.name v hrec⟩
              | nil =>
                cases nextTok? with
                | none =>
                  exact ⟨.error (.missingOptionValue opt.name),
                    .missingVal c recorded opt hopt (Or.inr hfresh) hbool rfl, rfl⟩
                | some raw =>
                  cases hp : Impl.parseValue opt.kind raw with
                  | none =>
                    exact ⟨.error (.invalidValue opt.name raw),
                      .nextInvalid c recorded opt raw hopt (Or.inr hfresh) hbool rfl
                        ((parseValue_eq_none_iff _ _).mp hp), by simp [hp, ShortResRel]⟩
                  | some v =>
                    exact ⟨.ok (.cont true (recordOptValue recorded opt.name v)),
                      .nextVal c recorded opt raw v hopt (Or.inr hfresh) hbool rfl
                        ((parseValue_eq_some_iff _ _ _).mp hp),
                      by simp [hp, ShortResRel, ShortOutRel, recEq_record recorded implRec opt.name v hrec]⟩

private theorem shortBundleSpec_sound (nextTok? : Option String) (shortHelp : Bool)
    (shortVer : Option String) (visible : List OptSpec) (chars : List Char)
    (recorded : RecordedOpts) (out : Except CmdLineError ShortBundleOutcome)
    (hvis : ValidVisibleOpts shortHelp shortVer.isSome visible)
    (hspec : ShortBundleSpec nextTok? shortHelp shortVer visible chars recorded out) :
    ∀ implRec, RecEq recorded implRec →
      ShortResRel out (Impl.scanShortBundle chars nextTok? shortHelp shortVer visible implRec) := by
  have noRes : ∀ c opt, opt ∈ visible ∧ opt.short = some c →
      (c == 'h' && shortHelp) = false ∧ ¬ (c = 'V' ∧ shortVer.isSome = true) := by
    intro c opt ⟨hm, hs⟩
    constructor
    · cases hsh : shortHelp
      · simp
      · have hne := hvis.2.2.2.2.2.1 hsh opt hm
        have hch : c ≠ 'h' := fun h => hne (h ▸ hs)
        simp [hch]
    · rintro ⟨rfl, hsv⟩
      exact hvis.2.2.2.2.2.2.1 hsv opt hm hs
  revert hspec
  have stepHead : ∀ c rest opt (implRec : List (String × List OptValue)),
      opt ∈ visible ∧ opt.short = some c →
      Impl.scanShortBundle (c :: rest) nextTok? shortHelp shortVer visible implRec =
        match some opt with
        | none => .error (.unknownOption ("-" ++ String.singleton c))
        | some opt =>
          if !opt.repeatable && (Impl.lookupRecorded opt.name implRec).isSome then
            .error (.duplicateOption opt.name)
          else if opt.kind == .bool then
            Impl.scanShortBundle rest nextTok? shortHelp shortVer visible
              (Impl.recordOpt opt.name (.bool true) implRec)
          else
            match rest with
            | _ :: _ =>
              let raw := String.ofList rest
              match Impl.parseValue opt.kind raw with
              | none => .error (.invalidValue opt.name raw)
              | some v => .ok (.cont false (Impl.recordOpt opt.name v implRec))
            | [] =>
              match nextTok? with
              | none => .error (.missingOptionValue opt.name)
              | some raw =>
                match Impl.parseValue opt.kind raw with
                | none => .error (.invalidValue opt.name raw)
                | some v => .ok (.cont true (Impl.recordOpt opt.name v implRec)) := by
    intro c rest opt implRec hopt
    obtain ⟨hhf, hnv⟩ := noRes c opt hopt
    have hfind := findByShort_unique visible opt c hopt.1 hopt.2 hvis.2.2.2.2.1
    have hnh : ¬ (c = 'h' ∧ shortHelp = true) := by simp_all
    rw [scanShortBundle_nonReserved c rest nextTok? shortHelp shortVer visible implRec hnh hnv, hfind]
  intro hspec
  induction hspec with
  | nil recorded =>
    intro implRec hrec; exact ⟨rfl, hrec⟩
  | help rest recorded hh =>
    intro implRec _; simp [Impl.scanShortBundle, hh, ShortResRel, ShortOutRel]
  | version rest recorded v hv =>
    intro implRec _; simp [Impl.scanShortBundle, hv, ShortResRel, ShortOutRel]
  | unknown c rest recorded nh nv hnone =>
    intro implRec _
    rw [scanShortBundle_nonReserved c rest nextTok? shortHelp shortVer visible implRec nh nv,
      (findByShort_none_iff c visible).mpr hnone]
    rfl
  | duplicate c rest recorded opt hopt hnonrep hdup =>
    intro implRec hrec
    rw [stepHead c rest opt implRec hopt]
    cases hlr : Impl.lookupRecorded opt.name implRec with
    | none => exact False.elim (hdup ((recEq_none_iff recorded implRec opt.name hrec).mp hlr))
    | some _ => simp [hnonrep, hlr, ShortResRel]
  | boolFlag c rest recorded opt out hopt hok hbool _ ih =>
    intro implRec hrec
    rw [stepHead c rest opt implRec hopt]
    dsimp only
    have hnd : (!opt.repeatable && (Impl.lookupRecorded opt.name implRec).isSome) = false := by
      rcases hok with hrt | hfr
      · simp [hrt]
      · simp [(recEq_none_iff recorded implRec opt.name hrec).mpr hfr]
    simp only [hnd, hbool, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    exact ih _ (recEq_record recorded implRec opt.name (.bool true) hrec)
  | attachedVal c r rs recorded opt v hopt hok hkind hval =>
    intro implRec hrec
    rw [stepHead c (r :: rs) opt implRec hopt]
    dsimp only
    have hnd : (!opt.repeatable && (Impl.lookupRecorded opt.name implRec).isSome) = false := by
      rcases hok with hrt | hfr
      · simp [hrt]
      · simp [(recEq_none_iff recorded implRec opt.name hrec).mpr hfr]
    simp only [hnd, beq_eq_false_iff_ne.mpr hkind, Bool.false_eq_true, ↓reduceIte,
      (parseValue_eq_some_iff _ _ _).mpr hval]
    exact ⟨rfl, recEq_record recorded implRec opt.name v hrec⟩
  | attachedInvalid c r rs recorded opt hopt hok hkind hbad =>
    intro implRec hrec
    rw [stepHead c (r :: rs) opt implRec hopt]
    dsimp only
    have hnd : (!opt.repeatable && (Impl.lookupRecorded opt.name implRec).isSome) = false := by
      rcases hok with hrt | hfr
      · simp [hrt]
      · simp [(recEq_none_iff recorded implRec opt.name hrec).mpr hfr]
    simp only [hnd, beq_eq_false_iff_ne.mpr hkind, Bool.false_eq_true, ↓reduceIte,
      (parseValue_eq_none_iff _ _).mpr hbad]
    rfl
  | missingVal c recorded opt hopt hok hkind hnext =>
    intro implRec hrec
    rw [stepHead c [] opt implRec hopt]
    have hnd : (!opt.repeatable && (Impl.lookupRecorded opt.name implRec).isSome) = false := by
      rcases hok with hrt | hfr
      · simp [hrt]
      · simp [(recEq_none_iff recorded implRec opt.name hrec).mpr hfr]
    simp [hnd, beq_eq_false_iff_ne.mpr hkind, hnext, ShortResRel]
  | nextVal c recorded opt raw v hopt hok hkind hnext hval =>
    intro implRec hrec
    rw [stepHead c [] opt implRec hopt]
    have hnd : (!opt.repeatable && (Impl.lookupRecorded opt.name implRec).isSome) = false := by
      rcases hok with hrt | hfr
      · simp [hrt]
      · simp [(recEq_none_iff recorded implRec opt.name hrec).mpr hfr]
    simp [hnd, beq_eq_false_iff_ne.mpr hkind, hnext, (parseValue_eq_some_iff _ _ _).mpr hval,
      ShortResRel, ShortOutRel, recEq_record recorded implRec opt.name v hrec]
  | nextInvalid c recorded opt raw hopt hok hkind hnext hbad =>
    intro implRec hrec
    rw [stepHead c [] opt implRec hopt]
    have hnd : (!opt.repeatable && (Impl.lookupRecorded opt.name implRec).isSome) = false := by
      rcases hok with hrt | hfr
      · simp [hrt]
      · simp [(recEq_none_iff recorded implRec opt.name hrec).mpr hfr]
    simp [hnd, beq_eq_false_iff_ne.mpr hkind, hnext, (parseValue_eq_none_iff _ _).mpr hbad, ShortResRel]

private theorem resolveOptions_iff (visible : List OptSpec) (recorded : RecordedOpts)
    (implRec : List (String × List OptValue)) (env : List (String × String))
    (hvalid : ∀ o ∈ visible, ValidOpt o) (hrec : RecEq recorded implRec)
    (out : Except CmdLineError (List (String × List OptValue))) :
    Impl.resolveOptions visible implRec env [] = out ↔
      ResolveOptionsSpec recorded env visible out := by
  have envEq : ∀ opt : OptSpec,
      (match opt.envVar with
       | none => none
       | some k => match Impl.lookupEnv k env with | some v => if v.isEmpty then none else some v | none => none) =
      effectiveEnv opt env := by
    intro opt
    unfold effectiveEnv
    cases opt.envVar with
    | none => rfl
    | some k =>
      dsimp only
      rw [lookupEnv_eq_lookup]
      cases env.lookup k with
      | none => rfl
      | some v =>
        by_cases he : v = ""
        · subst he; rfl
        · have hef : v.isEmpty = false := Bool.eq_false_iff.mpr fun h => he (String.isEmpty_iff.mp h)
          simp [he, hef]
  have stepIff : ∀ (opt : OptSpec) (rest : List OptSpec), ValidOpt opt →
      (∃ r, ResolveOptSpec opt recorded env r ∧
        Impl.resolveOptions (opt :: rest) implRec env [] =
          match r with
          | .error e => .error e
          | .ok none => Impl.resolveOptions rest implRec env []
          | .ok (some vals) => (Impl.resolveOptions rest implRec env []).map ((opt.name, vals) :: ·)) ∧
      (∀ r, ResolveOptSpec opt recorded env r →
        Impl.resolveOptions (opt :: rest) implRec env [] =
          match r with
          | .error e => .error e
          | .ok none => Impl.resolveOptions rest implRec env []
          | .ok (some vals) => (Impl.resolveOptions rest implRec env []).map ((opt.name, vals) :: ·)) := by
    intro opt rest hopt
    have hsound : ∀ r, ResolveOptSpec opt recorded env r →
        Impl.resolveOptions (opt :: rest) implRec env [] =
          match r with
          | .error e => .error e
          | .ok none => Impl.resolveOptions rest implRec env []
          | .ok (some vals) => (Impl.resolveOptions rest implRec env []).map ((opt.name, vals) :: ·) := by
      intro r hr
      have hStepNone : Impl.lookupRecorded opt.name implRec = none →
          Impl.resolveOptions (opt :: rest) implRec env [] =
            match effectiveEnv opt env with
            | some raw =>
              if opt.kind == .bool && opt.repeatable then
                match Impl.parseValue .bool raw with
                | some (.bool true) => Impl.resolveOptions rest implRec env [(opt.name, [.bool true])]
                | _ => .error (.invalidValue opt.name raw)
              else
                match Impl.parseValue opt.kind raw with
                | some v => Impl.resolveOptions rest implRec env [(opt.name, [v])]
                | none => .error (.invalidValue opt.name raw)
            | none =>
              match Impl.resolveOptFallback opt [] with
              | .ok nextAcc => Impl.resolveOptions rest implRec env nextAcc
              | .error e => .error e := by
        intro hlr
        rw [Impl.resolveOptions.eq_def]
        dsimp only
        rw [hlr]
        dsimp only
        rw [← envEq opt]
        rfl
      cases hr with
      | fromCli hne =>
        cases hlr : Impl.lookupRecorded opt.name implRec with
        | none => exact False.elim (hne ((recEq_none_iff recorded implRec opt.name hrec).mp hlr))
        | some vsRev =>
          have hval : recorded opt.name = vsRev.reverse := by rw [hrec.1, hlr]
          rw [Impl.resolveOptions.eq_def]
          simp only [hlr, hval]
          rw [resolveOptions_acc]
          rfl
      | fromEnvRepeatableBool hcli raw henv hrb htrue =>
        rw [hStepNone ((recEq_none_iff recorded implRec opt.name hrec).mpr hcli), henv]
        simp only [hrb.1, hrb.2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
          Impl.parseValue, (parseBoolStr_eq_some_iff raw true).mpr htrue]
        rw [resolveOptions_acc]
        rfl
      | fromEnvRepeatableBoolInvalid hcli raw henv hrb hnt =>
        rw [hStepNone ((recEq_none_iff recorded implRec opt.name hrec).mpr hcli), henv]
        simp only [hrb.1, hrb.2, beq_self_eq_true, Bool.and_self, ↓reduceIte, Impl.parseValue]
        cases hb : Impl.parseBoolStr raw with
        | none => rfl
        | some b =>
          cases b with
          | false => rfl
          | true => exact False.elim (hnt ((parseBoolStr_eq_some_iff raw true).mp hb))
      | fromEnv hcli raw v henv hnrb hval =>
        rw [hStepNone ((recEq_none_iff recorded implRec opt.name hrec).mpr hcli), henv]
        have hf : (opt.kind == .bool && opt.repeatable) = false := by simp_all
        simp only [hf, Bool.false_eq_true, ↓reduceIte, (parseValue_eq_some_iff _ _ _).mpr hval]
        rw [resolveOptions_acc]
        rfl
      | fromEnvInvalid hcli raw henv hnrb hbad =>
        rw [hStepNone ((recEq_none_iff recorded implRec opt.name hrec).mpr hcli), henv]
        have hf : (opt.kind == .bool && opt.repeatable) = false := by simp_all
        simp [hf, (parseValue_eq_none_iff _ _).mpr hbad]
      | fromDefault hcli henv d v hdef hval =>
        rw [hStepNone ((recEq_none_iff recorded implRec opt.name hrec).mpr hcli), henv]
        simp only [Impl.resolveOptFallback, hdef, (parseValue_eq_some_iff _ _ _).mpr hval]
        rw [resolveOptions_acc]
        rfl
      | missing hcli henv hdef hreq =>
        rw [hStepNone ((recEq_none_iff recorded implRec opt.name hrec).mpr hcli), henv]
        simp [Impl.resolveOptFallback, hdef, hreq]
      | defaultFalseBool hcli henv hdef hreq hbool =>
        rw [hStepNone ((recEq_none_iff recorded implRec opt.name hrec).mpr hcli), henv]
        simp only [Impl.resolveOptFallback, hdef, hreq, hbool.1, hbool.2, beq_self_eq_true,
          Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
        rw [resolveOptions_acc]
        rfl
      | omitted hcli henv hdef hreq hnb =>
        rw [hStepNone ((recEq_none_iff recorded implRec opt.name hrec).mpr hcli), henv]
        have hf : (opt.kind == .bool && !opt.repeatable) = false := by simp_all
        simp [Impl.resolveOptFallback, hdef, hreq, hf]
    have hex : ∃ r, ResolveOptSpec opt recorded env r := by
      by_cases hcli : recorded opt.name = []
      · cases henv : effectiveEnv opt env with
        | some raw =>
          by_cases hrb : opt.kind = .bool ∧ opt.repeatable = true
          · cases hb : Impl.parseBoolStr raw with
            | some b =>
              cases b with
              | true => exact ⟨_, .fromEnvRepeatableBool hcli raw henv hrb ((parseBoolStr_eq_some_iff raw true).mp hb)⟩
              | false =>
                exact ⟨_, .fromEnvRepeatableBoolInvalid hcli raw henv hrb fun ht => by
                  have := (parseBoolStr_eq_some_iff raw true).mpr ht; rw [hb] at this; cases this⟩
            | none =>
              exact ⟨_, .fromEnvRepeatableBoolInvalid hcli raw henv hrb fun ht => by
                have := (parseBoolStr_eq_some_iff raw true).mpr ht; rw [hb] at this; cases this⟩
          · cases hp : Impl.parseValue opt.kind raw with
            | some v => exact ⟨_, .fromEnv hcli raw v henv hrb ((parseValue_eq_some_iff _ _ _).mp hp)⟩
            | none => exact ⟨_, .fromEnvInvalid hcli raw henv hrb ((parseValue_eq_none_iff _ _).mp hp)⟩
        | none =>
          cases hdef : opt.default with
          | some d =>
            have hsome := (parseValue_isSome_iff opt.kind d).mpr (hopt.2.2.2.2.2.2.2.1 d hdef)
            cases hp : Impl.parseValue opt.kind d with
            | none => simp [hp] at hsome
            | some v => exact ⟨_, .fromDefault hcli henv d v hdef ((parseValue_eq_some_iff _ _ _).mp hp)⟩
          | none =>
            cases hreq : opt.required with
            | true => exact ⟨_, .missing hcli henv hdef hreq⟩
            | false =>
              by_cases hbool : opt.kind = .bool ∧ opt.repeatable = false
              · exact ⟨_, .defaultFalseBool hcli henv hdef hreq hbool⟩
              · exact ⟨_, .omitted hcli henv hdef hreq hbool⟩
      · exact ⟨_, .fromCli hcli⟩
    obtain ⟨r, hr⟩ := hex
    exact ⟨⟨r, hr, hsound r hr⟩, hsound⟩
  induction visible generalizing out with
  | nil =>
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons opt rest ih =>
    have hopt := hvalid opt (List.mem_cons_self ..)
    have hrest := fun o ho => hvalid o (List.mem_cons_of_mem _ ho)
    obtain ⟨⟨r, hr, heq⟩, hsound⟩ := stepIff opt rest hopt
    constructor
    · rintro rfl
      rw [heq]
      cases r with
      | error e => exact .err opt rest e hr
      | ok m =>
        cases m with
        | none => exact .skip opt rest _ hr ((ih hrest _).mp rfl)
        | some vals => exact .emit opt rest vals _ hr ((ih hrest _).mp rfl)
    · intro hspec
      cases hspec with
      | err _ _ e hre => rw [hsound _ hre]
      | skip _ _ _ hre hro => rw [hsound _ hre, (ih hrest _).mpr hro]
      | emit _ _ vals restOut hre hro => rw [hsound _ hre, (ih hrest _).mpr hro]

private theorem decodePosList_iff (argName : String) (kind : ValueKind)
    (xs : List String) (out : Except CmdLineError (List OptValue)) :
    Impl.parsePosList argName kind xs [] = out ↔ DecodePosList argName kind xs out := by
  induction xs generalizing out with
  | nil =>
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons raw rest ih =>
    constructor
    · rintro rfl
      rw [Impl.parsePosList.eq_def]
      dsimp only
      cases hp : Impl.parseValue kind raw with
      | none => exact .consErr raw rest ((parseValue_eq_none_iff _ _).mp hp)
      | some v =>
        dsimp only
        rw [parsePosList_acc]
        exact .consOk raw rest v _ ((parseValue_eq_some_iff _ _ _).mp hp) ((ih _).mp rfl)
    · intro h
      cases h with
      | consOk _ _ v restOut hv hrest =>
        rw [Impl.parsePosList.eq_def]
        dsimp only
        simp only [(parseValue_eq_some_iff _ _ _).mpr hv]
        rw [parsePosList_acc, (ih _).mpr hrest]
        rfl
      | consErr _ _ hbad =>
        rw [Impl.parsePosList.eq_def]
        simp [(parseValue_eq_none_iff _ _).mpr hbad]

private theorem resolveArgs_iff (specs : List ArgSpec) (pos : List String)
    (hvalid : ValidArgs specs)
    (out : Except CmdLineError (List (String × List OptValue))) :
    Impl.resolveArgs specs pos [] = out ↔ ResolveArgsSpec specs pos out := by
  induction specs generalizing pos out with
  | nil =>
    cases pos with
    | nil =>
      constructor
      · rintro rfl; exact .nilOk
      · intro h; cases h; rfl
    | cons t ts =>
      constructor
      · rintro rfl; exact .nilExtra t ts
      · intro h; cases h; rfl
  | cons arg rest ih =>
    have harg := hvalid.2.1 arg (List.mem_cons_self ..)
    have hpair := List.pairwise_cons.mp hvalid.2.2
    have hrestValid : ValidArgs rest :=
      ⟨(List.nodup_cons.mp hvalid.1).2, fun a ha => hvalid.2.1 a (List.mem_cons_of_mem _ ha), hpair.2⟩
    have varNil : arg.variadic = true → rest = [] := by
      intro hv
      cases rest with
      | nil => rfl
      | cons b _ =>
        have := (hpair.1 b (List.mem_cons_self ..)).1
        rw [hv] at this
        cases this
    constructor
    · rintro rfl
      rw [Impl.resolveArgs.eq_def]
      dsimp only
      cases hv : arg.variadic with
      | true =>
        have hrnil := varNil hv
        subst hrnil
        simp only [↓reduceIte]
        cases pos with
        | nil =>
          cases hreq : arg.required with
          | true => simp only [↓reduceIte]; exact .variadicMissing arg [] hv hreq
          | false => simp [Impl.resolveArgs]; exact .variadicOmitted arg [] hv hreq
        | cons t ts =>
          cases hd : Impl.parsePosList arg.name arg.kind (t :: ts) [] with
          | error e =>
            exact ResolveArgsSpec.variadicSome arg [] t ts (.error e) hv
              ((decodePosList_iff _ _ _ _).mp hd)
          | ok vals =>
            have hspec := (decodePosList_iff _ _ _ _).mp hd
            simpa [Impl.resolveArgs, Except.map] using ResolveArgsSpec.variadicSome arg [] t ts (.ok vals) hv hspec
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases pos with
        | cons raw more =>
          cases hp : Impl.parseValue arg.kind raw with
          | none => simpa [hp] using ResolveArgsSpec.singleErr arg rest raw more hv ((parseValue_eq_none_iff _ _).mp hp)
          | some v =>
            simp only [hp]
            rw [resolveArgs_acc]
            exact .singleOk arg rest raw more v _ hv ((parseValue_eq_some_iff _ _ _).mp hp)
              ((ih more hrestValid _).mp rfl)
        | nil =>
          cases hdef : arg.default with
          | some d =>
            have hsome := (parseValue_isSome_iff arg.kind d).mpr (harg.2.2.2 d hdef)
            cases hp : Impl.parseValue arg.kind d with
            | none => simp [hp] at hsome
            | some v =>
              simp only [hp]
              rw [resolveArgs_acc]
              exact .singleDefault arg rest d v _ hv hdef ((parseValue_eq_some_iff _ _ _).mp hp)
                ((ih [] hrestValid _).mp rfl)
          | none =>
            cases hreq : arg.required with
            | true => simp only [↓reduceIte]; exact .singleMissing arg rest hv hdef hreq
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact .singleOmitted arg rest _ hv hdef hreq ((ih [] hrestValid _).mp rfl)
    · intro hspec
      cases hspec with
      | variadicMissing _ _ hv hreq => simp [Impl.resolveArgs, hv, hreq]
      | variadicOmitted _ _ hv hreq => rw [varNil hv]; simp [Impl.resolveArgs, hv, hreq]
      | variadicSome _ _ t ts valsOut hv hdec =>
        rw [varNil hv, Impl.resolveArgs.eq_def]
        simp only [hv, ↓reduceIte, (decodePosList_iff _ _ _ _).mpr hdec]
        cases valsOut <;> rfl
      | singleOk _ _ raw more v restOut hv hval hrest =>
        rw [Impl.resolveArgs.eq_def]
        simp only [hv, Bool.false_eq_true, ↓reduceIte, (parseValue_eq_some_iff _ _ _).mpr hval]
        rw [resolveArgs_acc, (ih more hrestValid _).mpr hrest]
        rfl
      | singleErr _ _ raw more hv hbad =>
        rw [Impl.resolveArgs.eq_def]
        simp [hv, (parseValue_eq_none_iff _ _).mpr hbad]
      | singleDefault _ _ d v restOut hv hdef hval hrest =>
        rw [Impl.resolveArgs.eq_def]
        simp only [hv, Bool.false_eq_true, ↓reduceIte, hdef, (parseValue_eq_some_iff _ _ _).mpr hval]
        rw [resolveArgs_acc, (ih [] hrestValid _).mpr hrest]
        rfl
      | singleMissing _ _ hv hdef hreq => simp [Impl.resolveArgs, hv, hdef, hreq]
      | singleOmitted _ _ _ hv hdef hreq hrest =>
        rw [Impl.resolveArgs.eq_def]
        simp only [hv, Bool.false_eq_true, ↓reduceIte, hdef, hreq]
        exact (ih [] hrestValid _).mpr hrest

private theorem scan_short_step (tok : String) (c : Char) (cs : List Char) (rest : List String)
    (node : CommandSpec) (inherited : List OptSpec) (effVer : Option String)
    (pathRev : List String) (implRec : List (String × List OptValue))
    (posRev : List String) (env : List (String × String))
    (htok : tok.toList = '-' :: c :: cs) (hne : c ≠ '-') :
    Impl.scan (tok :: rest) node inherited effVer pathRev false implRec posRev env =
      let shortVer := if node.shortVersion then effVer else none
      match Impl.scanShortBundle (c :: cs) rest.head? node.shortHelp shortVer
          (inherited ++ node.options) implRec with
      | .error e => .error e
      | .ok .help => .ok (.help pathRev.reverse)
      | .ok (.version v) => .ok (.version pathRev.reverse v)
      | .ok (.cont false recorded') =>
        Impl.scan rest node inherited effVer pathRev false recorded' posRev env
      | .ok (.cont true recorded') =>
        match rest with
        | _ :: more => Impl.scan more node inherited effVer pathRev false recorded' posRev env
        | [] => .error (.missingOptionValue "") := by
  rw [Impl.scan.eq_def]
  simp only [Bool.false_eq_true, ↓reduceIte, htok]
  split
  · rename_i h; cases h; exact False.elim (hne rfl)
  · rename_i body h; cases h; exact False.elim (hne rfl)
  · rename_i c' cs' h; cases h; rfl
  · rename_i h1 h2 h3; exact False.elim (h3 c cs rfl)

private theorem scan_pos_step (tok : String) (rest : List String)
    (node : CommandSpec) (inherited : List OptSpec) (effVer : Option String)
    (pathRev : List String) (implRec : List (String × List OptValue))
    (posRev : List String) (env : List (String × String))
    (hpt : IsPositionalToken tok) :
    Impl.scan (tok :: rest) node inherited effVer pathRev false implRec posRev env =
      if node.subcommands.isEmpty then
        Impl.scan rest node inherited effVer pathRev false implRec (tok :: posRev) env
      else
        match Impl.findSubcommand tok node.subcommands with
        | none => .error (.unknownSubcommand tok)
        | some sub =>
          Impl.scan rest sub (inherited ++ node.options) (Impl.effectiveVersion effVer sub.version)
            (tok :: pathRev) false implRec posRev env := by
  rw [Impl.scan.eq_def]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases hpt with rfl | rfl | ⟨c, cs, htl, hc⟩
  · rfl
  · rw [show ("-" : String).toList = ['-'] from rfl]
    split <;> first | (rename_i h; cases h) | (rename_i _ h; cases h) | (rename_i _ _ h; cases h) | rfl
  · rw [htl]
    split
    · rename_i h; cases h; exact False.elim (hc rfl)
    · rename_i body h; cases h; exact False.elim (hc rfl)
    · rename_i c' cs' h; cases h; exact False.elim (hc rfl)
    · rfl

private theorem scan_to_spec (args : List String) (node : CommandSpec) (inherited : List OptSpec)
    (effVer : Option String) (pathRev : List String) (afterDD : Bool)
    (recorded : RecordedOpts) (implRec : List (String × List OptValue))
    (posRev : List String) (env : List (String × String))
    (hnode : ValidCommandNode inherited effVer node) (hrec : RecEq recorded implRec) :
    ScanSpec env node inherited effVer pathRev.reverse afterDD recorded posRev.reverse args
      (Impl.scan args node inherited effVer pathRev afterDD implRec posRev env) := by
  cases hnode with
  | mk _ _ _ hname hvis hparent hargs hsubs =>
    have hnode' := ValidCommandNode.mk inherited effVer node hname hvis hparent hargs hsubs
    cases args with
    | nil =>
      rw [Impl.scan.eq_def]
      cases hs : node.subcommands with
      | cons s ss =>
        exact .endMissingSub node inherited effVer pathRev.reverse afterDD recorded posRev.reverse
          (by simp [hs])
      | nil =>
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hro : Impl.resolveOptions (inherited ++ node.options) implRec env [] with
        | error e =>
          exact .endOptsErr node inherited effVer pathRev.reverse afterDD recorded posRev.reverse e hs
            ((resolveOptions_iff _ _ _ _ hvis.1 hrec _).mp hro)
        | ok resolvedOpts =>
          cases hra : Impl.resolveArgs node.args posRev.reverse [] with
          | error e =>
            exact .endArgsErr node inherited effVer pathRev.reverse afterDD recorded posRev.reverse
              resolvedOpts e hs ((resolveOptions_iff _ _ _ _ hvis.1 hrec _).mp hro)
              ((resolveArgs_iff _ _ hargs _).mp hra)
          | ok resolvedArgs =>
            exact .endOk node inherited effVer pathRev.reverse afterDD recorded posRev.reverse
              resolvedOpts resolvedArgs hs ((resolveOptions_iff _ _ _ _ hvis.1 hrec _).mp hro)
              ((resolveArgs_iff _ _ hargs _).mp hra)
    | cons tok rest =>
      rw [Impl.scan.eq_def]
      cases afterDD with
      | true =>
        cases hs : node.subcommands with
        | nil =>
          simp only [↓reduceIte, List.isEmpty_nil]
          simpa only [List.reverse_cons] using
            ScanSpec.afterDDLeaf node inherited effVer pathRev.reverse recorded posRev.reverse tok rest _ hs
              (List.reverse_cons ▸ scan_to_spec rest node inherited effVer pathRev true recorded implRec (tok :: posRev) env hnode' hrec)
        | cons s ss =>
          exact .afterDDParent node inherited effVer pathRev.reverse recorded posRev.reverse tok rest (by simp [hs])
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have posCase : IsPositionalToken tok →
            ScanSpec env node inherited effVer pathRev.reverse false recorded posRev.reverse (tok :: rest)
              (if node.subcommands.isEmpty = true then
                Impl.scan rest node inherited effVer pathRev false implRec (tok :: posRev) env
              else
                match Impl.findSubcommand tok node.subcommands with
                | none => .error (.unknownSubcommand tok)
                | some sub =>
                  Impl.scan rest sub (inherited ++ node.options) (Impl.effectiveVersion effVer sub.version)
                    (tok :: pathRev) false implRec posRev env) := by
          intro hpt
          cases hs : node.subcommands with
          | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte]
            exact ScanSpec.posLeaf node inherited effVer pathRev.reverse recorded posRev.reverse tok rest _ hpt hs
              (List.reverse_cons ▸ scan_to_spec rest node inherited effVer pathRev false recorded implRec (tok :: posRev) env hnode' hrec)
          | cons s ss =>
            have hne : node.subcommands ≠ [] := by simp [hs]
            rw [← hs]
            simp only [hs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            cases hf : Impl.findSubcommand tok (s :: ss) with
            | none =>
              exact .unknownSubcommand node inherited effVer pathRev.reverse recorded posRev.reverse tok rest
                hpt hne (by rw [hs]; exact (findSubcommand_none_iff tok (s :: ss)).mp hf)
            | some sub =>
              have hsf : sub ∈ node.subcommands ∧ sub.name = tok := by
                rw [hs]; exact findSubcommand_some tok (s :: ss) sub hf
              dsimp only
              rw [effectiveVersion_eq]
              exact ScanSpec.subcommand node inherited effVer pathRev.reverse recorded posRev.reverse tok rest sub _
                hpt hne hsf
                (List.reverse_cons ▸ scan_to_spec rest sub (inherited ++ node.options) (effectiveVersion effVer sub.version)
                  (tok :: pathRev) false recorded implRec posRev env (hsubs sub hsf.1) hrec)
        cases htl : tok.toList with
        | nil =>
          exact posCase (Or.inl (String.toList_inj.mp htl))
        | cons c0 r0 =>
          by_cases hc0 : c0 = '-'
          · subst hc0
            cases r0 with
            | nil =>
              exact posCase (Or.inr (Or.inl (String.toList_inj.mp htl)))
            | cons c1 r1 =>
              by_cases hc1 : c1 = '-'
              · subst hc1
                cases r1 with
                | nil =>
                  have ht : tok = "--" := String.toList_inj.mp htl
                  subst ht
                  exact .doubleDash node inherited effVer pathRev.reverse recorded posRev.reverse rest _
                    (scan_to_spec rest node inherited effVer pathRev true recorded implRec posRev env hnode' hrec)
                | cons b0 bs =>
                  let body := b0 :: bs
                  cases hsp : Impl.splitLongEq body [] with
                  | some kv =>
                    simp only [show Impl.splitLongEq (b0 :: bs) [] = some kv from hsp]
                    rcases kv with ⟨key, val⟩
                    obtain ⟨hbody, hnoeq⟩ := (splitLongEq_nil_some_iff body key val).mp hsp
                    have ht : tok = "--" ++ key ++ "=" ++ val := String.toList_inj.mp (by
                      rw [htl]
                      change '-' :: '-' :: body = ("--" ++ key ++ "=" ++ val).toList
                      rw [hbody]
                      simp [String.toList_append, List.append_assoc])
                    by_cases hhelp : key = "help"
                    · subst hhelp ht
                      exact .longEqHelp node inherited effVer pathRev.reverse recorded posRev.reverse val rest
                    · by_cases hver : key = "version"
                      · subst hver ht
                        simp only [show ("version" == "help") = false from rfl, beq_self_eq_true,
                          Bool.false_eq_true, ↓reduceIte]
                        cases hev : effVer with
                        | none => exact .longEqVersionUnknown node inherited pathRev.reverse recorded posRev.reverse val rest
                        | some v => exact .longEqVersionErr node inherited (some v) pathRev.reverse recorded posRev.reverse val rest rfl
                      · simp only [beq_eq_false_iff_ne.mpr hhelp, beq_eq_false_iff_ne.mpr hver,
                          Bool.false_eq_true, ↓reduceIte]
                        cases hfl : Impl.findByLong key (inherited ++ node.options) with
                        | some opt =>
                          have hopt := findByLong_some key _ opt hfl
                          by_cases hrb : opt.kind = .bool ∧ opt.repeatable = true
                          · simp only [hrb.1, hrb.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
                            rw [ht]
                            exact .longEqRepBool node inherited effVer pathRev.reverse recorded posRev.reverse
                              key val rest opt hnoeq hopt hrb.1 hrb.2
                          · have hrbf : (opt.kind == .bool && opt.repeatable) = false := by simp_all
                            simp only [hrbf, Bool.false_eq_true, ↓reduceIte]
                            by_cases hdup : opt.repeatable = false ∧ recorded opt.name ≠ []
                            · cases hlr : Impl.lookupRecorded opt.name implRec with
                              | none => exact False.elim (hdup.2 ((recEq_none_iff recorded implRec opt.name hrec).mp hlr))
                              | some _ =>
                                simp only [hdup.1, Bool.not_false, Option.isSome_some, Bool.and_self, ↓reduceIte]
                                rw [ht]
                                exact .longEqDup node inherited effVer pathRev.reverse recorded posRev.reverse
                                  key val rest opt hnoeq hopt hdup.1 hdup.2
                            · have hok : opt.repeatable = true ∨ recorded opt.name = [] := by
                                cases hr : opt.repeatable <;> simp_all
                              have hnd : (!opt.repeatable && (Impl.lookupRecorded opt.name implRec).isSome) = false := by
                                rcases hok with hrt | hfr
                                · simp [hrt]
                                · simp [(recEq_none_iff recorded implRec opt.name hrec).mpr hfr]
                              simp only [hnd, Bool.false_eq_true, ↓reduceIte]
                              cases hp : Impl.parseValue opt.kind val with
                              | none =>
                                rw [ht]
                                exact .longEqInvalid node inherited effVer pathRev.reverse recorded posRev.reverse
                                  key val rest opt hnoeq hopt hrb hok ((parseValue_eq_none_iff _ _).mp hp)
                              | some v =>
                                rw [ht]
                                exact .longEqOk node inherited effVer pathRev.reverse recorded posRev.reverse
                                  key val rest opt v _ hnoeq hopt hrb hok ((parseValue_eq_some_iff _ _ _).mp hp)
                                  (scan_to_spec rest node inherited effVer pathRev false
                                    (recordOptValue recorded opt.name v) (Impl.recordOpt opt.name v implRec)
                                    posRev env hnode' (recEq_record recorded implRec opt.name v hrec))
                        | none =>
                          have hnoLong : ∀ o ∈ inherited ++ node.options, o.long ≠ some key := by
                            intro o ho hol
                            have := findByLong_unique _ o key ho hol hvis.2.2.1
                            rw [hfl] at this; cases this
                          cases hfn : Impl.findNegBool key (inherited ++ node.options) with
                          | some opt =>
                            rw [ht]
                            exact .longEqNegBool node inherited effVer pathRev.reverse recorded posRev.reverse
                              key val rest opt hnoeq (findNegBool_some_full key _ opt hfn)
                          | none =>
                            rw [ht]
                            exact .longEqUnknown node inherited effVer pathRev.reverse recorded posRev.reverse
                              key val rest hnoeq hhelp hver hnoLong ((findNegBool_none_iff _ _).mp hfn)
                  | none =>
                    simp only [show Impl.splitLongEq (b0 :: bs) [] = none from hsp]
                    have hnoeq : '=' ∉ (String.ofList body).toList := by
                      rw [String.toList_ofList]
                      exact (splitLongEq_nil_none_iff body).mp hsp
                    let key := String.ofList body
                    have hkne : key ≠ "" := by
                      intro h; have := congrArg String.toList h; simp [key, body] at this
                    have ht : tok = "--" ++ key := String.toList_inj.mp (by
                      simp [htl, key, body, String.toList_append, String.toList_ofList])
                    by_cases hhelp : key = "help"
                    · rw [ht, hhelp]
                      change ScanSpec env node inherited effVer pathRev.reverse false recorded posRev.reverse
                        ("--help" :: rest) _
                      simp only [show String.ofList (b0 :: bs) = "help" from hhelp, beq_self_eq_true, ↓reduceIte]
                      exact .longHelp node inherited effVer pathRev.reverse recorded posRev.reverse rest
                    · by_cases hver : key = "version"
                      · rw [ht, hver]
                        change ScanSpec env node inherited effVer pathRev.reverse false recorded posRev.reverse
                          ("--version" :: rest) _
                        simp only [show String.ofList (b0 :: bs) = "version" from hver,
                          show ("version" == "help") = false from rfl, beq_self_eq_true,
                          Bool.false_eq_true, ↓reduceIte]
                        cases hev : effVer with
                        | none => exact .longVersionUnknown node inherited pathRev.reverse recorded posRev.reverse rest
                        | some v => exact .longVersion node inherited v pathRev.reverse recorded posRev.reverse rest
                      · simp only [show String.ofList (b0 :: bs) = key from rfl,
                          beq_eq_false_iff_ne.mpr hhelp, beq_eq_false_iff_ne.mpr hver,
                          Bool.false_eq_true, ↓reduceIte]
                        cases hfl : Impl.findByLong key (inherited ++ node.options) with
                        | some opt =>
                          have hopt := findByLong_some key _ opt hfl
                          by_cases hdup : opt.repeatable = false ∧ recorded opt.name ≠ []
                          · cases hlr : Impl.lookupRecorded opt.name implRec with
                            | none => exact False.elim (hdup.2 ((recEq_none_iff recorded implRec opt.name hrec).mp hlr))
                            | some _ =>
                              simp only [hlr, hdup.1, Bool.not_false, Option.isSome_some, Bool.and_self, ↓reduceIte]
                              rw [ht]
                              exact .longDup node inherited effVer pathRev.reverse recorded posRev.reverse
                                key rest opt hnoeq hopt hdup.1 hdup.2
                          · have hok : opt.repeatable = true ∨ recorded opt.name = [] := by
                              cases hr : opt.repeatable <;> simp_all
                            have hnd : (!opt.repeatable && (Impl.lookupRecorded opt.name implRec).isSome) = false := by
                              rcases hok with hrt | hfr
                              · simp [hrt]
                              · simp [(recEq_none_iff recorded implRec opt.name hrec).mpr hfr]
                            simp only [hnd, Bool.false_eq_true, ↓reduceIte]
                            by_cases hbool : opt.kind = .bool
                            · simp only [hbool, beq_self_eq_true, ↓reduceIte]
                              rw [ht]
                              exact .longBool node inherited effVer pathRev.reverse recorded posRev.reverse
                                key rest opt _ hnoeq hopt hok hbool
                                (scan_to_spec rest node inherited effVer pathRev false
                                  (recordOptValue recorded opt.name (.bool true))
                                  (Impl.recordOpt opt.name (.bool true) implRec)
                                  posRev env hnode' (recEq_record recorded implRec opt.name (.bool true) hrec))
                            · simp only [beq_eq_false_iff_ne.mpr hbool, Bool.false_eq_true, ↓reduceIte]
                              cases rest with
                              | nil =>
                                rw [ht]
                                exact .longMissingVal node inherited effVer pathRev.reverse recorded posRev.reverse
                                  key opt hnoeq hopt hok hbool
                              | cons raw more =>
                                cases hp : Impl.parseValue opt.kind raw with
                                | none =>
                                  simp only [hp]
                                  rw [ht]
                                  exact .longValInvalid node inherited effVer pathRev.reverse recorded posRev.reverse
                                    key raw more opt hnoeq hopt hok hbool ((parseValue_eq_none_iff _ _).mp hp)
                                | some v =>
                                  simp only [hp]
                                  rw [ht]
                                  exact .longValOk node inherited effVer pathRev.reverse recorded posRev.reverse
                                    key raw more opt v _ hnoeq hopt hok hbool ((parseValue_eq_some_iff _ _ _).mp hp)
                                    (scan_to_spec more node inherited effVer pathRev false
                                      (recordOptValue recorded opt.name v) (Impl.recordOpt opt.name v implRec)
                                      posRev env hnode' (recEq_record recorded implRec opt.name v hrec))
                        | none =>
                          have hnoLong : ∀ o ∈ inherited ++ node.options, o.long ≠ some key := by
                            intro o ho hol
                            have := findByLong_unique _ o key ho hol hvis.2.2.1
                            rw [hfl] at this; cases this
                          cases hfn : Impl.findNegBool key (inherited ++ node.options) with
                          | some opt =>
                            have hneg := findNegBool_some_full key _ opt hfn
                            cases hlr : Impl.lookupRecorded opt.name implRec with
                            | some _ =>
                              have hdup : recorded opt.name ≠ [] := fun he => by
                                rw [(recEq_none_iff recorded implRec opt.name hrec).mpr he] at hlr; cases hlr
                              simp only [hlr, Option.isSome_some, ↓reduceIte]
                              rw [ht]
                              exact .longNegDup node inherited effVer pathRev.reverse recorded posRev.reverse
                                key rest opt hnoeq hneg hdup
                            | none =>
                              have hfr := (recEq_none_iff recorded implRec opt.name hrec).mp hlr
                              simp only [hlr, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                              rw [ht]
                              exact .longNegOk node inherited effVer pathRev.reverse recorded posRev.reverse
                                key rest opt _ hnoeq hneg hfr
                                (scan_to_spec rest node inherited effVer pathRev false
                                  (recordOptValue recorded opt.name (.bool false))
                                  (Impl.recordOpt opt.name (.bool false) implRec)
                                  posRev env hnode' (recEq_record recorded implRec opt.name (.bool false) hrec))
                          | none =>
                            rw [ht]
                            exact .longUnknown node inherited effVer pathRev.reverse recorded posRev.reverse
                              key rest hkne hnoeq hhelp hver hnoLong ((findNegBool_none_iff _ _).mp hfn)
              · suffices ScanSpec env node inherited effVer pathRev.reverse false recorded posRev.reverse (tok :: rest)
                    (Impl.scan (tok :: rest) node inherited effVer pathRev false implRec posRev env) by
                  rw [Impl.scan.eq_def] at this
                  simpa only [Bool.false_eq_true, ↓reduceIte, htl] using this
                rw [scan_short_step tok c1 r1 rest node inherited effVer pathRev implRec posRev env htl hc1]
                dsimp only
                obtain ⟨sbOut, hsbSpec, hsbRel⟩ := scanShortBundle_to_spec (c1 :: r1) rest.head?
                  node.shortHelp (if node.shortVersion then effVer else none)
                  (inherited ++ node.options) recorded implRec hrec
                cases hsbImpl : Impl.scanShortBundle (c1 :: r1) rest.head? node.shortHelp
                    (if node.shortVersion then effVer else none) (inherited ++ node.options) implRec with
                | error e =>
                  rw [hsbImpl] at hsbRel
                  cases sbOut with
                  | ok _ => cases hsbRel
                  | error e' => cases hsbRel; exact .shortErr node inherited effVer pathRev.reverse recorded posRev.reverse tok c1 r1 rest e htl hc1 hsbSpec
                | ok implOut =>
                  rw [hsbImpl] at hsbRel
                  cases sbOut with
                  | error _ => cases hsbRel
                  | ok specOut =>
                    cases specOut with
                    | help =>
                      cases implOut with
                      | help => exact .shortHelp node inherited effVer pathRev.reverse recorded posRev.reverse tok c1 r1 rest htl hc1 hsbSpec
                      | version _ | cont _ _ => cases hsbRel
                    | version v1 =>
                      cases implOut with
                      | version v2 =>
                        cases hsbRel
                        exact .shortVersion node inherited effVer pathRev.reverse recorded posRev.reverse tok c1 r1 rest v1 htl hc1 hsbSpec
                      | help | cont _ _ => cases hsbRel
                    | cont b1 r1' =>
                      cases implOut with
                      | help | version _ => cases hsbRel
                      | cont b2 r2' =>
                        rcases hsbRel with ⟨rfl, hrec'⟩
                        cases b1 with
                        | false =>
                          exact .shortContSame node inherited effVer pathRev.reverse recorded posRev.reverse tok c1 r1 rest r1' _ htl hc1 hsbSpec
                            (scan_to_spec rest node inherited effVer pathRev false r1' r2' posRev env hnode' hrec')
                        | true =>
                          cases rest with
                          | nil =>
                            have hne : ∀ cs rec,
                                ShortBundleSpec none node.shortHelp (if node.shortVersion then effVer else none)
                                  (inherited ++ node.options) cs rec (.ok (.cont true r1')) → False := by
                              intro cs rec hs'
                              generalize ho : Except.ok (ShortBundleOutcome.cont true r1') = o at hs'
                              induction hs' with
                              | nil _ | attachedVal _ _ _ _ _ _ _ _ _ _ => cases ho
                              | boolFlag _ _ _ _ _ _ _ _ _ ih => exact ih ho
                              | nextVal _ _ _ _ _ _ _ _ hnx _ => cases hnx
                              | _ => cases ho
                            exact False.elim (hne (c1 :: r1) recorded hsbSpec)
                          | cons nextTok more =>
                            exact .shortContNext node inherited effVer pathRev.reverse recorded posRev.reverse tok c1 r1 nextTok more r1' _ htl hc1 hsbSpec
                              (scan_to_spec more node inherited effVer pathRev false r1' r2' posRev env hnode' hrec')
          · suffices ScanSpec env node inherited effVer pathRev.reverse false recorded posRev.reverse (tok :: rest)
                (Impl.scan (tok :: rest) node inherited effVer pathRev false implRec posRev env) by
              rw [Impl.scan.eq_def] at this
              simpa only [Bool.false_eq_true, ↓reduceIte, htl] using this
            rw [scan_pos_step tok rest node inherited effVer pathRev implRec posRev env (Or.inr (Or.inr ⟨c0, r0, htl, hc0⟩))]
            exact posCase (Or.inr (Or.inr ⟨c0, r0, htl, hc0⟩))
termination_by args.length

private theorem scanSpec_sound (env : List (String × String))
    (node : CommandSpec) (inherited : List OptSpec) (effVer : Option String)
    (path : List String) (afterDD : Bool) (recorded : RecordedOpts)
    (pos args : List String) (out : Except CmdLineError ParseResult)
    (hspec : ScanSpec env node inherited effVer path afterDD recorded pos args out) :
    ∀ pathRev implRec posRev,
      path = pathRev.reverse → pos = posRev.reverse →
      ValidCommandNode inherited effVer node → RecEq recorded implRec →
      Impl.scan args node inherited effVer pathRev afterDD implRec posRev env = out := by
  have stepLongEq : ∀ (key val : String) (rest : List String) (node : CommandSpec)
      (inherited : List OptSpec) (effVer : Option String) (pathRev : List String)
      (implRec : List (String × List OptValue)) (posRev : List String),
      '=' ∉ key.toList →
      Impl.scan (("--" ++ key ++ "=" ++ val) :: rest) node inherited effVer pathRev false implRec posRev env =
        let visible := inherited ++ node.options
        if key == "help" then
          .error (.unexpectedOptionValue "help")
        else if key == "version" then
          if effVer.isSome then .error (.unexpectedOptionValue "version")
          else .error (.unknownOption ("--" ++ key ++ "=" ++ val))
        else
          match Impl.findByLong key visible with
          | some opt =>
            if opt.kind == .bool && opt.repeatable then
              .error (.unexpectedOptionValue opt.name)
            else if !opt.repeatable && (Impl.lookupRecorded opt.name implRec).isSome then
              .error (.duplicateOption opt.name)
            else
              match Impl.parseValue opt.kind val with
              | none => .error (.invalidValue opt.name val)
              | some v =>
                Impl.scan rest node inherited effVer pathRev false (Impl.recordOpt opt.name v implRec) posRev env
          | none =>
            match Impl.findNegBool key visible with
            | some opt => .error (.unexpectedOptionValue opt.name)
            | none => .error (.unknownOption ("--" ++ key ++ "=" ++ val)) := by
    intro key val rest node inherited effVer pathRev implRec posRev hnoeq
    have ht : ("--" ++ key ++ "=" ++ val).toList = '-' :: '-' :: (key.toList ++ '=' :: val.toList) := by
      simp [String.toList_append, List.append_assoc]
    have hsp := (splitLongEq_nil_some_iff (key.toList ++ '=' :: val.toList) key val).mpr ⟨rfl, hnoeq⟩
    cases hkl : key.toList with
    | nil =>
      have hk : key = "" := String.toList_inj.mp hkl
      subst hk
      rw [hkl, List.nil_append] at ht
      rw [Impl.scan.eq_def]
      simp only [Bool.false_eq_true, ↓reduceIte, ht, Impl.splitLongEq, List.reverse_nil,
        String.ofList_nil, String.ofList_toList]
      rfl
    | cons c cs =>
      rw [hkl, List.cons_append] at ht hsp
      rw [Impl.scan.eq_def]
      simp only [Bool.false_eq_true, ↓reduceIte, ht, hsp]
      rfl
  have stepLong : ∀ (key : String) (hk : key ≠ "") (rest : List String) (node : CommandSpec)
      (inherited : List OptSpec) (effVer : Option String) (pathRev : List String)
      (implRec : List (String × List OptValue)) (posRev : List String),
      '=' ∉ key.toList →
      Impl.scan (("--" ++ key) :: rest) node inherited effVer pathRev false implRec posRev env =
        let visible := inherited ++ node.options
        if key == "help" then
          .ok (.help pathRev.reverse)
        else if key == "version" then
          match effVer with
          | some v => .ok (.version pathRev.reverse v)
          | none => .error (.unknownOption "--version")
        else
          match Impl.findByLong key visible with
          | some opt =>
            if !opt.repeatable && (Impl.lookupRecorded opt.name implRec).isSome then
              .error (.duplicateOption opt.name)
            else if opt.kind == .bool then
              Impl.scan rest node inherited effVer pathRev false
                (Impl.recordOpt opt.name (.bool true) implRec) posRev env
            else
              match rest with
              | [] => .error (.missingOptionValue opt.name)
              | raw :: more =>
                match Impl.parseValue opt.kind raw with
                | none => .error (.invalidValue opt.name raw)
                | some v =>
                  Impl.scan more node inherited effVer pathRev false
                    (Impl.recordOpt opt.name v implRec) posRev env
          | none =>
            match Impl.findNegBool key visible with
            | some opt =>
              if (Impl.lookupRecorded opt.name implRec).isSome then
                .error (.duplicateOption opt.name)
              else
                Impl.scan rest node inherited effVer pathRev false
                  (Impl.recordOpt opt.name (.bool false) implRec) posRev env
            | none => .error (.unknownOption ("--" ++ key)) := by
    intro key hk rest node inherited effVer pathRev implRec posRev hnoeq
    have ht : ("--" ++ key).toList = '-' :: '-' :: key.toList := by
      simp [String.toList_append]
    have hsp := (splitLongEq_nil_none_iff key.toList).mpr hnoeq
    cases hkl : key.toList with
    | nil => exact False.elim (hk (String.toList_inj.mp hkl))
    | cons c cs =>
      rw [hkl] at ht hsp
      have hof : String.ofList (c :: cs) = key := by rw [← hkl, String.ofList_toList]
      rw [Impl.scan.eq_def]
      simp only [Bool.false_eq_true, ↓reduceIte, ht, hsp, hof]
      rfl
  have longProps : ∀ {sh hv visible key opt}, ValidVisibleOpts sh hv visible →
      opt ∈ visible ∧ opt.long = some key →
      key ≠ "" ∧ key ≠ "help" ∧ key ≠ "version" ∧ Impl.findByLong key visible = some opt := by
    intro sh hv visible key opt hvis ⟨hm, hl⟩
    obtain ⟨c, cs, hcs, _, hh, hvr, _, _⟩ := (hvis.1 opt hm).2.2.1 key hl
    exact ⟨(fun he => by rw [he] at hcs; cases hcs), hh, hvr, findByLong_unique visible opt key hm hl hvis.2.2.1⟩
  have negProps : ∀ {sh hv visible key opt}, ValidVisibleOpts sh hv visible →
      IsNegBoolOpt visible key opt →
      key ≠ "" ∧ key ≠ "help" ∧ key ≠ "version" ∧
      Impl.findByLong key visible = none ∧ Impl.findNegBool key visible = some opt := by
    intro sh hv visible key opt hvis ⟨hm, hk, hr, l, hl, hkey⟩
    subst hkey
    have hnoLong : Impl.findByLong ("no-" ++ l) visible = none :=
      findByLong_none_of_forall visible ("no-" ++ l) fun o ho => hvis.2.2.2.1 opt hm hk l hl o ho
    have hne1 : "no-" ++ l ≠ "" := by intro h; have := congrArg String.toList h; simp [String.toList_append] at this
    have hne2 : "no-" ++ l ≠ "help" := by intro h; have := congrArg String.toList h; simp [String.toList_append] at this
    have hne3 : "no-" ++ l ≠ "version" := by intro h; have := congrArg String.toList h; simp [String.toList_append] at this
    exact ⟨hne1, hne2, hne3, hnoLong, findNegBool_unique visible opt l hm hk hr hl hvis.2.2.1⟩
  have shortVerEq : ∀ (node : CommandSpec) (effVer : Option String),
      (if node.shortVersion = true then effVer else none).isSome = (node.shortVersion && effVer.isSome) := by
    intro node effVer
    cases node.shortVersion <;> simp
  induction hspec with
  | endMissingSub node inherited effVer path afterDD recorded pos hparent =>
    intro pathRev implRec posRev _ _ _ _
    cases hs : node.subcommands with
    | nil => exact False.elim (hparent hs)
    | cons _ _ => simp [Impl.scan, hs]
  | endOptsErr node inherited effVer path afterDD recorded pos e hleaf hopts =>
    intro pathRev implRec posRev _ _ hnode hrec
    cases hnode with | mk _ _ _ _ hvis _ _ _ =>
      rw [Impl.scan.eq_def]
      simp [hleaf, (resolveOptions_iff _ _ _ _ hvis.1 hrec _).mpr hopts]
  | endArgsErr node inherited effVer path afterDD recorded pos resolvedOpts e hleaf hopts hargsSpec =>
    intro pathRev implRec posRev _ hpos hnode hrec
    subst hpos
    cases hnode with | mk _ _ _ _ hvis _ hargs _ =>
      rw [Impl.scan.eq_def]
      simp [hleaf, (resolveOptions_iff _ _ _ _ hvis.1 hrec _).mpr hopts,
        (resolveArgs_iff _ _ hargs _).mpr hargsSpec]
  | endOk node inherited effVer path afterDD recorded pos resolvedOpts resolvedArgs hleaf hopts hargsSpec =>
    intro pathRev implRec posRev hpath hpos hnode hrec
    subst hpath hpos
    cases hnode with | mk _ _ _ _ hvis _ hargs _ =>
      rw [Impl.scan.eq_def]
      simp [hleaf, (resolveOptions_iff _ _ _ _ hvis.1 hrec _).mpr hopts,
        (resolveArgs_iff _ _ hargs _).mpr hargsSpec]
  | afterDDLeaf node inherited effVer path recorded pos tok rest out hleaf _ ih =>
    intro pathRev implRec posRev hpath hpos hnode hrec
    rw [Impl.scan.eq_def]
    simp only [↓reduceIte, hleaf, List.isEmpty_nil]
    exact ih pathRev implRec (tok :: posRev) hpath (by simp [hpos]) hnode hrec
  | afterDDParent node inherited effVer path recorded pos tok rest hparent =>
    intro pathRev implRec posRev _ _ _ _
    cases hs : node.subcommands with
    | nil => exact False.elim (hparent hs)
    | cons _ _ => rw [Impl.scan.eq_def]; simp [hs]
  | doubleDash node inherited effVer path recorded pos rest out _ ih =>
    intro pathRev implRec posRev hpath hpos hnode hrec
    rw [Impl.scan.eq_def]
    exact ih pathRev implRec posRev hpath hpos hnode hrec
  | longEqHelp node inherited effVer path recorded pos val rest =>
    intro pathRev implRec posRev _ _ _ _
    have ht : ("--help=" ++ val) = "--" ++ "help" ++ "=" ++ val := rfl
    rw [ht, stepLongEq "help" val _ _ _ _ _ _ _ (by decide)]
    rfl
  | longEqVersionErr node inherited effVer path recorded pos val rest hver =>
    intro pathRev implRec posRev _ _ _ _
    have ht : ("--version=" ++ val) = "--" ++ "version" ++ "=" ++ val := rfl
    rw [ht, stepLongEq "version" val _ _ _ _ _ _ _ (by decide)]
    simp [hver]
  | longEqVersionUnknown node inherited path recorded pos val rest =>
    intro pathRev implRec posRev _ _ _ _
    have ht : ("--version=" ++ val) = "--" ++ "version" ++ "=" ++ val := rfl
    rw [ht, stepLongEq "version" val _ _ _ _ _ _ _ (by decide)]
    rfl
  | longEqRepBool node inherited effVer path recorded pos key val rest opt hnoeq hopt hbool hrep =>
    intro pathRev implRec posRev _ _ hnode _
    cases hnode with | mk _ _ _ _ hvis _ _ _ =>
      obtain ⟨_, hh, hvr, hfl⟩ := longProps hvis hopt
      rw [stepLongEq key val _ _ _ _ _ _ _ hnoeq]
      simp [hh, hvr, hfl, hbool, hrep]
  | longEqDup node inherited effVer path recorded pos key val rest opt hnoeq hopt hnonrep hdup =>
    intro pathRev implRec posRev _ _ hnode hrec
    cases hnode with | mk _ _ _ _ hvis _ _ _ =>
      obtain ⟨_, hh, hvr, hfl⟩ := longProps hvis hopt
      rw [stepLongEq key val _ _ _ _ _ _ _ hnoeq]
      cases hlr : Impl.lookupRecorded opt.name implRec with
      | none => exact False.elim (hdup ((recEq_none_iff recorded implRec opt.name hrec).mp hlr))
      | some _ => simp [hh, hvr, hfl, hnonrep, hlr]
  | longEqOk node inherited effVer path recorded pos key val rest opt v out hnoeq hopt hnrb hok hval _ ih =>
    intro pathRev implRec posRev hpath hpos hnode hrec
    cases hnode with | mk _ _ _ hname hvis hparent hargs hsubs =>
      obtain ⟨_, hh, hvr, hfl⟩ := longProps hvis hopt
      have hrbf : (opt.kind == .bool && opt.repeatable) = false := by simp_all
      have hnd : (!opt.repeatable && (Impl.lookupRecorded opt.name implRec).isSome) = false := by
        rcases hok with hrt | hfr
        · simp [hrt]
        · simp [(recEq_none_iff recorded implRec opt.name hrec).mpr hfr]
      rw [stepLongEq key val _ _ _ _ _ _ _ hnoeq]
      simp only [beq_eq_false_iff_ne.mpr hh, beq_eq_false_iff_ne.mpr hvr, hfl, hrbf, hnd,
        Bool.false_eq_true, ↓reduceIte, (parseValue_eq_some_iff _ _ _).mpr hval]
      exact ih pathRev _ posRev hpath hpos ⟨inherited, effVer, node, hname, hvis, hparent, hargs, hsubs⟩
        (recEq_record recorded implRec opt.name v hrec)
  | longEqInvalid node inherited effVer path recorded pos key val rest opt hnoeq hopt hnrb hok hbad =>
    intro pathRev implRec posRev _ _ hnode hrec
    cases hnode with | mk _ _ _ _ hvis _ _ _ =>
      obtain ⟨_, hh, hvr, hfl⟩ := longProps hvis hopt
      have hrbf : (opt.kind == .bool && opt.repeatable) = false := by simp_all
      have hnd : (!opt.repeatable && (Impl.lookupRecorded opt.name implRec).isSome) = false := by
        rcases hok with hrt | hfr
        · simp [hrt]
        · simp [(recEq_none_iff recorded implRec opt.name hrec).mpr hfr]
      rw [stepLongEq key val _ _ _ _ _ _ _ hnoeq]
      simp [hh, hvr, hfl, hrbf, hnd, (parseValue_eq_none_iff _ _).mpr hbad]
  | longEqNegBool node inherited effVer path recorded pos key val rest opt hnoeq hneg =>
    intro pathRev implRec posRev _ _ hnode _
    cases hnode with | mk _ _ _ _ hvis _ _ _ =>
      obtain ⟨_, hh, hvr, hfl, hfn⟩ := negProps hvis hneg
      rw [stepLongEq key val _ _ _ _ _ _ _ hnoeq]
      simp [hh, hvr, hfl, hfn]
  | longEqUnknown node inherited effVer path recorded pos key val rest hnoeq nh nv hnoLong hnoNeg =>
    intro pathRev implRec posRev _ _ _ _
    rw [stepLongEq key val _ _ _ _ _ _ _ hnoeq]
    simp [nh, nv, findByLong_none_of_forall _ _ hnoLong, (findNegBool_none_iff _ _).mpr hnoNeg]
  | longHelp node inherited effVer path recorded pos rest =>
    intro pathRev implRec posRev hpath _ _ _
    subst hpath
    rw [show ("--help" : String) = "--" ++ "help" from rfl, stepLong "help" (by decide) _ _ _ _ _ _ _ (by decide)]
    rfl
  | longVersion node inherited v path recorded pos rest =>
    intro pathRev implRec posRev hpath _ _ _
    subst hpath
    rw [show ("--version" : String) = "--" ++ "version" from rfl, stepLong "version" (by decide) _ _ _ _ _ _ _ (by decide)]
    rfl
  | longVersionUnknown node inherited path recorded pos rest =>
    intro pathRev implRec posRev _ _ _ _
    rw [show ("--version" : String) = "--" ++ "version" from rfl, stepLong "version" (by decide) _ _ _ _ _ _ _ (by decide)]
    rfl
  | longDup node inherited effVer path recorded pos key rest opt hnoeq hopt hnonrep hdup =>
    intro pathRev implRec posRev _ _ hnode hrec
    cases hnode with | mk _ _ _ _ hvis _ _ _ =>
      obtain ⟨hkne, hh, hvr, hfl⟩ := longProps hvis hopt
      rw [stepLong key hkne _ _ _ _ _ _ _ hnoeq]
      cases hlr : Impl.lookupRecorded opt.name implRec with
      | none => exact False.elim (hdup ((recEq_none_iff recorded implRec opt.name hrec).mp hlr))
      | some _ => simp [hh, hvr, hfl, hnonrep, hlr]
  | longBool node inherited effVer path recorded pos key rest opt out hnoeq hopt hok hbool _ ih =>
    intro pathRev implRec posRev hpath hpos hnode hrec
    cases hnode with | mk _ _ _ hname hvis hparent hargs hsubs =>
      obtain ⟨hkne, hh, hvr, hfl⟩ := longProps hvis hopt
      have hnd : (!opt.repeatable && (Impl.lookupRecorded opt.name implRec).isSome) = false := by
        rcases hok with hrt | hfr
        · simp [hrt]
        · simp [(recEq_none_iff recorded implRec opt.name hrec).mpr hfr]
      rw [stepLong key hkne _ _ _ _ _ _ _ hnoeq]
      simp only [beq_eq_false_iff_ne.mpr hh, beq_eq_false_iff_ne.mpr hvr,
        hfl, hnd, hbool, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      exact ih pathRev _ posRev hpath hpos ⟨inherited, effVer, node, hname, hvis, hparent, hargs, hsubs⟩
        (recEq_record recorded implRec opt.name (.bool true) hrec)
  | longMissingVal node inherited effVer path recorded pos key opt hnoeq hopt hok hkind =>
    intro pathRev implRec posRev _ _ hnode hrec
    cases hnode with | mk _ _ _ _ hvis _ _ _ =>
      obtain ⟨hkne, hh, hvr, hfl⟩ := longProps hvis hopt
      have hnd : (!opt.repeatable && (Impl.lookupRecorded opt.name implRec).isSome) = false := by
        rcases hok with hrt | hfr
        · simp [hrt]
        · simp [(recEq_none_iff recorded implRec opt.name hrec).mpr hfr]
      rw [stepLong key hkne _ _ _ _ _ _ _ hnoeq]
      simp [hh, hvr, hfl, hnd, beq_eq_false_iff_ne.mpr hkind]
  | longValOk node inherited effVer path recorded pos key raw more opt v out hnoeq hopt hok hkind hval _ ih =>
    intro pathRev implRec posRev hpath hpos hnode hrec
    cases hnode with | mk _ _ _ hname hvis hparent hargs hsubs =>
      obtain ⟨hkne, hh, hvr, hfl⟩ := longProps hvis hopt
      have hnd : (!opt.repeatable && (Impl.lookupRecorded opt.name implRec).isSome) = false := by
        rcases hok with hrt | hfr
        · simp [hrt]
        · simp [(recEq_none_iff recorded implRec opt.name hrec).mpr hfr]
      rw [stepLong key hkne _ _ _ _ _ _ _ hnoeq]
      simp only [beq_eq_false_iff_ne.mpr hh, beq_eq_false_iff_ne.mpr hvr,
        hfl, hnd, beq_eq_false_iff_ne.mpr hkind, Bool.false_eq_true, ↓reduceIte,
        (parseValue_eq_some_iff _ _ _).mpr hval]
      exact ih pathRev _ posRev hpath hpos ⟨inherited, effVer, node, hname, hvis, hparent, hargs, hsubs⟩
        (recEq_record recorded implRec opt.name v hrec)
  | longValInvalid node inherited effVer path recorded pos key raw more opt hnoeq hopt hok hkind hbad =>
    intro pathRev implRec posRev _ _ hnode hrec
    cases hnode with | mk _ _ _ _ hvis _ _ _ =>
      obtain ⟨hkne, hh, hvr, hfl⟩ := longProps hvis hopt
      have hnd : (!opt.repeatable && (Impl.lookupRecorded opt.name implRec).isSome) = false := by
        rcases hok with hrt | hfr
        · simp [hrt]
        · simp [(recEq_none_iff recorded implRec opt.name hrec).mpr hfr]
      rw [stepLong key hkne _ _ _ _ _ _ _ hnoeq]
      simp [hh, hvr, hfl, hnd, beq_eq_false_iff_ne.mpr hkind,
        (parseValue_eq_none_iff _ _).mpr hbad]
  | longNegDup node inherited effVer path recorded pos key rest opt hnoeq hneg hdup =>
    intro pathRev implRec posRev _ _ hnode hrec
    cases hnode with | mk _ _ _ _ hvis _ _ _ =>
      obtain ⟨hkne, hh, hvr, hfl, hfn⟩ := negProps hvis hneg
      rw [stepLong key hkne _ _ _ _ _ _ _ hnoeq]
      cases hlr : Impl.lookupRecorded opt.name implRec with
      | none => exact False.elim (hdup ((recEq_none_iff recorded implRec opt.name hrec).mp hlr))
      | some _ => simp [hh, hvr, hfl, hfn, hlr]
  | longNegOk node inherited effVer path recorded pos key rest opt out hnoeq hneg hfr _ ih =>
    intro pathRev implRec posRev hpath hpos hnode hrec
    cases hnode with | mk _ _ _ hname hvis hparent hargs hsubs =>
      obtain ⟨hkne, hh, hvr, hfl, hfn⟩ := negProps hvis hneg
      rw [stepLong key hkne _ _ _ _ _ _ _ hnoeq]
      simp only [beq_eq_false_iff_ne.mpr hh, beq_eq_false_iff_ne.mpr hvr,
        hfl, hfn, (recEq_none_iff recorded implRec opt.name hrec).mpr hfr, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte]
      exact ih pathRev _ posRev hpath hpos ⟨inherited, effVer, node, hname, hvis, hparent, hargs, hsubs⟩
        (recEq_record recorded implRec opt.name (.bool false) hrec)
  | longUnknown node inherited effVer path recorded pos key rest hkne hnoeq nh nv hnoLong hnoNeg =>
    intro pathRev implRec posRev _ _ _ _
    rw [stepLong key hkne _ _ _ _ _ _ _ hnoeq]
    simp [nh, nv, findByLong_none_of_forall _ _ hnoLong, (findNegBool_none_iff _ _).mpr hnoNeg]
  | shortErr node inherited effVer path recorded pos tok c cs rest e htok hne hsb =>
    intro pathRev implRec posRev _ _ hnode hrec
    cases hnode with | mk _ _ _ _ hvis _ _ _ =>
      have hrel := shortBundleSpec_sound rest.head? node.shortHelp
        (if node.shortVersion then effVer else none) (inherited ++ node.options) (c :: cs)
        recorded (.error e) (shortVerEq node effVer ▸ hvis) hsb implRec hrec
      rw [scan_short_step tok c cs rest node inherited effVer pathRev implRec posRev env htok hne]
      dsimp only
      cases hm : Impl.scanShortBundle (c :: cs) rest.head? node.shortHelp
          (if node.shortVersion then effVer else none) (inherited ++ node.options) implRec with
      | ok _ => rw [hm] at hrel; cases hrel
      | error e' => rw [hm] at hrel; cases hrel; rfl
  | shortHelp node inherited effVer path recorded pos tok c cs rest htok hne hsb =>
    intro pathRev implRec posRev hpath _ hnode hrec
    subst hpath
    cases hnode with | mk _ _ _ _ hvis _ _ _ =>
      have hrel := shortBundleSpec_sound rest.head? node.shortHelp
        (if node.shortVersion then effVer else none) (inherited ++ node.options) (c :: cs)
        recorded (.ok .help) (shortVerEq node effVer ▸ hvis) hsb implRec hrec
      rw [scan_short_step tok c cs rest node inherited effVer pathRev implRec posRev env htok hne]
      dsimp only
      cases hm : Impl.scanShortBundle (c :: cs) rest.head? node.shortHelp
          (if node.shortVersion then effVer else none) (inherited ++ node.options) implRec with
      | error _ => rw [hm] at hrel; cases hrel
      | ok o => rw [hm] at hrel; cases o with | help => rfl | version _ | cont _ _ => cases hrel
  | shortVersion node inherited effVer path recorded pos tok c cs rest v htok hne hsb =>
    intro pathRev implRec posRev hpath _ hnode hrec
    subst hpath
    cases hnode with | mk _ _ _ _ hvis _ _ _ =>
      have hrel := shortBundleSpec_sound rest.head? node.shortHelp
        (if node.shortVersion then effVer else none) (inherited ++ node.options) (c :: cs)
        recorded (.ok (.version v)) (shortVerEq node effVer ▸ hvis) hsb implRec hrec
      rw [scan_short_step tok c cs rest node inherited effVer pathRev implRec posRev env htok hne]
      dsimp only
      cases hm : Impl.scanShortBundle (c :: cs) rest.head? node.shortHelp
          (if node.shortVersion then effVer else none) (inherited ++ node.options) implRec with
      | error _ => rw [hm] at hrel; cases hrel
      | ok o => rw [hm] at hrel; cases o with | version v' => cases hrel; rfl | help | cont _ _ => cases hrel
  | shortContSame node inherited effVer path recorded pos tok c cs rest recorded' out htok hne hsb _ ih =>
    intro pathRev implRec posRev hpath hpos hnode hrec
    cases hnode with | mk _ _ _ hname hvis hparent hargs hsubs =>
      have hrel := shortBundleSpec_sound rest.head? node.shortHelp
        (if node.shortVersion then effVer else none) (inherited ++ node.options) (c :: cs)
        recorded (.ok (.cont false recorded')) (shortVerEq node effVer ▸ hvis) hsb implRec hrec
      rw [scan_short_step tok c cs rest node inherited effVer pathRev implRec posRev env htok hne]
      dsimp only
      cases hm : Impl.scanShortBundle (c :: cs) rest.head? node.shortHelp
          (if node.shortVersion then effVer else none) (inherited ++ node.options) implRec with
      | error _ => rw [hm] at hrel; cases hrel
      | ok o =>
        rw [hm] at hrel
        cases o with
        | help | version _ => cases hrel
        | cont b implRec' =>
          rcases hrel with ⟨rfl, hrec'⟩
          exact ih pathRev implRec' posRev hpath hpos
            ⟨inherited, effVer, node, hname, hvis, hparent, hargs, hsubs⟩ hrec'
  | shortContNext node inherited effVer path recorded pos tok c cs nextTok more recorded' out htok hne hsb _ ih =>
    intro pathRev implRec posRev hpath hpos hnode hrec
    cases hnode with | mk _ _ _ hname hvis hparent hargs hsubs =>
      have hrel := shortBundleSpec_sound (some nextTok) node.shortHelp
        (if node.shortVersion then effVer else none) (inherited ++ node.options) (c :: cs)
        recorded (.ok (.cont true recorded')) (shortVerEq node effVer ▸ hvis) hsb implRec hrec
      rw [scan_short_step tok c cs (nextTok :: more) node inherited effVer pathRev implRec posRev env htok hne]
      dsimp only [List.head?]
      cases hm : Impl.scanShortBundle (c :: cs) (some nextTok) node.shortHelp
          (if node.shortVersion then effVer else none) (inherited ++ node.options) implRec with
      | error _ => rw [hm] at hrel; cases hrel
      | ok o =>
        rw [hm] at hrel
        cases o with
        | help | version _ => cases hrel
        | cont b implRec' =>
          rcases hrel with ⟨rfl, hrec'⟩
          exact ih pathRev implRec' posRev hpath hpos
            ⟨inherited, effVer, node, hname, hvis, hparent, hargs, hsubs⟩ hrec'
  | posLeaf node inherited effVer path recorded pos tok rest out hpt hleaf _ ih =>
    intro pathRev implRec posRev hpath hpos hnode hrec
    rw [scan_pos_step tok rest node inherited effVer pathRev implRec posRev env hpt]
    simp only [hleaf, List.isEmpty_nil, ↓reduceIte]
    exact ih pathRev implRec (tok :: posRev) hpath (by simp [hpos]) hnode hrec
  | subcommand node inherited effVer path recorded pos tok rest sub out hpt hparent hsub _ ih =>
    intro pathRev implRec posRev hpath hpos hnode hrec
    cases hnode with | mk _ _ _ _ _ hp _ hsubs =>
      have hf := findSubcommand_unique node.subcommands sub tok hsub.1 hsub.2 (hp hparent).2
      have hemp : node.subcommands.isEmpty = false := by
        cases hs : node.subcommands <;> simp_all
      rw [scan_pos_step tok rest node inherited effVer pathRev implRec posRev env hpt]
      simp only [hemp, Bool.false_eq_true, ↓reduceIte, hf, effectiveVersion_eq]
      exact ih (tok :: pathRev) implRec posRev (by simp [hpath]) hpos (hsubs sub hsub.1) hrec
  | unknownSubcommand node inherited effVer path recorded pos tok rest hpt hparent hnone =>
    intro pathRev implRec posRev _ _ _ _
    have hf := (findSubcommand_none_iff tok node.subcommands).mpr hnone
    have hemp : node.subcommands.isEmpty = false := by
      cases hs : node.subcommands <;> simp_all
    rw [scan_pos_step tok rest node inherited effVer pathRev implRec posRev env hpt]
    simp only [hemp, Bool.false_eq_true, ↓reduceIte, hf]

/-- `parse spec args env` produces `out` if and only if `ParseSpec spec args env out` holds. -/
theorem parse_iff_parseSpec (spec : CommandSpec) (args : List String)
    (env : List (String × String)) (out : Except CmdLineError ParseResult) :
    parse spec args env = out ↔ ParseSpec spec args env out := by
  constructor
  · rintro rfl
    by_cases h : ValidSpec spec
    · have hval : Impl.validateSpec spec = .ok () := (validateSpec_iff_validSpec spec).mpr h
      change ParseSpec spec args env (Impl.parse spec args env)
      rw [Impl.parse, hval]
      exact .valid h _ (scan_to_spec args spec [] spec.version [] false (fun _ => []) [] [] env h
        ⟨fun _ => rfl, fun _ _ hg => by cases hg⟩)
    · rw [parse_rejects_invalidSpec spec args env h]
      exact .invalid h
  · intro hspec
    cases hspec with
    | invalid h => exact parse_rejects_invalidSpec spec args env h
    | valid h _ hscan =>
      have hval : Impl.validateSpec spec = .ok () := (validateSpec_iff_validSpec spec).mpr h
      change Impl.parse spec args env = _
      rw [Impl.parse, hval]
      exact scanSpec_sound env spec [] spec.version [] false (fun _ => []) [] args _ hscan
        [] [] [] rfl rfl h ⟨fun _ => rfl, fun _ _ hg => by cases hg⟩

private theorem canonicalFlag_iff (opt : OptSpec) (hopt : ValidOpt opt) (tok : String) :
    Impl.flagToken opt = tok ↔ CanonicalFlag opt tok := by
  unfold Impl.flagToken CanonicalFlag
  cases hl : opt.long with
  | some l => simp [eq_comm]
  | none =>
    cases hs : opt.short with
    | some c => simp [eq_comm]
    | none =>
      exfalso
      rcases hopt.2.1 with h1 | h2
      · simp [hl] at h1
      · simp [hs] at h2

private theorem defaultIsBoolTrue_iff (opt : OptSpec) :
    Impl.defaultIsBoolTrue opt = true ↔ DefaultIsTrue opt := by
  unfold Impl.defaultIsBoolTrue DefaultIsTrue
  cases hd : opt.default with
  | none => simp
  | some d =>
    simp only [Impl.parseValue, Option.some.injEq, exists_eq_left']
    cases hb : Impl.parseBoolStr d with
    | none =>
      simp only [reduceCtorEq, beq_iff_eq, false_iff]
      intro ht
      have := (parseBoolStr_eq_some_iff d true).mpr ht
      rw [hb] at this
      cases this
    | some b =>
      cases b with
      | true => simpa using (parseBoolStr_eq_some_iff d true).mp hb
      | false =>
        simp only [beq_iff_eq, Option.some.injEq, OptValue.bool.injEq, Bool.false_eq_true, false_iff]
        intro ht
        have := (parseBoolStr_eq_some_iff d true).mpr ht
        rw [hb] at this
        cases this

private theorem walkSubcommands_iff (path : List String) (inherited : List OptSpec)
    (effVer : Option String) (node : CommandSpec)
    (hnode : ValidCommandNode inherited effVer node)
    (out : Except CmdLineError (List OptSpec × CommandSpec)) :
    Impl.walkSubcommands path inherited node = out ↔ WalkSubcommandsSpec path inherited node out := by
  induction path generalizing inherited effVer node out with
  | nil =>
    constructor
    · rintro rfl
      unfold Impl.walkSubcommands
      cases hs : node.subcommands with
      | nil => exact .leaf inherited node hs
      | cons _ _ => exact .missingSub inherited node (by simp [hs])
    · intro h
      cases h with
      | leaf _ _ hleaf => simp [Impl.walkSubcommands, hleaf]
      | missingSub _ _ hparent =>
        cases hs : node.subcommands with
        | nil => exact False.elim (hparent hs)
        | cons _ _ => simp [Impl.walkSubcommands, hs]
  | cons seg rest ih =>
    cases hnode with | mk _ _ _ _ _ hparent _ hsubs =>
      constructor
      · rintro rfl
        unfold Impl.walkSubcommands
        cases hf : Impl.findSubcommand seg node.subcommands with
        | none => exact .unknownSub seg rest inherited node ((findSubcommand_none_iff seg _).mp hf)
        | some sub =>
          have hsf := findSubcommand_some seg _ sub hf
          exact .step seg rest inherited node sub _ hsf
            ((ih (inherited ++ node.options) (effectiveVersion effVer sub.version) sub
              (hsubs sub hsf.1) _).mp rfl)
      · intro h
        cases h with
        | step _ _ _ _ sub _ hsf hrest =>
          have hne : node.subcommands ≠ [] := fun he => by rw [he] at hsf; cases hsf.1
          rw [Impl.walkSubcommands, findSubcommand_unique node.subcommands sub seg hsf.1 hsf.2 (hparent hne).2]
          exact (ih (inherited ++ node.options) (effectiveVersion effVer sub.version) sub
            (hsubs sub hsf.1) _).mpr hrest
        | unknownSub _ _ _ _ hnone =>
          rw [Impl.walkSubcommands, (findSubcommand_none_iff seg _).mpr hnone]

private theorem pushArgVals_iff (name : String) (kind : ValueKind) (vals : List OptValue)
    (out : Except CmdLineError (List String)) :
    (Impl.pushArgVals name kind vals []).map List.reverse = out ↔
      FormatTypedVals name kind vals out := by
  induction vals generalizing out with
  | nil =>
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons v rest ih =>
    constructor
    · rintro rfl
      rw [Impl.pushArgVals.eq_def]
      by_cases hm : Impl.valueMatchesKind kind v = true
      · simp only [hm, ↓reduceIte]
        rw [pushArgVals_acc]
        have hspec := (ih _).mp rfl
        have hmap : ((Impl.pushArgVals name kind rest []).map (· ++ [Impl.formatValue v])).map List.reverse =
            ((Impl.pushArgVals name kind rest []).map List.reverse).map (Impl.formatValue v :: ·) := by
          cases Impl.pushArgVals name kind rest [] <;> simp [Except.map]
        rw [hmap]
        exact .consOk v rest (Impl.formatValue v) _ ((valueMatchesKind_iff kind v).mp hm)
          ((formatValue_iff v _).mp rfl) hspec
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, Except.map]
        exact .consErr v rest (Impl.formatValue v) (fun hv => hm ((valueMatchesKind_iff kind v).mpr hv))
          ((formatValue_iff v _).mp rfl)
    · intro h
      cases h with
      | consOk _ _ s restOut hv hfmt hrest =>
        rw [Impl.pushArgVals.eq_def]
        dsimp only
        rw [(valueMatchesKind_iff kind v).mpr hv, (formatValue_iff v s).mpr hfmt]
        simp only [↓reduceIte]
        rw [pushArgVals_acc, ← (ih _).mpr hrest]
        cases Impl.pushArgVals name kind rest [] <;> simp [Except.map]
      | consErr _ _ s hnv hfmt =>
        have hmf : Impl.valueMatchesKind kind v = false :=
          Bool.eq_false_iff.mpr fun hv => hnv ((valueMatchesKind_iff kind v).mp hv)
        rw [Impl.pushArgVals.eq_def]
        dsimp only
        rw [hmf, (formatValue_iff v s).mpr hfmt]
        rfl

private theorem pushNonBoolOptVals_iff (name flag : String) (kind : ValueKind) (vals : List OptValue)
    (out : Except CmdLineError (List String)) :
    (Impl.pushNonBoolOptVals name flag kind vals []).map List.reverse = out ↔
      ∃ rawOut, FormatTypedVals name kind vals rawOut ∧
        out = rawOut.map (List.flatMap fun s => [flag, s]) := by
  have heq : (Impl.pushNonBoolOptVals name flag kind vals []).map List.reverse =
      ((Impl.pushArgVals name kind vals []).map List.reverse).map (List.flatMap fun s => [flag, s]) := by
    induction vals with
    | nil => rfl
    | cons v rest ih =>
      rw [Impl.pushNonBoolOptVals.eq_def, Impl.pushArgVals.eq_def]
      by_cases hm : Impl.valueMatchesKind kind v = true
      · simp only [hm, ↓reduceIte]
        rw [pushNonBoolOptVals_acc, pushArgVals_acc]
        cases h1 : Impl.pushNonBoolOptVals name flag kind rest [] <;>
          cases h2 : Impl.pushArgVals name kind rest [] <;>
          simp_all [Except.map]
      · simp [hm, Except.map]
  rw [heq]
  constructor
  · rintro rfl
    exact ⟨_, (pushArgVals_iff name kind vals _).mp rfl, rfl⟩
  · rintro ⟨rawOut, hfmt, rfl⟩
    rw [(pushArgVals_iff name kind vals rawOut).mpr hfmt]

private theorem pushRepeatableBool_eq_ok (name flag : String) (vals : List OptValue)
    (hall : ∀ v ∈ vals, v = .bool true) :
    (Impl.pushRepeatableBool name flag vals []).map List.reverse = .ok (vals.map fun _ => flag) := by
  induction vals with
  | nil => rfl
  | cons v rest ih =>
    have hv := hall v (List.mem_cons_self ..)
    subst hv
    rw [Impl.pushRepeatableBool.eq_def]
    dsimp only
    rw [pushRepeatableBool_acc]
    have hr := ih fun x hx => hall x (List.mem_cons_of_mem _ hx)
    cases h1 : Impl.pushRepeatableBool name flag rest [] <;> simp_all [Except.map]

private theorem pushRepeatableBool_eq_err (name flag : String) (pre : List OptValue)
    (bad : OptValue) (suf : List OptValue)
    (hall : ∀ v ∈ pre, v = .bool true) (hbad : bad ≠ .bool true) :
    Impl.pushRepeatableBool name flag (pre ++ bad :: suf) [] =
      .error (.invalidValue name (Impl.formatValue bad)) := by
  induction pre with
  | nil =>
    cases bad with
    | bool b => cases b with
      | true => exact False.elim (hbad rfl)
      | false => rfl
    | _ => rfl
  | cons v rest ih =>
    have hv := hall v (List.mem_cons_self ..)
    subst hv
    rw [List.cons_append, Impl.pushRepeatableBool.eq_def]
    dsimp only
    rw [pushRepeatableBool_acc,
      ih fun x hx => hall x (List.mem_cons_of_mem _ hx)]
    rfl

private theorem renderOptions_iff (visible : List OptSpec) (entries : List (String × List OptValue))
    (hvalid : ∀ o ∈ visible, ValidOpt o) (out : Except CmdLineError (List String)) :
    Impl.renderOptions visible entries [] = out ↔ RenderOptionsSpec visible entries out := by
  have headOpt : ∀ opt vals (hopt : ValidOpt opt),
      ∀ ro, RenderOptValsSpec opt vals ro →
        ∀ restV restE,
          Impl.renderOptions (opt :: restV) ((opt.name, vals) :: restE) [] =
            match ro with
            | .error e => .error e
            | .ok toks => (Impl.renderOptions restV restE []).map (toks ++ ·) := by
    intro opt vals hopt ro hro restV restE
    rw [Impl.renderOptions.eq_def]
    simp only [beq_self_eq_true, ↓reduceIte]
    cases hro with
    | empty => rfl
    | duplicate v1 v2 vs hnonrep => simp [hnonrep]
    | repBoolOk vals flag hbool hrep hne hall hflag =>
      cases vals with
      | nil => exact False.elim (hne rfl)
      | cons v vs =>
        have hpr := pushRepeatableBool_eq_ok opt.name flag (v :: vs) hall
        simp only [hrep, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          hbool, beq_self_eq_true, (canonicalFlag_iff opt hopt flag).mpr hflag]
        cases hp : Impl.pushRepeatableBool opt.name flag (v :: vs) [] with
        | error e => rw [hp] at hpr; cases hpr
        | ok acc' =>
          rw [hp, Except.map, Except.ok.injEq] at hpr
          dsimp only
          rw [renderOptions_acc, hpr]
    | repBoolErr pre bad suf s hbool hrep hall hbad hfmt =>
      cases hcons : pre ++ bad :: suf with
      | nil => cases pre <;> cases hcons
      | cons v vs =>
        have hpr := pushRepeatableBool_eq_err opt.name (Impl.flagToken opt) pre bad suf hall hbad
        rw [hcons] at hpr
        simp [hrep, hbool, hpr, (formatValue_iff bad s).mpr hfmt]
    | boolTrue flag hbool hnonrep hflag =>
      simp only [hnonrep, List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, hbool, beq_self_eq_true, (canonicalFlag_iff opt hopt flag).mpr hflag]
      rw [renderOptions_acc]
      rfl
    | boolFalseNeg l hbool hnonrep hneed hlong =>
      have hn : (opt.required || Impl.defaultIsBoolTrue opt) = true := by
        rcases hneed with hr | hd
        · simp [hr]
        · simp [(defaultIsBoolTrue_iff opt).mpr hd]
      simp only [hnonrep, List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, hbool, beq_self_eq_true, hn, hlong]
      rw [renderOptions_acc]
      rfl
    | boolFalseNoLong hbool hnonrep hneed hlong =>
      have hn : (opt.required || Impl.defaultIsBoolTrue opt) = true := by
        rcases hneed with hr | hd
        · simp [hr]
        · simp [(defaultIsBoolTrue_iff opt).mpr hd]
      simp [hnonrep, hbool, hn, hlong]
    | boolFalseOmit hbool hnonrep hreq hdef =>
      have hdf : Impl.defaultIsBoolTrue opt = false :=
        Bool.eq_false_iff.mpr fun h => hdef ((defaultIsBoolTrue_iff opt).mp h)
      simp [hnonrep, hbool, hreq, hdf]
      cases Impl.renderOptions restV restE [] <;> rfl
    | boolBadType v s hbool hnonrep hnb hfmt =>
      simp only [hnonrep, List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, hbool, beq_self_eq_true]
      cases v with
      | bool b => exact False.elim (hnb b rfl)
      | _ => simp [(formatValue_iff _ s).mpr hfmt]
    | nonBool vals flag rawOut hkind hne hcard hflag hfmt =>
      cases vals with
      | nil => exact False.elim (hne rfl)
      | cons v vs =>
        have hnd : (!opt.repeatable && !vs.isEmpty) = false := by
          rcases hcard with hrt | hlen
          · simp [hrt]
          · cases vs <;> simp_all
        have hpn := (pushNonBoolOptVals_iff opt.name flag opt.kind (v :: vs) _).mpr ⟨rawOut, hfmt, rfl⟩
        simp only [hnd, beq_eq_false_iff_ne.mpr hkind, Bool.false_eq_true, ↓reduceIte,
          (canonicalFlag_iff opt hopt flag).mpr hflag]
        cases hp : Impl.pushNonBoolOptVals opt.name flag opt.kind (v :: vs) [] with
        | error e =>
          rw [hp] at hpn
          cases rawOut <;> simp_all [Except.map]
        | ok acc' =>
          rw [hp] at hpn
          cases rawOut with
          | error _ => simp [Except.map] at hpn
          | ok raws =>
            simp only [Except.map, Except.ok.injEq] at hpn
            dsimp only
            rw [renderOptions_acc, hpn]
            rfl
  have headOptEx : ∀ opt vals, ValidOpt opt → ∃ ro, RenderOptValsSpec opt vals ro := by
    intro opt vals hopt
    cases vals with
    | nil => exact ⟨_, .empty⟩
    | cons v vs =>
      by_cases hdup : opt.repeatable = false ∧ vs ≠ []
      · cases vs with
        | nil => exact False.elim (hdup.2 rfl)
        | cons v2 vs' => exact ⟨_, .duplicate v v2 vs' hdup.1⟩
      · have hcard : opt.repeatable = true ∨ (v :: vs).length = 1 := by
          cases hr : opt.repeatable <;> cases vs <;> simp_all
        have hflag := (canonicalFlag_iff opt hopt (Impl.flagToken opt)).mp rfl
        by_cases hbool : opt.kind = .bool
        · cases hrep : opt.repeatable with
          | true =>
            have splitBool : ∀ xs : List OptValue,
                (∀ x ∈ xs, x = .bool true) ∨
                ∃ pre bad suf, xs = pre ++ bad :: suf ∧ (∀ x ∈ pre, x = .bool true) ∧ bad ≠ .bool true := by
              intro xs
              induction xs with
              | nil => exact Or.inl fun _ h => nomatch h
              | cons x xr ih =>
                by_cases hx : x = .bool true
                · subst hx
                  rcases ih with hall | ⟨pre, bad, suf, rfl, hp, hb⟩
                  · exact Or.inl fun y hy => by
                      rcases List.mem_cons.mp hy with rfl | h
                      · rfl
                      · exact hall y h
                  · exact Or.inr ⟨.bool true :: pre, bad, suf, rfl, fun y hy => by
                      rcases List.mem_cons.mp hy with rfl | h
                      · rfl
                      · exact hp y h, hb⟩
                · exact Or.inr ⟨[], x, xr, rfl, (fun _ h => nomatch h), hx⟩
            rcases splitBool (v :: vs) with hall | ⟨pre, bad, suf, heq, hp, hb⟩
            · exact ⟨_, .repBoolOk (v :: vs) _ hbool hrep (by simp) hall hflag⟩
            · rw [heq]
              exact ⟨_, .repBoolErr pre bad suf _ hbool hrep hp hb ((formatValue_iff bad _).mp rfl)⟩
          | false =>
            have hvs : vs = [] := by cases vs <;> simp_all
            subst hvs
            cases v with
            | bool b =>
              cases b with
              | true => exact ⟨_, .boolTrue _ hbool hrep hflag⟩
              | false =>
                by_cases hneed : opt.required = true ∨ DefaultIsTrue opt
                · cases hl : opt.long with
                  | some l => exact ⟨_, .boolFalseNeg l hbool hrep hneed hl⟩
                  | none => exact ⟨_, .boolFalseNoLong hbool hrep hneed hl⟩
                · exact ⟨_, .boolFalseOmit hbool hrep
                    (Bool.eq_false_iff.mpr fun h => hneed (Or.inl h))
                    (fun h => hneed (Or.inr h))⟩
            | _ => exact ⟨_, .boolBadType _ _ hbool hrep (fun _ h => nomatch h) ((formatValue_iff _ _).mp rfl)⟩
        · exact ⟨_, .nonBool (v :: vs) _ _ hbool (by simp) hcard hflag ((pushArgVals_iff opt.name opt.kind (v :: vs) _).mp rfl)⟩
  have reqIff : ∀ opt : OptSpec,
      (opt.required || opt.default.isSome || (opt.kind == .bool && !opt.repeatable)) = true ↔
        OptEntryRequired opt := by
    intro opt
    simp [OptEntryRequired, or_assoc]
  induction visible generalizing entries out with
  | nil =>
    cases entries with
    | nil =>
      constructor
      · rintro rfl; exact .nilOk
      · intro h; cases h; rfl
    | cons kv rest =>
      rcases kv with ⟨k, vals⟩
      constructor
      · rintro rfl; exact .nilUnknown k vals rest
      · intro h; cases h; rfl
  | cons opt restV ih =>
    have hopt := hvalid opt (List.mem_cons_self ..)
    have hrest := fun o ho => hvalid o (List.mem_cons_of_mem _ ho)
    have absentEq : (∀ vals restE, entries ≠ (opt.name, vals) :: restE) →
        Impl.renderOptions (opt :: restV) entries [] =
          if opt.required || opt.default.isSome || (opt.kind == .bool && !opt.repeatable) then
            .error (.missingOption opt.name)
          else
            Impl.renderOptions restV entries [] := by
      intro habs
      cases entries with
      | nil => rfl
      | cons kv restE =>
        rcases kv with ⟨k, vals⟩
        have hne : k ≠ opt.name := fun h => habs vals restE (h ▸ rfl)
        rw [Impl.renderOptions.eq_def]
        simp [hne]
    constructor
    · rintro rfl
      by_cases hpres : ∃ vals restE, entries = (opt.name, vals) :: restE
      · rcases hpres with ⟨vals, restE, rfl⟩
        obtain ⟨ro, hro⟩ := headOptEx opt vals hopt
        rw [headOpt opt vals hopt ro hro restV restE]
        cases ro with
        | error e => exact .presentErr opt restV vals restE e hro
        | ok toks => exact .presentOk opt restV vals restE toks _ hro ((ih restE hrest _).mp rfl)
      · have habs : ∀ vals restE, entries ≠ (opt.name, vals) :: restE := fun v r h => hpres ⟨v, r, h⟩
        rw [absentEq habs]
        by_cases hr : (opt.required || opt.default.isSome || (opt.kind == .bool && !opt.repeatable)) = true
        · simp only [hr, ↓reduceIte]
          exact .absentErr opt restV entries habs ((reqIff opt).mp hr)
        · simp only [hr, Bool.false_eq_true, ↓reduceIte]
          exact .absentSkip opt restV entries _ habs (fun h => hr ((reqIff opt).mpr h))
            ((ih entries hrest _).mp rfl)
    · intro hspec
      cases hspec with
      | presentErr _ _ vals restE e hro =>
        rw [headOpt opt vals hopt (.error e) hro restV restE]
      | presentOk _ _ vals restE toks restOut hro hroRest =>
        rw [headOpt opt vals hopt (.ok toks) hro restV restE, (ih restE hrest _).mpr hroRest]
      | absentErr _ _ _ habs hreq =>
        rw [absentEq habs, (reqIff opt).mpr hreq]
        rfl
      | absentSkip _ _ _ _ habs hnreq hroRest =>
        have hrf : (opt.required || opt.default.isSome || (opt.kind == .bool && !opt.repeatable)) = false :=
          Bool.eq_false_iff.mpr fun h => hnreq ((reqIff opt).mp h)
        rw [absentEq habs, hrf]
        exact (ih entries hrest _).mpr hroRest

private theorem renderPosArgs_iff (specs : List ArgSpec) (entries : List (String × List OptValue))
    (omitted? : Option String) (hvalid : ∀ a ∈ specs, ValidArg a)
    (out : Except CmdLineError (List String)) :
    Impl.renderPosArgs specs entries omitted? [] = out ↔
      RenderPosArgsSpec specs entries omitted? out := by
  have orEq : ∀ (o : Option String) (name : String),
      (match o with | some m => some m | none => some name) = o.or (some name) := by
    intro o name; cases o <;> rfl
  induction specs generalizing entries omitted? out with
  | nil =>
    cases entries with
    | nil =>
      constructor
      · rintro rfl; exact .nilOk omitted?
      · intro h; cases h; rfl
    | cons kv rest =>
      rcases kv with ⟨k, vals⟩
      constructor
      · rintro rfl; exact .nilExtra k vals rest omitted?
      · intro h; cases h; rfl
  | cons arg restS ih =>
    have harg := hvalid arg (List.mem_cons_self ..)
    have hrest := fun a ha => hvalid a (List.mem_cons_of_mem _ ha)
    have absentEq : (∀ vals restE, entries ≠ (arg.name, vals) :: restE) →
        Impl.renderPosArgs (arg :: restS) entries omitted? [] =
          if arg.required || arg.default.isSome then
            .error (.missingArgument arg.name)
          else
            Impl.renderPosArgs restS entries (omitted?.or (some arg.name)) [] := by
      intro habs
      cases entries with
      | nil =>
        rw [Impl.renderPosArgs.eq_def]
        dsimp only
        cases hreq : (arg.required || arg.default.isSome)
        · exact congrArg (fun o => Impl.renderPosArgs restS [] o []) (orEq omitted? arg.name)
        · rfl
      | cons kv restE =>
        rcases kv with ⟨k, vals⟩
        have hne : k ≠ arg.name := fun h => habs vals restE (h ▸ rfl)
        rw [Impl.renderPosArgs.eq_def]
        simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
        cases hreq : (arg.required || arg.default.isSome)
        · exact congrArg (fun o => Impl.renderPosArgs restS ((k, vals) :: restE) o []) (orEq omitted? arg.name)
        · rfl
    constructor
    · rintro rfl
      by_cases hpres : ∃ vals restE, entries = (arg.name, vals) :: restE
      · rcases hpres with ⟨vals, restE, rfl⟩
        rw [Impl.renderPosArgs.eq_def]
        simp only [beq_self_eq_true, ↓reduceIte]
        cases vals with
        | nil => exact .presentEmpty arg restS restE omitted?
        | cons v vs =>
          by_cases hmulti : arg.variadic = false ∧ vs ≠ []
          · cases vs with
            | nil => exact False.elim (hmulti.2 rfl)
            | cons v2 vs' =>
              have hlen : (!arg.variadic && (v :: v2 :: vs').length != 1) = true := by simp [hmulti.1]
              change RenderPosArgsSpec (arg :: restS) ((arg.name, v :: v2 :: vs') :: restE) omitted?
                (if (!arg.variadic && (v :: v2 :: vs').length != 1) = true then _ else _)
              rw [hlen]
              exact .presentMultiNonVar arg restS v v2 vs' restE omitted? hmulti.1
          · have hcard : arg.variadic = true ∨ (v :: vs).length = 1 := by
              cases hv : arg.variadic <;> cases vs <;> simp_all
            have hmf : (!arg.variadic && (v :: vs).length != 1) = false := by
              rcases hcard with hvt | hlen
              · simp [hvt]
              · simp [hlen]
            simp only [hmf, Bool.false_eq_true, ↓reduceIte]
            cases omitted? with
            | some missingName =>
              cases hdef : arg.default with
              | none =>
                exact .presentAfterOmitErr arg restS (v :: vs) restE missingName (by simp) hcard
                  (by rintro ⟨_, d, _, hd, _⟩; rw [hdef] at hd; cases hd)
              | some d =>
                have hsome := (parseValue_isSome_iff arg.kind d).mpr (harg.2.2.2 d hdef)
                cases hp : Impl.parseValue arg.kind d with
                | none => simp [hp] at hsome
                | some dv =>
                  have hdv := (parseValue_eq_some_iff arg.kind d dv).mp hp
                  simp only [hp]
                  by_cases hmatch : arg.variadic = false ∧ v :: vs = [dv]
                  · rcases hmatch with ⟨hnv, hveq⟩
                    cases hveq
                    simp only [hnv, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte]
                    exact .presentAfterOmitDefault arg restS d v restE missingName _ hnv hdef hdv
                      ((ih restE (some missingName) hrest _).mp rfl)
                  · have hmf2 : (!arg.variadic && (v :: vs == [dv])) = false := by
                      cases hv : arg.variadic <;> simp_all
                    simp only [hmf2, Bool.false_eq_true, ↓reduceIte]
                    refine .presentAfterOmitErr arg restS (v :: vs) restE missingName (by simp) hcard ?_
                    rintro ⟨hnv, d', dv', hd', hdv', heqv⟩
                    rw [hdef, Option.some.injEq] at hd'
                    subst hd'
                    have huniq := (parseValue_eq_some_iff arg.kind d dv').mpr hdv'
                    rw [hp, Option.some.injEq] at huniq
                    subst huniq
                    exact hmatch ⟨hnv, heqv⟩
            | none =>
              dsimp only
              have hfmt := (pushArgVals_iff arg.name arg.kind (v :: vs) _).mp rfl
              cases hp : Impl.pushArgVals arg.name arg.kind (v :: vs) [] with
              | error e =>
                rw [hp] at hfmt
                exact .presentErr arg restS (v :: vs) restE e (by simp) hcard hfmt
              | ok acc' =>
                rw [hp, Except.map] at hfmt
                dsimp only
                rw [renderPosArgs_acc]
                exact .presentOk arg restS (v :: vs) restE acc'.reverse _ (by simp) hcard hfmt
                  ((ih restE none hrest _).mp rfl)
      · have habs : ∀ vals restE, entries ≠ (arg.name, vals) :: restE := fun v r h => hpres ⟨v, r, h⟩
        rw [absentEq habs]
        by_cases hr : (arg.required || arg.default.isSome) = true
        · simp only [hr, ↓reduceIte]
          exact .absentErr arg restS entries omitted? habs (Bool.or_eq_true_iff.mp hr)
        · have hreq : arg.required = false := by cases h : arg.required <;> simp_all
          have hdef : arg.default = none := by cases h : arg.default <;> simp_all
          simp only [hr, Bool.false_eq_true, ↓reduceIte]
          exact .absentSkip arg restS entries omitted? _ habs hreq hdef
            ((ih entries (omitted?.or (some arg.name)) hrest _).mp rfl)
    · intro hspec
      cases hspec with
      | presentEmpty _ _ restE _ => simp [Impl.renderPosArgs]
      | presentMultiNonVar _ _ v1 v2 vs restE _ hnv => simp [Impl.renderPosArgs, hnv]
      | presentAfterOmitDefault _ _ d dv restE missingName _ hnv hdef hdv hrestSpec =>
        rw [Impl.renderPosArgs.eq_def]
        simp only [beq_self_eq_true, ↓reduceIte, hnv, Bool.not_false, List.length_singleton,
          bne_self_eq_false, Bool.and_false, Bool.false_eq_true, hdef,
          (parseValue_eq_some_iff arg.kind d dv).mpr hdv, Bool.and_self]
        exact (ih restE (some missingName) hrest _).mpr hrestSpec
      | presentAfterOmitErr _ _ vals restE missingName hne hcard hnot =>
        cases vals with
        | nil => exact False.elim (hne rfl)
        | cons v vs =>
          have hmf : (!arg.variadic && (v :: vs).length != 1) = false := by
            rcases hcard with hvt | hlen
            · simp [hvt]
            · simp [hlen]
          rw [Impl.renderPosArgs.eq_def]
          simp only [beq_self_eq_true, ↓reduceIte, hmf, Bool.false_eq_true]
          cases hdef : arg.default with
          | none => rfl
          | some d =>
            have hsome := (parseValue_isSome_iff arg.kind d).mpr (harg.2.2.2 d hdef)
            cases hp : Impl.parseValue arg.kind d with
            | none => simp [hp] at hsome
            | some dv =>
              have hmf2 : (!arg.variadic && (v :: vs == [dv])) = false := by
                cases hv : arg.variadic with
                | true => rfl
                | false =>
                  simp only [Bool.not_false, Bool.true_and, beq_eq_false_iff_ne]
                  intro heqv
                  exact hnot ⟨hv, d, dv, hdef, (parseValue_eq_some_iff arg.kind d dv).mp hp, heqv⟩
              simp only [hp, hmf2, Bool.false_eq_true, ↓reduceIte]
      | presentErr _ _ vals restE e hne hcard hfmt =>
        cases vals with
        | nil => exact False.elim (hne rfl)
        | cons v vs =>
          have hmf : (!arg.variadic && (v :: vs).length != 1) = false := by
            rcases hcard with hvt | hlen
            · simp [hvt]
            · simp [hlen]
          have hp := (pushArgVals_iff arg.name arg.kind (v :: vs) (.error e)).mpr hfmt
          rw [Impl.renderPosArgs.eq_def]
          simp only [beq_self_eq_true, ↓reduceIte, hmf, Bool.false_eq_true]
          cases h1 : Impl.pushArgVals arg.name arg.kind (v :: vs) [] <;> simp_all [Except.map]
      | presentOk _ _ vals restE toks restOut hne hcard hfmt hrestSpec =>
        cases vals with
        | nil => exact False.elim (hne rfl)
        | cons v vs =>
          have hmf : (!arg.variadic && (v :: vs).length != 1) = false := by
            rcases hcard with hvt | hlen
            · simp [hvt]
            · simp [hlen]
          have hp := (pushArgVals_iff arg.name arg.kind (v :: vs) (.ok toks)).mpr hfmt
          rw [Impl.renderPosArgs.eq_def]
          simp only [beq_self_eq_true, ↓reduceIte, hmf, Bool.false_eq_true]
          cases h1 : Impl.pushArgVals arg.name arg.kind (v :: vs) [] with
          | error _ => rw [h1] at hp; cases hp
          | ok acc' =>
            rw [h1, Except.map, Except.ok.injEq] at hp
            dsimp only
            rw [renderPosArgs_acc, hp, (ih restE none hrest _).mpr hrestSpec]
      | absentErr _ _ _ _ habs hreq =>
        rw [absentEq habs, Bool.or_eq_true_iff.mpr hreq]
        rfl
      | absentSkip _ _ _ _ _ habs hreq hdef hrestSpec =>
        rw [absentEq habs]
        simp only [hreq, hdef, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        exact (ih entries (omitted?.or (some arg.name)) hrest _).mpr hrestSpec

private theorem anyStartsWithDash_eq (xs : List String) :
    Impl.anyStartsWithDash xs = xs.any startsWithDash := by
  induction xs with
  | nil => rfl
  | cons s rest ih =>
    unfold Impl.anyStartsWithDash
    cases htl : s.toList with
    | nil => simp [startsWithDash, htl, ih]
    | cons c _ =>
      by_cases hc : c = '-'
      · subst hc; simp [startsWithDash, htl]
      · simp [startsWithDash, htl, hc, ih]

/-- `renderArgs spec cmd` produces `out` if and only if `RenderSpec spec cmd out` holds. -/
theorem renderArgs_iff_renderSpec (spec : CommandSpec) (cmd : ParsedCmd)
    (out : Except CmdLineError (List String)) :
    renderArgs spec cmd = out ↔ RenderSpec spec cmd out := by
  constructor
  · rintro rfl
    by_cases h : ValidSpec spec
    · have hval : Impl.validateSpec spec = .ok () := (validateSpec_iff_validSpec spec).mpr h
      change RenderSpec spec cmd (Impl.renderArgs spec cmd)
      rw [Impl.renderArgs, hval]
      dsimp only
      cases hw : Impl.walkSubcommands cmd.subcommandPath [] spec with
      | error e =>
        exact .walkErr h e ((walkSubcommands_iff _ [] spec.version spec h _).mp hw)
      | ok res =>
        rcases res with ⟨inherited, leaf⟩
        have hwSpec := (walkSubcommands_iff _ [] spec.version spec h _).mp hw
        obtain ⟨hleafValid, _⟩ := walkSubcommands_valid cmd.subcommandPath [] spec.version spec inherited leaf h hw
        cases hleafValid with | mk _ _ _ _ hvis _ hargs _ =>
          dsimp only
          cases hro : Impl.renderOptions (inherited ++ leaf.options) cmd.options [] with
          | error e =>
            exact .optsErr h inherited leaf e hwSpec ((renderOptions_iff _ _ hvis.1 _).mp hro)
          | ok optToks =>
            have hroSpec := (renderOptions_iff _ _ hvis.1 _).mp hro
            dsimp only
            cases hra : Impl.renderPosArgs leaf.args cmd.args none [] with
            | error e =>
              exact .argsErr h inherited leaf optToks e hwSpec hroSpec
                ((renderPosArgs_iff _ _ none hargs.2.1 _).mp hra)
            | ok posToks =>
              dsimp only
              simp only [anyStartsWithDash_eq]
              exact .ok h inherited leaf optToks posToks hwSpec hroSpec
                ((renderPosArgs_iff _ _ none hargs.2.1 _).mp hra)
    · rw [renderArgs_rejects_invalidSpec spec cmd h]
      exact .invalid h
  · intro hspec
    cases hspec with
    | invalid h => exact renderArgs_rejects_invalidSpec spec cmd h
    | walkErr h e hwSpec =>
      have hval : Impl.validateSpec spec = .ok () := (validateSpec_iff_validSpec spec).mpr h
      change Impl.renderArgs spec cmd = .error e
      rw [Impl.renderArgs, hval]
      exact (walkSubcommands_iff _ [] spec.version spec h _).mpr hwSpec |> fun hw => by simp [hw]
    | optsErr h inherited leaf e hwSpec hroSpec =>
      have hval : Impl.validateSpec spec = .ok () := (validateSpec_iff_validSpec spec).mpr h
      have hw := (walkSubcommands_iff _ [] spec.version spec h _).mpr hwSpec
      obtain ⟨hleafValid, _⟩ := walkSubcommands_valid cmd.subcommandPath [] spec.version spec inherited leaf h hw
      cases hleafValid with | mk _ _ _ _ hvis _ _ _ =>
        change Impl.renderArgs spec cmd = .error e
        simp [Impl.renderArgs, hval, hw, (renderOptions_iff _ _ hvis.1 _).mpr hroSpec]
    | argsErr h inherited leaf optToks e hwSpec hroSpec hraSpec =>
      have hval : Impl.validateSpec spec = .ok () := (validateSpec_iff_validSpec spec).mpr h
      have hw := (walkSubcommands_iff _ [] spec.version spec h _).mpr hwSpec
      obtain ⟨hleafValid, _⟩ := walkSubcommands_valid cmd.subcommandPath [] spec.version spec inherited leaf h hw
      cases hleafValid with | mk _ _ _ _ hvis _ hargs _ =>
        change Impl.renderArgs spec cmd = .error e
        simp [Impl.renderArgs, hval, hw, (renderOptions_iff _ _ hvis.1 _).mpr hroSpec,
          (renderPosArgs_iff _ _ none hargs.2.1 _).mpr hraSpec]
    | ok h inherited leaf optToks posToks hwSpec hroSpec hraSpec =>
      have hval : Impl.validateSpec spec = .ok () := (validateSpec_iff_validSpec spec).mpr h
      have hw := (walkSubcommands_iff _ [] spec.version spec h _).mpr hwSpec
      obtain ⟨hleafValid, _⟩ := walkSubcommands_valid cmd.subcommandPath [] spec.version spec inherited leaf h hw
      cases hleafValid with | mk _ _ _ _ hvis _ hargs _ =>
        change Impl.renderArgs spec cmd = _
        simp [Impl.renderArgs, hval, hw, (renderOptions_iff _ _ hvis.1 _).mpr hroSpec,
          (renderPosArgs_iff _ _ none hargs.2.1 _).mpr hraSpec, anyStartsWithDash_eq]

/-- On a valid leaf command with no positional arguments and a single long non-boolean option, supplying a valid CLI value succeeds with that decoded value for any environment, overriding environment bindings. -/
theorem parse_cli_overrides_env (spec : CommandSpec) (opt : OptSpec) (l raw : String) (v : OptValue)
    (env : List (String × String))
    (hvalid : ValidSpec spec) (hleaf : spec.subcommands = []) (hargs : spec.args = [])
    (hopts : spec.options = [opt]) (hlong : opt.long = some l) (hkind : opt.kind ≠ .bool)
    (hval : DecodeValue opt.kind raw v) :
    parse spec ["--" ++ l, raw] env =
      .ok (.parsed { subcommandPath := [], options := [(opt.name, [v])], args := [] }) := by
  cases hvalid with
  | mk _ _ _ hname hvis hparent hvargs hsubs =>
    have hopt := hvis.1 opt (by simp [hopts])
    obtain ⟨_, _, _, _, _, _, _, hchars⟩ := hopt.2.2.1 l hlong
    have hnoeq : '=' ∉ l.toList := fun hm => (hchars '=' hm).2.1 rfl
    have hcli : ResolveOptSpec opt (recordOptValue (fun _ => []) opt.name v) env (.ok (some [v])) := by
      have h := ResolveOptSpec.fromCli (opt := opt)
        (recorded := recordOptValue (fun _ => []) opt.name v) (env := env) (by simp [recordOptValue])
      simpa [recordOptValue] using h
    exact (parse_iff_parseSpec _ _ _ _).mpr
      (.valid ⟨[], spec.version, spec, hname, hvis, hparent, hvargs, hsubs⟩ _
        (.longValOk spec [] spec.version [] (fun _ => []) [] l raw [] opt v _
          hnoeq ⟨by simp [hopts], hlong⟩ (Or.inr rfl) hkind hval
          (.endOk spec [] spec.version [] false _ [] [(opt.name, [v])] [] hleaf
            (by rw [List.nil_append, hopts]; exact .emit opt [] [v] (.ok []) hcli .nil)
            (by rw [hargs]; exact .nilOk))))

/-- On a valid leaf command with no positional arguments and a single option bound to `k`, a leading `(k, "")` entry shadows `envTail` and resolves directly to the empty-environment outcome produced by `ResolveOptSpec`. -/
theorem parse_empty_env_falls_through (spec : CommandSpec) (opt : OptSpec) (k : String)
    (envTail : List (String × String)) (resolved : Option (List OptValue))
    (hvalid : ValidSpec spec) (hleaf : spec.subcommands = []) (hargs : spec.args = [])
    (hopts : spec.options = [opt]) (henv : opt.envVar = some k)
    (hres : ResolveOptSpec opt (fun _ => []) [] (.ok resolved)) :
    parse spec [] ((k, "") :: envTail) =
      .ok (.parsed {
        subcommandPath := []
        options := match resolved with | some vs => [(opt.name, vs)] | none => []
        args := []
      }) := by
  have heff : effectiveEnv opt ((k, "") :: envTail) = none := by
    simp [effectiveEnv, henv]
  have hres' : ResolveOptSpec opt (fun _ => []) ((k, "") :: envTail) (.ok resolved) := by
    cases hres with
    | fromCli hne => exact False.elim (hne rfl)
    | fromEnvRepeatableBool _ _ h _ _ => simp [effectiveEnv, henv] at h
    | fromEnv _ _ _ h _ _ => simp [effectiveEnv, henv] at h
    | fromDefault hcli _ d v hdef hval => exact .fromDefault hcli heff d v hdef hval
    | defaultFalseBool hcli _ hdef hreq hbool => exact .defaultFalseBool hcli heff hdef hreq hbool
    | omitted hcli _ hdef hreq hnb => exact .omitted hcli heff hdef hreq hnb
  apply (parse_iff_parseSpec _ _ _ _).mpr
  refine .valid hvalid _ (.endOk spec [] spec.version [] false (fun _ => []) [] _ [] hleaf ?_ (by rw [hargs]; exact .nilOk))
  rw [List.nil_append, hopts]
  cases resolved with
  | none => exact .skip opt [] (.ok []) hres' .nil
  | some vs => exact .emit opt [] vs (.ok []) hres' .nil

/-- On a valid leaf command with a single repeatable `.bool` option bound to `k`, a non-empty environment value that is not a truthy boolean literal fails with `CmdLineError.invalidValue`. -/
theorem parse_repeatable_bool_env_rejects_non_true (spec : CommandSpec) (opt : OptSpec)
    (k raw : String) (envTail : List (String × String))
    (hvalid : ValidSpec spec) (hleaf : spec.subcommands = [])
    (hopts : spec.options = [opt]) (hkind : opt.kind = .bool) (hrep : opt.repeatable = true)
    (henv : opt.envVar = some k) (hne : raw ≠ "") (hnotTrue : ¬ DecodeBool raw true) :
    parse spec [] ((k, raw) :: envTail) = .error (.invalidValue opt.name raw) := by
  apply (parse_iff_parseSpec _ _ _ _).mpr
  refine .valid hvalid _ (.endOptsErr spec [] spec.version [] false (fun _ => []) [] _ hleaf ?_)
  rw [List.nil_append, hopts]
  exact .err opt [] _ (.fromEnvRepeatableBoolInvalid rfl raw (by simp [effectiveEnv, henv, hne]) ⟨hkind, hrep⟩ hnotTrue)

/-- On a valid option-free leaf command with a single variadic `.string` positional argument, any non-empty token list after `"--"` parses verbatim as that argument under the empty environment. -/
theorem parse_double_dash_preserves_positionals (spec : CommandSpec) (arg : ArgSpec)
    (toks : List String)
    (hvalid : ValidSpec spec) (hleaf : spec.subcommands = []) (hopts : spec.options = [])
    (hargs : spec.args = [arg]) (hkind : arg.kind = .string) (hvar : arg.variadic = true)
    (hne : toks ≠ []) :
    parse spec ("--" :: toks) [] =
      .ok (.parsed {
        subcommandPath := []
        options := []
        args := [(arg.name, toks.map OptValue.string)]
      }) := by
  have hvalOk : Impl.validateSpec spec = .ok () := (validateSpec_iff_validSpec spec).mpr hvalid
  have hpos : ∀ xs : List String,
      Impl.parsePosList arg.name .string xs [] = .ok (xs.map OptValue.string) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      rw [Impl.parsePosList.eq_def]
      change (match some (OptValue.string x) with
        | some v => Impl.parsePosList arg.name .string rest [v]
        | none => .error (.invalidValue arg.name x)) = _
      dsimp only
      rw [parsePosList_acc, ih]
      rfl
  change Impl.parse spec ("--" :: toks) [] = _
  unfold Impl.parse
  simp only [hvalOk]
  have hdd : Impl.scan ("--" :: toks) spec [] spec.version [] false [] [] [] =
      Impl.scan toks spec [] spec.version [] true [] [] [] := rfl
  rw [hdd, scan_afterDD_leaf toks spec [] spec.version [] [] [] [] hleaf]
  unfold Impl.scan
  simp only [hleaf, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, hopts, Impl.resolveOptions, List.reverse_nil, hargs]
  unfold Impl.resolveArgs
  cases toks with
  | nil => exact False.elim (hne rfl)
  | cons t ts =>
    simp [hvar, hkind, hpos (t :: ts), Impl.resolveArgs]

/-- `--help` short-circuits immediately at the root command of any valid schema. -/
theorem parse_help_short_circuit (spec : CommandSpec) (rest : List String)
    (env : List (String × String)) (hvalid : ValidSpec spec) :
    parse spec ("--help" :: rest) env = .ok (.help []) := by
  have hvalOk : Impl.validateSpec spec = .ok () := (validateSpec_iff_validSpec spec).mpr hvalid
  change Impl.parse spec ("--help" :: rest) env = .ok (.help [])
  rw [Impl.parse, hvalOk]
  rw [Impl.scan.eq_def]
  simp [show ("--help" : String).toList = ['-', '-', 'h', 'e', 'l', 'p'] from rfl, Impl.splitLongEq]

/-- `--version` short-circuits immediately at the root command when a version string is configured. -/
theorem parse_version_short_circuit (spec : CommandSpec) (v : String) (rest : List String)
    (env : List (String × String)) (hvalid : ValidSpec spec) (hver : spec.version = some v) :
    parse spec ("--version" :: rest) env = .ok (.version [] v) := by
  have hvalOk : Impl.validateSpec spec = .ok () := (validateSpec_iff_validSpec spec).mpr hvalid
  change Impl.parse spec ("--version" :: rest) env = .ok (.version [] v)
  rw [Impl.parse, hvalOk, hver]
  rw [Impl.scan.eq_def]
  simp [show ("--version" : String).toList = ['-', '-', 'v', 'e', 'r', 's', 'i', 'o', 'n'] from rfl, Impl.splitLongEq]

end LeanSweProofs.Pure.CmdLine
