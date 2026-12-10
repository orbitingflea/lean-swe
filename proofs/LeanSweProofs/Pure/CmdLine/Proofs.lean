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

/-- Visibility and uniqueness predicate across inherited ancestor global options and a node's own options. -/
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

/-- Recursive well-formedness predicate for a command node under inherited globals and version. -/
inductive ValidCommandNode : List OptSpec → Option String → CommandSpec → Prop where
  | mk (inherited : List OptSpec) (effVer : Option String) (node : CommandSpec)
      (hname : ValidCommandName node.name)
      (hopts : ValidVisibleOpts node.shortHelp (node.shortVersion && effVer.isSome) (inherited ++ node.options))
      (hparent : node.subcommands ≠ [] →
        node.args = [] ∧
        (∀ o ∈ node.options, o.global = true) ∧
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

private theorem allGlobal_iff (opts : List OptSpec) :
    Impl.allGlobal opts = true ↔ ∀ o ∈ opts, o.global = true := by
  induction opts with
  | nil => simp [Impl.allGlobal]
  | cons o rest ih => simp [Impl.allGlobal, ih]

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
        (∀ o ∈ node.options, o.global = true) ∧
        (node.subcommands.map CommandSpec.name).Nodup) ∧
      ValidArgs node.args := by
  unfold Impl.validNode ValidVisibleOpts ValidArgs
  have hvarg := validArgOrder_iff false false node.args
  simp only [Bool.false_eq_true, false_implies, true_and] at hvarg
  simp only [Bool.and_eq_true, validCommandName_iff, allValidOpts_iff, optNamesDistinct_iff,
    optLongsDistinct_iff, noNegBoolCollisions_iff, optShortsDistinct_iff,
    optReservedShortsOk_iff, optEnvVarsDistinct_iff, argNamesDistinct_iff, hvarg]
  have hsub : (if node.subcommands.isEmpty = true then true
      else node.args.isEmpty && Impl.allGlobal node.options && Impl.subNamesDistinct node.subcommands) = true ↔
      (node.subcommands ≠ [] →
        node.args = [] ∧
        (∀ o ∈ node.options, o.global = true) ∧
        (node.subcommands.map CommandSpec.name).Nodup) := by
    cases hs : node.subcommands <;>
      simp [allGlobal_iff, subNamesDistinct_iff, List.isEmpty_iff, and_assoc]
  rw [hsub]
  exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7, h8⟩, h9⟩, h10⟩, h11⟩, h12, h13⟩ =>
      ⟨h1, ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, ⟨h11, h12, h13⟩⟩,
    fun ⟨h1, ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, ⟨h11, h12, h13⟩⟩ =>
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7, h8⟩, h9⟩, h10⟩, h11⟩, h12, h13⟩⟩

private theorem frameWeight_shift (frames : List Impl.ValidateFrame) (init : Nat) :
    frames.foldl (fun acc frame => acc + sizeOf frame.node) init =
      init + frames.foldl (fun acc frame => acc + sizeOf frame.node) 0 := by
  induction frames generalizing init with
  | nil => simp
  | cons f fs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + sizeOf f.node), ih (sizeOf f.node)]
    omega

private theorem pushSubFrames_frameWeight (visible : List OptSpec) (effVer : Option String)
    (subs : List CommandSpec) (acc : List Impl.ValidateFrame) :
    (Impl.pushSubFrames visible effVer subs acc).foldl (fun a f => a + sizeOf f.node) 0 ≤
      sizeOf subs + acc.foldl (fun a f => a + sizeOf f.node) 0 := by
  induction subs generalizing acc with
  | nil => simp [Impl.pushSubFrames]
  | cons s ss ih =>
    simp only [Impl.pushSubFrames]
    have hstep := ih ({ inherited := visible, effectiveVersion := Impl.effectiveVersion effVer s.version, node := s } :: acc)
    have hcons :
        ({ inherited := visible, effectiveVersion := Impl.effectiveVersion effVer s.version, node := s } :: acc).foldl
          (fun a f => a + sizeOf f.node) 0 =
        sizeOf s + acc.foldl (fun a f => a + sizeOf f.node) 0 := by
      simp only [List.foldl_cons, Nat.zero_add]
      exact frameWeight_shift acc (sizeOf s)
    rw [hcons] at hstep
    simp only [List.cons.sizeOf_spec]
    omega

private theorem mem_pushSubFrames (visible : List OptSpec) (effVer : Option String)
    (subs : List CommandSpec) (acc : List Impl.ValidateFrame) (f : Impl.ValidateFrame) :
    f ∈ Impl.pushSubFrames visible effVer subs acc ↔
      f ∈ acc ∨ ∃ sub ∈ subs,
        f = { inherited := visible, effectiveVersion := effectiveVersion effVer sub.version, node := sub } := by
  induction subs generalizing acc with
  | nil => simp [Impl.pushSubFrames]
  | cons s ss ih =>
    simp only [Impl.pushSubFrames, ih, List.mem_cons, effectiveVersion_eq]
    constructor
    · rintro ((rfl | hacc) | ⟨sub, hmem, rfl⟩)
      · exact Or.inr ⟨s, Or.inl rfl, rfl⟩
      · exact Or.inl hacc
      · exact Or.inr ⟨sub, Or.inr hmem, rfl⟩
    · rintro (hacc | ⟨sub, rfl | hmem, rfl⟩)
      · exact Or.inl (Or.inr hacc)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨sub, hmem, rfl⟩

private theorem validateStack_iff (frames : List Impl.ValidateFrame) :
    Impl.validateStack frames = true ↔
      ∀ f ∈ frames, ValidCommandNode f.inherited f.effectiveVersion f.node := by
  match frames with
  | [] => simp [Impl.validateStack]
  | frame :: rest =>
    have hdec :
        (Impl.pushSubFrames (frame.inherited ++ frame.node.options)
          frame.effectiveVersion frame.node.subcommands rest).foldl (fun a f => a + sizeOf f.node) 0 <
        (frame :: rest).foldl (fun a f => a + sizeOf f.node) 0 := by
      have hpush := pushSubFrames_frameWeight (frame.inherited ++ frame.node.options)
        frame.effectiveVersion frame.node.subcommands rest
      have hcons :
          (frame :: rest).foldl (fun a f => a + sizeOf f.node) 0 =
            sizeOf frame.node + rest.foldl (fun a f => a + sizeOf f.node) 0 := by
        simp only [List.foldl_cons, Nat.zero_add]
        exact frameWeight_shift rest (sizeOf frame.node)
      have hsub : sizeOf frame.node.subcommands < sizeOf frame.node := by
        cases frame.node
        simp only [CommandSpec.mk.sizeOf_spec]
        omega
      omega
    unfold Impl.validateStack
    by_cases hnode : Impl.validNode frame.inherited frame.effectiveVersion frame.node = true
    · simp only [hnode, ↓reduceIte]
      rw [validateStack_iff]
      have ⟨hname, hopts, hparent, hargs⟩ := (validNode_iff _ _ _).mp hnode
      constructor
      · intro hall f hf
        simp only [List.mem_cons] at hf
        rcases hf with rfl | hrest
        · refine ValidCommandNode.mk _ _ _ hname hopts hparent hargs ?_
          intro sub hsub
          exact hall _ ((mem_pushSubFrames _ _ _ _ _).mpr (Or.inr ⟨sub, hsub, rfl⟩))
        · exact hall f ((mem_pushSubFrames _ _ _ _ _).mpr (Or.inl hrest))
      · intro hall f hf
        rcases (mem_pushSubFrames _ _ _ _ _).mp hf with hrest | ⟨sub, hsub, rfl⟩
        · exact hall f (List.mem_cons_of_mem _ hrest)
        · cases hall frame (List.mem_cons_self ..) with
          | mk _ _ _ _ _ _ _ hsubs => exact hsubs sub hsub
    · simp only [hnode, Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      cases hall frame (List.mem_cons_self ..) with
      | mk _ _ _ hname hopts hparent hargs _ =>
        exact hnode ((validNode_iff _ _ _).mpr ⟨hname, hopts, hparent, hargs⟩)
termination_by frames.foldl (fun acc frame => acc + sizeOf frame.node) 0
decreasing_by
  exact hdec

/-- `validateSpec spec` succeeds if and only if `spec` satisfies `ValidSpec`. -/
theorem validateSpec_iff_validSpec (spec : CommandSpec) :
    validateSpec spec = .ok () ↔ ValidSpec spec := by
  change Impl.validateSpec spec = .ok () ↔ ValidSpec spec
  unfold Impl.validateSpec ValidSpec
  have h := validateStack_iff [{ inherited := [], effectiveVersion := spec.version, node := spec }]
  simp only [List.mem_singleton, forall_eq] at h
  cases hs : Impl.validateStack [{ inherited := [], effectiveVersion := spec.version, node := spec }] <;>
    simp_all

/-- `parse` rejects every schema that does not satisfy `ValidSpec` with `CmdLineError.invalidSpec`. -/
theorem parse_rejects_invalidSpec (spec : CommandSpec) (args : List String)
    (env : List (String × String)) (h : ¬ ValidSpec spec) :
    parse spec args env = .error .invalidSpec := by
  change Impl.parse spec args env = .error .invalidSpec
  unfold Impl.parse
  have hval : Impl.validateSpec spec ≠ .ok () := fun hok => h ((validateSpec_iff_validSpec spec).mp hok)
  unfold Impl.validateSpec at hval ⊢
  cases hs : Impl.validateStack [{ inherited := [], effectiveVersion := spec.version, node := spec }]
  · rfl
  · exact False.elim (hval (by simp [hs]))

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

/-- On a valid leaf command with no positional arguments and a single long non-boolean option, supplying a valid CLI value yields the same parse result for any non-empty environment as for the empty environment. -/
theorem parse_cli_overrides_env (spec : CommandSpec) (opt : OptSpec) (l k raw envVal : String)
    (envTail : List (String × String))
    (hvalid : ValidSpec spec) (hleaf : spec.subcommands = []) (hargs : spec.args = [])
    (hopts : spec.options = [opt]) (hlong : opt.long = some l) (hkind : opt.kind ≠ .bool)
    (hraw : ValidRawValue opt.kind raw) :
    parse spec ["--" ++ l, raw] ((k, envVal) :: envTail) = parse spec ["--" ++ l, raw] [] := by
  have hvalOk : Impl.validateSpec spec = .ok () := (validateSpec_iff_validSpec spec).mpr hvalid
  cases hvalid with
  | mk _ _ _ _ hvis _ _ _ =>
    rw [List.nil_append, hopts] at hvis
    have hopt := hvis.1 opt (List.mem_cons_self ..)
    obtain ⟨c, cs, hcs, _, hhelp, hver, _, hchars⟩ := hopt.2.2.1 l hlong
    have hsplit : Impl.splitLongEq l.toList [] = none :=
      splitLongEq_none_of_no_eq l.toList [] fun ch hch => (hchars ch hch).2.1
    have hsome := (parseValue_isSome_iff opt.kind raw).mpr hraw
    cases hp : Impl.parseValue opt.kind raw with
    | none => simp [hp] at hsome
    | some v =>
      have hkf : (opt.kind == .bool) = false := beq_eq_false_iff_ne.mpr hkind
      have htok : ("--" ++ l).toList = '-' :: '-' :: l.toList := by
        rw [String.toList_append]; rfl
      change Impl.parse spec ["--" ++ l, raw] ((k, envVal) :: envTail) =
        Impl.parse spec ["--" ++ l, raw] []
      unfold Impl.parse
      simp only [hvalOk]
      rw [Impl.scan.eq_def]
      conv => rhs; rw [Impl.scan.eq_def]
      simp only [Bool.false_eq_true, ↓reduceIte, htok]
      cases hcs_eq : l.toList with
      | nil => rw [hcs] at hcs_eq; cases hcs_eq
      | cons _ _ =>
        simp only
        rw [← hcs_eq]
        simp only [hsplit, String.ofList_toList, hhelp, hver, hopts, Impl.findByLong, hlong,
          Impl.lookupRecorded, hkf, hp, Impl.recordOpt, Impl.recordOptGo, beq_self_eq_true,
          beq_iff_eq, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          List.nil_append, List.reverse_cons, List.reverse_nil]
        rw [Impl.scan.eq_def]
        conv => rhs; rw [Impl.scan.eq_def]
        simp [hleaf, hargs, hopts, Impl.resolveOptions, Impl.lookupRecorded, Impl.resolveArgs]

/-- On a leaf command with a single option bound to environment variable `k`, parsing empty argv with `(k, "")` at the head of `env` matches parsing with the empty environment, shadowing later entries in `envTail`. -/
theorem parse_empty_env_falls_through (spec : CommandSpec) (opt : OptSpec) (k : String)
    (envTail : List (String × String))
    (hleaf : spec.subcommands = []) (hopts : spec.options = [opt]) (henv : opt.envVar = some k) :
    parse spec [] ((k, "") :: envTail) = parse spec [] [] := by
  change Impl.parse spec [] ((k, "") :: envTail) = Impl.parse spec [] []
  unfold Impl.parse
  cases Impl.validateSpec spec with
  | error _ => rfl
  | ok _ =>
    simp [Impl.scan, hleaf, hopts, Impl.resolveOptions, Impl.lookupRecorded, henv, Impl.lookupEnv]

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
