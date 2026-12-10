import LeanSwe.Pure.Toml.Interface
import LeanSweProofs.Pure.NumParse.Proofs

namespace LeanSweProofs.Pure.Toml

open LeanSwe.Pure.Toml

/-- RFC 3339 four-digit year bound for `Std.Time.PlainDate` (`0000..9999`). -/
def WellFormedDate (d : Std.Time.PlainDate) : Prop :=
  0 ≤ d.year ∧ d.year ≤ 9999

/-- TOML 1.0 non-leap-second bound for `Std.Time.PlainTime` (`00..59`). -/
def WellFormedTime (t : Std.Time.PlainTime) : Prop :=
  t.second.val ≤ 59

/-- RFC 3339 minute-granularity UTC offset bound (`-23:59..+23:59`, multiple of 60 seconds). -/
def WellFormedOffset (o : Std.Time.TimeZone.Offset) : Prop :=
  o.second.val % 60 = 0 ∧ -86340 ≤ o.second.val ∧ o.second.val ≤ 86340

/-- Pairwise distinct keys across ordered TOML table entries. -/
def DistinctKeys (entries : List (String × TomlValue)) : Prop :=
  (entries.map Prod.fst).Nodup

/-- Well-formedness predicate for values canonically round-trippable through `render` and `parse`. -/
def WellFormedValue : TomlValue → Prop
  | .offsetDateTime dt =>
    WellFormedDate dt.dateTime.date ∧ WellFormedTime dt.dateTime.time ∧ WellFormedOffset dt.offset
  | .localDateTime dt => WellFormedDate dt.date ∧ WellFormedTime dt.time
  | .localDate d => WellFormedDate d
  | .localTime t => WellFormedTime t
  | .array items => values items.toList
  | .table entriesList => DistinctKeys entriesList.toList ∧ entries entriesList.toList
  | _ => True
where
  /-- Pointwise `WellFormedValue` over array elements. -/
  values : List TomlValue → Prop
    | [] => True
    | v :: vs => WellFormedValue v ∧ values vs
  /-- Pointwise `WellFormedValue` over table entry values. -/
  entries : List (String × TomlValue) → Prop
    | [] => True
    | (_, v) :: rest => WellFormedValue v ∧ entries rest

/-- Well-formedness predicate for a top-level `TomlTable`. -/
def WellFormedTable (doc : TomlTable) : Prop :=
  DistinctKeys doc.toList ∧ WellFormedValue.entries doc.toList

private abbrev SafeChar (c : Char) : Prop :=
  c ≠ '\r' ∧ Impl.isDisallowedControl c = false

private abbrev SafeChars (cs : List Char) : Prop :=
  ∀ c ∈ cs, SafeChar c

private def IsRenderStop : List Char → Prop
  | '\n' :: _ => True
  | ',' :: _ => True
  | ']' :: _ => True
  | ' ' :: '}' :: _ => True
  | _ => False

private theorem safeChars_nil : SafeChars [] := fun _ h => nomatch h

private theorem safeChars_cons {c : Char} {cs : List Char} (hc : SafeChar c) (hcs : SafeChars cs) :
    SafeChars (c :: cs) :=
  fun _ hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hc) (hcs _)

private theorem safeChars_append {a b : List Char} (ha : SafeChars a) (hb : SafeChars b) :
    SafeChars (a ++ b) :=
  fun c hc => (List.mem_append.mp hc).elim (ha c) (hb c)

private theorem toNat_ofNat_lt {n : Nat} (h : n < 0xD800) : (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := Or.inl h
  change (Char.ofNat n).val.toNat = n
  simp only [Char.ofNat, hv, ↓reduceDIte, Char.ofNatAux]
  rfl

private theorem char_ne_of_toNat {a b : Char} (h : a.toNat ≠ b.toNat) : a ≠ b :=
  fun e => h (congrArg Char.toNat e)

private theorem safeChar_of_ge20 {c : Char} (h1 : 0x20 ≤ c.toNat) (h2 : c.toNat ≠ 0x7F) :
    SafeChar c := by
  refine ⟨char_ne_of_toNat (by change c.toNat ≠ 0x0D; omega), ?_⟩
  simp only [Impl.isDisallowedControl, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, beq_eq_false_iff_ne]
  omega

private theorem not_delim_of_range {c : Char}
    (h : (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨ c = '_' ∨ c = '-') :
    Impl.isUnquotedDelim c = false := by
  rcases h with ⟨h1, h2⟩ | rfl | rfl
  · simp only [Impl.isUnquotedDelim, Impl.isHorizWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
      and_assoc]
    refine ⟨char_ne_of_toNat (by change c.toNat ≠ 0x20; omega),
      char_ne_of_toNat (by change c.toNat ≠ 0x09; omega),
      char_ne_of_toNat (by change c.toNat ≠ 0x0A; omega),
      char_ne_of_toNat (by change c.toNat ≠ 0x0D; omega),
      char_ne_of_toNat (by change c.toNat ≠ 0x23; omega),
      char_ne_of_toNat (by change c.toNat ≠ 0x2C; omega),
      char_ne_of_toNat (by change c.toNat ≠ 0x5D; omega),
      char_ne_of_toNat (by change c.toNat ≠ 0x7D; omega)⟩
  · decide
  · decide

private theorem not_delim_head_fields {c : Char} (h : Impl.isUnquotedDelim c = false) :
    Impl.isHorizWs c = false ∧ c ≠ '\n' ∧ c ≠ '\r' ∧ c ≠ '#' ∧ c ≠ ']' := by
  simp only [Impl.isUnquotedDelim, Bool.or_eq_false_iff, beq_eq_false_iff_ne, and_assoc] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩

private theorem checkControl_safe (pos : Nat) (cs : List Char) (h : SafeChars cs) :
    Impl.checkControl pos cs = none := by
  induction cs generalizing pos with
  | nil => rfl
  | cons c rest ih =>
    have ⟨hne, hnd⟩ := h c List.mem_cons_self
    have hrest : SafeChars rest := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hstep : Impl.checkControl pos (c :: rest) =
        if Impl.isDisallowedControl c then some (Impl.mkErr .invalidControl pos)
        else Impl.checkControl (pos + 1) rest := by
      cases rest with
      | nil => exact Impl.checkControl.eq_4 pos c [] (fun _ h _ => hne h) hne
      | cons _ _ => exact Impl.checkControl.eq_4 pos c _ (fun _ h _ => hne h) hne
    rw [hstep]
    simp [hnd, ih (pos + 1) hrest]

private theorem digitChar_toNat {d : Nat} (hd : d < 10) : (Impl.digitChar d).toNat = 0x30 + d :=
  toNat_ofNat_lt (by omega)

private theorem safeChar_digitChar {d : Nat} (hd : d < 10) : SafeChar (Impl.digitChar d) :=
  have h := digitChar_toNat hd
  safeChar_of_ge20 (by omega) (by omega)

private theorem digitChar_isAsciiDigit {d : Nat} (hd : d < 10) :
    Impl.isAsciiDigit (Impl.digitChar d) = true := by
  have h := digitChar_toNat hd
  simp only [Impl.isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq, Char.le_def,
    UInt32.le_iff_toNat_le]
  change 0x30 ≤ (Impl.digitChar d).toNat ∧ (Impl.digitChar d).toNat ≤ 0x39
  omega

private theorem digitChar_not_delim {d : Nat} (hd : d < 10) :
    Impl.isUnquotedDelim (Impl.digitChar d) = false :=
  have h := digitChar_toNat hd
  not_delim_of_range (Or.inl (by omega))

private theorem not_open_of_range {c : Char}
    (h : (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨ c = '_' ∨ c = '-') :
    c ≠ '"' ∧ c ≠ '\'' ∧ c ≠ '[' ∧ c ≠ '{' := by
  rcases h with ⟨h1, h2⟩ | rfl | rfl
  · exact ⟨char_ne_of_toNat (by change c.toNat ≠ 0x22; omega),
      char_ne_of_toNat (by change c.toNat ≠ 0x27; omega),
      char_ne_of_toNat (by change c.toNat ≠ 0x5B; omega),
      char_ne_of_toNat (by change c.toNat ≠ 0x7B; omega)⟩
  · decide
  · decide

private theorem digitVal_digitChar {d : Nat} (hd : d < 10) :
    Impl.digitVal (Impl.digitChar d) = d := by
  simp [Impl.digitVal, digitChar_toNat hd]

private theorem twoDigitsNat_pad2 {n : Nat} (hn : n < 100) :
    Impl.twoDigitsNat (Impl.digitChar (n / 10 % 10)) (Impl.digitChar (n % 10)) = some n := by
  have h1 : n / 10 % 10 < 10 := by omega
  have h2 : n % 10 < 10 := by omega
  simp [Impl.twoDigitsNat, digitChar_isAsciiDigit h1, digitChar_isAsciiDigit h2,
    digitVal_digitChar h1, digitVal_digitChar h2]
  omega

private theorem fourDigitsNat_pad4 {n : Nat} (hn : n < 10000) :
    Impl.fourDigitsNat (Impl.digitChar (n / 1000 % 10)) (Impl.digitChar (n / 100 % 10))
      (Impl.digitChar (n / 10 % 10)) (Impl.digitChar (n % 10)) = some n := by
  have h1 : n / 1000 % 10 < 10 := by omega
  have h2 : n / 100 % 10 < 10 := by omega
  have h3 : n / 10 % 10 < 10 := by omega
  have h4 : n % 10 < 10 := by omega
  simp [Impl.fourDigitsNat, digitChar_isAsciiDigit h1, digitChar_isAsciiDigit h2,
    digitChar_isAsciiDigit h3, digitChar_isAsciiDigit h4,
    digitVal_digitChar h1, digitVal_digitChar h2, digitVal_digitChar h3, digitVal_digitChar h4]
  omega

private theorem hexUpperChar_toNat {d : Nat} (hd : d < 16) :
    (Impl.hexUpperChar d).toNat = if d < 10 then 0x30 + d else 0x41 + (d - 10) := by
  unfold Impl.hexUpperChar
  split <;> exact toNat_ofNat_lt (by omega)

private theorem safeChar_hexUpperChar {d : Nat} (hd : d < 16) : SafeChar (Impl.hexUpperChar d) := by
  have h := hexUpperChar_toNat hd
  split at h <;> exact safeChar_of_ge20 (by omega) (by omega)

private theorem hexVal_hexUpperChar {d : Nat} (hd : d < 16) :
    Impl.hexVal (Impl.hexUpperChar d) = some d := by
  have htn := hexUpperChar_toNat hd
  by_cases h : d < 10
  · simp only [h, ↓reduceIte] at htn
    have hlo : '0' ≤ Impl.hexUpperChar d := UInt32.le_iff_toNat_le.mpr (by change 0x30 ≤ (Impl.hexUpperChar d).toNat; omega)
    have hhi : Impl.hexUpperChar d ≤ '9' := UInt32.le_iff_toNat_le.mpr (by change (Impl.hexUpperChar d).toNat ≤ 0x39; omega)
    simp [Impl.hexVal, hlo, hhi, htn]
  · simp only [h, ↓reduceIte] at htn
    have hnd : ¬('0' ≤ Impl.hexUpperChar d ∧ Impl.hexUpperChar d ≤ '9') := by
      rintro ⟨_, h2⟩; change (Impl.hexUpperChar d).toNat ≤ 0x39 at h2; omega
    have hnl : ¬('a' ≤ Impl.hexUpperChar d ∧ Impl.hexUpperChar d ≤ 'f') := by
      rintro ⟨h1, _⟩; change 0x61 ≤ (Impl.hexUpperChar d).toNat at h1; omega
    have hlo : 'A' ≤ Impl.hexUpperChar d := UInt32.le_iff_toNat_le.mpr (by change 0x41 ≤ (Impl.hexUpperChar d).toNat; omega)
    have hhi : Impl.hexUpperChar d ≤ 'F' := UInt32.le_iff_toNat_le.mpr (by change (Impl.hexUpperChar d).toNat ≤ 0x46; omega)
    simp [Impl.hexVal, hnd, hnl, hlo, hhi, htn]
    omega

private theorem safeChars_escapeBasicChar (c : Char) : SafeChars (Impl.escapeBasicChar c) := by
  unfold Impl.escapeBasicChar
  dsimp only
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · decide
  split
  · next hctrl =>
    have hlt : c.toNat < 128 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hctrl; omega
    exact safeChars_cons (by decide) <| safeChars_cons (by decide) <| safeChars_cons (by decide) <|
      safeChars_cons (by decide) <| safeChars_cons (safeChar_hexUpperChar (by omega)) <|
      safeChars_cons (safeChar_hexUpperChar (by omega)) safeChars_nil
  · next hctrl =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hctrl
    exact safeChars_cons (safeChar_of_ge20 (by omega) hctrl.2) safeChars_nil

private theorem safeChars_escapeBasicChars (cs : List Char) :
    SafeChars (Impl.escapeBasicChars cs) := by
  induction cs with
  | nil => exact safeChars_nil
  | cons c _ ih => exact safeChars_append (safeChars_escapeBasicChar c) ih

private theorem escapeBasicChars_length_ge (cs : List Char) :
    cs.length ≤ (Impl.escapeBasicChars cs).length := by
  have h1 : ∀ c : Char, 0 < (Impl.escapeBasicChar c).length := fun c => by
    unfold Impl.escapeBasicChar; dsimp only
    split <;> try decide
    split <;> try decide
    split <;> try decide
    split <;> try decide
    split <;> try decide
    split <;> try decide
    split <;> try decide
    split <;> simp
  induction cs with
  | nil => simp [Impl.escapeBasicChars]
  | cons c _ ih => have := h1 c; simp only [Impl.escapeBasicChars, List.length_append, List.length_cons]; omega

private theorem escapeBasicChars_head_ne_quote (cs rest : List Char)
    (hrest : rest.head? ≠ some '"') :
    ∀ tail, Impl.escapeBasicChars cs ++ '"' :: rest ≠ '"' :: '"' :: tail := by
  cases cs with
  | nil => intro _ h; cases h; exact hrest rfl
  | cons c _ =>
    intro _ h
    simp only [Impl.escapeBasicChars, List.append_assoc] at h
    unfold Impl.escapeBasicChar at h
    dsimp only at h
    by_cases h1 : c == '\\'; · simp [h1] at h
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : c == '"'; · simp [h2] at h
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h3 : c.toNat == 0x08; · simp [h3] at h
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h4 : c.toNat == 0x09; · simp [h4] at h
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h5 : c.toNat == 0x0A; · simp [h5] at h
    simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h6 : c.toNat == 0x0C; · simp [h6] at h
    simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h7 : c.toNat == 0x0D; · simp [h7] at h
    simp only [h7, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h8 : decide (c.toNat < 0x20) || (c.toNat == 0x7F); · simp [h8] at h
    simp only [h8, Bool.false_eq_true, ↓reduceIte, List.singleton_append] at h
    have hhead : c = '"' := (List.cons.inj h).1
    subst hhead
    exact h2 (by decide)

private theorem parseBasicStringBodyFuel_escape (fuel pos : Nat) (acc cs rest : List Char)
    (hfuel : cs.length < fuel) :
    Impl.parseBasicStringBodyFuel fuel pos acc (Impl.escapeBasicChars cs ++ '"' :: rest) =
      .ok (String.ofList (acc.reverse ++ cs), rest, pos + (Impl.escapeBasicChars cs).length + 1) := by
  induction cs generalizing fuel pos acc with
  | nil =>
    cases fuel with
    | zero => omega
    | succ _ => simp [Impl.escapeBasicChars, Impl.parseBasicStringBodyFuel]
  | cons c more ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [Impl.escapeBasicChars, List.append_assoc, List.length_append]
      have hfm : more.length < f := by simp only [List.length_cons] at hfuel; omega
      have hstep : ∃ k, (Impl.escapeBasicChar c).length = k ∧
          Impl.parseBasicStringBodyFuel (f + 1) pos acc
            (Impl.escapeBasicChar c ++ (Impl.escapeBasicChars more ++ '"' :: rest)) =
          Impl.parseBasicStringBodyFuel f (pos + k) (c :: acc)
            (Impl.escapeBasicChars more ++ '"' :: rest) := by
        unfold Impl.escapeBasicChar
        dsimp only
        by_cases h1 : c = '\\'
        · subst h1; exact ⟨2, rfl, rfl⟩
        simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : c = '"'
        · subst h2; exact ⟨2, rfl, rfl⟩
        simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : c.toNat = 0x08
        · have hc : c = Char.ofNat 0x08 := Char.ext (UInt32.toNat_inj.mp h3)
          subst hc; exact ⟨2, rfl, rfl⟩
        simp only [beq_false_of_ne h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : c.toNat = 0x09
        · have hc : c = '\t' := Char.ext (UInt32.toNat_inj.mp h4)
          subst hc; exact ⟨2, rfl, rfl⟩
        simp only [beq_false_of_ne h4, Bool.false_eq_true, ↓reduceIte]
        by_cases h5 : c.toNat = 0x0A
        · have hc : c = '\n' := Char.ext (UInt32.toNat_inj.mp h5)
          subst hc; exact ⟨2, rfl, rfl⟩
        simp only [beq_false_of_ne h5, Bool.false_eq_true, ↓reduceIte]
        by_cases h6 : c.toNat = 0x0C
        · have hc : c = Char.ofNat 0x0C := Char.ext (UInt32.toNat_inj.mp h6)
          subst hc; exact ⟨2, rfl, rfl⟩
        simp only [beq_false_of_ne h6, Bool.false_eq_true, ↓reduceIte]
        by_cases h7 : c.toNat = 0x0D
        · have hc : c = '\r' := Char.ext (UInt32.toNat_inj.mp h7)
          subst hc; exact ⟨2, rfl, rfl⟩
        simp only [beq_false_of_ne h7, Bool.false_eq_true, ↓reduceIte]
        by_cases h8 : c.toNat < 0x20 ∨ c.toNat = 0x7F
        · have hb8 : (decide (c.toNat < 0x20) || (c.toNat == 0x7F)) = true := by
            rcases h8 with hlt | heq
            · simp [hlt]
            · simp [heq]
          simp only [hb8, ↓reduceIte]
          have hhi : c.toNat / 16 < 16 := by omega
          have hlo : c.toNat % 16 < 16 := by omega
          have hcomb : ((0 * 16 + 0) * 16 + c.toNat / 16) * 16 + c.toNat % 16 = c.toNat := by omega
          have hcaux : Char.ofNatAux c.toNat c.valid = c := by cases c; rfl
          refine ⟨6, rfl, ?_⟩
          have hvalid : c.toNat.isValidChar := c.valid
          simp only [List.cons_append, List.nil_append, Impl.parseBasicStringBodyFuel,
            Impl.parseBasicEscape, Impl.parseUnicodeHex, Impl.takeHexDigits,
            show Impl.hexVal '0' = some 0 from rfl,
            hexVal_hexUpperChar hhi, hexVal_hexUpperChar hlo, hcomb, hvalid, ↓reduceDIte, hcaux]
        · have hb8 : (decide (c.toNat < 0x20) || (c.toNat == 0x7F)) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
            exact ⟨fun hlt => h8 (Or.inl hlt), fun heq => h8 (Or.inr heq)⟩
          simp only [hb8, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
          have hnn : c ≠ '\n' := fun h => h5 (by rw [h]; rfl)
          have hnr : c ≠ '\r' := fun h => h7 (by rw [h]; rfl)
          refine ⟨1, rfl, ?_⟩
          exact Impl.parseBasicStringBodyFuel.eq_7 pos acc f c _ hnn hnr h2 h1
      obtain ⟨k, hk, hrun⟩ := hstep
      rw [hrun, ih f (pos + k) (c :: acc) hfm]
      simp [hk, List.append_assoc, Nat.add_assoc]

private theorem parseBasicStringBody_escape (pos : Nat) (s : String) (rest : List Char) :
    Impl.parseBasicStringBody pos (Impl.escapeBasicChars s.toList ++ '"' :: rest) =
      .ok (s, rest, pos + (Impl.escapeBasicChars s.toList).length + 1) := by
  unfold Impl.parseBasicStringBody
  have hlen := escapeBasicChars_length_ge s.toList
  rw [parseBasicStringBodyFuel_escape _ pos [] s.toList rest (by simp; omega)]
  simp

private theorem toList_ne_nil_of_not_isEmpty {s : String} (h : (!s.isEmpty) = true) :
    s.toList ≠ [] := by
  intro e
  have : s = "" := String.toList_inj.mp e
  subst this
  cases h

private theorem isBareKeyChar_safe {c : Char} (h : Impl.isBareKeyChar c = true) : SafeChar c := by
  simp only [Impl.isBareKeyChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Char.le_def, UInt32.le_iff_toNat_le] at h
  change ((((0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A) ∨ (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x7A)) ∨
    (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39)) ∨ c = '_') ∨ c = '-' at h
  rcases h with (((h | h) | h) | rfl) | rfl
  · exact safeChar_of_ge20 (by omega) (by omega)
  · exact safeChar_of_ge20 (by omega) (by omega)
  · exact safeChar_of_ge20 (by omega) (by omega)
  · decide
  · decide

private theorem takeBareKeyChars_append (pos : Nat) (acc ks rest : List Char)
    (hks : ∀ c ∈ ks, Impl.isBareKeyChar c = true)
    (hrest : ∀ c t, rest = c :: t → Impl.isBareKeyChar c = false) :
    Impl.takeBareKeyChars pos acc (ks ++ rest) = (acc.reverse ++ ks, rest, pos + ks.length) := by
  induction ks generalizing pos acc with
  | nil =>
    cases rest with
    | nil => simp [Impl.takeBareKeyChars]
    | cons c t => simp [Impl.takeBareKeyChars, hrest c t rfl]
  | cons c _ ih =>
    simp only [List.cons_append, Impl.takeBareKeyChars, hks c List.mem_cons_self, ↓reduceIte]
    rw [ih (pos + 1) (c :: acc) (fun x hx => hks x (List.mem_cons_of_mem _ hx))]
    simp [List.append_assoc]; omega

private theorem renderKeyChars_safe (k : String) : SafeChars (Impl.renderKeyChars k) := by
  unfold Impl.renderKeyChars
  split
  · next h =>
    simp only [Impl.isValidBareKey, Bool.and_eq_true, List.all_eq_true] at h
    exact fun c hc => isBareKeyChar_safe (h.2 c hc)
  · exact safeChars_cons (by decide) (safeChars_append (safeChars_escapeBasicChars k.toList)
      (safeChars_cons (by decide) safeChars_nil))

private theorem renderKeyChars_head (k : String) :
    ∃ c t, Impl.renderKeyChars k = c :: t ∧
      Impl.isHorizWs c = false ∧ c ≠ '\n' ∧ c ≠ '\r' ∧ c ≠ '#' ∧ c ≠ '[' ∧ c ≠ '}' := by
  unfold Impl.renderKeyChars
  split
  · next h =>
    simp only [Impl.isValidBareKey, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.exists_cons_of_ne_nil (toList_ne_nil_of_not_isEmpty h.1) with ⟨c, t, hk⟩
    have hc := h.2 c (hk ▸ List.mem_cons_self)
    refine ⟨c, t, hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases hws : Impl.isHorizWs c with
      | false => rfl
      | true =>
        simp only [Impl.isHorizWs, Bool.or_eq_true, beq_iff_eq] at hws
        rcases hws with rfl | rfl <;> cases hc
    all_goals (intro e; subst e; cases hc)
  · exact ⟨'"', _, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

private theorem parseKeySegment_renderKey (pos : Nat) (k : String) (rest : List Char) :
    Impl.parseKeySegment pos (Impl.renderKeyChars k ++ ' ' :: '=' :: rest) =
      .ok (k, ' ' :: '=' :: rest, pos + (Impl.renderKeyChars k).length) := by
  unfold Impl.renderKeyChars
  split
  · next h =>
    simp only [Impl.isValidBareKey, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.exists_cons_of_ne_nil (toList_ne_nil_of_not_isEmpty h.1) with ⟨c, cs, hk⟩
    have hc := h.2 c (hk ▸ List.mem_cons_self)
    have hnq : c ≠ '"' := fun e => by subst e; cases hc
    have hnsq : c ≠ '\'' := fun e => by subst e; cases hc
    have htake := takeBareKeyChars_append pos [] (c :: cs) (' ' :: '=' :: rest)
      (fun x hx => h.2 x (hk ▸ hx)) (fun _ _ hx => by cases hx; rfl)
    simp only [List.reverse_nil, List.nil_append] at htake
    rw [hk]
    have hstep : Impl.parseKeySegment pos ((c :: cs) ++ ' ' :: '=' :: rest) =
        .ok (String.ofList (c :: cs), ' ' :: '=' :: rest, pos + (c :: cs).length) := by
      simp only [List.cons_append]
      rw [Impl.parseKeySegment.eq_5 _ _ (fun _ h => hnq (List.cons.inj h).1)
        (fun _ h => hnsq (List.cons.inj h).1) (fun _ h => hnq (List.cons.inj h).1)
        (fun _ h => hnsq (List.cons.inj h).1)]
      rw [← List.cons_append, htake]
      rfl
    rw [hstep, ← hk, String.ofList_toList]
  · simp only [List.cons_append, List.append_assoc, List.nil_append]
    have hne := escapeBasicChars_head_ne_quote k.toList (' ' :: '=' :: rest) (by intro h; cases h)
    have hstep : Impl.parseKeySegment pos ('"' :: (Impl.escapeBasicChars k.toList ++ '"' :: ' ' :: '=' :: rest)) =
        Impl.parseBasicStringBody (pos + 1) (Impl.escapeBasicChars k.toList ++ '"' :: ' ' :: '=' :: rest) :=
      Impl.parseKeySegment.eq_3 _ _ (fun tail h => hne tail h)
    rw [hstep, parseBasicStringBody_escape (pos + 1) k (' ' :: '=' :: rest)]
    simp only [List.length_cons, List.length_append, List.length_nil]
    rw [show pos + 1 + (Impl.escapeBasicChars k.toList).length + 1 =
      pos + ((Impl.escapeBasicChars k.toList).length + 1 + 1) by omega]

private theorem parseDottedKey_renderKey (pos : Nat) (k : String) (rest : List Char) :
    Impl.parseDottedKey pos (Impl.renderKeyChars k ++ ' ' :: '=' :: rest) =
      .ok ([k], '=' :: rest, pos + (Impl.renderKeyChars k).length + 1) := by
  unfold Impl.parseDottedKey
  rw [Impl.parseDottedKeyFuel, parseKeySegment_renderKey pos k rest]
  rfl

private theorem isUnquotedDelim_of_stop {rest : List Char} (h : IsRenderStop rest) :
    ∀ c t, rest = c :: t → Impl.isUnquotedDelim c = true ∧ c ≠ '"' := by
  cases rest with
  | nil => cases h
  | cons c t =>
    intro c' t' hrc
    rcases List.cons.inj hrc with ⟨rfl, rfl⟩
    by_cases h1 : c = '\n'; · subst h1; exact ⟨rfl, by decide⟩
    by_cases h2 : c = ','; · subst h2; exact ⟨rfl, by decide⟩
    by_cases h3 : c = ']'; · subst h3; exact ⟨rfl, by decide⟩
    by_cases h4 : c = ' '; · subst h4; exact ⟨rfl, by decide⟩
    have : IsRenderStop (c :: t) = False := by
      cases t <;> simp [IsRenderStop, h1, h2, h3, h4]
    rw [this] at h
    cases h

private theorem takeNonDelim_append (pos : Nat) (acc tok rest : List Char)
    (htok : ∀ c ∈ tok, Impl.isUnquotedDelim c = false)
    (hrest : ∀ c t, rest = c :: t → Impl.isUnquotedDelim c = true) :
    Impl.takeNonDelim pos acc (tok ++ rest) = (acc.reverse ++ tok, rest, pos + tok.length) := by
  induction tok generalizing pos acc with
  | nil =>
    cases rest with
    | nil => simp [Impl.takeNonDelim]
    | cons c t => simp [Impl.takeNonDelim, hrest c t rfl]
  | cons c _ ih =>
    simp only [List.cons_append, Impl.takeNonDelim, htok c List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
    rw [ih (pos + 1) (c :: acc) (fun x hx => htok x (List.mem_cons_of_mem _ hx))]
    simp [List.append_assoc]; omega

private theorem isAsciiDigit_not_delim {c : Char} (h : Impl.isAsciiDigit c = true) :
    Impl.isUnquotedDelim c = false := by
  simp only [Impl.isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq, Char.le_def,
    UInt32.le_iff_toNat_le] at h
  exact not_delim_of_range (Or.inl h)

private theorem takeUnquotedToken_append (pos : Nat) (tok rest : List Char)
    (htok : ∀ c ∈ tok, Impl.isUnquotedDelim c = false)
    (hstop : IsRenderStop rest) :
    Impl.takeUnquotedTokenChars pos (tok ++ rest) = (tok, rest, pos + tok.length) := by
  have hnd := takeNonDelim_append pos [] tok rest htok (fun c t h => (isUnquotedDelim_of_stop hstop c t h).1)
  simp only [List.reverse_nil, List.nil_append] at hnd
  unfold Impl.takeUnquotedTokenChars
  split
  · next y1 y2 y3 y4 m1 m2 d1 d2 t0 tail heq =>
    have hsp : (Impl.isAsciiDigit y1 && Impl.isAsciiDigit y2 && Impl.isAsciiDigit y3 &&
        Impl.isAsciiDigit y4 && Impl.isAsciiDigit m1 && Impl.isAsciiDigit m2 &&
        Impl.isAsciiDigit d1 && Impl.isAsciiDigit d2 && Impl.isAsciiDigit t0) = false := by
      apply Bool.eq_false_iff.mpr
      intro hall
      by_cases hlt : 10 < tok.length
      · have h10 : (tok ++ rest)[10]'(by simp; omega) = ' ' := by simp [heq]
        rw [List.getElem_append_left hlt] at h10
        exact absurd (htok ' ' (h10 ▸ List.getElem_mem hlt)) (by decide)
      · by_cases heq10 : tok.length = 10
        · have hrest : rest = ' ' :: t0 :: tail := by
            have := congrArg (List.drop 10) heq
            simpa [heq10] using this
          rw [hrest] at hstop
          by_cases hbr : t0 = '}'
          · rw [hbr] at hall; simp [Impl.isAsciiDigit] at hall
          · simp [IsRenderStop, hbr] at hstop
        · have hne : tok.length < 10 := by omega
          rcases List.exists_cons_of_ne_nil (show rest ≠ [] by intro hr; rw [hr] at hstop; cases hstop) with ⟨rc, rt, hrc⟩
          have hd := (isUnquotedDelim_of_stop hstop rc rt hrc).1
          have hrc_eq : (tok ++ rest)[tok.length]'(by simp [hrc]) = rc := by simp [hrc]
          simp only [Bool.and_eq_true] at hall
          rcases hall with ⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, _⟩
          have hidx : Impl.isUnquotedDelim ([y1, y2, y3, y4, '-', m1, m2, '-', d1, d2][tok.length]'hne) = false := by
            match tok.length, hne with
            | 0, _ => exact isAsciiDigit_not_delim c0
            | 1, _ => exact isAsciiDigit_not_delim c1
            | 2, _ => exact isAsciiDigit_not_delim c2
            | 3, _ => exact isAsciiDigit_not_delim c3
            | 4, _ => rfl
            | 5, _ => exact isAsciiDigit_not_delim c4
            | 6, _ => exact isAsciiDigit_not_delim c5
            | 7, _ => rfl
            | 8, _ => exact isAsciiDigit_not_delim c6
            | 9, _ => exact isAsciiDigit_not_delim c7
          have helem : (tok ++ rest)[tok.length]'(by simp [hrc]) =
              [y1, y2, y3, y4, '-', m1, m2, '-', d1, d2][tok.length]'hne := by
            simp only [heq]
            exact List.getElem_append_left (as := [y1, y2, y3, y4, '-', m1, m2, '-', d1, d2]) (bs := ' ' :: t0 :: tail) hne
          rw [helem] at hrc_eq
          rw [hrc_eq, hd] at hidx
          cases hidx
    simp only [hsp, Bool.false_eq_true, ↓reduceIte]
    exact hnd
  · exact hnd

private theorem ascii_toList_of_bytes {s : String} {bs : List UInt8}
    (hb : s.toByteArray.data.toList = bs) (hascii : ∀ b ∈ bs, b.toNat < 0x80) :
    s.toList = bs.map fun b => Char.ofNat b.toNat := by
  have hflat : ∀ l : List UInt8, (∀ b ∈ l, b.toNat < 0x80) →
      (l.map fun b => Char.ofNat b.toNat).flatMap String.utf8EncodeChar = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons b _ ih =>
      have hlt := hl b List.mem_cons_self
      have htn := toNat_ofNat_lt (n := b.toNat) (by omega)
      have hle : (Char.ofNat b.toNat).val.toNat ≤ 127 := by change (Char.ofNat b.toNat).toNat ≤ 127; omega
      have hbe : UInt8.ofNat (Char.ofNat b.toNat).val.toNat = b :=
        UInt8.toNat_inj.mp (by change (Char.ofNat b.toNat).toNat % 256 = b.toNat; omega)
      have henc : String.utf8EncodeChar (Char.ofNat b.toNat) = [b] := by
        unfold String.utf8EncodeChar
        simp only [hle, ↓reduceIte, hbe]
      rw [List.map_cons, List.flatMap_cons, henc, List.singleton_append]
      exact congrArg (b :: ·) (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
  have hba : (String.ofList (bs.map fun b => Char.ofNat b.toNat)).toByteArray = s.toByteArray := by
    rw [String.toByteArray_ofList]
    cases hs : s.toByteArray with
    | mk arr =>
      rw [hs] at hb
      cases arr with
      | mk data =>
        dsimp only at hb
        subst hb
        exact congrArg (ByteArray.mk ∘ Array.mk) (hflat data hascii)
  rw [String.toByteArray_inj.mp hba.symm, String.toList_ofList]

private theorem isCanonicalDecimal_zero_pair (c : Char)
    (hc : c = 'x' ∨ c = 'X' ∨ c = 'o' ∨ c = 'O' ∨ c = 'b' ∨ c = 'B') (rest : List Char) :
    LeanSweProofs.Pure.NumParse.isCanonicalDecimal (String.ofList ('0' :: c :: rest)) = false := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem isCanonicalDecimal_plus (rest : List Char) :
    LeanSweProofs.Pure.NumParse.isCanonicalDecimal (String.ofList ('+' :: rest)) = false := rfl

private theorem isBaseDigit10_props {b : UInt8} {d : Nat}
    (hbd : LeanSweProofs.Pure.NumParse.isBaseDigit 10 b d) :
    0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39 ∧ d = b.toNat - 0x30 ∧
      Char.ofNat b.toNat ≠ '_' ∧ Impl.isAsciiDigit (Char.ofNat b.toNat) = true ∧
      Impl.digitVal (Char.ofNat b.toNat) = d := by
  rcases hbd with ⟨hlt, ⟨h1, h2, hd⟩ | ⟨_, _, hd⟩ | ⟨_, _, hd⟩⟩
  · have a : 0x30 ≤ b.toNat := h1
    have hi : b.toNat ≤ 0x39 := h2
    have htn := toNat_ofNat_lt (n := b.toNat) (by omega)
    refine ⟨a, hi, hd, char_ne_of_toNat (by change (Char.ofNat b.toNat).toNat ≠ 0x5F; omega), ?_,
      by simp [Impl.digitVal, htn, hd]⟩
    simp only [Impl.isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le]
    change 0x30 ≤ (Char.ofNat b.toNat).toNat ∧ (Char.ofNat b.toNat).toNat ≤ 0x39
    omega
  · omega
  · omega

private theorem digitSeqBytes10_range {bs : List UInt8} {ds : List Nat}
    (h : LeanSweProofs.Pure.NumParse.DigitSeqBytes 10 bs ds) :
    ∀ c ∈ bs.map (fun b => Char.ofNat b.toNat), (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨ c = '_' := by
  have ofDig : ∀ {b d}, LeanSweProofs.Pure.NumParse.isBaseDigit 10 b d →
      0x30 ≤ (Char.ofNat b.toNat).toNat ∧ (Char.ofNat b.toNat).toNat ≤ 0x39 := by
    intro b d hbd
    have ⟨a, hi, _⟩ := isBaseDigit10_props hbd
    have htn := toNat_ofNat_lt (n := b.toNat) (by omega)
    omega
  induction h with
  | single hd => intro _ hc; simp at hc; subst hc; exact Or.inl (ofDig hd)
  | consDigit hd _ ih =>
    intro _ hc; rcases List.mem_cons.mp hc with rfl | hm; exact Or.inl (ofDig hd); exact ih _ hm
  | consSep hd _ ih =>
    intro _ hc
    rcases List.mem_cons.mp hc with rfl | hm
    · exact Or.inl (ofDig hd)
    · rcases List.mem_cons.mp hm with rfl | hm2
      · exact Or.inr rfl
      · exact ih _ hm2

private theorem validIntLit_ascii {bs : List UInt8} {n : Int}
    (h : LeanSweProofs.Pure.NumParse.ValidIntLitBytes bs n) :
    ∀ b ∈ bs, b.toNat < 0x80 := by
  have hbdLt : ∀ {base b d}, LeanSweProofs.Pure.NumParse.isBaseDigit base b d → b.toNat < 0x80 := by
    intro _ b _ h1
    rcases h1 with ⟨_, ⟨_, hi, _⟩ | ⟨_, hi, _⟩ | ⟨_, hi, _⟩⟩
    · exact Nat.lt_of_le_of_lt hi (by decide)
    · exact Nat.lt_of_le_of_lt hi (by decide)
    · exact Nat.lt_of_le_of_lt hi (by decide)
  have hd : ∀ {base bs ds}, LeanSweProofs.Pure.NumParse.DigitSeqBytes base bs ds →
      ∀ b ∈ bs, b.toNat < 0x80 := by
    intro _ _ _ hs b hb
    induction hs with
    | single h1 => simp at hb; subst hb; exact hbdLt h1
    | consDigit h1 _ ih => rcases List.mem_cons.mp hb with rfl | hm; exact hbdLt h1; exact ih hm
    | consSep h1 _ ih =>
      rcases List.mem_cons.mp hb with rfl | hm
      · exact hbdLt h1
      · rcases List.mem_cons.mp hm with rfl | hm2; decide; exact ih hm2
  have hdec : ∀ {bs ds}, LeanSweProofs.Pure.NumParse.DecMagBytes bs ds → ∀ b ∈ bs, b.toNat < 0x80 := by
    intro _ _ dm b hb
    rcases dm with ⟨rfl, rfl⟩ | ⟨_, _, rfl, _, hs⟩
    · simp at hb; subst hb; decide
    · exact hd hs b hb
  cases h with
  | decUnsigned dm => exact hdec dm
  | decPlus dm | decMinus dm =>
    intro b hb; rcases List.mem_cons.mp hb with rfl | hm; decide; exact hdec dm b hm
  | hex hp hs | oct hp hs | bin hp hs =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · decide
    · rcases List.mem_cons.mp hb with rfl | hb
      · rcases hp with rfl | rfl <;> decide
      · exact hd hs b hb

private theorem formatInt_decForm (n : Int) :
    ∃ bs ds, LeanSweProofs.Pure.NumParse.DecMagBytes bs ds ∧
      ((n = Int.ofNat (LeanSweProofs.Pure.NumParse.evalDigits 10 ds) ∧
          (LeanSwe.Pure.NumParse.formatInt n).toList = bs.map fun b => Char.ofNat b.toNat) ∨
       (n = -(Int.ofNat (LeanSweProofs.Pure.NumParse.evalDigits 10 ds)) ∧
          0 < LeanSweProofs.Pure.NumParse.evalDigits 10 ds ∧
          (LeanSwe.Pure.NumParse.formatInt n).toList = '-' :: bs.map fun b => Char.ofNat b.toNat)) := by
  have hv : LeanSweProofs.Pure.NumParse.ValidIntLitBytes (LeanSwe.Pure.NumParse.formatInt n).toByteArray.data.toList n :=
    (LeanSweProofs.Pure.NumParse.parseInt_eq_some_iff _ _).mp
      (LeanSweProofs.Pure.NumParse.parseInt_formatInt n)
  have hc := LeanSweProofs.Pure.NumParse.formatInt_isCanonicalDecimal n
  have hlist := ascii_toList_of_bytes rfl (validIntLit_ascii hv)
  generalize LeanSwe.Pure.NumParse.formatInt n = s at hv hc hlist
  have hsof : String.ofList s.toList = s := String.ofList_toList
  cases hvb : s.toByteArray.data.toList with
  | nil =>
    rw [hvb] at hv
    cases hv with
    | decUnsigned dm =>
      rcases dm with ⟨h1, _⟩ | ⟨_, _, _, _, hs⟩
      · cases h1
      · cases hs
  | cons b0 brest =>
    rw [hvb] at hv hlist
    cases hv with
    | decUnsigned dm => exact ⟨_, _, dm, Or.inl ⟨rfl, hlist⟩⟩
    | decPlus dm =>
      have hcf := isCanonicalDecimal_plus (brest.map fun b => Char.ofNat b.toNat)
      rw [show '+' :: brest.map (fun b => Char.ofNat b.toNat) = s.toList from hlist.symm, hsof] at hcf
      rw [hcf] at hc; cases hc
    | decMinus dm =>
      rename_i ds
      have hl' : s.toList = '-' :: brest.map (fun b => Char.ofNat b.toNat) := hlist
      by_cases hz : LeanSweProofs.Pure.NumParse.evalDigits 10 ds = 0
      · rcases dm with ⟨rfl, rfl⟩ | ⟨d0, dr, rfl, hd0, _⟩
        · have hs0 : s = "-0" := by rw [← hsof, hl']; rfl
          subst hs0
          cases (by decide : LeanSweProofs.Pure.NumParse.isCanonicalDecimal "-0" = false).symm.trans hc
        · simp only [LeanSweProofs.Pure.NumParse.evalDigits] at hz
          have : 0 < d0 * 10 ^ dr.length := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
          omega
      · exact ⟨_, ds, dm, Or.inr ⟨rfl, by omega, hl'⟩⟩
    | @hex p tail _ hp _ =>
      have hcf := isCanonicalDecimal_zero_pair (Char.ofNat p.toNat)
        (hp.elim (fun e => by subst e; exact Or.inl rfl) (fun e => by subst e; exact Or.inr (Or.inl rfl)))
        (tail.map fun b => Char.ofNat b.toNat)
      rw [show '0' :: Char.ofNat p.toNat :: tail.map (fun b => Char.ofNat b.toNat) = s.toList from hlist.symm, hsof] at hcf
      rw [hcf] at hc; cases hc
    | @oct p tail _ hp _ =>
      have hcf := isCanonicalDecimal_zero_pair (Char.ofNat p.toNat)
        (hp.elim (fun e => by subst e; exact Or.inr (Or.inr (Or.inl rfl)))
          (fun e => by subst e; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        (tail.map fun b => Char.ofNat b.toNat)
      rw [show '0' :: Char.ofNat p.toNat :: tail.map (fun b => Char.ofNat b.toNat) = s.toList from hlist.symm, hsof] at hcf
      rw [hcf] at hc; cases hc
    | @bin p tail _ hp _ =>
      have hcf := isCanonicalDecimal_zero_pair (Char.ofNat p.toNat)
        (hp.elim (fun e => by subst e; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          (fun e => by subst e; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
        (tail.map fun b => Char.ofNat b.toNat)
      rw [show '0' :: Char.ofNat p.toNat :: tail.map (fun b => Char.ofNat b.toNat) = s.toList from hlist.symm, hsof] at hcf
      rw [hcf] at hc; cases hc

private theorem decMag_chars_range {bs : List UInt8} {ds : List Nat}
    (dm : LeanSweProofs.Pure.NumParse.DecMagBytes bs ds) :
    0 < bs.length ∧ ∀ c ∈ bs.map (fun b => Char.ofNat b.toNat),
      (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨ c = '_' := by
  rcases dm with ⟨rfl, rfl⟩ | ⟨_, _, rfl, _, hs⟩
  · exact ⟨by decide, fun _ hc => by simp at hc; subst hc; exact Or.inl (by decide)⟩
  · exact ⟨by cases hs <;> simp, digitSeqBytes10_range hs⟩

private theorem decChar_ne {c lit : Char}
    (hc : (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨ c = '_')
    (hlit : (lit.toNat < 0x30 ∨ 0x39 < lit.toNat) ∧ lit ≠ '_') : c ≠ lit := by
  rcases hc with ⟨h1, h2⟩ | rfl
  · exact char_ne_of_toNat (by omega)
  · exact hlit.2.symm

private theorem scanFloatDigits_digitSeq {bs : List UInt8} {ds : List Nat}
    (hs : LeanSweProofs.Pure.NumParse.DigitSeqBytes 10 bs ds)
    (acc count : Nat) (prevSep : Bool) (rest : List Char)
    (hrest : ∀ c t, rest = c :: t → c ≠ '_' ∧ Impl.isAsciiDigit c = false) :
    Impl.scanFloatDigits acc count prevSep (bs.map (fun b => Char.ofNat b.toNat) ++ rest) =
      some (acc * 10 ^ ds.length + LeanSweProofs.Pure.NumParse.evalDigits 10 ds, count + ds.length, rest) := by
  have step : ∀ (a k : Nat) (ps : Bool) (c : Char) (r : List Char),
      c ≠ '_' → Impl.isAsciiDigit c = true →
      Impl.scanFloatDigits a k ps (c :: r) =
        Impl.scanFloatDigits (a * 10 + Impl.digitVal c) (k + 1) false r := by
    intro a k ps c r hne his
    simp [Impl.scanFloatDigits, his]
  induction hs generalizing acc count prevSep with
  | single hbd =>
    obtain ⟨_, _, _, hne, his, hdv⟩ := isBaseDigit10_props hbd
    rw [List.map_singleton, List.singleton_append, step _ _ _ _ _ hne his, hdv]
    simp only [LeanSweProofs.Pure.NumParse.evalDigits, List.length_singleton, Nat.pow_one, Nat.add_zero]
    cases rest with
    | nil => simp [Impl.scanFloatDigits]
    | cons rc rt =>
      obtain ⟨hn1, hn2⟩ := hrest rc rt rfl
      simp [Impl.scanFloatDigits, hn2]
  | @consDigit _ d _ ds' hbd _ ih =>
    obtain ⟨_, _, _, hne, his, hdv⟩ := isBaseDigit10_props hbd
    rw [List.map_cons, List.cons_append, step _ _ _ _ _ hne his, hdv, ih (acc * 10 + d) (count + 1) false]
    simp only [List.length_cons, LeanSweProofs.Pure.NumParse.evalDigits, Nat.pow_succ]
    refine congrArg some (Prod.ext ?_ (Prod.ext (show count + 1 + ds'.length = count + (ds'.length + 1) by omega) rfl))
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ ds'.length), Nat.add_assoc]
  | @consSep _ d _ ds' hbd _ ih =>
    obtain ⟨_, _, _, hne, his, hdv⟩ := isBaseDigit10_props hbd
    simp only [List.map_cons, List.cons_append, show Char.ofNat (0x5f : UInt8).toNat = '_' from rfl]
    rw [step _ _ _ _ _ hne his, hdv]
    simp only [Impl.scanFloatDigits, Bool.false_or]
    have hnz : (count + 1 == 0) = false := by simp
    rw [hnz]
    rw [ih (acc * 10 + d) (count + 1) true]
    simp only [List.length_cons, LeanSweProofs.Pure.NumParse.evalDigits, Nat.pow_succ]
    refine congrArg some (Prod.ext ?_ (Prod.ext (show count + 1 + ds'.length = count + (ds'.length + 1) by omega) rfl))
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ ds'.length), Nat.add_assoc]

private theorem parseFloatInt_decMag {bs : List UInt8} {ds : List Nat}
    (dm : LeanSweProofs.Pure.NumParse.DecMagBytes bs ds) (tail : List Char) :
    (match bs.map (fun b => Char.ofNat b.toNat) ++ 'e' :: tail with
      | '0' :: rest => some (0, rest)
      | c :: rest =>
        if Impl.isAsciiDigit19 c then
          match Impl.scanFloatDigits (Impl.digitVal c) 1 false rest with
          | some (mag, _, after) => some (mag, after)
          | none => none
        else none
      | [] => none) = some (LeanSweProofs.Pure.NumParse.evalDigits 10 ds, 'e' :: tail) := by
  rcases dm with ⟨rfl, rfl⟩ | ⟨d0, dr, rfl, hd0, hs⟩
  · rfl
  · have hscan := scanFloatDigits_digitSeq hs 0 0 false ('e' :: tail) (fun _ _ h => by cases h; decide)
    have hfirst : ∀ (b0 : UInt8) (hd : LeanSweProofs.Pure.NumParse.isBaseDigit 10 b0 d0) (r : List Char),
        (match Char.ofNat b0.toNat :: r with
          | '0' :: rest => some (0, rest)
          | c :: rest =>
            if Impl.isAsciiDigit19 c then
              match Impl.scanFloatDigits (Impl.digitVal c) 1 false rest with
              | some (mag, _, after) => some (mag, after)
              | none => none
            else none
          | [] => none) =
        match Impl.scanFloatDigits 0 0 false (Char.ofNat b0.toNat :: r) with
        | some (mag, _, after) => some (mag, after)
        | none => none := by
      intro b0 hbd r
      obtain ⟨_, hi, hd, hne_, his, hdv⟩ := isBaseDigit10_props hbd
      have htn := toNat_ofNat_lt (n := b0.toNat) (by omega)
      have hne0 : Char.ofNat b0.toNat ≠ '0' := char_ne_of_toNat (by change _ ≠ 0x30; omega)
      have h19 : Impl.isAsciiDigit19 (Char.ofNat b0.toNat) = true := by
        simp only [Impl.isAsciiDigit19, Bool.and_eq_true, decide_eq_true_eq, Char.le_def, UInt32.le_iff_toNat_le]
        change 0x31 ≤ (Char.ofNat b0.toNat).toNat ∧ (Char.ofNat b0.toNat).toNat ≤ 0x39; omega
      have hstep : Impl.scanFloatDigits 0 0 false (Char.ofNat b0.toNat :: r) =
          Impl.scanFloatDigits d0 1 false r := by
        simp [Impl.scanFloatDigits, his, hdv]
      rw [hstep]
      rw [show (match Char.ofNat b0.toNat :: r with
        | '0' :: rest => some (0, rest)
        | c :: rest =>
          if Impl.isAsciiDigit19 c = true then
            match Impl.scanFloatDigits (Impl.digitVal c) 1 false rest with
            | some (mag, _, after) => some (mag, after)
            | none => none
          else none
        | [] => none) =
        if Impl.isAsciiDigit19 (Char.ofNat b0.toNat) = true then
          match Impl.scanFloatDigits (Impl.digitVal (Char.ofNat b0.toNat)) 1 false r with
          | some (mag, _, after) => some (mag, after)
          | none => none
        else none by simp]
      simp only [h19, hdv, ↓reduceIte]
    cases hs with
    | single hbd =>
      simp only [List.map_singleton, List.singleton_append] at hscan ⊢
      rw [hfirst _ hbd, hscan]; simp
    | consDigit hbd _ =>
      simp only [List.map_cons, List.cons_append] at hscan ⊢
      rw [hfirst _ hbd, hscan]; simp
    | consSep hbd _ =>
      simp only [List.map_cons, List.cons_append] at hscan ⊢
      rw [hfirst _ hbd, hscan]; simp

private theorem list_not_contains {cs : List Char} {x : Char} (h : ∀ c ∈ cs, c ≠ x) :
    cs.contains x = false := by
  simp only [List.contains_eq_mem, decide_eq_false_iff_not]
  intro hm
  exact h x hm rfl

private theorem parseFloat_renderFloat (pos : Nat) (f : TomlFloat) :
    let tok := Impl.renderFloatChars f
    0 < tok.length ∧ SafeChars tok ∧ (∀ c ∈ tok, Impl.isUnquotedDelim c = false) ∧
      (∀ c t, tok = c :: t → c ≠ '"' ∧ c ≠ '\'' ∧ c ≠ '[' ∧ c ≠ '{') ∧
      Impl.classifyScalar pos tok = .ok (.float f) := by
  cases f with
  | posInf => exact ⟨by decide, by decide, by decide, fun _ _ h => by cases h; decide, rfl⟩
  | negInf => exact ⟨by decide, by decide, by decide, fun _ _ h => by cases h; decide, rfl⟩
  | nan => exact ⟨by decide, by decide, by decide, fun _ _ h => by cases h; decide, rfl⟩
  | finite neg m e =>
    obtain ⟨mbs, mds, mdm, hm⟩ := formatInt_decForm (Int.ofNat m)
    have ⟨hmEq, hmList⟩ : m = LeanSweProofs.Pure.NumParse.evalDigits 10 mds ∧
        (LeanSwe.Pure.NumParse.formatInt (Int.ofNat m)).toList = mbs.map fun b => Char.ofNat b.toNat := by
      rcases hm with ⟨h1, h2⟩ | ⟨h1, hpos, _⟩
      · exact ⟨Int.ofNat.inj h1, h2⟩
      · exfalso
        cases hk : LeanSweProofs.Pure.NumParse.evalDigits 10 mds with
        | zero => omega
        | succ k => rw [hk] at h1; cases h1
    obtain ⟨ebs, eds, edm, he⟩ := formatInt_decForm e
    obtain ⟨hmlen, hmR⟩ := decMag_chars_range mdm
    obtain ⟨helen, heR⟩ := decMag_chars_range edm
    have hmlen' : 0 < (mbs.map fun b => Char.ofNat b.toNat).length := by simp [hmlen]
    have helen' : 0 < (ebs.map fun b => Char.ofNat b.toNat).length := by simp [helen]
    let mcs := mbs.map fun b => Char.ofNat b.toNat
    have heRange : ∀ c ∈ (LeanSwe.Pure.NumParse.formatInt e).toList, (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨ c = '_' ∨ c = '-' := by
      intro c hc
      rcases he with ⟨_, hlist⟩ | ⟨_, _, hlist⟩
      · rw [hlist] at hc; rcases heR c hc with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · rw [hlist] at hc; rcases List.mem_cons.mp hc with rfl | h2
        · exact Or.inr (Or.inr rfl)
        · rcases heR c h2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    let ecs := (LeanSwe.Pure.NumParse.formatInt e).toList
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hmlen') with ⟨mc, mt, hmc⟩
    have hmcR := hmR mc (hmc ▸ List.mem_cons_self)
    let sgn : List Char := if neg then ['-'] else []
    have htokEq : Impl.renderFloatChars (.finite neg m e) = sgn ++ mcs ++ 'e' :: ecs := by
      unfold Impl.renderFloatChars
      dsimp only [sgn, mcs, ecs]
      rw [hmList, List.append_assoc]
    have hsafe : SafeChars (sgn ++ mcs ++ 'e' :: ecs) := by
      refine safeChars_append (safeChars_append ?_ ?_) (safeChars_cons (by decide) ?_)
      · cases neg <;> simp [sgn]
        · exact safeChars_nil
        · exact safeChars_cons (by decide) safeChars_nil
      · intro c hc; rcases hmR c hc with ⟨h1, h2⟩ | rfl; exact safeChar_of_ge20 (by omega) (by omega); decide
      · intro c hc; rcases heRange c hc with ⟨h1, h2⟩ | rfl | rfl
        · exact safeChar_of_ge20 (by omega) (by omega)
        · decide
        · decide
    have hnd : ∀ c ∈ sgn ++ mcs ++ 'e' :: ecs, Impl.isUnquotedDelim c = false := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · cases neg <;> simp [sgn] at h1a; subst h1a; decide
        · exact not_delim_of_range ((hmR c h1b).imp id Or.inl)
      · rcases List.mem_cons.mp h2 with rfl | h2b
        · decide
        · exact not_delim_of_range (heRange c h2b)
    have hnoCol : ∀ c ∈ sgn ++ mcs ++ 'e' :: ecs, c ≠ ':' := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · cases neg <;> simp [sgn] at h1a; subst h1a; decide
        · exact decChar_ne (hmR c h1b) (by decide)
      · rcases List.mem_cons.mp h2 with rfl | h2b
        · decide
        · rcases heRange c h2b with h | rfl | rfl
          · exact decChar_ne (Or.inl h) (by decide)
          · decide
          · decide
    have hnoDate : Impl.hasDatePrefix (sgn ++ mcs ++ 'e' :: ecs) = false := by
      cases neg
      · change Impl.hasDatePrefix (mcs ++ 'e' :: ecs) = false
        cases hdp : Impl.hasDatePrefix (mcs ++ 'e' :: ecs) with
        | false => rfl
        | true =>
          unfold Impl.hasDatePrefix at hdp
          split at hdp
          · next y1 y2 y3 y4 m1 m2 d1 d2 rest heq =>
            have hy4 : Impl.isAsciiDigit y1 = true ∧ Impl.isAsciiDigit y2 = true ∧
                Impl.isAsciiDigit y3 = true ∧ Impl.isAsciiDigit y4 = true := by
              simp only [Bool.and_eq_true] at hdp
              exact ⟨hdp.1.1.1.1.1.1.1, hdp.1.1.1.1.1.1.2, hdp.1.1.1.1.1.2, hdp.1.1.1.1.2⟩
            by_cases h4 : 4 < mcs.length
            · have hch : (mcs ++ 'e' :: ecs)[4]'(by simp; omega) = '-' := by simp [heq]
              rw [List.getElem_append_left h4] at hch
              exact absurd hch (decChar_ne (hmR _ (List.getElem_mem h4)) (lit := '-') (by decide))
            · have hch : (mcs ++ 'e' :: ecs)[mcs.length]'(by simp) = 'e' := by simp
              have hlt5 : mcs.length < 5 := by omega
              have hch2 : [y1, y2, y3, y4, '-'][mcs.length]'hlt5 = 'e' := by
                rw [← hch]
                simp only [heq]
                exact (List.getElem_append_left (as := [y1, y2, y3, y4, '-'])
                  (bs := m1 :: m2 :: '-' :: d1 :: d2 :: rest) hlt5).symm
              revert hlt5 hch2
              cases hmLen : mcs.length with
              | zero => intro _ h; simp at h; subst h; simp [Impl.isAsciiDigit] at hy4
              | succ k1 =>
                cases k1 with
                | zero => intro _ h; simp at h; subst h; simp [Impl.isAsciiDigit] at hy4
                | succ k2 =>
                  cases k2 with
                  | zero => intro _ h; simp at h; subst h; simp [Impl.isAsciiDigit] at hy4
                  | succ k3 =>
                    cases k3 with
                    | zero => intro _ h; simp at h; subst h; simp [Impl.isAsciiDigit] at hy4
                    | succ k4 =>
                      cases k4 with
                      | zero => intro _ h; simp at h
                      | succ _ => intro hlt5 _; omega
          · cases hdp
      · simp only [sgn, ↓reduceIte, List.singleton_append, Impl.hasDatePrefix]
        split
        · next heq => rw [← (List.cons.inj heq).1]; simp [Impl.isAsciiDigit]
        · rfl
    have hnoTime : Impl.hasTimePrefix (sgn ++ mcs ++ 'e' :: ecs) = false := by
      cases htp : Impl.hasTimePrefix (sgn ++ mcs ++ 'e' :: ecs) with
      | false => rfl
      | true =>
        unfold Impl.hasTimePrefix at htp
        split at htp
        · next heq => exact absurd rfl (hnoCol ':' (heq ▸ by simp))
        · cases htp
    have hmcP : mc ≠ '+' := decChar_ne hmcR (lit := '+') (by decide)
    have hmcM : mc ≠ '-' := decChar_ne hmcR (lit := '-') (by decide)
    have hmcI : mc ≠ 'i' := decChar_ne hmcR (lit := 'i') (by decide)
    have hmcN : mc ≠ 'n' := decChar_ne hmcR (lit := 'n') (by decide)
    have hmcT : mc ≠ 't' := decChar_ne hmcR (lit := 't') (by decide)
    have hmcF : mc ≠ 'f' := decChar_ne hmcR (lit := 'f') (by decide)
    have hfc : Impl.isFloatCandidate (sgn ++ mcs ++ 'e' :: ecs) = true := by
      have hnox : 'x' ∉ sgn ++ mcs ++ 'e' :: ecs := by
        intro hx
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with (hs | hm') | hxe | he'
        · cases neg <;> simp [sgn] at hs
        · exact decChar_ne (hmR 'x' hm') (lit := 'x') (by decide) rfl
        · cases hxe
        · exact decChar_ne (by rcases heRange 'x' he' with h | h | h; exact Or.inl h; exact Or.inr h; cases h) (lit := 'x') (by decide) rfl
      have hnoX : 'X' ∉ sgn ++ mcs ++ 'e' :: ecs := by
        intro hX
        simp only [List.mem_append, List.mem_cons] at hX
        rcases hX with (hs | hm') | hXe | he'
        · cases neg <;> simp [sgn] at hs
        · exact decChar_ne (hmR 'X' hm') (lit := 'X') (by decide) rfl
        · cases hXe
        · exact decChar_ne (by rcases heRange 'X' he' with h | h | h; exact Or.inl h; exact Or.inr h; cases h) (lit := 'X') (by decide) rfl
      have hnoHex : ∀ l : List Char, 'x' ∉ l → 'X' ∉ l →
          (match l with
          | '0' :: 'x' :: _ => true
          | '0' :: 'X' :: _ => true
          | '+' :: '0' :: 'x' :: _ => true
          | '-' :: '0' :: 'x' :: _ => true
          | '+' :: '0' :: 'X' :: _ => true
          | '-' :: '0' :: 'X' :: _ => true
          | _ => false) = false := by
        intro l hx hX
        split
        · exact absurd (by simp) hx
        · exact absurd (by simp) hX
        · exact absurd (by simp) hx
        · exact absurd (by simp) hx
        · exact absurd (by simp) hX
        · exact absurd (by simp) hX
        · rfl
      simp only [Impl.isFloatCandidate, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      exact Or.inr ⟨hnoHex _ hnox hnoX, Or.inl (Or.inr (by simp))⟩
    have hparseF : Impl.parseFloatChars pos (sgn ++ mcs ++ 'e' :: ecs) = .ok (.finite neg m e) := by
      have hsignSplit : (match sgn ++ mcs ++ 'e' :: ecs with
          | '+' :: rest => (false, rest)
          | '-' :: rest => (true, rest)
          | other => (false, other)) = (neg, mcs ++ 'e' :: ecs) := by
        cases neg
        · change (match mcs ++ 'e' :: ecs with | '+' :: rest => (false, rest) | '-' :: rest => (true, rest) | other => (false, other)) = (false, mcs ++ 'e' :: ecs)
          dsimp only [mcs]; rw [hmc]; simp [hmcP, hmcM]
        · rfl
      have hscanE : Impl.scanFloatDigits 0 0 false (ebs.map fun b => Char.ofNat b.toNat) =
          some (LeanSweProofs.Pure.NumParse.evalDigits 10 eds, eds.length, []) := by
        rcases edm with ⟨rfl, rfl⟩ | ⟨_, _, rfl, _, hs⟩
        · rfl
        · simpa using scanFloatDigits_digitSeq hs 0 0 false [] (fun _ _ h => by cases h)
      have hexpAux : ∀ l : List Char,
          ((l = ebs.map (fun b => Char.ofNat b.toNat) ∧ e = Int.ofNat (LeanSweProofs.Pure.NumParse.evalDigits 10 eds)) ∨
           (l = '-' :: ebs.map (fun b => Char.ofNat b.toNat) ∧ e = -Int.ofNat (LeanSweProofs.Pure.NumParse.evalDigits 10 eds))) →
          (match Impl.scanFloatDigits 0 0 false
            (match l with
              | '+' :: r => (false, r)
              | '-' :: r => (true, r)
              | o => (false, o)).snd with
            | some (expMag, _, after) =>
              some (true, if (match l with | '+' :: r => (false, r) | '-' :: r => (true, r) | o => (false, o)).fst = true
                then -Int.ofNat expMag else Int.ofNat expMag, after)
            | none => none) = some (true, e, []) := by
        intro l hl
        rcases hl with ⟨rfl, heqE⟩ | ⟨rfl, heqE⟩
        · rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos helen') with ⟨ec, et, hec⟩
          have hecP : ec ≠ '+' := decChar_ne (heR ec (by rw [hec]; simp)) (lit := '+') (by decide)
          have hecM : ec ≠ '-' := decChar_ne (heR ec (by rw [hec]; simp)) (lit := '-') (by decide)
          have hsc : Impl.scanFloatDigits 0 0 false (ec :: et) = some (LeanSweProofs.Pure.NumParse.evalDigits 10 eds, eds.length, []) :=
            hec ▸ hscanE
          simp only [hec]
          split <;> simp_all
        · simp [hscanE, heqE]
      have hexp2 := hexpAux ecs (he.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2.2, h.1⟩))
      unfold Impl.parseFloatChars
      have hns1 : sgn ++ mcs ++ 'e' :: ecs ≠ ['i', 'n', 'f'] := by cases neg <;> (dsimp only [sgn, mcs]; rw [hmc]; simp [hmcI])
      have hns2 : sgn ++ mcs ++ 'e' :: ecs ≠ ['+', 'i', 'n', 'f'] := by cases neg <;> (dsimp only [sgn, mcs]; rw [hmc]; simp [hmcP])
      have hns3 : sgn ++ mcs ++ 'e' :: ecs ≠ ['-', 'i', 'n', 'f'] := by cases neg <;> (dsimp only [sgn, mcs]; rw [hmc]; simp [hmcM, hmcI])
      have hns4 : sgn ++ mcs ++ 'e' :: ecs ≠ ['n', 'a', 'n'] := by cases neg <;> (dsimp only [sgn, mcs]; rw [hmc]; simp [hmcN])
      have hns5 : sgn ++ mcs ++ 'e' :: ecs ≠ ['+', 'n', 'a', 'n'] := by cases neg <;> (dsimp only [sgn, mcs]; rw [hmc]; simp [hmcP])
      have hns6 : sgn ++ mcs ++ 'e' :: ecs ≠ ['-', 'n', 'a', 'n'] := by cases neg <;> (dsimp only [sgn, mcs]; rw [hmc]; simp [hmcM, hmcN])
      have hheadMatch : (match sgn ++ mcs ++ 'e' :: ecs with
        | ['i', 'n', 'f'] | ['+', 'i', 'n', 'f'] => Except.ok TomlFloat.posInf
        | ['-', 'i', 'n', 'f'] => Except.ok TomlFloat.negInf
        | ['n', 'a', 'n'] | ['+', 'n', 'a', 'n'] | ['-', 'n', 'a', 'n'] => Except.ok TomlFloat.nan
        | _ =>
          let (neg', r0) := match sgn ++ mcs ++ 'e' :: ecs with | '+' :: r => (false, r) | '-' :: r => (true, r) | o => (false, o)
          let intPart := match r0 with
            | '0' :: rest => some (0, rest)
            | c :: rest => if Impl.isAsciiDigit19 c then match Impl.scanFloatDigits (Impl.digitVal c) 1 false rest with | some (mag, _, after) => some (mag, after) | none => none else none
            | [] => none
          match intPart with
          | none => .error (Impl.mkErr .parseError pos)
          | some (intMag, r1) =>
            let fracPart := match r1 with
              | '.' :: rest => match Impl.scanFloatDigits intMag 0 false rest with | some (mag, cnt, after) => some (true, mag, cnt, after) | none => none
              | other => some (false, intMag, 0, other)
            match fracPart with
            | none => .error (Impl.mkErr .parseError pos)
            | some (hasFrac, mag, fracLen, r2) =>
              let expPart := match r2 with
                | 'e' :: rest | 'E' :: rest =>
                  let (expNeg, r3) := match rest with | '+' :: r => (false, r) | '-' :: r => (true, r) | o => (false, o)
                  match Impl.scanFloatDigits 0 0 false r3 with | some (expMag, _, after) => some (true, if expNeg then -(Int.ofNat expMag) else Int.ofNat expMag, after) | none => none
                | other => some (false, 0, other)
              match expPart with
              | some (hasExp, rawExp, []) => if hasFrac || hasExp then .ok (.finite neg' mag (rawExp - Int.ofNat fracLen)) else .error (Impl.mkErr .parseError pos)
              | _ => .error (Impl.mkErr .parseError pos)) =
          .ok (.finite neg m e) := by
        split
        · exact absurd ‹_› hns1
        · exact absurd ‹_› hns2
        · exact absurd ‹_› hns3
        · exact absurd ‹_› hns4
        · exact absurd ‹_› hns5
        · exact absurd ‹_› hns6
        · dsimp only
          rw [hsignSplit]
          dsimp only
          rw [parseFloatInt_decMag mdm ecs]
          dsimp only
          rw [show (match 'e' :: ecs with
            | '.' :: rest => match Impl.scanFloatDigits (LeanSweProofs.Pure.NumParse.evalDigits 10 mds) 0 false rest with
              | some (mag, cnt, after) => some (true, mag, cnt, after)
              | none => none
            | other => some (false, LeanSweProofs.Pure.NumParse.evalDigits 10 mds, 0, other)) =
            some (false, LeanSweProofs.Pure.NumParse.evalDigits 10 mds, 0, 'e' :: ecs) from rfl]
          dsimp only
          have hexpMatch : (match 'e' :: ecs with
            | 'e' :: rest =>
              match Impl.scanFloatDigits 0 0 false
                (match rest with | '+' :: r => (false, r) | '-' :: r => (true, r) | o => (false, o)).snd with
              | some (expMag, _, after) =>
                some (true, if (match rest with | '+' :: r => (false, r) | '-' :: r => (true, r) | o => (false, o)).fst = true
                  then -Int.ofNat expMag else Int.ofNat expMag, after)
              | none => none
            | 'E' :: rest =>
              match Impl.scanFloatDigits 0 0 false
                (match rest with | '+' :: r => (false, r) | '-' :: r => (true, r) | o => (false, o)).snd with
              | some (expMag, _, after) =>
                some (true, if (match rest with | '+' :: r => (false, r) | '-' :: r => (true, r) | o => (false, o)).fst = true
                  then -Int.ofNat expMag else Int.ofNat expMag, after)
              | none => none
            | other => some (false, 0, other)) = some (true, e, []) := hexp2
          rw [hexpMatch, hmEq]
          simp
      exact hheadMatch
    have hcls : Impl.classifyScalar pos (sgn ++ mcs ++ 'e' :: ecs) = .ok (.float (.finite neg m e)) := by
      have hne0 : sgn ++ mcs ++ 'e' :: ecs ≠ [] := by cases neg <;> simp [sgn, mcs, hmc]
      have hnt : sgn ++ mcs ++ 'e' :: ecs ≠ ['t', 'r', 'u', 'e'] := by cases neg <;> simp [sgn, mcs, hmc, hmcT]
      have hnf : sgn ++ mcs ++ 'e' :: ecs ≠ ['f', 'a', 'l', 's', 'e'] := by cases neg <;> simp [sgn, mcs, hmc, hmcF]
      have hcolF := list_not_contains hnoCol
      rw [Impl.classifyScalar.eq_4 pos _ hne0 hnt hnf]
      simp only [Impl.parseDateTimeChars, hnoDate, hnoTime, hcolF, Bool.false_eq_true, ↓reduceIte, hfc, hparseF]
    rw [htokEq]
    refine ⟨by simp; omega, hsafe, hnd, ?_, hcls⟩
    intro c _ h
    cases neg
    · simp only [sgn, mcs, Bool.false_eq_true, ↓reduceIte, List.nil_append, hmc, List.cons_append, List.cons.injEq] at h
      rw [← h.1]; exact not_open_of_range (hmcR.imp id Or.inl)
    · simp only [sgn, mcs, ↓reduceIte, List.cons_append, List.cons.injEq] at h
      rw [← h.1]; decide

private theorem parseInt64_renderInt (pos : Nat) (n : Int64) :
    let tok := (LeanSwe.Pure.NumParse.formatInt n.toInt).toList
    0 < tok.length ∧ SafeChars tok ∧ (∀ c ∈ tok, Impl.isUnquotedDelim c = false) ∧
      (∀ c t, tok = c :: t → c ≠ '"' ∧ c ≠ '\'' ∧ c ≠ '[' ∧ c ≠ '{') ∧
      Impl.classifyScalar pos tok = .ok (.int n) := by
  obtain ⟨bs, _, dm, hf⟩ := formatInt_decForm n.toInt
  obtain ⟨hlen, hcsR⟩ := decMag_chars_range dm
  have hlen' : 0 < (bs.map fun b => Char.ofNat b.toNat).length := by simp [hlen]
  let cs := bs.map fun b => Char.ofNat b.toNat
  rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hlen') with ⟨c0, ct, hc0⟩
  have hc0R := hcsR c0 (hc0 ▸ List.mem_cons_self)
  have hc0P : c0 ≠ '+' := decChar_ne hc0R (lit := '+') (by decide)
  have hc0M : c0 ≠ '-' := decChar_ne hc0R (lit := '-') (by decide)
  have hc0I : c0 ≠ 'i' := decChar_ne hc0R (lit := 'i') (by decide)
  have hc0N : c0 ≠ 'n' := decChar_ne hc0R (lit := 'n') (by decide)
  have hc0T : c0 ≠ 't' := decChar_ne hc0R (lit := 't') (by decide)
  have hc0F : c0 ≠ 'f' := decChar_ne hc0R (lit := 'f') (by decide)
  have hround : LeanSwe.Pure.NumParse.parseInt64 (String.ofList (LeanSwe.Pure.NumParse.formatInt n.toInt).toList) = some n := by
    rw [String.ofList_toList]
    exact LeanSweProofs.Pure.NumParse.parseInt64_formatInt n
  have hcsSafe : SafeChars cs := fun c hc => by
    rcases hcsR c hc with ⟨h1, h2⟩ | rfl; exact safeChar_of_ge20 (by omega) (by omega); decide
  have hcsNd : ∀ c ∈ cs, Impl.isUnquotedDelim c = false := fun c hc =>
    not_delim_of_range ((hcsR c hc).imp id Or.inl)
  have hnoCol : ∀ c ∈ cs, c ≠ ':' := fun c hc => decChar_ne (hcsR c hc) (lit := ':') (by decide)
  have hnoDot : ∀ c ∈ cs, c ≠ '.' := fun c hc => decChar_ne (hcsR c hc) (lit := '.') (by decide)
  have hnoE : ∀ c ∈ cs, c ≠ 'e' := fun c hc => decChar_ne (hcsR c hc) (lit := 'e') (by decide)
  have hnoEU : ∀ c ∈ cs, c ≠ 'E' := fun c hc => decChar_ne (hcsR c hc) (lit := 'E') (by decide)
  have hnotUp : ∀ pfx : List Char, (pfx = [] ∨ pfx = ['-']) → Impl.hasUppercaseBasePrefix (pfx ++ cs) = false := by
    intro pfx hp
    rcases hp with rfl | rfl <;> (dsimp only [cs]; simp only [List.nil_append, List.singleton_append]; rw [hc0]) <;> cases ct with
    | nil => simp [Impl.hasUppercaseBasePrefix]
    | cons c1 _ =>
      have h1X : c1 ≠ 'X' := decChar_ne (hcsR c1 (by rw [hc0]; simp)) (lit := 'X') (by decide)
      have h1O : c1 ≠ 'O' := decChar_ne (hcsR c1 (by rw [hc0]; simp)) (lit := 'O') (by decide)
      have h1B : c1 ≠ 'B' := decChar_ne (hcsR c1 (by rw [hc0]; simp)) (lit := 'B') (by decide)
      by_cases h0 : c0 = '0'
      · subst h0; simp [Impl.hasUppercaseBasePrefix, h1X, h1O, h1B]
      · simp [Impl.hasUppercaseBasePrefix, h0, hc0P, hc0M]
  have hgo : ∀ (pfx : List Char) (tok : List Char), (pfx = [] ∨ pfx = ['-']) → tok = pfx ++ cs →
      LeanSwe.Pure.NumParse.parseInt64 (String.ofList tok) = some n →
      0 < tok.length ∧ SafeChars tok ∧ (∀ c ∈ tok, Impl.isUnquotedDelim c = false) ∧
        (∀ c t, tok = c :: t → c ≠ '"' ∧ c ≠ '\'' ∧ c ≠ '[' ∧ c ≠ '{') ∧
        Impl.classifyScalar pos tok = .ok (.int n) := by
    intro pfx tok hp htok hr
    subst htok
    have hndate : Impl.hasDatePrefix (pfx ++ cs) = false := by
      rcases hp with rfl | rfl
      · cases hdp : Impl.hasDatePrefix cs with
        | false => exact hdp
        | true =>
          have hdMem : '-' ∈ cs := by
            unfold Impl.hasDatePrefix at hdp
            dsimp only [cs] at hdp ⊢
            split at hdp
            · next heq => rw [heq]; simp
            · cases hdp
          exact absurd rfl (decChar_ne (hcsR '-' hdMem) (lit := '-') (by decide))
      · simp only [List.singleton_append, Impl.hasDatePrefix]
        split
        · next heq => rw [← (List.cons.inj heq).1]; simp [Impl.isAsciiDigit]
        · rfl
    have hcol : (pfx ++ cs).contains ':' = false := list_not_contains fun c hc => by
      rcases List.mem_append.mp hc with h1 | h2
      · rcases hp with rfl | rfl; cases h1; simp at h1; subst h1; decide
      · exact hnoCol c h2
    have hntime : Impl.hasTimePrefix (pfx ++ cs) = false := by
      cases htp : Impl.hasTimePrefix (pfx ++ cs) with
      | false => rfl
      | true =>
        unfold Impl.hasTimePrefix at htp
        split at htp
        · next heq =>
          have : (pfx ++ cs).contains ':' = true := by rw [heq]; simp
          rw [this] at hcol; cases hcol
        · cases htp
    have hfc : Impl.isFloatCandidate (pfx ++ cs) = false := by
      have hd' : (pfx ++ cs).contains '.' = false := list_not_contains fun c hc => by
        rcases List.mem_append.mp hc with h1 | h2
        · rcases hp with rfl | rfl; cases h1; simp at h1; subst h1; decide
        · exact hnoDot c h2
      have he' : (pfx ++ cs).contains 'e' = false := list_not_contains fun c hc => by
        rcases List.mem_append.mp hc with h1 | h2
        · rcases hp with rfl | rfl; cases h1; simp at h1; subst h1; decide
        · exact hnoE c h2
      have hE' : (pfx ++ cs).contains 'E' = false := list_not_contains fun c hc => by
        rcases List.mem_append.mp hc with h1 | h2
        · rcases hp with rfl | rfl; cases h1; simp at h1; subst h1; decide
        · exact hnoEU c h2
      have hns1 : pfx ++ cs ≠ ['i', 'n', 'f'] := by rcases hp with rfl | rfl <;> (dsimp only [cs]; rw [hc0]; simp [hc0I])
      have hns2 : pfx ++ cs ≠ ['+', 'i', 'n', 'f'] := by rcases hp with rfl | rfl <;> (dsimp only [cs]; rw [hc0]; simp [hc0P])
      have hns3 : pfx ++ cs ≠ ['-', 'i', 'n', 'f'] := by rcases hp with rfl | rfl <;> (dsimp only [cs]; rw [hc0]; simp [hc0M, hc0I])
      have hns4 : pfx ++ cs ≠ ['n', 'a', 'n'] := by rcases hp with rfl | rfl <;> (dsimp only [cs]; rw [hc0]; simp [hc0N])
      have hns5 : pfx ++ cs ≠ ['+', 'n', 'a', 'n'] := by rcases hp with rfl | rfl <;> (dsimp only [cs]; rw [hc0]; simp [hc0P])
      have hns6 : pfx ++ cs ≠ ['-', 'n', 'a', 'n'] := by rcases hp with rfl | rfl <;> (dsimp only [cs]; rw [hc0]; simp [hc0M, hc0N])
      simp only [Impl.isFloatCandidate, hd', he', hE', Bool.or_self, Bool.and_false, Bool.or_false,
        Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨⟨⟨⟨⟨hns1, hns2⟩, hns3⟩, hns4⟩, hns5⟩, hns6⟩
    have hne0 : pfx ++ cs ≠ [] := by rcases hp with rfl | rfl <;> (dsimp only [cs]; rw [hc0]; simp)
    have hnt : pfx ++ cs ≠ ['t', 'r', 'u', 'e'] := by rcases hp with rfl | rfl <;> (dsimp only [cs]; rw [hc0]; simp [hc0T])
    have hnf : pfx ++ cs ≠ ['f', 'a', 'l', 's', 'e'] := by rcases hp with rfl | rfl <;> (dsimp only [cs]; rw [hc0]; simp [hc0F])
    refine ⟨by rcases hp with rfl | rfl <;> (dsimp only [cs]; rw [hc0]; simp), ?_, ?_, ?_, ?_⟩
    · rcases hp with rfl | rfl; exact hcsSafe; exact safeChars_cons (by decide) hcsSafe
    · intro c hc; rcases hp with rfl | rfl
      · exact hcsNd c hc
      · rcases List.mem_cons.mp hc with rfl | hm; decide; exact hcsNd c hm
    · intro c _ h; rcases hp with rfl | rfl
      · dsimp only [cs] at h; rw [hc0] at h; cases h; exact not_open_of_range (hc0R.imp id Or.inl)
      · cases h; decide
    · have hup := hnotUp pfx hp
      rw [Impl.classifyScalar.eq_4 pos _ hne0 hnt hnf]
      simp only [Impl.parseDateTimeChars, hndate, hntime, hcol, hfc, hup, Bool.false_eq_true, ↓reduceIte, hr]
  rcases hf with ⟨_, hlist⟩ | ⟨_, _, hlist⟩
  · exact hgo [] _ (Or.inl rfl) hlist hround
  · exact hgo ['-'] _ (Or.inr rfl) hlist hround

private theorem pad2Chars_props (n : Nat) :
    SafeChars (Impl.pad2Chars n) ∧ (∀ c ∈ Impl.pad2Chars n, Impl.isUnquotedDelim c = false) := by
  refine ⟨safeChars_cons (safeChar_digitChar (by omega)) (safeChars_cons (safeChar_digitChar (by omega)) safeChars_nil), ?_⟩
  intro c hc
  simp only [Impl.pad2Chars, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact digitChar_not_delim (by omega)

private theorem pad4Chars_props (n : Nat) :
    SafeChars (Impl.pad4Chars n) ∧ (∀ c ∈ Impl.pad4Chars n, Impl.isUnquotedDelim c = false) := by
  refine ⟨safeChars_cons (safeChar_digitChar (by omega)) <| safeChars_cons (safeChar_digitChar (by omega)) <|
    safeChars_cons (safeChar_digitChar (by omega)) <| safeChars_cons (safeChar_digitChar (by omega)) safeChars_nil, ?_⟩
  intro c hc
  simp only [Impl.pad4Chars, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> exact digitChar_not_delim (by omega)

private theorem trimTrailingZerosRev_ne {c : Char} {rest : List Char} (h : c ≠ '0') :
    Impl.trimTrailingZerosRev (c :: rest) = c :: rest := by
  simp [Impl.trimTrailingZerosRev, h]

private theorem trimTrailingZerosRev_sub {cs : List Char} :
    ∀ c ∈ Impl.trimTrailingZerosRev cs, c ∈ cs := by
  induction cs with
  | nil => intro _ h; exact h
  | cons c rest ih =>
    intro x hx
    by_cases h0 : c = '0'
    · subst h0; exact List.mem_cons_of_mem _ (ih x hx)
    · rw [trimTrailingZerosRev_ne h0] at hx; exact hx

private theorem fracDigitsToNanosAux_append_zero (k acc : Nat) (ds : List Char) :
    Impl.fracDigitsToNanosAux k acc (ds ++ ['0']) = Impl.fracDigitsToNanosAux k acc ds := by
  induction k generalizing acc ds with
  | zero => rfl
  | succ _ ih =>
    cases ds with
    | nil => simp [Impl.fracDigitsToNanosAux, Impl.digitVal]
    | cons _ rest => simp only [List.cons_append, Impl.fracDigitsToNanosAux]; exact ih _ rest

private theorem fracDigitsToNanosAux_trim (k acc : Nat) (rev : List Char) :
    Impl.fracDigitsToNanosAux k acc (Impl.trimTrailingZerosRev rev).reverse =
      Impl.fracDigitsToNanosAux k acc rev.reverse := by
  induction rev with
  | nil => rfl
  | cons c _ ih =>
    by_cases h0 : c = '0'
    · subst h0; simp only [Impl.trimTrailingZerosRev, List.reverse_cons]; rw [ih, fracDigitsToNanosAux_append_zero]
    · rw [trimTrailingZerosRev_ne h0]

private theorem trimTrailingZerosRev_ne_nil_of_mem {rev : List Char} {c : Char}
    (hm : c ∈ rev) (hne : c ≠ '0') : (Impl.trimTrailingZerosRev rev).reverse ≠ [] := by
  induction rev with
  | nil => cases hm
  | cons x _ ih =>
    by_cases h0 : x = '0'
    · subst h0
      rcases List.mem_cons.mp hm with rfl | hr
      · exact absurd rfl hne
      · exact ih hr
    · rw [trimTrailingZerosRev_ne h0]; simp

private theorem takeDigits_append (acc ds rest : List Char)
    (hds : ∀ c ∈ ds, Impl.isAsciiDigit c = true)
    (hrest : ∀ c t, rest = c :: t → Impl.isAsciiDigit c = false) :
    Impl.takeDigits acc (ds ++ rest) = (acc.reverse ++ ds, rest) := by
  induction ds generalizing acc with
  | nil =>
    cases rest with
    | nil => simp [Impl.takeDigits]
    | cons c t => simp [Impl.takeDigits, hrest c t rfl]
  | cons c _ ih =>
    simp only [List.cons_append, Impl.takeDigits, hds c List.mem_cons_self, ↓reduceIte]
    rw [ih (c :: acc) (fun x hx => hds x (List.mem_cons_of_mem _ hx))]
    simp [List.append_assoc]

private theorem pad9_digits_val {n : Nat} (hn : n < 1000000000) :
    Impl.fracDigitsToNanosAux 9 0 (Impl.pad9Chars n) = n := by
  simp only [Impl.pad9Chars, Impl.fracDigitsToNanosAux,
    digitVal_digitChar (show n / 100000000 % 10 < 10 by omega),
    digitVal_digitChar (show n / 10000000 % 10 < 10 by omega),
    digitVal_digitChar (show n / 1000000 % 10 < 10 by omega),
    digitVal_digitChar (show n / 100000 % 10 < 10 by omega),
    digitVal_digitChar (show n / 10000 % 10 < 10 by omega),
    digitVal_digitChar (show n / 1000 % 10 < 10 by omega),
    digitVal_digitChar (show n / 100 % 10 < 10 by omega),
    digitVal_digitChar (show n / 10 % 10 < 10 by omega),
    digitVal_digitChar (show n % 10 < 10 by omega)]
  have h1 := Nat.div_add_mod n 10
  have h2 := Nat.div_add_mod (n / 10) 10
  have h3 := Nat.div_add_mod (n / 100) 10
  have h4 := Nat.div_add_mod (n / 1000) 10
  have h5 := Nat.div_add_mod (n / 10000) 10
  have h6 := Nat.div_add_mod (n / 100000) 10
  have h7 := Nat.div_add_mod (n / 1000000) 10
  have h8 := Nat.div_add_mod (n / 10000000) 10
  have h9m : n / 100000000 % 10 = n / 100000000 := Nat.mod_eq_of_lt (by omega)
  simp only [Nat.div_div_eq_div_mul] at h2 h3 h4 h5 h6 h7 h8
  omega

private theorem pad9_exists_ne_zero {n : Nat} (hpos : 0 < n) (hn : n < 1000000000) :
    ∃ c ∈ (Impl.pad9Chars n).reverse, c ≠ '0' :=
  Classical.byContradiction fun hall => by
  have hz : ∀ c ∈ Impl.pad9Chars n, c = '0' := fun c hc => by
    by_cases h0 : c = '0'
    · exact h0
    · exact absurd ⟨c, List.mem_reverse.mpr hc, h0⟩ hall
  have hfold : ∀ (k : Nat) (ds : List Char), (∀ c ∈ ds, c = '0') → Impl.fracDigitsToNanosAux k 0 ds = 0 := by
    intro k ds hds
    induction k generalizing ds with
    | zero => rfl
    | succ k ih =>
      cases ds with
      | nil => exact ih [] (fun _ h => nomatch h)
      | cons c rest =>
        rw [hds c List.mem_cons_self]
        exact ih rest (fun x hx => hds x (List.mem_cons_of_mem _ hx))
  have hval := pad9_digits_val hn
  rw [hfold 9 (Impl.pad9Chars n) hz] at hval
  omega

private theorem parseDatePart_renderDate (pos : Nat) (d : Std.Time.PlainDate)
    (hd : WellFormedDate d) (rest : List Char) :
    Impl.hasDatePrefix (Impl.renderDateChars d ++ rest) = true ∧
      Impl.parseDatePart pos (Impl.renderDateChars d ++ rest) = .ok (d, rest) := by
  rcases d with ⟨yr, ⟨mo, hm1, hm2⟩, ⟨dy, hd1, hd2⟩, dval⟩
  have hy1 : (0 : Int) ≤ yr := hd.1
  have hy2 : yr ≤ 9999 := hd.2
  have hm1' : (1 : Int) ≤ mo := hm1
  have hm2' : mo ≤ 12 := hm2
  have hd1' : (1 : Int) ≤ dy := hd1
  have hd2' : dy ≤ 31 := hd2
  have hpref : Impl.hasDatePrefix (Impl.renderDateChars ⟨yr, ⟨mo, hm1, hm2⟩, ⟨dy, hd1, hd2⟩, dval⟩ ++ rest) = true := by
    simp [Impl.renderDateChars, Impl.pad4Chars, Impl.pad2Chars, Impl.hasDatePrefix,
      digitChar_isAsciiDigit (show yr.toNat / 1000 % 10 < 10 by omega),
      digitChar_isAsciiDigit (show yr.toNat / 100 % 10 < 10 by omega),
      digitChar_isAsciiDigit (show yr.toNat / 10 % 10 < 10 by omega),
      digitChar_isAsciiDigit (show yr.toNat % 10 < 10 by omega),
      digitChar_isAsciiDigit (show mo.toNat / 10 % 10 < 10 by omega),
      digitChar_isAsciiDigit (show mo.toNat % 10 < 10 by omega),
      digitChar_isAsciiDigit (show dy.toNat / 10 % 10 < 10 by omega),
      digitChar_isAsciiDigit (show dy.toNat % 10 < 10 by omega)]
  refine ⟨hpref, ?_⟩
  have hyeq : Std.Time.Year.Offset.ofInt (Int.ofNat yr.toNat) = yr := Int.toNat_of_nonneg hy1
  have hmeq : Std.Time.Month.Ordinal.ofNat mo.toNat (by omega) = ⟨mo, hm1, hm2⟩ :=
    Subtype.ext (Int.toNat_of_nonneg (by omega))
  have hdeq : Std.Time.Day.Ordinal.ofNat dy.toNat (by omega) = ⟨dy, hd1, hd2⟩ :=
    Subtype.ext (Int.toNat_of_nonneg (by omega))
  have hmOk : 1 ≤ mo.toNat ∧ mo.toNat ≤ 12 := by omega
  have hdOk : 1 ≤ dy.toNat ∧ dy.toNat ≤ 31 := by omega
  have hyLt : yr.toNat < 10000 := by
    cases yr with
    | ofNat k => have : k ≤ 9999 := Int.ofNat_le.mp hy2; simp; omega
    | negSucc _ => cases hy1
  have hmLt : mo.toNat < 100 := by omega
  have hdLt : dy.toNat < 100 := by omega
  simp only [Impl.renderDateChars, Impl.pad4Chars, Impl.pad2Chars, List.cons_append, List.nil_append,
    Impl.parseDatePart, fourDigitsNat_pad4 hyLt, twoDigitsNat_pad2 hmLt, twoDigitsNat_pad2 hdLt,
    hmOk, hdOk, and_self, ↓reduceDIte, hyeq, hmeq, hdeq, Std.Time.PlainDate.ofYearMonthDay?, dval]

private theorem parseTimePart_renderTime (pos : Nat) (t : Std.Time.PlainTime)
    (ht : WellFormedTime t) (rest : List Char)
    (hrest : ∀ c r, rest = c :: r → c ≠ '.' ∧ Impl.isAsciiDigit c = false) :
    Impl.hasTimePrefix (Impl.renderTimeChars t ++ rest) = true ∧
      Impl.parseTimePart pos (Impl.renderTimeChars t ++ rest) = .ok (t, rest) := by
  rcases t with ⟨⟨hh, hh1, hh2⟩, ⟨mm, hm1, hm2⟩, ⟨ss, hs1, hs2b⟩, ⟨nn, hn1, hn2⟩⟩
  have hh1' : (0 : Int) ≤ hh := hh1
  have hh2' : hh ≤ 23 := hh2
  have hm1' : (0 : Int) ≤ mm := hm1
  have hm2' : mm ≤ 59 := hm2
  have hs1' : (0 : Int) ≤ ss := hs1
  have hs2' : ss ≤ 59 := ht
  have hn1' : (0 : Int) ≤ nn := hn1
  have hn2' : nn ≤ 999999999 := hn2
  have hheq : Std.Time.Hour.Ordinal.ofNat hh.toNat (by omega) = ⟨hh, hh1, hh2⟩ :=
    Subtype.ext (Int.toNat_of_nonneg hh1')
  have hmeq : Std.Time.Minute.Ordinal.ofNat mm.toNat (by omega) = ⟨mm, hm1, hm2⟩ :=
    Subtype.ext (Int.toNat_of_nonneg hm1')
  have hseq : Std.Time.Second.Ordinal.ofNat ss.toNat (Nat.le_trans (show ss.toNat ≤ 59 by omega) (by decide)) = ⟨ss, hs1, hs2b⟩ :=
    Subtype.ext (Int.toNat_of_nonneg hs1')
  have hpref : Impl.hasTimePrefix (Impl.renderTimeChars ⟨⟨hh, hh1, hh2⟩, ⟨mm, hm1, hm2⟩, ⟨ss, hs1, hs2b⟩, ⟨nn, hn1, hn2⟩⟩ ++ rest) = true := by
    simp [Impl.renderTimeChars, Impl.pad2Chars, Impl.hasTimePrefix,
      digitChar_isAsciiDigit (show hh.toNat / 10 % 10 < 10 by omega),
      digitChar_isAsciiDigit (show hh.toNat % 10 < 10 by omega),
      digitChar_isAsciiDigit (show mm.toNat / 10 % 10 < 10 by omega),
      digitChar_isAsciiDigit (show mm.toNat % 10 < 10 by omega),
      digitChar_isAsciiDigit (show ss.toNat / 10 % 10 < 10 by omega),
      digitChar_isAsciiDigit (show ss.toNat % 10 < 10 by omega)]
  refine ⟨hpref, ?_⟩
  simp only [Impl.renderTimeChars, Impl.pad2Chars, List.cons_append, List.nil_append,
    Impl.parseTimePart,
    twoDigitsNat_pad2 (show hh.toNat < 100 by omega),
    twoDigitsNat_pad2 (show mm.toNat < 100 by omega),
    twoDigitsNat_pad2 (show ss.toNat < 100 by omega),
    show hh.toNat ≤ 23 by omega,
    show mm.toNat ≤ 59 by omega,
    show ss.toNat ≤ 59 by omega,
    ↓reduceDIte, hheq, hmeq, hseq]
  by_cases hn0 : nn.toNat = 0
  · have hneq : Std.Time.Nanosecond.Ordinal.ofNat 0 (by decide) = ⟨nn, hn1, hn2⟩ :=
      Subtype.ext (by change (0 : Int) = nn; omega)
    simp only [Impl.renderNanosChars, show (nn.toNat == 0) = true from beq_iff_eq.mpr hn0,
      ↓reduceIte, List.nil_append]
    cases rest with
    | nil => simp [hneq]
    | cons rc rt => simp [(hrest rc rt rfl).1, hneq]
  · simp only [Impl.renderNanosChars, show (nn.toNat == 0) = false from beq_eq_false_iff_ne.mpr hn0,
      Bool.false_eq_true, ↓reduceIte, List.cons_append]
    let trimmed := (Impl.trimTrailingZerosRev (Impl.pad9Chars nn.toNat).reverse).reverse
    have hdigs : ∀ c ∈ trimmed, Impl.isAsciiDigit c = true := by
      intro c hc
      have hp := List.mem_reverse.mp (trimTrailingZerosRev_sub c (List.mem_reverse.mp hc))
      simp only [Impl.pad9Chars, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact digitChar_isAsciiDigit (by omega)
    rcases pad9_exists_ne_zero (n := nn.toNat) (by omega) (by omega) with ⟨zc, hzcm, hzcne⟩
    have hne : trimmed ≠ [] := trimTrailingZerosRev_ne_nil_of_mem hzcm hzcne
    have htd := takeDigits_append [] trimmed rest hdigs (fun c r h => (hrest c r h).2)
    simp only [List.reverse_nil, List.nil_append] at htd
    have hnnLt : nn.toNat < 1000000000 := by omega
    have hval : Impl.fracDigitsToNanos trimmed = nn.toNat := by
      rw [Impl.fracDigitsToNanos, fracDigitsToNanosAux_trim, List.reverse_reverse, pad9_digits_val hnnLt]
      exact Nat.min_eq_right (Nat.le_of_lt_succ hnnLt)
    have hneq : Std.Time.Nanosecond.Ordinal.ofNat (Impl.fracDigitsToNanos trimmed) (Nat.min_le_left _ _) =
        ⟨nn, hn1, hn2⟩ := Subtype.ext (by change Int.ofNat (Impl.fracDigitsToNanos trimmed) = nn; rw [hval]; exact Int.toNat_of_nonneg hn1')
    change (let x := Impl.takeDigits [] (trimmed ++ rest)
      if x.1.isEmpty = true then Except.error (Impl.mkErr TomlErrorKind.parseError pos)
      else Except.ok (Std.Time.PlainTime.mk ⟨hh, hh1, hh2⟩ ⟨mm, hm1, hm2⟩ ⟨ss, hs1, hs2b⟩
        (Std.Time.Nanosecond.Ordinal.ofNat (Impl.fracDigitsToNanos x.1) (Nat.min_le_left _ _)), x.2)) = _
    rw [htd]
    simp only [List.isEmpty_eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte, hneq]

private theorem renderDateChars_props (d : Std.Time.PlainDate) :
    SafeChars (Impl.renderDateChars d) ∧ (∀ c ∈ Impl.renderDateChars d, Impl.isUnquotedDelim c = false) := by
  have p4 := pad4Chars_props d.year.toNat
  have p2m := pad2Chars_props d.month.val.toNat
  have p2d := pad2Chars_props d.day.val.toNat
  refine ⟨safeChars_append (safeChars_append p4.1 (safeChars_cons (by decide) p2m.1))
    (safeChars_cons (by decide) p2d.1), ?_⟩
  intro c hc
  unfold Impl.renderDateChars at hc
  rcases List.mem_append.mp hc with h1 | h2
  · rcases List.mem_append.mp h1 with h1a | h1b
    · exact p4.2 c h1a
    · rcases List.mem_cons.mp h1b with rfl | h1c; decide; exact p2m.2 c h1c
  · rcases List.mem_cons.mp h2 with rfl | h2a; decide; exact p2d.2 c h2a

private theorem renderTimeChars_props (t : Std.Time.PlainTime) :
    SafeChars (Impl.renderTimeChars t) ∧ (∀ c ∈ Impl.renderTimeChars t, Impl.isUnquotedDelim c = false) := by
  have p2h := pad2Chars_props t.hour.val.toNat
  have p2m := pad2Chars_props t.minute.val.toNat
  have p2s := pad2Chars_props t.second.val.toNat
  have pn : SafeChars (Impl.renderNanosChars t.nanosecond.val.toNat) ∧
      (∀ c ∈ Impl.renderNanosChars t.nanosecond.val.toNat, Impl.isUnquotedDelim c = false) := by
    unfold Impl.renderNanosChars
    split
    · exact ⟨safeChars_nil, fun _ h => nomatch h⟩
    · have hsub : ∀ c ∈ (Impl.trimTrailingZerosRev (Impl.pad9Chars t.nanosecond.val.toNat).reverse).reverse,
          SafeChar c ∧ Impl.isUnquotedDelim c = false := by
        intro c hc
        have hp := List.mem_reverse.mp (trimTrailingZerosRev_sub c (List.mem_reverse.mp hc))
        simp only [Impl.pad9Chars, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨safeChar_digitChar (by omega), digitChar_not_delim (by omega)⟩
      exact ⟨safeChars_cons (by decide) (fun c hc => (hsub c hc).1),
        fun c hc => (List.mem_cons.mp hc).elim (fun e => by subst e; decide) (fun hm => (hsub c hm).2)⟩
  refine ⟨safeChars_append (safeChars_append (safeChars_append p2h.1 (safeChars_cons (by decide) p2m.1))
    (safeChars_cons (by decide) p2s.1)) pn.1, ?_⟩
  intro c hc
  unfold Impl.renderTimeChars at hc
  rcases List.mem_append.mp hc with h1 | h2
  · rcases List.mem_append.mp h1 with h1a | h1b
    · rcases List.mem_append.mp h1a with ha | hb
      · exact p2h.2 c ha
      · rcases List.mem_cons.mp hb with rfl | hc2; decide; exact p2m.2 c hc2
    · rcases List.mem_cons.mp h1b with rfl | hc3; decide; exact p2s.2 c hc3
  · exact pn.2 c h2

private theorem renderOffsetChars_props (o : Std.Time.TimeZone.Offset) :
    SafeChars (Impl.renderOffsetChars o) ∧
      (∀ c ∈ Impl.renderOffsetChars o, Impl.isUnquotedDelim c = false) ∧
      Impl.renderOffsetChars o ≠ [] ∧
      ∀ c r, Impl.renderOffsetChars o = c :: r → c ≠ '.' ∧ Impl.isAsciiDigit c = false := by
  unfold Impl.renderOffsetChars
  dsimp only
  split
  · exact ⟨by decide, by decide, by decide, fun _ _ h => by cases h; decide⟩
  · let sgn : Char := if o.second.val < 0 then '-' else '+'
    have hsgn : SafeChar sgn ∧ Impl.isUnquotedDelim sgn = false ∧ sgn ≠ '.' ∧ Impl.isAsciiDigit sgn = false := by
      by_cases h : o.second.val < 0 <;> simp [sgn, h] <;> decide
    have p2h := pad2Chars_props (o.second.val.natAbs / 60 / 60)
    have p2m := pad2Chars_props (o.second.val.natAbs / 60 % 60)
    refine ⟨safeChars_cons hsgn.1 (safeChars_append p2h.1 (safeChars_cons (by decide) p2m.1)), ?_, by simp,
      fun _ _ h => by cases h; exact ⟨hsgn.2.2.1, hsgn.2.2.2⟩⟩
    intro c hc
    rcases List.mem_cons.mp hc with h0 | h1
    · rw [h0]; exact hsgn.2.1
    · rcases List.mem_append.mp h1 with h | h2
      · exact p2h.2 c h
      · rcases List.mem_cons.mp h2 with rfl | h3; decide; exact p2m.2 c h3

private theorem parseOffsetPart_renderOffset (pos : Nat) (o : Std.Time.TimeZone.Offset)
    (ho : WellFormedOffset o) :
    Impl.parseOffsetPart pos (Impl.renderOffsetChars o) = .ok o := by
  obtain ⟨hmod, hlo, hhi⟩ := ho
  unfold Impl.renderOffsetChars
  dsimp only
  by_cases hz : o.second.val = 0
  · simp only [hz, beq_self_eq_true, ↓reduceIte, Impl.parseOffsetPart]
    cases o with | ofSeconds s => cases s; simp at hz; subst hz; rfl
  · simp only [beq_eq_false_iff_ne.mpr hz, Bool.false_eq_true, ↓reduceIte, Impl.pad2Chars,
      List.cons_append, List.nil_append, Impl.parseOffsetPart]
    let mins := o.second.val.natAbs / 60
    have hhh : mins / 60 ≤ 23 := by omega
    have hmm : mins % 60 ≤ 59 := by omega
    have htot : mins / 60 * 3600 + mins % 60 * 60 = o.second.val.natAbs := by omega
    have hnz : (Int.ofNat o.second.val.natAbs == 0) = false := by simp; omega
    by_cases hneg : o.second.val < 0
    · simp only [hneg, ↓reduceIte, beq_self_eq_true, Bool.or_true,
        twoDigitsNat_pad2 (show o.second.val.natAbs / 60 / 60 < 100 by omega),
        twoDigitsNat_pad2 (show o.second.val.natAbs / 60 % 60 < 100 by omega),
        show o.second.val.natAbs / 60 / 60 ≤ 23 from hhh,
        show o.second.val.natAbs / 60 % 60 ≤ 59 from hmm, decide_true, Bool.and_self,
        show o.second.val.natAbs / 60 / 60 * 3600 + o.second.val.natAbs / 60 % 60 * 60 = o.second.val.natAbs from htot,
        hnz]
      cases o with | ofSeconds s => cases s with | ofInt v =>
        dsimp only at hneg ⊢
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply congrArg Except.ok; apply congrArg Std.Time.TimeZone.Offset.ofSeconds; apply congrArg Std.Time.Second.Offset.ofInt
        cases v with
        | ofNat k => exact absurd hneg (Int.not_lt.mpr (Int.natCast_nonneg k))
        | negSucc _ => rfl
    · simp only [hneg, ↓reduceIte, beq_self_eq_true, Bool.true_or,
        twoDigitsNat_pad2 (show o.second.val.natAbs / 60 / 60 < 100 by omega),
        twoDigitsNat_pad2 (show o.second.val.natAbs / 60 % 60 < 100 by omega),
        show o.second.val.natAbs / 60 / 60 ≤ 23 from hhh,
        show o.second.val.natAbs / 60 % 60 ≤ 59 from hmm, decide_true, Bool.and_self,
        show o.second.val.natAbs / 60 / 60 * 3600 + o.second.val.natAbs / 60 % 60 * 60 = o.second.val.natAbs from htot,
        hnz, show ('+' == '-') = false from rfl, Bool.false_eq_true]
      cases o with | ofSeconds s => cases s with | ofInt v =>
        apply congrArg Except.ok; apply congrArg Std.Time.TimeZone.Offset.ofSeconds; apply congrArg Std.Time.Second.Offset.ofInt
        exact Int.ofNat_natAbs_of_nonneg (Int.not_lt.mp hneg)

private theorem renderValueChars_safe : ∀ v : TomlValue, SafeChars (Impl.renderValueChars v)
  | .string s => safeChars_cons (by decide) (safeChars_append (safeChars_escapeBasicChars s.toList)
      (safeChars_cons (by decide) safeChars_nil))
  | .int n => (parseInt64_renderInt 0 n).2.1
  | .float f => (parseFloat_renderFloat 0 f).2.1
  | .bool true => by decide
  | .bool false => by decide
  | .offsetDateTime dt => safeChars_append (safeChars_append (renderDateChars_props dt.dateTime.date).1
      (safeChars_cons (by decide) (renderTimeChars_props dt.dateTime.time).1))
      (renderOffsetChars_props dt.offset).1
  | .localDateTime dt => safeChars_append (renderDateChars_props dt.date).1
      (safeChars_cons (by decide) (renderTimeChars_props dt.time).1)
  | .localDate d => (renderDateChars_props d).1
  | .localTime t => (renderTimeChars_props t).1
  | .array items => safeChars_cons (by decide) (safeChars_append (renderArrayItemsChars_safe items.toList)
      (safeChars_cons (by decide) safeChars_nil))
  | .table entries => by
    dsimp only [Impl.renderValueChars]
    split
    · decide
    · exact safeChars_cons (by decide) (safeChars_cons (by decide)
        (safeChars_append (renderInlineEntriesChars_safe entries.toList)
          (safeChars_cons (by decide) (safeChars_cons (by decide) safeChars_nil))))
where
  renderArrayItemsChars_safe :
      ∀ vs : List TomlValue, SafeChars (Impl.renderValueChars.renderArrayItemsChars vs)
    | [] => safeChars_nil
    | [v] => renderValueChars_safe v
    | v :: v2 :: vs => safeChars_append (renderValueChars_safe v)
        (safeChars_cons (by decide) (safeChars_cons (by decide) (renderArrayItemsChars_safe (v2 :: vs))))
  renderInlineEntriesChars_safe :
      ∀ kvs : List (String × TomlValue), SafeChars (Impl.renderValueChars.renderInlineEntriesChars kvs)
    | [] => safeChars_nil
    | [(k, v)] => safeChars_append (renderKeyChars_safe k)
        (safeChars_cons (by decide) (safeChars_cons (by decide) (safeChars_cons (by decide) (renderValueChars_safe v))))
    | (k, v) :: kv2 :: rest => safeChars_append (safeChars_append (renderKeyChars_safe k)
        (safeChars_cons (by decide) (safeChars_cons (by decide) (safeChars_cons (by decide)
          (renderValueChars_safe v)))))
        (safeChars_cons (by decide) (safeChars_cons (by decide) (renderInlineEntriesChars_safe (kv2 :: rest))))

private theorem renderDocChars_safe (kvs : List (String × TomlValue)) :
    SafeChars (Impl.renderDocChars kvs) := by
  induction kvs with
  | nil => exact safeChars_nil
  | cons kv _ ih => exact safeChars_append (safeChars_append (renderKeyChars_safe kv.1)
      (safeChars_cons (by decide) (safeChars_cons (by decide) (safeChars_cons (by decide)
        (renderValueChars_safe kv.2))))) (safeChars_cons (by decide) ih)

private theorem renderInlineEntriesChars_ne_nil {kv : String × TomlValue}
    {rest : List (String × TomlValue)} :
    Impl.renderValueChars.renderInlineEntriesChars (kv :: rest) ≠ [] := by
  obtain ⟨c, _, hc, _⟩ := renderKeyChars_head kv.1
  cases rest <;> simp [Impl.renderValueChars.renderInlineEntriesChars, hc]

private theorem renderValueChars_head_ne_trivia (v : TomlValue) :
    ∃ c t, Impl.renderValueChars v = c :: t ∧
      Impl.isHorizWs c = false ∧ c ≠ '\n' ∧ c ≠ '\r' ∧ c ≠ '#' ∧ c ≠ ']' := by
  cases v with
  | string _ => exact ⟨'"', _, rfl, rfl, by decide, by decide, by decide, by decide⟩
  | bool b => cases b <;> exact ⟨_, _, rfl, rfl, by decide, by decide, by decide, by decide⟩
  | array _ => exact ⟨'[', _, rfl, rfl, by decide, by decide, by decide, by decide⟩
  | table _ => dsimp only [Impl.renderValueChars]; split <;> exact ⟨'{', _, rfl, rfl, by decide, by decide, by decide, by decide⟩
  | int n =>
    have hp := parseInt64_renderInt 0 n
    have hne : (LeanSwe.Pure.NumParse.formatInt n.toInt).toList ≠ [] := fun e => by
      have := hp.1; rw [e] at this; cases this
    rcases List.exists_cons_of_ne_nil hne with ⟨c, t, h⟩
    exact ⟨c, t, h, not_delim_head_fields (hp.2.2.1 c (h ▸ List.mem_cons_self))⟩
  | float f =>
    have hp := parseFloat_renderFloat 0 f
    have hne : Impl.renderFloatChars f ≠ [] := fun e => by
      have := hp.1; rw [e] at this; cases this
    rcases List.exists_cons_of_ne_nil hne with ⟨c, t, h⟩
    exact ⟨c, t, h, not_delim_head_fields (hp.2.2.1 c (h ▸ List.mem_cons_self))⟩
  | offsetDateTime dt =>
    refine ⟨Impl.digitChar (dt.dateTime.date.year.toNat / 1000 % 10), _, rfl,
      not_delim_head_fields (digitChar_not_delim (show dt.dateTime.date.year.toNat / 1000 % 10 < 10 by omega))⟩
  | localDateTime dt =>
    refine ⟨Impl.digitChar (dt.date.year.toNat / 1000 % 10), _, rfl,
      not_delim_head_fields (digitChar_not_delim (show dt.date.year.toNat / 1000 % 10 < 10 by omega))⟩
  | localDate d =>
    refine ⟨Impl.digitChar (d.year.toNat / 1000 % 10), _, rfl,
      not_delim_head_fields (digitChar_not_delim (show d.year.toNat / 1000 % 10 < 10 by omega))⟩
  | localTime t =>
    refine ⟨Impl.digitChar (t.hour.val.toNat / 10 % 10), _, rfl,
      not_delim_head_fields (digitChar_not_delim (show t.hour.val.toNat / 10 % 10 < 10 by omega))⟩

private theorem assocLookupNode_none {k : String} {entries : List (String × Impl.Node)}
    (h : k ∉ entries.map Prod.fst) : Impl.assocLookupNode k entries = none := by
  induction entries with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [Impl.assocLookupNode, beq_eq_false_iff_ne.mpr h.1, ih h.2]

private theorem assocSetNode_of_not_mem {k : String} {v : Impl.Node}
    {entries : List (String × Impl.Node)} (h : k ∉ entries.map Prod.fst) :
    Impl.assocSetNode k v entries = entries ++ [(k, v)] := by
  induction entries with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [Impl.assocSetNode, beq_eq_false_iff_ne.mpr h.1, ih h.2]

private theorem entriesToTomlList_append (a b : List (String × Impl.Node)) :
    Impl.nodeToTomlValue.entriesToTomlList (a ++ b) = Impl.nodeToTomlValue.entriesToTomlList a ++ Impl.nodeToTomlValue.entriesToTomlList b := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [Impl.nodeToTomlValue.entriesToTomlList, ih]

private theorem nodeToTomlValue_inline : ∀ v : TomlValue,
    Impl.nodeToTomlValue (Impl.valueToInlineNode v) = v
  | .table t => by
    cases t with
    | mk data => simp [Impl.valueToInlineNode, Impl.nodeToTomlValue, entriesToTomlList_inline data]
  | .string _ | .int _ | .float _ | .bool _ | .offsetDateTime _ | .localDateTime _ |
    .localDate _ | .localTime _ | .array _ => rfl
where
  entriesToTomlList_inline : ∀ kvs : List (String × TomlValue),
      Impl.nodeToTomlValue.entriesToTomlList (Impl.valueToInlineNode.inlineListToNodes kvs) = kvs
    | [] => rfl
    | (_, v) :: rest => by
      simp [Impl.valueToInlineNode.inlineListToNodes, Impl.nodeToTomlValue.entriesToTomlList,
        nodeToTomlValue_inline v, entriesToTomlList_inline rest]

private theorem parseScalarValue_unquoted (fuel pos : Nat) (tok rest : List Char) (v : TomlValue)
    (hfuel : 0 < fuel)
    (htok : ∀ c ∈ tok, Impl.isUnquotedDelim c = false)
    (hhead : ∀ c t, tok = c :: t → c ≠ '"' ∧ c ≠ '\'' ∧ c ≠ '[' ∧ c ≠ '{')
    (hcls : Impl.classifyScalar pos tok = .ok v)
    (hstop : IsRenderStop rest) :
    Impl.parseValueFuel fuel pos (tok ++ rest) = .ok (v, rest, pos + tok.length) := by
  cases fuel with
  | zero => omega
  | succ f =>
    have htake := takeUnquotedToken_append pos tok rest htok hstop
    cases tok with
    | nil => cases hcls
    | cons c t =>
      obtain ⟨h1, h2, h3, h4⟩ := hhead c t rfl
      have hfall : Impl.parseValueFuel (f + 1) pos (c :: (t ++ rest)) =
          let r := Impl.takeUnquotedTokenChars pos (c :: (t ++ rest))
          match Impl.classifyScalar pos r.1 with
          | .error e => .error e
          | .ok val => .ok (val, r.2.1, r.2.2) :=
        Impl.parseValueFuel.eq_8 pos _ f (fun _ h => h1 (List.cons.inj h).1)
          (fun _ h => h1 (List.cons.inj h).1) (fun _ h => h2 (List.cons.inj h).1)
          (fun _ h => h2 (List.cons.inj h).1) (fun _ h => h3 (List.cons.inj h).1)
          (fun _ h => h4 (List.cons.inj h).1)
      rw [List.cons_append, hfall, ← List.cons_append, htake]
      dsimp only
      rw [hcls]

private theorem parseDateTime_of_date (pos : Nat) (d : Std.Time.PlainDate) (rest : List Char)
    (hd : WellFormedDate d) :
    Impl.classifyScalar pos (Impl.renderDateChars d ++ rest) =
      match rest with
      | [] => .ok (.localDate d)
      | sep :: timeCs =>
        if sep == 'T' || sep == 't' || sep == ' ' then
          match Impl.parseTimePart pos timeCs with
          | .error e => .error e
          | .ok (tm, []) => .ok (.localDateTime (Std.Time.PlainDateTime.mk d tm))
          | .ok (tm, offCs) =>
            match Impl.parseOffsetPart pos offCs with
            | .error e => .error e
            | .ok off => .ok (.offsetDateTime { dateTime := Std.Time.PlainDateTime.mk d tm, offset := off })
        else .error (Impl.mkErr .parseError pos) := by
  obtain ⟨hpref, hdate⟩ := parseDatePart_renderDate pos d hd rest
  unfold Impl.classifyScalar
  split
  · next h => simp [Impl.renderDateChars, Impl.pad4Chars] at h
  · next h => simp [Impl.renderDateChars, Impl.pad4Chars] at h
  · next h => simp [Impl.renderDateChars, Impl.pad4Chars] at h
  · simp only [Impl.parseDateTimeChars, hpref, hdate, ↓reduceIte]
    cases rest with
    | nil => rfl
    | cons sep timeCs =>
      cases hsep : (sep == 'T' || sep == 't' || sep == ' ') with
      | false => simp [hsep]
      | true =>
        simp only [hsep, ↓reduceIte]
        cases Impl.parseTimePart pos timeCs with
        | error _ => rfl
        | ok p =>
          rcases p with ⟨tm, offCs⟩
          cases offCs with
          | nil => rfl
          | cons _ _ =>
            dsimp only
            cases Impl.parseOffsetPart pos _ <;> rfl

private theorem skipTriviaNewlines_head {pos : Nat} {c : Char} {t : List Char}
    (hws : Impl.isHorizWs c = false) (hn : c ≠ '\n') (hr : c ≠ '\r') (hh : c ≠ '#') :
    Impl.skipTriviaNewlines pos (c :: t) = (c :: t, pos) := by
  rw [Impl.skipTriviaNewlines, Impl.skipTriviaNewlinesAux.eq_4 false pos c t (fun h => hn h) (fun _ h _ => hr h)]
  simp [hws, hh]

private theorem bool_not_delim (b : Bool) : ∀ c ∈ Impl.renderValueChars (.bool b), Impl.isUnquotedDelim c = false := by
  cases b <;> decide

private theorem parseValueFuel_render : ∀ (v : TomlValue) (_wf : WellFormedValue v)
      (fuel pos : Nat) (rest : List Char),
      (Impl.renderValueChars v).length ≤ fuel → IsRenderStop rest →
      Impl.parseValueFuel fuel pos (Impl.renderValueChars v ++ rest) =
        .ok (v, rest, pos + (Impl.renderValueChars v).length)
    | .string s, _, fuel, pos, rest, hfuel, hstop => by
      cases fuel with
      | zero => simp [Impl.renderValueChars] at hfuel
      | succ f =>
        have hnq : rest.head? ≠ some '"' := by
          cases rest with
          | nil => intro h; cases h
          | cons rc rt => simp [(isUnquotedDelim_of_stop hstop rc rt rfl).2]
        have hne := escapeBasicChars_head_ne_quote s.toList rest hnq
        simp only [Impl.renderValueChars, List.cons_append, List.append_assoc, List.nil_append]
        have hstep : Impl.parseValueFuel (f + 1) pos ('"' :: (Impl.escapeBasicChars s.toList ++ '"' :: rest)) =
            match Impl.parseBasicStringBody (pos + 1) (Impl.escapeBasicChars s.toList ++ '"' :: rest) with
            | .error e => .error e
            | .ok (str, after, p) => .ok (.string str, after, p) :=
          Impl.parseValueFuel.eq_3 pos f _ (fun tail h => hne tail h)
        rw [hstep, parseBasicStringBody_escape (pos + 1) s rest]
        simp only [List.length_cons, List.length_append, List.length_nil]
        rw [show pos + 1 + (Impl.escapeBasicChars s.toList).length + 1 =
          pos + ((Impl.escapeBasicChars s.toList).length + 1 + 1) by omega]
    | .int n, _, fuel, pos, rest, hfuel, hstop =>
      have hp := parseInt64_renderInt pos n
      parseScalarValue_unquoted fuel pos _ rest (.int n) (Nat.lt_of_lt_of_le hp.1 hfuel) hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hstop
    | .float f, _, fuel, pos, rest, hfuel, hstop =>
      have hp := parseFloat_renderFloat pos f
      parseScalarValue_unquoted fuel pos _ rest (.float f) (Nat.lt_of_lt_of_le hp.1 hfuel) hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hstop
    | .bool b, _, fuel, pos, rest, hfuel, hstop =>
      parseScalarValue_unquoted fuel pos _ rest (.bool b)
        (by cases b <;> simp [Impl.renderValueChars] at hfuel <;> omega)
        (bool_not_delim b)
        (fun _ _ h => by cases b <;> cases h <;> decide)
        (by cases b <;> rfl) hstop
    | .localDate d, hd, fuel, pos, rest, hfuel, hstop =>
      have hcls := by simpa using parseDateTime_of_date pos d [] hd
      parseScalarValue_unquoted fuel pos (Impl.renderDateChars d) rest (.localDate d)
        (by simp [Impl.renderValueChars, Impl.renderDateChars, Impl.pad4Chars] at hfuel; omega)
        (renderDateChars_props d).2
        (fun _ _ h => by
          rw [Impl.renderDateChars, Impl.pad4Chars] at h
          have hc := (List.cons.inj h).1
          rw [← hc]
          have htn := digitChar_toNat (show d.year.toNat / 1000 % 10 < 10 by omega)
          exact not_open_of_range (Or.inl (by omega)))
        hcls hstop
    | .localDateTime dt, ⟨hd, ht⟩, fuel, pos, rest, hfuel, hstop => by
      have hcls := parseDateTime_of_date pos dt.date ('T' :: Impl.renderTimeChars dt.time) hd
      have htm := (parseTimePart_renderTime pos dt.time ht [] (fun _ _ h => by cases h)).2
      rw [List.append_nil] at htm
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, htm] at hcls
      exact parseScalarValue_unquoted fuel pos _ rest (.localDateTime dt)
        (by simp [Impl.renderValueChars, Impl.renderDateChars, Impl.pad4Chars] at hfuel; omega)
        (fun c hc => by
          rcases List.mem_append.mp hc with h1 | h2
          · exact (renderDateChars_props dt.date).2 c h1
          · rcases List.mem_cons.mp h2 with rfl | h3; decide; exact (renderTimeChars_props dt.time).2 c h3)
        (fun _ _ h => by
          rw [Impl.renderValueChars, Impl.renderDateChars, Impl.pad4Chars] at h
          have hc := (List.cons.inj h).1
          rw [← hc]
          have htn := digitChar_toNat (show dt.date.year.toNat / 1000 % 10 < 10 by omega)
          exact not_open_of_range (Or.inl (by omega)))
        hcls hstop
    | .offsetDateTime dt, ⟨hd, ht, ho⟩, fuel, pos, rest, hfuel, hstop => by
      have hop := renderOffsetChars_props dt.offset
      have hcls := parseDateTime_of_date pos dt.dateTime.date
        ('T' :: (Impl.renderTimeChars dt.dateTime.time ++ Impl.renderOffsetChars dt.offset)) hd
      have htm := (parseTimePart_renderTime pos dt.dateTime.time ht (Impl.renderOffsetChars dt.offset) hop.2.2.2).2
      have hoff := parseOffsetPart_renderOffset pos dt.offset ho
      rcases List.exists_cons_of_ne_nil hop.2.2.1 with ⟨oc, ot, hoc⟩
      rw [hoc] at htm hoff hcls
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, htm, hoff] at hcls
      rw [← hoc] at hcls
      have hcls' : Impl.classifyScalar pos (Impl.renderValueChars (TomlValue.offsetDateTime dt)) =
          .ok (.offsetDateTime dt) := by
        simpa [Impl.renderValueChars, List.append_assoc] using hcls
      exact parseScalarValue_unquoted fuel pos _ rest (.offsetDateTime dt)
        (by simp [Impl.renderValueChars, Impl.renderDateChars, Impl.pad4Chars] at hfuel; omega)
        (fun c hc => by
          simp only [Impl.renderValueChars, List.mem_append, List.mem_cons] at hc
          rcases hc with (h | rfl | h) | h
          · exact (renderDateChars_props dt.dateTime.date).2 c h
          · decide
          · exact (renderTimeChars_props dt.dateTime.time).2 c h
          · exact hop.2.1 c h)
        (fun _ _ h => by
          rw [Impl.renderValueChars, Impl.renderDateChars, Impl.pad4Chars] at h
          have hc := (List.cons.inj h).1
          rw [← hc]
          have htn := digitChar_toNat (show dt.dateTime.date.year.toNat / 1000 % 10 < 10 by omega)
          exact not_open_of_range (Or.inl (by omega)))
        hcls' hstop
    | .localTime t, ht, fuel, pos, rest, hfuel, hstop => by
      have ⟨hpref, htm⟩ := parseTimePart_renderTime pos t ht [] (fun _ _ h => by cases h)
      rw [List.append_nil] at hpref htm
      have htn := digitChar_toNat (show t.hour.val.toNat / 10 % 10 < 10 by omega)
      have hnd : Impl.hasDatePrefix (Impl.renderTimeChars t) = false := by
        simp only [Impl.renderTimeChars, Impl.pad2Chars, List.cons_append, List.nil_append, Impl.hasDatePrefix]
        split
        · next heq => rw [← (List.cons.inj (List.cons.inj (List.cons.inj heq).2).2).1]; simp [Impl.isAsciiDigit]
        · rfl
      have hne0 : Impl.renderTimeChars t ≠ [] := by intro h; cases h
      have hnt : Impl.renderTimeChars t ≠ ['t', 'r', 'u', 'e'] := fun h =>
        char_ne_of_toNat (by rw [htn]; change _ ≠ 0x74; omega) (List.cons.inj h).1
      have hnf : Impl.renderTimeChars t ≠ ['f', 'a', 'l', 's', 'e'] := fun h =>
        char_ne_of_toNat (by rw [htn]; change _ ≠ 0x66; omega) (List.cons.inj h).1
      have hcls : Impl.classifyScalar pos (Impl.renderTimeChars t) = .ok (.localTime t) := by
        rw [Impl.classifyScalar.eq_4 pos _ hne0 hnt hnf]
        simp only [Impl.parseDateTimeChars, hnd, hpref, htm, Bool.false_eq_true, ↓reduceIte]
      exact parseScalarValue_unquoted fuel pos _ rest (.localTime t)
        (by simp [Impl.renderValueChars, Impl.renderTimeChars, Impl.pad2Chars] at hfuel; omega)
        (renderTimeChars_props t).2
        (fun _ _ h => by
          rw [Impl.renderValueChars, Impl.renderTimeChars, Impl.pad2Chars] at h
          have hc := (List.cons.inj h).1
          rw [← hc]
          exact not_open_of_range (Or.inl (by omega)))
        hcls hstop
    | .array items, hwf, fuel, pos, rest, hfuel, _ => by
      cases fuel with
      | zero => simp [Impl.renderValueChars] at hfuel
      | succ f =>
        simp only [Impl.renderValueChars, List.cons_append, List.append_assoc,
          Impl.parseValueFuel]
        have h := parseArrayFuel_render items.toList hwf f (pos + 1) [] rest
          (by simp [Impl.renderValueChars] at hfuel; omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    | .table entries, ⟨hdist, hwf⟩, fuel, pos, rest, hfuel, _ => by
      cases fuel with
      | zero => dsimp only [Impl.renderValueChars] at hfuel; split at hfuel <;> simp at hfuel
      | succ f =>
        cases hlist : entries.toList with
        | nil =>
          have hempty : entries = #[] := by cases entries; simp at hlist; subst hlist; rfl
          subst hempty
          rfl
        | cons kv more =>
          have hne : (Impl.renderValueChars.renderInlineEntriesChars (kv :: more)).isEmpty = false :=
            List.isEmpty_eq_false_iff.mpr renderInlineEntriesChars_ne_nil
          obtain ⟨kc, kt, hkc, hkws, _, _, _, _, hknb⟩ := renderKeyChars_head kv.1
          have hhd : ∃ t, Impl.renderValueChars.renderInlineEntriesChars (kv :: more) ++ ' ' :: '}' :: rest = kc :: t := by
            cases more <;> simp [Impl.renderValueChars.renderInlineEntriesChars, hkc]
          obtain ⟨tail, hhdEq⟩ := hhd
          simp only [Impl.renderValueChars, hlist, hne, Bool.false_eq_true, ↓reduceIte,
            List.cons_append, List.append_assoc, List.nil_append, Impl.parseValueFuel,
            Impl.skipHorizWs, Impl.isHorizWs, beq_self_eq_true, Bool.true_or]
          have hsk : Impl.skipHorizWs (pos + 1 + 1) (Impl.renderValueChars.renderInlineEntriesChars (kv :: more) ++ ' ' :: '}' :: rest) =
              (kc :: tail, pos + 1 + 1) := by
            rw [hhdEq]; simp [Impl.skipHorizWs, hkws]
          rw [hsk]
          split
          · next heq => cases heq; exact absurd rfl hknb
          · next heq =>
            cases heq
            rw [← hhdEq]
            rw [hlist] at hdist hwf
            have hlen : (Impl.renderValueChars.renderInlineEntriesChars (kv :: more)).length ≤ f := by
              simp only [Impl.renderValueChars, hlist, hne, Bool.false_eq_true, ↓reduceIte,
                List.length_cons, List.length_append] at hfuel
              omega
            rw [parseInlineTableFuel_render (kv :: more) hdist hwf f (pos + 1 + 1) [] rest
              (by simp) hlen (by simp)]
            have hent : (kv :: more).toArray = entries := by rw [← hlist, Array.toArray_toList]
            simp only [hent, Impl.nodeToTomlValue.entriesToTomlList, List.nil_append]
            congr 1; congr 1; simp [List.length_cons, List.length_append, List.length_nil]; omega
termination_by _ _ fuel _ _ _ _ => fuel

where
  parseArrayFuel_render : ∀ (vs : List TomlValue) (_hwf : WellFormedValue.values vs)
      (fuel pos : Nat) (revAcc : List TomlValue) (rest : List Char),
      (Impl.renderValueChars.renderArrayItemsChars vs).length < fuel →
      Impl.parseValueFuel.parseArrayFuel fuel pos (Impl.renderValueChars.renderArrayItemsChars vs ++ ']' :: rest) revAcc =
        .ok (.array (revAcc.reverse ++ vs).toArray, rest, pos + (Impl.renderValueChars.renderArrayItemsChars vs).length + 1)
    | [], _, fuel, pos, revAcc, rest, hfuel => by
      cases fuel with
      | zero => omega
      | succ _ => simp [Impl.renderValueChars.renderArrayItemsChars, Impl.parseValueFuel.parseArrayFuel, Impl.skipTriviaNewlines,
          Impl.skipTriviaNewlinesAux, Impl.isHorizWs]
    | [v], ⟨hv, _⟩, fuel, pos, revAcc, rest, hfuel => by
      cases fuel with
      | zero => omega
      | succ f =>
        obtain ⟨c, t, hct, hws, hn, hr, hh, hnb⟩ := renderValueChars_head_ne_trivia v
        simp only [Impl.renderValueChars.renderArrayItemsChars] at hfuel ⊢
        have hstep : Impl.parseValueFuel.parseArrayFuel (f + 1) pos (Impl.renderValueChars v ++ ']' :: rest) revAcc =
            match Impl.parseValueFuel f pos (Impl.renderValueChars v ++ ']' :: rest) with
            | .error e => .error e
            | .ok (val, r1, p2) =>
              match Impl.skipTriviaNewlines p2 r1 with
              | (',' :: afterComma, p3) => Impl.parseValueFuel.parseArrayFuel f (p3 + 1) afterComma (val :: revAcc)
              | (']' :: afterClose, p3) => .ok (.array (val :: revAcc).reverse.toArray, afterClose, p3 + 1)
              | (_, p3) => .error (Impl.mkErr .parseError p3) := by
          rw [Impl.parseValueFuel.parseArrayFuel, hct, List.cons_append, skipTriviaNewlines_head hws hn hr hh]
          split
          · next heq => exact absurd (List.cons.inj (Prod.mk.inj heq).1).1 hnb
          · next heq => exact absurd (Prod.mk.inj heq).1 (by intro h; cases h)
          · next heq => rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
        rw [hstep, parseValueFuel_render v hv f pos (']' :: rest) (by omega) trivial]
        simp [Impl.skipTriviaNewlines, Impl.skipTriviaNewlinesAux, Impl.isHorizWs, Nat.add_assoc]
    | v :: v2 :: vs, ⟨hv, hrestWf⟩, fuel, pos, revAcc, rest, hfuel => by
      cases fuel with
      | zero => omega
      | succ f =>
        obtain ⟨c, t, hct, hws, hn, hr, hh, hnb⟩ := renderValueChars_head_ne_trivia v
        simp only [Impl.renderValueChars.renderArrayItemsChars, List.append_assoc, List.length_append,
          List.length_cons] at hfuel ⊢
        let afterV := ',' :: ' ' :: (Impl.renderValueChars.renderArrayItemsChars (v2 :: vs) ++ ']' :: rest)
        have hstep : Impl.parseValueFuel.parseArrayFuel (f + 1) pos (Impl.renderValueChars v ++ afterV) revAcc =
            match Impl.parseValueFuel f pos (Impl.renderValueChars v ++ afterV) with
            | .error e => .error e
            | .ok (val, r1, p2) =>
              match Impl.skipTriviaNewlines p2 r1 with
              | (',' :: afterComma, p3) => Impl.parseValueFuel.parseArrayFuel f (p3 + 1) afterComma (val :: revAcc)
              | (']' :: afterClose, p3) => .ok (.array (val :: revAcc).reverse.toArray, afterClose, p3 + 1)
              | (_, p3) => .error (Impl.mkErr .parseError p3) := by
          rw [Impl.parseValueFuel.parseArrayFuel, hct, List.cons_append, skipTriviaNewlines_head hws hn hr hh]
          split
          · next heq => exact absurd (List.cons.inj (Prod.mk.inj heq).1).1 hnb
          · next heq => exact absurd (Prod.mk.inj heq).1 (by intro h; cases h)
          · next heq => rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
        change Impl.parseValueFuel.parseArrayFuel (f + 1) pos (Impl.renderValueChars v ++ afterV) revAcc = _
        rw [hstep, parseValueFuel_render v hv f pos afterV (by omega) trivial]
        dsimp only
        rw [show Impl.skipTriviaNewlines (pos + (Impl.renderValueChars v).length) afterV =
            (afterV, pos + (Impl.renderValueChars v).length) by
          simp [afterV, Impl.skipTriviaNewlines, Impl.skipTriviaNewlinesAux, Impl.isHorizWs]]
        have hskipSp : Impl.parseValueFuel.parseArrayFuel f (pos + (Impl.renderValueChars v).length + 1)
            (' ' :: (Impl.renderValueChars.renderArrayItemsChars (v2 :: vs) ++ ']' :: rest)) (v :: revAcc) =
            Impl.parseValueFuel.parseArrayFuel f (pos + (Impl.renderValueChars v).length + 1 + 1)
            (Impl.renderValueChars.renderArrayItemsChars (v2 :: vs) ++ ']' :: rest) (v :: revAcc) := by
          cases f with
          | zero => omega
          | succ _ => simp [Impl.parseValueFuel.parseArrayFuel, Impl.skipTriviaNewlines, Impl.skipTriviaNewlinesAux, Impl.isHorizWs]
        change Impl.parseValueFuel.parseArrayFuel f (pos + (Impl.renderValueChars v).length + 1)
          (' ' :: (Impl.renderValueChars.renderArrayItemsChars (v2 :: vs) ++ ']' :: rest)) (v :: revAcc) = _
        rw [hskipSp, parseArrayFuel_render (v2 :: vs) hrestWf f
          (pos + (Impl.renderValueChars v).length + 1 + 1) (v :: revAcc) rest (by omega)]
        simp [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  termination_by _ _ fuel _ _ _ _ => fuel

  parseInlineTableFuel_render : ∀ (kvs : List (String × TomlValue))
      (_hdist : DistinctKeys kvs) (_hwf : WellFormedValue.entries kvs)
      (fuel pos : Nat) (acc : List (String × Impl.Node)) (rest : List Char),
      kvs ≠ [] →
      (Impl.renderValueChars.renderInlineEntriesChars kvs).length ≤ fuel →
      (∀ k ∈ kvs.map Prod.fst, k ∉ acc.map Prod.fst) →
      Impl.parseValueFuel.parseInlineTableFuel fuel pos (Impl.renderValueChars.renderInlineEntriesChars kvs ++ ' ' :: '}' :: rest) acc =
        .ok (.table (Impl.nodeToTomlValue.entriesToTomlList acc ++ kvs).toArray, rest,
          pos + (Impl.renderValueChars.renderInlineEntriesChars kvs).length + 2)
    | [], _, _, _, _, _, _, hne, _, _ => absurd rfl hne
    | [(k, v)], _, ⟨hv, _⟩, fuel, pos, acc, rest, _, hfuel, hfresh => by
      cases fuel with
      | zero => simp [Impl.renderValueChars.renderInlineEntriesChars] at hfuel
      | succ f =>
        obtain ⟨kc, kt, hkc, hkws, _⟩ := renderKeyChars_head k
        obtain ⟨vc, vt, hvc, hvws, _⟩ := renderValueChars_head_ne_trivia v
        have hfk : k ∉ acc.map Prod.fst := hfresh k (by simp)
        simp only [Impl.renderValueChars.renderInlineEntriesChars, List.append_assoc, List.cons_append, List.length_append,
          List.length_cons] at hfuel ⊢
        rw [Impl.parseValueFuel.parseInlineTableFuel]
        have hskK : Impl.skipHorizWs pos (Impl.renderKeyChars k ++ ' ' :: '=' :: ' ' :: (Impl.renderValueChars v ++ ' ' :: '}' :: rest)) =
            (Impl.renderKeyChars k ++ ' ' :: '=' :: ' ' :: (Impl.renderValueChars v ++ ' ' :: '}' :: rest), pos) := by
          rw [hkc, List.cons_append]; simp [Impl.skipHorizWs, hkws]
        have hskV : Impl.skipHorizWs (pos + (Impl.renderKeyChars k).length + 1 + 1 + 1)
            (Impl.renderValueChars v ++ ' ' :: '}' :: rest) =
            (Impl.renderValueChars v ++ ' ' :: '}' :: rest,
              pos + (Impl.renderKeyChars k).length + 1 + 1 + 1) := by
          rw [hvc, List.cons_append]; simp [Impl.skipHorizWs, hvws]
        have hskEq : Impl.skipHorizWs (pos + (Impl.renderKeyChars k).length + 1)
            ('=' :: ' ' :: (Impl.renderValueChars v ++ ' ' :: '}' :: rest)) =
            ('=' :: ' ' :: (Impl.renderValueChars v ++ ' ' :: '}' :: rest), pos + (Impl.renderKeyChars k).length + 1) := rfl
        have hskSp : Impl.skipHorizWs (pos + (Impl.renderKeyChars k).length + 1 + 1)
            (' ' :: (Impl.renderValueChars v ++ ' ' :: '}' :: rest)) =
            (Impl.renderValueChars v ++ ' ' :: '}' :: rest, pos + (Impl.renderKeyChars k).length + 1 + 1 + 1) := hskV
        have hskEnd : Impl.skipHorizWs (pos + (Impl.renderKeyChars k).length + 1 + 1 + 1 + (Impl.renderValueChars v).length)
            (' ' :: '}' :: rest) =
            ('}' :: rest, pos + (Impl.renderKeyChars k).length + 1 + 1 + 1 + (Impl.renderValueChars v).length + 1) := rfl
        dsimp only
        rw [hskK, parseDottedKey_renderKey]
        simp only [hskEq, hskSp]
        rw [parseValueFuel_render v hv f _ (' ' :: '}' :: rest) (by omega) trivial]
        simp only [Impl.insertDottedEntries, assocLookupNode_none hfk, assocSetNode_of_not_mem hfk,
          hskEnd, entriesToTomlList_append, Impl.nodeToTomlValue.entriesToTomlList, nodeToTomlValue_inline v]
        congr 1; congr 1; congr 1; omega
    | (k, v) :: kv2 :: more, hdist, ⟨hv, hrestWf⟩, fuel, pos, acc, rest, _, hfuel, hfresh => by
      cases fuel with
      | zero => simp [Impl.renderValueChars.renderInlineEntriesChars] at hfuel
      | succ f =>
        obtain ⟨kc, kt, hkc, hkws, _⟩ := renderKeyChars_head k
        obtain ⟨vc, vt, hvc, hvws, _⟩ := renderValueChars_head_ne_trivia v
        obtain ⟨kc2, kt2, hkc2, hkws2, _, _, _, _, hknb2⟩ := renderKeyChars_head kv2.1
        have hfk : k ∉ acc.map Prod.fst := hfresh k (by simp)
        simp only [DistinctKeys, List.map_cons, List.nodup_cons] at hdist
        simp only [Impl.renderValueChars.renderInlineEntriesChars, List.append_assoc, List.cons_append, List.length_append,
          List.length_cons] at hfuel ⊢
        rw [Impl.parseValueFuel.parseInlineTableFuel]
        let tailAll := ',' :: ' ' :: (Impl.renderValueChars.renderInlineEntriesChars (kv2 :: more) ++ ' ' :: '}' :: rest)
        have hskK : Impl.skipHorizWs pos (Impl.renderKeyChars k ++ ' ' :: '=' :: ' ' :: (Impl.renderValueChars v ++ tailAll)) =
            (Impl.renderKeyChars k ++ ' ' :: '=' :: ' ' :: (Impl.renderValueChars v ++ tailAll), pos) := by
          rw [hkc, List.cons_append]; simp [Impl.skipHorizWs, hkws]
        have hskV : Impl.skipHorizWs (pos + (Impl.renderKeyChars k).length + 1 + 1 + 1)
            (Impl.renderValueChars v ++ tailAll) =
            (Impl.renderValueChars v ++ tailAll, pos + (Impl.renderKeyChars k).length + 1 + 1 + 1) := by
          rw [hvc, List.cons_append]; simp [Impl.skipHorizWs, hvws]
        have hhd2 : ∃ tail2, Impl.renderValueChars.renderInlineEntriesChars (kv2 :: more) ++ ' ' :: '}' :: rest = kc2 :: tail2 := by
          cases more <;> simp [Impl.renderValueChars.renderInlineEntriesChars, hkc2]
        obtain ⟨tail2, hhd2Eq⟩ := hhd2
        have hsk2 : Impl.skipHorizWs (pos + (Impl.renderKeyChars k).length + 1 + 1 + 1 + (Impl.renderValueChars v).length + 1 + 1)
            (Impl.renderValueChars.renderInlineEntriesChars (kv2 :: more) ++ ' ' :: '}' :: rest) =
            (kc2 :: tail2, pos + (Impl.renderKeyChars k).length + 1 + 1 + 1 + (Impl.renderValueChars v).length + 1 + 1) := by
          rw [hhd2Eq]; simp [Impl.skipHorizWs, hkws2]
        have hskEq : Impl.skipHorizWs (pos + (Impl.renderKeyChars k).length + 1)
            ('=' :: ' ' :: (Impl.renderValueChars v ++ tailAll)) =
            ('=' :: ' ' :: (Impl.renderValueChars v ++ tailAll), pos + (Impl.renderKeyChars k).length + 1) := rfl
        have hskSp : Impl.skipHorizWs (pos + (Impl.renderKeyChars k).length + 1 + 1)
            (' ' :: (Impl.renderValueChars v ++ tailAll)) =
            (Impl.renderValueChars v ++ tailAll, pos + (Impl.renderKeyChars k).length + 1 + 1 + 1) := hskV
        have hskCom : Impl.skipHorizWs (pos + (Impl.renderKeyChars k).length + 1 + 1 + 1 + (Impl.renderValueChars v).length)
            tailAll =
            (tailAll, pos + (Impl.renderKeyChars k).length + 1 + 1 + 1 + (Impl.renderValueChars v).length) := rfl
        have hskAfterCom : Impl.skipHorizWs (pos + (Impl.renderKeyChars k).length + 1 + 1 + 1 + (Impl.renderValueChars v).length + 1)
            (' ' :: (Impl.renderValueChars.renderInlineEntriesChars (kv2 :: more) ++ ' ' :: '}' :: rest)) =
            (kc2 :: tail2, pos + (Impl.renderKeyChars k).length + 1 + 1 + 1 + (Impl.renderValueChars v).length + 1 + 1) := hsk2
        dsimp only
        rw [hskK, parseDottedKey_renderKey]
        simp only [hskEq, hskSp]
        rw [parseValueFuel_render v hv f _ tailAll (by omega) trivial]
        simp only [Impl.insertDottedEntries, assocLookupNode_none hfk, assocSetNode_of_not_mem hfk,
          hskCom]
        dsimp only [tailAll]
        simp only [hskAfterCom]
        split
        · next heq => cases heq; exact absurd rfl hknb2
        · next heq =>
          cases heq
          rw [← hhd2Eq]
          have hfresh2 : ∀ k' ∈ (kv2 :: more).map Prod.fst,
              k' ∉ (acc ++ [(k, Impl.valueToInlineNode v)]).map Prod.fst := by
            intro k' hk' hmem
            simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hmem
            rcases hmem with ha | rfl
            · exact hfresh k' (List.mem_cons_of_mem _ hk') ha
            · exact hdist.1 hk'
          rw [parseInlineTableFuel_render (kv2 :: more) (List.nodup_cons.mpr hdist.2) hrestWf f
            (pos + (Impl.renderKeyChars k).length + 1 + 1 + 1 + (Impl.renderValueChars v).length + 1 + 1)
            (acc ++ [(k, Impl.valueToInlineNode v)]) rest (by simp) (by omega) hfresh2]
          simp only [entriesToTomlList_append, Impl.nodeToTomlValue.entriesToTomlList, nodeToTomlValue_inline v,
            List.append_assoc, List.cons_append, List.nil_append]
          congr 1; congr 1; congr 1; omega
  termination_by _ _ _ fuel _ _ _ _ _ _ => fuel

private theorem parseDocumentFuel_render (kvs : List (String × TomlValue))
    (hdist : DistinctKeys kvs) (hwf : WellFormedValue.entries kvs)
    (fuel pos : Nat) (root : List (String × Impl.Node))
    (hfuel : kvs.length ≤ fuel)
    (hfresh : ∀ k ∈ kvs.map Prod.fst, k ∉ root.map Prod.fst) :
    Impl.parseDocumentFuel fuel pos (Impl.renderDocChars kvs) [] root =
      .ok (root ++ kvs.map fun kv => (kv.1, Impl.valueToInlineNode kv.2)) := by
  induction kvs generalizing fuel pos root with
  | nil => cases fuel <;> simp [Impl.renderDocChars, Impl.parseDocumentFuel, Impl.skipTriviaNewlines, Impl.skipTriviaNewlinesAux]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      simp only [DistinctKeys, List.map_cons, List.nodup_cons] at hdist
      obtain ⟨hv, hrestWf⟩ := hwf
      obtain ⟨kc, kt, hkc, hkws, hkn, hkr, hkh, hklb, _⟩ := renderKeyChars_head k
      obtain ⟨vc, vt, hvc, hvws, _⟩ := renderValueChars_head_ne_trivia v
      have hfk : k ∉ root.map Prod.fst := hfresh k (by simp)
      simp only [Impl.renderDocChars, List.append_assoc, List.length_cons] at hfuel ⊢
      let line := Impl.renderKeyChars k ++ ' ' :: '=' :: ' ' :: (Impl.renderValueChars v ++ '\n' :: Impl.renderDocChars rest)
      have hskL : Impl.skipTriviaNewlines pos line = (line, pos) := by
        simp only [line, hkc, List.cons_append]
        exact skipTriviaNewlines_head hkws hkn hkr hkh
      have hstep : Impl.parseDocumentFuel (f + 1) pos line [] root =
          match Impl.parseDottedKey pos line with
          | .error e => .error e
          | .ok (relPath, r1, p1) =>
            match Impl.skipHorizWs p1 r1 with
            | ('=' :: r2, p2) =>
              let rp := Impl.skipHorizWs (p2 + 1) r2
              match Impl.parseValue rp.2 rp.1 with
              | .error e => .error e
              | .ok (val, r4, p4) =>
                match Impl.consumeStatementEnd p4 r4 with
                | .error e => .error e
                | .ok (nextCs, nextPos) =>
                  match Impl.insertAtActivePath pos root [] relPath (Impl.valueToInlineNode val) with
                  | .error e => .error e
                  | .ok nextRoot => Impl.parseDocumentFuel f nextPos nextCs [] nextRoot
            | (_, p2) => .error (Impl.mkErr .parseError p2) := by
        rw [Impl.parseDocumentFuel, hskL]
        simp only [line, hkc, List.cons_append]
        split
        · next heq => exact absurd (Prod.mk.inj heq).1 (by intro h; cases h)
        · next heq => exact absurd (List.cons.inj (Prod.mk.inj heq).1).1 hklb
        · next heq => exact absurd (List.cons.inj (Prod.mk.inj heq).1).1 hklb
        · next heq => rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
      have hskV : Impl.skipHorizWs (pos + (Impl.renderKeyChars k).length + 1 + 1 + 1)
          (Impl.renderValueChars v ++ '\n' :: Impl.renderDocChars rest) =
          (Impl.renderValueChars v ++ '\n' :: Impl.renderDocChars rest,
            pos + (Impl.renderKeyChars k).length + 1 + 1 + 1) := by
        rw [hvc, List.cons_append]; simp [Impl.skipHorizWs, hvws]
      have hpv : Impl.parseValue (pos + (Impl.renderKeyChars k).length + 1 + 1 + 1)
          (Impl.renderValueChars v ++ '\n' :: Impl.renderDocChars rest) =
          .ok (v, '\n' :: Impl.renderDocChars rest,
            pos + (Impl.renderKeyChars k).length + 1 + 1 + 1 + (Impl.renderValueChars v).length) :=
        parseValueFuel_render v hv _ _ ('\n' :: Impl.renderDocChars rest) (by simp; omega) trivial
      change Impl.parseDocumentFuel (f + 1) pos line [] root = _
      rw [hstep]
      dsimp only [line]
      rw [parseDottedKey_renderKey]
      have hcs : Impl.consumeStatementEnd (pos + (Impl.renderKeyChars k).length + 1 + 1 + 1 + (Impl.renderValueChars v).length)
          ('\n' :: Impl.renderDocChars rest) =
          .ok (Impl.renderDocChars rest, pos + (Impl.renderKeyChars k).length + 1 + 1 + 1 + (Impl.renderValueChars v).length + 1) := rfl
      simp only [Impl.skipHorizWs, Impl.isHorizWs, beq_self_eq_true, Bool.true_or, ↓reduceIte,
        show ('=' == ' ' || '=' == '\t') = false from rfl, Bool.false_eq_true,
        hskV, hpv, hcs,
        Impl.insertAtActivePath, Impl.insertDottedEntries, assocLookupNode_none hfk,
        assocSetNode_of_not_mem hfk]
      have hfresh2 : ∀ k' ∈ rest.map Prod.fst,
          k' ∉ (root ++ [(k, Impl.valueToInlineNode v)]).map Prod.fst := by
        intro k' hk' hmem
        simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with ha | rfl
        · exact hfresh k' (by simp [hk']) ha
        · exact hdist.1 hk'
      rw [ih hdist.2 hrestWf f _ (root ++ [(k, Impl.valueToInlineNode v)]) (by omega) hfresh2]
      simp [List.append_assoc]

private theorem renderDocChars_length_ge (kvs : List (String × TomlValue)) :
    kvs.length ≤ (Impl.renderDocChars kvs).length := by
  induction kvs with
  | nil => simp [Impl.renderDocChars]
  | cons _ _ ih => simp [Impl.renderDocChars]; omega

private theorem entriesToTomlList_map_inline (kvs : List (String × TomlValue)) :
    Impl.nodeToTomlValue.entriesToTomlList (kvs.map fun kv => (kv.1, Impl.valueToInlineNode kv.2)) = kvs := by
  induction kvs with
  | nil => rfl
  | cons kv _ ih => simp [Impl.nodeToTomlValue.entriesToTomlList, nodeToTomlValue_inline kv.2, ih]

/-- Parsing the canonical rendering of any well-formed `TomlTable` recovers it verbatim. -/
theorem parse_render {doc : TomlTable} (h : WellFormedTable doc) :
    parse (render doc) = .ok doc := by
  unfold parse render Impl.parse Impl.render
  dsimp only
  rw [String.toList_ofList, checkControl_safe 0 _ (renderDocChars_safe doc.toList)]
  rw [parseDocumentFuel_render doc.toList h.1 h.2 _ 0 [] (by have := renderDocChars_length_ge doc.toList; omega) (by simp)]
  simp [entriesToTomlList_map_inline]

/-- Looking up an empty path yields the table itself wrapped in `TomlValue.table`. -/
theorem getPath_nil (table : TomlTable) : getPath table [] = some (.table table) := rfl

/-- Looking up a single-segment path delegates directly to `getField`. -/
theorem getPath_singleton (table : TomlTable) (key : String) :
    getPath table [key] = getField table key := rfl

/-- Looking up a multi-segment path descends through nested tables via `getField`. -/
theorem getPath_cons (table : TomlTable) (key : String) (rest : List String) (hne : rest ≠ []) :
    getPath table (key :: rest) =
      match getField table key with
      | some (.table sub) => getPath sub rest
      | _ => none := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

private theorem getFieldList_of_mem_nodup {entries : List (String × TomlValue)} {key : String}
    {val : TomlValue} (hnodup : (entries.map Prod.fst).Nodup) (hmem : (key, val) ∈ entries) :
    Impl.getFieldList key entries = some val := by
  induction entries with
  | nil => cases hmem
  | cons kv rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp [Impl.getFieldList]
    · have hne : kv.1 ≠ key := fun heq => hnodup.1 (heq ▸ List.mem_map.mpr ⟨(key, val), htail, rfl⟩)
      simp [Impl.getFieldList, hne, ih hnodup.2 htail]

private theorem mem_of_getFieldList_some {entries : List (String × TomlValue)} {key : String}
    {val : TomlValue} (h : Impl.getFieldList key entries = some val) :
    (key, val) ∈ entries := by
  induction entries with
  | nil => cases h
  | cons kv rest ih =>
    unfold Impl.getFieldList at h
    by_cases heq : kv.1 = key
    · subst heq; simp at h; subst h; exact List.mem_cons_self
    · simp [heq] at h; exact List.mem_cons_of_mem _ (ih h)

/-- `getField` returns the first matching entry in `table.toList`, including when duplicate keys exist. -/
theorem getField_eq_lookup (table : TomlTable) (key : String) :
    getField table key = table.toList.lookup key := by
  rcases table with ⟨entries⟩
  induction entries with
  | nil => rfl
  | cons kv rest ih =>
    by_cases h : kv.1 = key
    · subst h; simp [getField, Impl.getField, Impl.getFieldList, List.lookup]
    · have h' : (key == kv.1) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simpa [getField, Impl.getField, Impl.getFieldList, List.lookup, h, h'] using ih

/-- On a table with distinct keys, `getField` uniquely characterizes membership in `table.toList`. -/
theorem getField_eq_some_iff {table : TomlTable} (h : DistinctKeys table.toList)
    (key : String) (val : TomlValue) :
    getField table key = some val ↔ (key, val) ∈ table.toList :=
  ⟨mem_of_getFieldList_some, getFieldList_of_mem_nodup h⟩

/-- Single-input witness that repeating `a` fails with `.duplicateKey` at offset 6. -/
theorem reject_duplicate_key : parse "a = 1\na = 2\n" = .error { kind := .duplicateKey, offset := 6 } :=
  rfl

/-- Single-input witness that reopening dotted-defined table `a` with `[a]` fails with `.redefinedTable` at offset 8. -/
theorem reject_redefined_table :
    parse "a.b = 1\n[a]\nc = 2\n" = .error { kind := .redefinedTable, offset := 8 } :=
  rfl

/-- Single-input witness that extending inline table `a` via `a.c` fails with `.immutableInlineTable` at offset 14. -/
theorem reject_immutable_inline_table :
    parse "a = { b = 1 }\na.c = 2\n" = .error { kind := .immutableInlineTable, offset := 14 } :=
  rfl

/-- Single-input witness that raw `U+0007` inside a basic string fails with `.invalidControl` at offset 5. -/
theorem reject_invalid_control :
    parse "a = \"\x07\"\n" = .error { kind := .invalidControl, offset := 5 } :=
  rfl

/-- Single-input witness that `9223372036854775808` (`Int64.maxValue + 1`) fails with `.numericOverflow` at offset 4. -/
theorem reject_numeric_overflow :
    parse "a = 9223372036854775808\n" = .error { kind := .numericOverflow, offset := 4 } :=
  rfl

end LeanSweProofs.Pure.Toml
