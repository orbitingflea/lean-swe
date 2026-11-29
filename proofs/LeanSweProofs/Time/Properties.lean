import LeanSwe.Time.Types
import LeanSwe.Time.Interface
import LeanSweProofs.Time.Model

/-!
# Direct Pure Properties for `LeanSwe.Time`

Direct algebraic, structural, and universally quantified negative-zero rejection
specifications proved against the pure operations in `LeanSwe.Time.Interface`
(`elapsedDuration`, `deadlineNanos`, `isMonoExpired`, `formatUtcDate`,
`formatUtcCompact`, `formatUtcIso8601`, `parseUtcDate`, `parseUtcIso8601`,
`timestampOfUtcDate`) without duplicating codec implementations or pinning literal
English error strings. Full proleptic Gregorian calendar/Hinnant round-trip proofs
(`utcIso8601_roundTrip`, `utcDate_roundTrip`, `utcDate_timestamp_roundTrip`) and
total parser error-invariant theorems (`parseUtcIso8601_err_nonEmpty`,
`parseUtcDate_err_nonEmpty`) live in `LeanSweProofs.Time.Proofs`.
-/

namespace LeanSwe.Time.Properties

open Std.Time
open LeanSwe.Time

private theorem toNanoseconds_ofNanoseconds (n : Nanosecond.Offset) :
    (Duration.ofNanoseconds n).toNanoseconds = n := by
  apply Std.Time.Internal.UnitVal.ext
  change (n.val.tdiv 1000000000) * 1000000000 + (n.val.tmod 1000000000) = n.val
  have h := Int.mul_tdiv_add_tmod n.val 1000000000
  omega

private theorem digitChar_bounds (n : Nat) :
    '0' ≤ Internal.digitChar n ∧ Internal.digitChar n ≤ '9' := by
  have hfin : ∀ k : Fin 10, ('0' ≤ Internal.digitChar k.val && Internal.digitChar k.val ≤ '9') = true := by
    decide
  have hm := hfin ⟨n % 10, Nat.mod_lt n (by decide)⟩
  simp only [Internal.digitChar, Nat.mod_mod, Bool.and_eq_true, decide_eq_true_eq] at hm
  exact hm

private theorem digitChar_ne_dash (n : Nat) : (Internal.digitChar n != '-') = true := by
  have hfin : ∀ k : Fin 10, (Internal.digitChar k.val != '-') = true := by decide
  have hm := hfin ⟨n % 10, Nat.mod_lt n (by decide)⟩
  simp only [Internal.digitChar, Nat.mod_mod] at hm ⊢
  exact hm

private theorem digitChar_ne_colon (n : Nat) : (Internal.digitChar n != ':') = true := by
  have hfin : ∀ k : Fin 10, (Internal.digitChar k.val != ':') = true := by decide
  have hm := hfin ⟨n % 10, Nat.mod_lt n (by decide)⟩
  simp only [Internal.digitChar, Nat.mod_mod] at hm ⊢
  exact hm

/-! ### `elapsedDuration` -/

/-- When `startMono ≤ stopMono`, `elapsedDuration` has exact nanosecond value `stopMono - startMono`. -/
theorem elapsedDuration_toNanoseconds_of_le {startMono stopMono : Nat} (h : startMono ≤ stopMono) :
    (LeanSwe.Time.elapsedDuration startMono stopMono).toNanoseconds.val =
      Int.ofNat (stopMono - startMono) := by
  change (Internal.elapsedDuration startMono stopMono).toNanoseconds.val = _
  simp only [Internal.elapsedDuration, h, ↓reduceIte]
  exact congrArg Std.Time.Internal.UnitVal.val
    (toNanoseconds_ofNanoseconds (Nanosecond.Offset.ofNat (stopMono - startMono)))

/-- When `stopMono < startMono`, `elapsedDuration` clamps to `0`. -/
theorem elapsedDuration_eq_zero_of_lt {startMono stopMono : Nat} (h : stopMono < startMono) :
    LeanSwe.Time.elapsedDuration startMono stopMono = 0 := by
  change Internal.elapsedDuration startMono stopMono = 0
  have hnot : ¬ startMono ≤ stopMono := Nat.not_le.mpr h
  simp [Internal.elapsedDuration, hnot]

/-- Measuring identical monotonic readings produces `0`. -/
theorem elapsedDuration_self (t : Nat) :
    LeanSwe.Time.elapsedDuration t t = 0 := by
  change Internal.elapsedDuration t t = 0
  simp only [Internal.elapsedDuration, Nat.le_refl, ↓reduceIte, Nat.sub_self]
  decide

/-- `elapsedDuration` is always non-negative in nanoseconds. -/
theorem elapsedDuration_nonneg (startMono stopMono : Nat) :
    0 ≤ (LeanSwe.Time.elapsedDuration startMono stopMono).toNanoseconds.val := by
  by_cases h : startMono ≤ stopMono
  · rw [elapsedDuration_toNanoseconds_of_le h]
    exact Int.natCast_nonneg _
  · rw [elapsedDuration_eq_zero_of_lt (Nat.lt_of_not_ge h)]
    decide

/-! ### `deadlineNanos` -/

/-- For non-negative `limit`, `deadlineNanos` adds `limit.toNanoseconds.val.toNat` to `startMono`. -/
theorem deadlineNanos_of_nonneg (startMono : Nat) {limit : Duration}
    (h : 0 ≤ limit.toNanoseconds.val) :
    LeanSwe.Time.deadlineNanos startMono limit = startMono + limit.toNanoseconds.val.toNat := by
  change Internal.deadlineNanos startMono limit = _
  simp [Internal.deadlineNanos, h]

/-- For negative `limit`, `deadlineNanos` clamps at `startMono`. -/
theorem deadlineNanos_of_neg (startMono : Nat) {limit : Duration}
    (h : limit.toNanoseconds.val < 0) :
    LeanSwe.Time.deadlineNanos startMono limit = startMono := by
  change Internal.deadlineNanos startMono limit = _
  have hnot : ¬ limit.toNanoseconds.val ≥ 0 := by omega
  simp [Internal.deadlineNanos, hnot]

/-- `deadlineNanos` never returns a value earlier than `startMono`. -/
theorem le_deadlineNanos (startMono : Nat) (limit : Duration) :
    startMono ≤ LeanSwe.Time.deadlineNanos startMono limit := by
  by_cases h : 0 ≤ limit.toNanoseconds.val
  · rw [deadlineNanos_of_nonneg startMono h]
    exact Nat.le_add_right _ _
  · rw [deadlineNanos_of_neg startMono (by omega)]
    exact Nat.le_refl _

/-! ### `isMonoExpired` -/

/-- `isMonoExpired nowMono deadlineMono` decides `deadlineMono ≤ nowMono`. -/
theorem isMonoExpired_eq_decide (nowMono deadlineMono : Nat) :
    LeanSwe.Time.isMonoExpired nowMono deadlineMono = decide (deadlineMono ≤ nowMono) :=
  rfl

/-- `isMonoExpired nowMono deadlineMono = true` iff `deadlineMono ≤ nowMono`. -/
theorem isMonoExpired_eq_true_iff (nowMono deadlineMono : Nat) :
    LeanSwe.Time.isMonoExpired nowMono deadlineMono = true ↔ deadlineMono ≤ nowMono := by
  rw [isMonoExpired_eq_decide]
  exact Iff.of_eq decide_eq_true_eq

/-! ### `timestampOfUtcDate` -/

/-- `timestampOfUtcDate d` is UTC midnight `d.toEpochDay.val * 86_400_000_000_000` ns. -/
theorem timestampOfUtcDate_toNanoseconds (d : PlainDate) :
    (LeanSwe.Time.timestampOfUtcDate d).toNanosecondsSinceUnixEpoch.val =
      d.toEpochDay.val * 86400000000000 :=
  congrArg Std.Time.Internal.UnitVal.val
    (toNanoseconds_ofNanoseconds (Nanosecond.Offset.ofInt (d.toEpochDay.val * 86400000000000)))

/-! ### `formatUtcDate`, `formatUtcCompact`, and `formatUtcIso8601` structure -/

/-- For years `0000..9999`, `formatUtcDate d` is 10 characters `YYYY-MM-DD` with `'-'` at indices 4 and 7
    and ASCII digits at all other 8 indices. -/
theorem formatUtcDate_structure (d : PlainDate)
    (h : 0 ≤ d.year.toInt ∧ d.year.toInt ≤ 9999) :
    (LeanSwe.Time.formatUtcDate d).length = 10 ∧
    (LeanSwe.Time.formatUtcDate d).toList[4]? = some '-' ∧
    (LeanSwe.Time.formatUtcDate d).toList[7]? = some '-' ∧
    ∀ i (hi : i < (LeanSwe.Time.formatUtcDate d).toList.length), i ≠ 4 → i ≠ 7 →
      '0' ≤ (LeanSwe.Time.formatUtcDate d).toList[i] ∧
      (LeanSwe.Time.formatUtcDate d).toList[i] ≤ '9' := by
  have hlist : (LeanSwe.Time.formatUtcDate d).toList =
      Internal.fourDigitsChars d.year.toInt.toNat ++
      '-' :: Internal.twoDigitsChars d.month.val.toNat ++
      '-' :: Internal.twoDigitsChars d.day.val.toNat := by
    change (String.ofList (Internal.formatUtcDateChars d)).toList = _
    rw [String.toList_ofList]
    simp [Internal.formatUtcDateChars, Internal.formatYearChars, h.1, h.2]
  rw [← String.length_toList, hlist]
  refine ⟨by simp [Internal.fourDigitsChars, Internal.twoDigitsChars],
    by simp [Internal.fourDigitsChars, Internal.twoDigitsChars],
    by simp [Internal.fourDigitsChars, Internal.twoDigitsChars], ?_⟩
  intro i hi h4 h7
  simp only [Internal.fourDigitsChars, Internal.twoDigitsChars, List.cons_append, List.nil_append] at hi ⊢
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 8, _ | 9, _ => exact digitChar_bounds _
  | 4, _ => exact absurd rfl h4
  | 7, _ => exact absurd rfl h7

/-- For timestamps whose UTC date lies in years `0000..9999`, `formatUtcCompact ts` is 16 characters
    `YYYYMMDDTHHMMSSZ` with `'T'` at index 8, `'Z'` at index 15, and ASCII digits at all other 14 indices. -/
theorem formatUtcCompact_structure (ts : Timestamp)
    (h : 0 ≤ (LeanSwe.Time.utcDateOfTimestamp ts).year.toInt ∧
      (LeanSwe.Time.utcDateOfTimestamp ts).year.toInt ≤ 9999) :
    (LeanSwe.Time.formatUtcCompact ts).length = 16 ∧
    (LeanSwe.Time.formatUtcCompact ts).toList[8]? = some 'T' ∧
    (LeanSwe.Time.formatUtcCompact ts).toList[15]? = some 'Z' ∧
    ∀ i (hi : i < (LeanSwe.Time.formatUtcCompact ts).toList.length), i ≠ 8 → i ≠ 15 →
      '0' ≤ (LeanSwe.Time.formatUtcCompact ts).toList[i] ∧
      (LeanSwe.Time.formatUtcCompact ts).toList[i] ≤ '9' := by
  change 0 ≤ (Internal.utcSplitTimestamp ts).1.year.toInt ∧
    (Internal.utcSplitTimestamp ts).1.year.toInt ≤ 9999 at h
  change (Internal.formatUtcCompact ts).length = 16 ∧
    (Internal.formatUtcCompact ts).toList[8]? = some 'T' ∧
    (Internal.formatUtcCompact ts).toList[15]? = some 'Z' ∧
    ∀ i (hi : i < (Internal.formatUtcCompact ts).toList.length), i ≠ 8 → i ≠ 15 →
      '0' ≤ (Internal.formatUtcCompact ts).toList[i] ∧
      (Internal.formatUtcCompact ts).toList[i] ≤ '9'
  dsimp only [Internal.formatUtcCompact]
  generalize Internal.utcSplitTimestamp ts = sp at h ⊢
  rcases sp with ⟨d, hh, mm, ss, nano⟩
  rw [← String.length_toList, String.toList_ofList]
  have hfmt : Internal.formatYearChars d.year.toInt = Internal.fourDigitsChars d.year.toInt.toNat := by
    simp [Internal.formatYearChars, h.1, h.2]
  rw [hfmt]
  refine ⟨by simp [Internal.fourDigitsChars, Internal.twoDigitsChars],
    by simp [Internal.fourDigitsChars, Internal.twoDigitsChars],
    by simp [Internal.fourDigitsChars, Internal.twoDigitsChars], ?_⟩
  intro i hi h8 h15
  simp only [Internal.fourDigitsChars, Internal.twoDigitsChars, List.cons_append, List.nil_append] at hi ⊢
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ => exact digitChar_bounds _
  | 8, _ => exact absurd rfl h8
  | 15, _ => exact absurd rfl h15
  | _ + 16, hlt => exfalso; simp at hlt; omega

/-- For timestamps whose UTC date lies in years `0000..9999`, `formatUtcIso8601 ts` is 30 characters
    `YYYY-MM-DDTHH:MM:SS.nnnnnnnnnZ` with separators `'-'`, `'T'`, `':'`, `'.'`, and `'Z'`, and ASCII
    digits at all remaining 23 indices. -/
theorem formatUtcIso8601_structure (ts : Timestamp)
    (h : 0 ≤ (LeanSwe.Time.utcDateOfTimestamp ts).year.toInt ∧
      (LeanSwe.Time.utcDateOfTimestamp ts).year.toInt ≤ 9999) :
    (LeanSwe.Time.formatUtcIso8601 ts).length = 30 ∧
    (LeanSwe.Time.formatUtcIso8601 ts).toList[4]? = some '-' ∧
    (LeanSwe.Time.formatUtcIso8601 ts).toList[7]? = some '-' ∧
    (LeanSwe.Time.formatUtcIso8601 ts).toList[10]? = some 'T' ∧
    (LeanSwe.Time.formatUtcIso8601 ts).toList[13]? = some ':' ∧
    (LeanSwe.Time.formatUtcIso8601 ts).toList[16]? = some ':' ∧
    (LeanSwe.Time.formatUtcIso8601 ts).toList[19]? = some '.' ∧
    (LeanSwe.Time.formatUtcIso8601 ts).toList[29]? = some 'Z' ∧
    ∀ i (hi : i < (LeanSwe.Time.formatUtcIso8601 ts).toList.length),
      i ≠ 4 → i ≠ 7 → i ≠ 10 → i ≠ 13 → i ≠ 16 → i ≠ 19 → i ≠ 29 →
      '0' ≤ (LeanSwe.Time.formatUtcIso8601 ts).toList[i] ∧
      (LeanSwe.Time.formatUtcIso8601 ts).toList[i] ≤ '9' := by
  change 0 ≤ (Internal.utcSplitTimestamp ts).1.year.toInt ∧
    (Internal.utcSplitTimestamp ts).1.year.toInt ≤ 9999 at h
  change (Internal.formatUtcIso8601 ts).length = 30 ∧
    (Internal.formatUtcIso8601 ts).toList[4]? = some '-' ∧
    (Internal.formatUtcIso8601 ts).toList[7]? = some '-' ∧
    (Internal.formatUtcIso8601 ts).toList[10]? = some 'T' ∧
    (Internal.formatUtcIso8601 ts).toList[13]? = some ':' ∧
    (Internal.formatUtcIso8601 ts).toList[16]? = some ':' ∧
    (Internal.formatUtcIso8601 ts).toList[19]? = some '.' ∧
    (Internal.formatUtcIso8601 ts).toList[29]? = some 'Z' ∧
    ∀ i (hi : i < (Internal.formatUtcIso8601 ts).toList.length),
      i ≠ 4 → i ≠ 7 → i ≠ 10 → i ≠ 13 → i ≠ 16 → i ≠ 19 → i ≠ 29 →
      '0' ≤ (Internal.formatUtcIso8601 ts).toList[i] ∧
      (Internal.formatUtcIso8601 ts).toList[i] ≤ '9'
  dsimp only [Internal.formatUtcIso8601, Internal.formatUtcDateChars]
  generalize Internal.utcSplitTimestamp ts = sp at h ⊢
  rcases sp with ⟨d, hh, mm, ss, nano⟩
  rw [← String.length_toList, String.toList_ofList]
  have hfmt : Internal.formatYearChars d.year.toInt = Internal.fourDigitsChars d.year.toInt.toNat := by
    simp [Internal.formatYearChars, h.1, h.2]
  rw [hfmt]
  refine ⟨by simp [Internal.fourDigitsChars, Internal.twoDigitsChars, Internal.nineDigitsChars],
    by simp [Internal.fourDigitsChars, Internal.twoDigitsChars, Internal.nineDigitsChars],
    by simp [Internal.fourDigitsChars, Internal.twoDigitsChars, Internal.nineDigitsChars],
    by simp [Internal.fourDigitsChars, Internal.twoDigitsChars, Internal.nineDigitsChars],
    by simp [Internal.fourDigitsChars, Internal.twoDigitsChars, Internal.nineDigitsChars],
    by simp [Internal.fourDigitsChars, Internal.twoDigitsChars, Internal.nineDigitsChars],
    by simp [Internal.fourDigitsChars, Internal.twoDigitsChars, Internal.nineDigitsChars],
    by simp [Internal.fourDigitsChars, Internal.twoDigitsChars, Internal.nineDigitsChars], ?_⟩
  intro i hi h4 h7 h10 h13 h16 h19 h29
  simp only [Internal.fourDigitsChars, Internal.twoDigitsChars, Internal.nineDigitsChars,
    List.cons_append, List.nil_append] at hi ⊢
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 8, _ | 9, _
  | 11, _ | 12, _ | 14, _ | 15, _ | 17, _ | 18, _
  | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ =>
    exact digitChar_bounds _
  | 4, _ => exact absurd rfl h4
  | 7, _ => exact absurd rfl h7
  | 10, _ => exact absurd rfl h10
  | 13, _ => exact absurd rfl h13
  | 16, _ => exact absurd rfl h16
  | 19, _ => exact absurd rfl h19
  | 29, _ => exact absurd rfl h29
  | _ + 30, hlt => exfalso; simp at hlt; omega

/-- For timestamps whose UTC date lies in years `0000..9999`, `formatUtcCompact ts` equals the first
    19 characters of `formatUtcIso8601 ts` with `'-'` and `':'` stripped, followed by `'Z'`. -/
theorem formatUtcCompact_eq_strip_iso8601 (ts : Timestamp)
    (h : 0 ≤ (LeanSwe.Time.utcDateOfTimestamp ts).year.toInt ∧
      (LeanSwe.Time.utcDateOfTimestamp ts).year.toInt ≤ 9999) :
    (LeanSwe.Time.formatUtcCompact ts).toList =
      ((LeanSwe.Time.formatUtcIso8601 ts).toList.take 19).filter (fun c => c != '-' && c != ':') ++ ['Z'] := by
  change 0 ≤ (Internal.utcSplitTimestamp ts).1.year.toInt ∧
    (Internal.utcSplitTimestamp ts).1.year.toInt ≤ 9999 at h
  change (Internal.formatUtcCompact ts).toList =
    ((Internal.formatUtcIso8601 ts).toList.take 19).filter (fun c => c != '-' && c != ':') ++ ['Z']
  dsimp only [Internal.formatUtcCompact, Internal.formatUtcIso8601]
  generalize Internal.utcSplitTimestamp ts = sp at h ⊢
  rcases sp with ⟨d, hh, mm, ss, nano⟩
  rw [String.toList_ofList, String.toList_ofList]
  simp [Internal.formatUtcDateChars, Internal.formatYearChars, h.1, h.2,
    Internal.fourDigitsChars, Internal.twoDigitsChars, digitChar_ne_dash, digitChar_ne_colon]

/-! ### Negative-zero year rejection (`-0000`) -/

private theorem parseDateHead_negZeroYear (tail : List Char) :
    ∃ e : TimeError,
      Internal.parseDateHead ('-' :: '0' :: '0' :: '0' :: '0' :: tail) = .error e ∧
      e.kind = .invalidFormat ∧ e.message ≠ "" := by
  have hpop4 : Internal.popFourDigitsNat? ('0' :: '0' :: '0' :: '0' :: tail) = some (0, tail) := rfl
  change ∃ e, Internal.parseDatePrefix true ('0' :: '0' :: '0' :: '0' :: tail) = .error e ∧ _
  dsimp only [Internal.parseDatePrefix]
  rw [hpop4]
  dsimp only
  cases Internal.pop1? tail with
  | none => exact ⟨_, rfl, rfl, by decide⟩
  | some p1 =>
    rcases p1 with ⟨s1, r2⟩
    dsimp only
    split
    · exact ⟨_, rfl, rfl, by decide⟩
    · cases Internal.popTwoDigitsNat? r2 with
      | none => exact ⟨_, rfl, rfl, by decide⟩
      | some p2 =>
        rcases p2 with ⟨mNat, r3⟩
        dsimp only
        cases Internal.pop1? r3 with
        | none => exact ⟨_, rfl, rfl, by decide⟩
        | some p3 =>
          rcases p3 with ⟨s2, r4⟩
          dsimp only
          split
          · exact ⟨_, rfl, rfl, by decide⟩
          · cases Internal.popTwoDigitsNat? r4 with
            | none => exact ⟨_, rfl, rfl, by decide⟩
            | some p4 =>
              rcases p4 with ⟨dNat, rest⟩
              exact ⟨_, rfl, rfl, by decide⟩

/-- Every string starting with negative-zero year `"-0000"` is rejected by `parseUtcDate`
    with `.invalidFormat` and a non-empty message. -/
theorem parseUtcDate_negZeroYear_err (suffix : String) :
    ∃ e : TimeError, LeanSwe.Time.parseUtcDate ("-0000" ++ suffix) = .error e ∧
      e.kind = .invalidFormat ∧ e.message ≠ "" := by
  change ∃ e, Internal.parseUtcDate ("-0000" ++ suffix) = .error e ∧ _
  have hlist : ("-0000" ++ suffix).toList = '-' :: '0' :: '0' :: '0' :: '0' :: suffix.toList := by
    rw [String.toList_append]; rfl
  rcases parseDateHead_negZeroYear suffix.toList with ⟨e, he, hk, hm⟩
  refine ⟨e, ?_, hk, hm⟩
  dsimp only [Internal.parseUtcDate, Bind.bind, Except.bind]
  rw [hlist, he]

/-- Every string starting with negative-zero year `"-0000"` is rejected by `parseUtcIso8601`
    with `.invalidFormat` and a non-empty message. -/
theorem parseUtcIso8601_negZeroYear_err (suffix : String) :
    ∃ e : TimeError, LeanSwe.Time.parseUtcIso8601 ("-0000" ++ suffix) = .error e ∧
      e.kind = .invalidFormat ∧ e.message ≠ "" := by
  change ∃ e, Internal.parseUtcIso8601 ("-0000" ++ suffix) = .error e ∧ _
  have hlist : ("-0000" ++ suffix).toList = '-' :: '0' :: '0' :: '0' :: '0' :: suffix.toList := by
    rw [String.toList_append]; rfl
  rcases parseDateHead_negZeroYear suffix.toList with ⟨e, he, hk, hm⟩
  refine ⟨e, ?_, hk, hm⟩
  dsimp only [Internal.parseUtcIso8601, Bind.bind, Except.bind]
  rw [hlist, he]

end LeanSwe.Time.Properties
