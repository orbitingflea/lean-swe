import LeanSwe.Pure.NumParse.Interface

namespace LeanSweProofs.Pure.NumParse

open LeanSwe.Pure.NumParse

private def allDecBytes (s : String) (i : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
    let b := Impl.strByteAt s i
    0x30 <= b && b <= 0x39 && allDecBytes s (i + 1) r

private def isPosDecFrom (s : String) (start n : Nat) : Bool :=
  if start < n then
    let b0 := Impl.strByteAt s start
    0x31 <= b0 && b0 <= 0x39 && allDecBytes s (start + 1) (n - (start + 1))
  else false

/-- Return `true` when `s` is `"0"`, `[1-9][0-9]*`, or `-[1-9][0-9]*` over UTF-8 bytes. -/
def isCanonicalDecimal (s : String) : Bool :=
  let n := s.utf8ByteSize
  if n == 0 then false
  else
    let b0 := Impl.strByteAt s 0
    if b0 == 0x30 then n == 1
    else if b0 == 0x2d then isPosDecFrom s 1 n
    else isPosDecFrom s 0 n

private theorem byteArray_ext {a b : ByteArray} (hsz : a.size = b.size)
    (hget : ∀ i (ha : i < a.size), a[i] = b[i]'(hsz ▸ ha)) : a = b := by
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      congr 1
      apply Array.ext
      · exact hsz
      · intro i ha _
        exact hget i ha

private theorem strByteAt_eq_getUTF8Byte (s : String) (i : Nat) (h : i < s.utf8ByteSize) :
    Impl.strByteAt s i = s.getUTF8Byte ⟨i⟩ h := by
  simp [Impl.strByteAt, h]

private theorem string_ext_strByteAt {s1 s2 : String}
    (hsz : s1.utf8ByteSize = s2.utf8ByteSize)
    (hget : ∀ i, i < s1.utf8ByteSize → Impl.strByteAt s1 i = Impl.strByteAt s2 i) :
    s1 = s2 := by
  apply String.toByteArray_inj.mp
  exact byteArray_ext (by rw [String.size_toByteArray, String.size_toByteArray, hsz]) fun i hi => by
    have h1 : i < s1.utf8ByteSize := by rwa [String.size_toByteArray] at hi
    have h2 : i < s2.utf8ByteSize := hsz ▸ h1
    have h := hget i h1
    rw [strByteAt_eq_getUTF8Byte s1 i h1, strByteAt_eq_getUTF8Byte s2 i h2,
        String.getUTF8Byte_eq_getElem, String.getUTF8Byte_eq_getElem] at h
    exact h

private theorem char_ofNat_val_lt (n : Nat) (hn : n < 0x80) :
    (Char.ofNat n).val.toNat = n := by
  have hv : n.isValidChar := Or.inl (by omega)
  simp [Char.ofNat, Char.ofNatAux, hv]

private theorem char_ofNat_toUInt8 (n : Nat) (hn : n < 0x80) :
    (Char.ofNat n).val.toUInt8.toNat = n := by
  rw [UInt32.toNat_toUInt8, char_ofNat_val_lt n hn]
  omega

private theorem utf8EncodeChar_ascii (c : Char) (hc : c.val < 0x80) :
    String.utf8EncodeChar c = [c.val.toUInt8] := by
  have hle : c.val.toNat ≤ 127 := Nat.le_of_lt_succ (show c.val.toNat < 128 from hc)
  have hbyte : UInt8.ofNat c.val.toNat = c.val.toUInt8 :=
    UInt8.toNat_inj.mp (by change c.val.toNat % 256 = c.val.toNat % 256; rfl)
  simp only [String.utf8EncodeChar, hle, ↓reduceIte, hbyte]

private theorem flatMap_utf8EncodeChar_ascii (cs : List Char) (h : ∀ c ∈ cs, c.val < 0x80) :
    cs.flatMap String.utf8EncodeChar = cs.map (fun c => c.val.toUInt8) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.flatMap_cons, List.map_cons,
      utf8EncodeChar_ascii c (h c (by simp)), List.singleton_append]
    congr 1
    exact ih fun x hx => h x (by simp [hx])

private theorem toByteArray_ofList_ascii (cs : List Char) (h : ∀ c ∈ cs, c.val < 0x80) :
    (String.ofList cs).toByteArray = ByteArray.mk ⟨cs.map fun c => c.val.toUInt8⟩ := by
  rw [String.toByteArray_ofList]
  change ByteArray.mk ⟨cs.flatMap String.utf8EncodeChar⟩ = _
  congr 1
  congr 1
  exact flatMap_utf8EncodeChar_ascii cs h

private theorem utf8ByteSize_ofList_ascii (cs : List Char) (h : ∀ c ∈ cs, c.val < 0x80) :
    (String.ofList cs).utf8ByteSize = cs.length := by
  rw [← String.size_toByteArray, toByteArray_ofList_ascii cs h]
  change (Array.mk (cs.map fun c => c.val.toUInt8)).size = cs.length
  simp

private theorem strByteAt_ofList_ascii (cs : List Char) (h : ∀ c ∈ cs, c.val < 0x80)
    (i : Nat) (hi : i < cs.length) :
    Impl.strByteAt (String.ofList cs) i = (cs[i]'hi).val.toUInt8 := by
  have hsz : (String.ofList cs).utf8ByteSize = cs.length := utf8ByteSize_ofList_ascii cs h
  have hib : i < (String.ofList cs).utf8ByteSize := hsz ▸ hi
  rw [strByteAt_eq_getUTF8Byte _ i hib, String.getUTF8Byte_eq_getElem]
  have hba := toByteArray_ofList_ascii cs h
  have hidx : ∀ (ba : ByteArray) (heq : (String.ofList cs).toByteArray = ba) (hj : i < ba.size),
      (String.ofList cs).toByteArray[i]'(by rw [String.size_toByteArray]; exact hib) = ba[i]'hj := by
    intro ba heq _; subst heq; rfl
  rw [hidx _ hba (by change (cs.map fun c => c.val.toUInt8).length > i; simp [hi])]
  change (cs.map fun c => c.val.toUInt8)[i]'(by simp [hi]) = (cs[i]'hi).val.toUInt8
  exact List.getElem_map _

private theorem digitChar_ascii {d : Nat} (hd : d < 10) : (Impl.digitChar d).val < 0x80 := by
  change (Char.ofNat (d + 48)).val.toNat < 0x80
  rw [char_ofNat_val_lt (d + 48) (by omega)]
  omega

private theorem digitChar_byte_toNat {d : Nat} (hd : d < 10) :
    (Impl.digitChar d).val.toUInt8.toNat = d + 48 := by
  unfold Impl.digitChar
  exact char_ofNat_toUInt8 (d + 48) (by omega)

private theorem digitChar_byte_bounds {d : Nat} (hd : d < 10) :
    (0x30 : UInt8) ≤ (Impl.digitChar d).val.toUInt8 ∧
      (Impl.digitChar d).val.toUInt8 ≤ 0x39 := by
  have h := digitChar_byte_toNat hd
  constructor
  · change 48 ≤ (Impl.digitChar d).val.toUInt8.toNat; omega
  · change (Impl.digitChar d).val.toUInt8.toNat ≤ 57; omega

private theorem digitChar_byte_ne_sep {d : Nat} (hd : d < 10) :
    (Impl.digitChar d).val.toUInt8 ≠ 0x5f := by
  intro heq
  have h := congrArg UInt8.toNat heq
  rw [digitChar_byte_toNat hd] at h
  change d + 48 = 95 at h
  omega

private theorem digitVal_digitChar {d : Nat} (hd : d < 10) :
    Impl.digitVal 10 (Impl.digitChar d).val.toUInt8 = some d := by
  have hn := digitChar_byte_toNat hd
  have hge : (0x30 : UInt8) ≤ (Impl.digitChar d).val.toUInt8 := by
    change (0x30 : Nat) ≤ (Impl.digitChar d).val.toUInt8.toNat; omega
  have hle : (Impl.digitChar d).val.toUInt8 ≤ 0x39 := by
    change (Impl.digitChar d).val.toUInt8.toNat ≤ 0x39; omega
  have hsub : ((Impl.digitChar d).val.toUInt8 - 0x30).toNat = d := by
    rw [UInt8.toNat_sub_of_le _ _ hge, hn]
    change d + 48 - 48 = d
    omega
  simp only [Impl.digitVal, Impl.rawDigit, Bool.and_eq_true, decide_eq_true_eq, hge, hle, and_self,
    ↓reduceIte, hsub, hd]

private theorem digitVal_dec_byte {b : UInt8} (hge : (0x30 : UInt8) ≤ b) (hle : b ≤ 0x39) :
    Impl.digitVal 10 b = some (b - 0x30).toNat := by
  have hb1 : 48 ≤ b.toNat := hge
  have hb2 : b.toNat ≤ 57 := hle
  have hsub : (b - 0x30).toNat = b.toNat - 48 := UInt8.toNat_sub_of_le b 0x30 hge
  have hlt : (b - 0x30).toNat < 10 := by omega
  simp only [Impl.digitVal, Impl.rawDigit, Bool.and_eq_true, decide_eq_true_eq, hge, hle, and_self,
    ↓reduceIte, hlt]

private theorem formatNatAux_append (n : Nat) (acc : List Char) :
    Impl.formatNatAux n acc = Impl.formatNatAux n [] ++ acc := by
  unfold Impl.formatNatAux
  by_cases h : n < 10
  · simp [h]
  · simp only [h, ↓reduceDIte]
    have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by omega)
    rw [formatNatAux_append (n / 10) (Impl.digitChar (n % 10) :: acc),
        formatNatAux_append (n / 10) [Impl.digitChar (n % 10)]]
    simp
termination_by n

private theorem formatNatAux_lt_ten {n : Nat} (h : n < 10) :
    Impl.formatNatAux n [] = [Impl.digitChar n] := by
  rw [Impl.formatNatAux]
  simp [h]

private theorem formatNatAux_eq_snoc {n : Nat} (h : 10 ≤ n) :
    Impl.formatNatAux n [] = Impl.formatNatAux (n / 10) [] ++ [Impl.digitChar (n % 10)] := by
  have hnot : ¬(n < 10) := by omega
  conv => lhs; rw [Impl.formatNatAux]
  simp only [hnot, ↓reduceDIte]
  exact formatNatAux_append (n / 10) [Impl.digitChar (n % 10)]

private theorem formatNatAux_nonempty (n : Nat) : 0 < (Impl.formatNatAux n []).length := by
  by_cases h : n < 10
  · rw [formatNatAux_lt_ten h]; simp
  · rw [formatNatAux_eq_snoc (by omega)]; simp

private theorem formatNatAux_digits (n : Nat) :
    ∀ c ∈ Impl.formatNatAux n [], ∃ d, d < 10 ∧ c = Impl.digitChar d := by
  by_cases h : n < 10
  · rw [formatNatAux_lt_ten h]
    intro c hc
    simp only [List.mem_singleton] at hc
    exact ⟨n, h, hc⟩
  · rw [formatNatAux_eq_snoc (by omega)]
    have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by omega)
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact formatNatAux_digits (n / 10) c h1
    · simp only [List.mem_singleton] at h2
      exact ⟨n % 10, Nat.mod_lt n (by omega), h2⟩
termination_by n

private theorem formatNatAux_ascii (n : Nat) :
    ∀ c ∈ Impl.formatNatAux n [], c.val < 0x80 := by
  intro c hc
  rcases formatNatAux_digits n c hc with ⟨d, hd, rfl⟩
  exact digitChar_ascii hd

private theorem formatNatAux_head_pos (n : Nat) (hn : 0 < n) :
    ∃ d, 0 < d ∧ d < 10 ∧
      (Impl.formatNatAux n [])[0]'(formatNatAux_nonempty n) = Impl.digitChar d := by
  by_cases h : n < 10
  · refine ⟨n, hn, h, ?_⟩
    simp [formatNatAux_lt_ten h]
  · have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by omega)
    have hq : 0 < n / 10 := by omega
    rcases formatNatAux_head_pos (n / 10) hq with ⟨d, hd0, hd10, hhd⟩
    refine ⟨d, hd0, hd10, ?_⟩
    have hne : 0 < (Impl.formatNatAux (n / 10) []).length := formatNatAux_nonempty (n / 10)
    have hsnoc := formatNatAux_eq_snoc (show 10 ≤ n by omega)
    have hget : (Impl.formatNatAux n [])[0]'(formatNatAux_nonempty n) =
        (Impl.formatNatAux (n / 10) [] ++ [Impl.digitChar (n % 10)])[0]'(by simp) := by
      congr 1
    rw [hget, List.getElem_append_left hne, hhd]
termination_by n

private theorem formatInt_chars_ascii (n : Int) :
    ∃ cs : List Char, formatInt n = String.ofList cs ∧ 0 < cs.length ∧
      ∀ c ∈ cs, c.val < 0x80 := by
  cases n with
  | ofNat k =>
    exact ⟨Impl.formatNatAux k [], rfl, formatNatAux_nonempty k, formatNatAux_ascii k⟩
  | negSucc k =>
    refine ⟨'-' :: Impl.formatNatAux (k + 1) [], rfl, by simp, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hrest
    · decide
    · exact formatNatAux_ascii (k + 1) c hrest

private theorem allDecBytes_iff (s : String) (i r : Nat) :
    allDecBytes s i r = true ↔
      ∀ j, j < r → (0x30 : UInt8) ≤ Impl.strByteAt s (i + j) ∧
        Impl.strByteAt s (i + j) ≤ 0x39 := by
  induction r generalizing i with
  | zero =>
    simp [allDecBytes]
  | succ r ih =>
    simp only [allDecBytes, Bool.and_eq_true, decide_eq_true_eq]
    rw [ih (i + 1)]
    constructor
    · rintro ⟨⟨h1, h2⟩, hrest⟩ j hj
      cases j with
      | zero => simpa using And.intro h1 h2
      | succ j' =>
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrest j' (by omega)
    · intro h
      refine ⟨?_, fun j hj => ?_⟩
      · simpa using h 0 (by omega)
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (j + 1) (by omega)

private theorem scanDigits_snoc_of_some (s : String) (base i r acc : Nat) (prevSep : Bool)
    (v d : Nat) (hs : Impl.scanDigits s base none i r acc prevSep = some v)
    (hne : Impl.strByteAt s (i + r) ≠ 0x5f)
    (hd : Impl.digitVal base (Impl.strByteAt s (i + r)) = some d) :
    Impl.scanDigits s base none i (r + 1) acc prevSep = some (v * base + d) := by
  induction r generalizing i acc prevSep with
  | zero =>
    simp only [Impl.scanDigits] at hs
    cases prevSep with
    | true => simp at hs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      simp only [Nat.add_zero] at hne hd
      simp [Impl.scanDigits, Impl.withinLimit, hne, hd]
  | succ r ih =>
    simp only [Impl.scanDigits] at hs ⊢
    by_cases hsep : Impl.strByteAt s i == 0x5f
    · simp only [hsep, ↓reduceIte] at hs ⊢
      cases prevSep with
      | true => simp at hs
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
        have hidx : i + 1 + r = i + (r + 1) := by omega
        exact ih (i + 1) acc true hs (hidx ▸ hne) (hidx ▸ hd)
    · simp only [hsep, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      cases hdig : Impl.digitVal base (Impl.strByteAt s i) with
      | none => simp [hdig] at hs
      | some d' =>
        simp only [hdig, Impl.withinLimit, ↓reduceIte] at hs ⊢
        have hidx : i + 1 + r = i + (r + 1) := by omega
        exact ih (i + 1) (acc * base + d') false hs (hidx ▸ hne) (hidx ▸ hd)

private theorem parseDecFrom_formatNatAux (s : String) (start n : Nat)
    (hbytes : ∀ j (hj : j < (Impl.formatNatAux n []).length),
      Impl.strByteAt s (start + j) = ((Impl.formatNatAux n [])[j]'hj).val.toUInt8) :
    Impl.parseDecFrom s none start (start + (Impl.formatNatAux n []).length) = some n := by
  by_cases h0 : n = 0
  · subst h0
    have hfmt : Impl.formatNatAux 0 [] = [Impl.digitChar 0] := formatNatAux_lt_ten (by omega)
    have hb0 : Impl.strByteAt s start = 0x30 := by
      have h := hbytes 0 (by rw [hfmt]; simp)
      simp only [Nat.add_zero] at h
      rw [h]
      have : (Impl.formatNatAux 0 [])[0]'(by rw [hfmt]; simp) = Impl.digitChar 0 := by
        simp [hfmt]
      rw [this]
      decide
    rw [Impl.parseDecFrom]
    simp [hfmt, hb0]
  · by_cases hlt : n < 10
    · have hfmt : Impl.formatNatAux n [] = [Impl.digitChar n] := formatNatAux_lt_ten hlt
      have hb0 : Impl.strByteAt s start = (Impl.digitChar n).val.toUInt8 := by
        have h := hbytes 0 (by rw [hfmt]; simp)
        simp only [Nat.add_zero] at h
        rw [h]
        congr 1
        simp [hfmt]
      have hbn : (Impl.digitChar n).val.toUInt8.toNat = n + 48 := digitChar_byte_toNat hlt
      have hne0 : Impl.strByteAt s start ≠ 0x30 := by
        rw [hb0]; intro heq
        have := congrArg UInt8.toNat heq; rw [hbn] at this; change n + 48 = 48 at this; omega
      have hge1 : (0x31 : UInt8) ≤ Impl.strByteAt s start := by
        rw [hb0]; change 49 ≤ (Impl.digitChar n).val.toUInt8.toNat; omega
      have hle9 : Impl.strByteAt s start ≤ 0x39 := by
        rw [hb0]; change (Impl.digitChar n).val.toUInt8.toNat ≤ 57; omega
      have hsub : (Impl.strByteAt s start - 0x30).toNat = n := by
        rw [hb0, UInt8.toNat_sub_of_le _ _ (by change 48 ≤ (Impl.digitChar n).val.toUInt8.toNat; omega),
            hbn]
        change n + 48 - 48 = n; omega
      rw [Impl.parseDecFrom]
      simp [hfmt, hne0, hge1, hle9, hsub, Impl.withinLimit, Impl.scanDigits]
    · have hdec : n / 10 < n := Nat.div_lt_self (by omega) (by omega)
      have hsnoc : Impl.formatNatAux n [] =
          Impl.formatNatAux (n / 10) [] ++ [Impl.digitChar (n % 10)] :=
        formatNatAux_eq_snoc (by omega)
      have hlen : (Impl.formatNatAux n []).length = (Impl.formatNatAux (n / 10) []).length + 1 := by
        rw [hsnoc]; simp
      have hqne : 0 < (Impl.formatNatAux (n / 10) []).length := formatNatAux_nonempty (n / 10)
      have hpref : ∀ j (hj : j < (Impl.formatNatAux (n / 10) []).length),
          Impl.strByteAt s (start + j) = ((Impl.formatNatAux (n / 10) [])[j]'hj).val.toUInt8 := by
        intro j hj
        have h := hbytes j (by rw [hlen]; omega)
        rw [h]
        congr 1
        have hget : (Impl.formatNatAux n [])[j]'(by rw [hlen]; omega) =
            (Impl.formatNatAux (n / 10) [] ++ [Impl.digitChar (n % 10)])[j]'(by simp; omega) := by
          congr 1
        rw [hget, List.getElem_append_left hj]
      have ih := parseDecFrom_formatNatAux s start (n / 10) hpref
      have hlast : Impl.strByteAt s (start + (Impl.formatNatAux (n / 10) []).length) =
          (Impl.digitChar (n % 10)).val.toUInt8 := by
        have h := hbytes (Impl.formatNatAux (n / 10) []).length (by rw [hlen]; omega)
        rw [h]
        congr 1
        have hget : (Impl.formatNatAux n [])[(Impl.formatNatAux (n / 10) []).length]'(by rw [hlen]; omega) =
            (Impl.formatNatAux (n / 10) [] ++
              [Impl.digitChar (n % 10)])[(Impl.formatNatAux (n / 10) []).length]'(by simp) := by
          congr 1
        rw [hget, List.getElem_append_right (Nat.le_refl _)]
        simp
      rcases formatNatAux_head_pos (n / 10) (by omega) with ⟨d0, hd0pos, hd0lt, hhd⟩
      have hb0 : Impl.strByteAt s start = (Impl.digitChar d0).val.toUInt8 := by
        have h := hpref 0 hqne
        simpa [hhd] using h
      have hbn0 : (Impl.digitChar d0).val.toUInt8.toNat = d0 + 48 := digitChar_byte_toNat hd0lt
      have hne0 : Impl.strByteAt s start ≠ 0x30 := by
        rw [hb0]; intro heq
        have := congrArg UInt8.toNat heq; rw [hbn0] at this; change d0 + 48 = 48 at this; omega
      have hge1 : (0x31 : UInt8) ≤ Impl.strByteAt s start := by
        rw [hb0]; change 49 ≤ (Impl.digitChar d0).val.toUInt8.toNat; omega
      have hle9 : Impl.strByteAt s start ≤ 0x39 := by
        rw [hb0]; change (Impl.digitChar d0).val.toUInt8.toNat ≤ 57; omega
      unfold Impl.parseDecFrom at ih ⊢
      have hst1 : start < start + (Impl.formatNatAux (n / 10) []).length := by omega
      have hst2 : start < start + (Impl.formatNatAux n []).length := by omega
      simp only [hst1, hst2, ↓reduceIte, beq_iff_eq, hne0, Bool.and_eq_true, decide_eq_true_eq,
        hge1, hle9, and_self, Impl.withinLimit] at ih ⊢
      have hrem : start + (Impl.formatNatAux n []).length - (start + 1) =
          (start + (Impl.formatNatAux (n / 10) []).length - (start + 1)) + 1 := by omega
      have hpos : (start + 1) + (start + (Impl.formatNatAux (n / 10) []).length - (start + 1)) =
          start + (Impl.formatNatAux (n / 10) []).length := by omega
      rw [hrem]
      have hmod : n % 10 < 10 := Nat.mod_lt n (by omega)
      have hstep := scanDigits_snoc_of_some s 10 (start + 1)
        (start + (Impl.formatNatAux (n / 10) []).length - (start + 1))
        (Impl.strByteAt s start - 0x30).toNat false (n / 10) (n % 10) ih
        (by rw [hpos, hlast]; exact digitChar_byte_ne_sep hmod)
        (by rw [hpos, hlast]; exact digitVal_digitChar hmod)
      rw [hstep]
      congr 1
      omega
termination_by n

private theorem scanDigits_allDec_format (s : String) (i r acc : Nat) (hacc : 0 < acc)
    (hall : allDecBytes s i r = true) :
    ∃ v, Impl.scanDigits s 10 none i r acc false = some v ∧ 0 < v ∧
      Impl.formatNatAux v [] =
        Impl.formatNatAux acc [] ++
          (List.range r).map fun j => Char.ofNat (Impl.strByteAt s (i + j)).toNat := by
  induction r generalizing i acc with
  | zero =>
    exact ⟨acc, rfl, hacc, by simp⟩
  | succ r ih =>
    simp only [allDecBytes, Bool.and_eq_true, decide_eq_true_eq] at hall
    rcases hall with ⟨⟨hge, hle⟩, hrest⟩
    have hb1 : 48 ≤ (Impl.strByteAt s i).toNat := hge
    have hb2 : (Impl.strByteAt s i).toNat ≤ 57 := hle
    have hne : Impl.strByteAt s i ≠ 0x5f := by
      intro heq
      have := congrArg UInt8.toNat heq
      change (Impl.strByteAt s i).toNat = 95 at this
      omega
    have hdig : Impl.digitVal 10 (Impl.strByteAt s i) = some (Impl.strByteAt s i - 0x30).toNat :=
      digitVal_dec_byte hge hle
    let d := (Impl.strByteAt s i - 0x30).toNat
    have hd_eq : d = (Impl.strByteAt s i).toNat - 48 := UInt8.toNat_sub_of_le _ 0x30 hge
    have hd_lt : d < 10 := by omega
    have hacc' : 0 < acc * 10 + d := by omega
    rcases ih (i + 1) (acc * 10 + d) hacc' hrest with ⟨v, hscan, hvpos, hvfmt⟩
    refine ⟨v, ?_, hvpos, ?_⟩
    · simp [Impl.scanDigits, Impl.withinLimit, hne, hdig, d, hscan]
    · have hsnoc : Impl.formatNatAux (acc * 10 + d) [] =
          Impl.formatNatAux acc [] ++ [Impl.digitChar d] := by
        rw [formatNatAux_eq_snoc (show 10 ≤ acc * 10 + d by omega)]
        have hq : (acc * 10 + d) / 10 = acc := by omega
        have hm : (acc * 10 + d) % 10 = d := by omega
        rw [hq, hm]
      have hch : Impl.digitChar d = Char.ofNat (Impl.strByteAt s i).toNat := by
        unfold Impl.digitChar
        congr 1
        omega
      rw [hvfmt, hsnoc, hch, List.append_assoc, List.singleton_append, List.range_succ_eq_map,
          List.map_cons, List.map_map]
      congr 1
      simp only [Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_def, show i + (j + 1) = i + 1 + j by omega]

private theorem parseDecFrom_isPosDecFrom_format (s : String) (start n : Nat)
    (hpos : isPosDecFrom s start n = true) :
    ∃ v, Impl.parseDecFrom s none start n = some v ∧ 0 < v ∧
      Impl.formatNatAux v [] =
        (List.range (n - start)).map fun j => Char.ofNat (Impl.strByteAt s (start + j)).toNat := by
  unfold isPosDecFrom at hpos
  split at hpos
  · rename_i hlt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos
    rcases hpos with ⟨⟨hge1, hle9⟩, hall⟩
    have hb1 : 49 ≤ (Impl.strByteAt s start).toNat := hge1
    have hb2 : (Impl.strByteAt s start).toNat ≤ 57 := hle9
    have hne0 : Impl.strByteAt s start ≠ 0x30 := by
      intro heq
      have := congrArg UInt8.toNat heq
      change (Impl.strByteAt s start).toNat = 48 at this
      omega
    let d0 := (Impl.strByteAt s start - 0x30).toNat
    have hd0_eq : d0 = (Impl.strByteAt s start).toNat - 48 :=
      UInt8.toNat_sub_of_le _ 0x30 (by change 48 ≤ (Impl.strByteAt s start).toNat; omega)
    have hd0_pos : 0 < d0 := by omega
    have hd0_lt : d0 < 10 := by omega
    rcases scanDigits_allDec_format s (start + 1) (n - (start + 1)) d0 hd0_pos hall with
      ⟨v, hscan, hvpos, hvfmt⟩
    refine ⟨v, ?_, hvpos, ?_⟩
    · simp [Impl.parseDecFrom, Impl.withinLimit, hlt, hne0, hge1, hle9, d0, hscan]
    · have hlen : n - start = (n - (start + 1)) + 1 := by omega
      have hch : Impl.digitChar d0 = Char.ofNat (Impl.strByteAt s start).toNat := by
        unfold Impl.digitChar
        congr 1
        omega
      rw [hvfmt, formatNatAux_lt_ten hd0_lt, hch, List.singleton_append, hlen,
          List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_def, show start + (j + 1) = start + 1 + j by omega]
  · simp at hpos

private theorem int64_toInt_bounds (x : Int64) :
    (-9223372036854775808 : Int) ≤ x.toInt ∧ x.toInt ≤ 9223372036854775807 := by
  have h1 : -(2 ^ 63 : Int) ≤ x.toBitVec.toInt := by
    simpa using BitVec.le_toInt x.toBitVec
  have h2 : x.toBitVec.toInt < (2 ^ 63 : Int) := by
    simpa using BitVec.toInt_lt (x := x.toBitVec)
  change (-9223372036854775808 : Int) ≤ x.toBitVec.toInt ∧
    x.toBitVec.toInt ≤ 9223372036854775807
  omega

private theorem scanDigits_mono (s : String) (base i r acc : Nat) (prevSep : Bool) (v : Nat)
    (h : Impl.scanDigits s base none i r acc prevSep = some v) : acc ≤ v := by
  induction r generalizing i acc prevSep with
  | zero =>
    cases prevSep <;> simp [Impl.scanDigits] at h
    exact Nat.le_of_eq h
  | succ r ih =>
    unfold Impl.scanDigits at h
    by_cases hsep : Impl.strByteAt s i == 0x5f
    · simp only [hsep, ↓reduceIte] at h
      cases prevSep with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact ih (i + 1) acc true h
    · simp only [hsep, Bool.false_eq_true, ↓reduceIte] at h
      cases hdig : Impl.digitVal base (Impl.strByteAt s i) with
      | none => simp [hdig] at h
      | some d =>
        simp only [hdig, Impl.withinLimit, ↓reduceIte] at h
        have hbase : 1 ≤ base := by
          unfold Impl.digitVal at hdig
          cases hraw : Impl.rawDigit (Impl.strByteAt s i) with
          | none => simp [hraw] at hdig
          | some d0 =>
            simp only [hraw] at hdig
            split at hdig
            · omega
            · simp at hdig
        have hstep : acc ≤ acc * base + d := by
          have : acc * 1 ≤ acc * base := Nat.mul_le_mul_left acc hbase
          omega
        exact Nat.le_trans hstep (ih (i + 1) (acc * base + d) false h)

private theorem scanDigits_bounded (s : String) (base lim i r acc : Nat) (prevSep : Bool) (v : Nat)
    (hacc : acc ≤ lim) :
    Impl.scanDigits s base (some lim) i r acc prevSep = some v ↔
      Impl.scanDigits s base none i r acc prevSep = some v ∧ v ≤ lim := by
  induction r generalizing i acc prevSep with
  | zero =>
    cases prevSep with
    | true => simp [Impl.scanDigits]
    | false =>
      simp only [Impl.scanDigits, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      constructor
      · intro h; subst h; exact ⟨rfl, hacc⟩
      · exact And.left
  | succ r ih =>
    unfold Impl.scanDigits
    by_cases hsep : Impl.strByteAt s i == 0x5f
    · simp only [hsep, ↓reduceIte]
      cases prevSep with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (i + 1) acc true hacc
    · simp only [hsep, Bool.false_eq_true, ↓reduceIte]
      cases hdig : Impl.digitVal base (Impl.strByteAt s i) with
      | none => simp
      | some d =>
        simp only [Impl.withinLimit, ↓reduceIte]
        by_cases hle : acc * base + d ≤ lim
        · simp only [decide_eq_true hle, ↓reduceIte]
          exact ih (i + 1) (acc * base + d) false hle
        · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff,
            not_and]
          intro hsome hv
          exact hle (Nat.le_trans
            (scanDigits_mono s base (i + 1) r (acc * base + d) false v hsome) hv)

private theorem parseDecFrom_bounded (s : String) (lim start n v : Nat) :
    Impl.parseDecFrom s (some lim) start n = some v ↔
      Impl.parseDecFrom s none start n = some v ∧ v ≤ lim := by
  unfold Impl.parseDecFrom
  by_cases hlt : start < n
  · simp only [hlt, ↓reduceIte]
    by_cases hd0 : Impl.strByteAt s start == 0x30
    · simp only [hd0, ↓reduceIte]
      by_cases h1 : start + 1 == n
      · simp only [h1, ↓reduceIte, Option.some.injEq]
        constructor
        · intro h; subst h; exact ⟨rfl, Nat.zero_le lim⟩
        · exact And.left
      · simp [h1]
    · simp only [hd0, Bool.false_eq_true, ↓reduceIte]
      by_cases hr : 0x31 <= Impl.strByteAt s start && Impl.strByteAt s start <= 0x39
      · simp only [hr, ↓reduceIte, Impl.withinLimit]
        let d := (Impl.strByteAt s start - 0x30).toNat
        by_cases hle : d ≤ lim
        · simp only [d, decide_eq_true hle, ↓reduceIte]
          exact scanDigits_bounded s 10 lim (start + 1) (n - (start + 1)) d false v hle
        · simp only [d, decide_eq_false hle, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
            false_iff, not_and]
          intro hsome hv
          exact hle (Nat.le_trans
            (scanDigits_mono s 10 (start + 1) (n - (start + 1)) d false v hsome) hv)
      · simp [hr]
  · simp [hlt]

private theorem option_map_pair_bounded {o1 o2 : Option Nat} {b neg : Bool} {k posLim negLim : Nat}
    (h : o1 = some k ↔ o2 = some k ∧ k ≤ if b then negLim else posLim) :
    o1.map (b, ·) = some (neg, k) ↔
      o2.map (b, ·) = some (neg, k) ∧ k ≤ if neg then negLim else posLim := by
  constructor
  · intro hm
    rcases Option.map_eq_some_iff.mp hm with ⟨a, ha, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rcases h.mp ha with ⟨h2, hk⟩
    exact ⟨by simp [h2], hk⟩
  · rintro ⟨hm, hk⟩
    rcases Option.map_eq_some_iff.mp hm with ⟨a, ha, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have h1 := h.mpr ⟨ha, hk⟩
    simp [h1]

private theorem parseSigned_bounded (s : String) (posLim negLim : Nat) (neg : Bool) (k : Nat) :
    Impl.parseSigned s (some posLim) (some negLim) = some (neg, k) ↔
      Impl.parseSigned s none none = some (neg, k) ∧ k ≤ if neg then negLim else posLim := by
  unfold Impl.parseSigned
  by_cases h0 : s.utf8ByteSize == 0
  · simp [h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hp : Impl.strByteAt s 0 == 0x2b
    · simp only [hp, ↓reduceIte]
      exact option_map_pair_bounded (b := false) (parseDecFrom_bounded s posLim 1 s.utf8ByteSize k)
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      by_cases hm : Impl.strByteAt s 0 == 0x2d
      · simp only [hm, ↓reduceIte]
        exact option_map_pair_bounded (b := true) (parseDecFrom_bounded s negLim 1 s.utf8ByteSize k)
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        by_cases hz : Impl.strByteAt s 0 == 0x30 && 2 <= s.utf8ByteSize
        · simp only [hz, ↓reduceIte]
          by_cases hx : Impl.strByteAt s 1 == 0x78 || Impl.strByteAt s 1 == 0x58
          · simp only [hx, ↓reduceIte]
            exact option_map_pair_bounded (b := false)
              (scanDigits_bounded s 16 posLim 2 (s.utf8ByteSize - 2) 0 true k (Nat.zero_le posLim))
          · simp only [hx, Bool.false_eq_true, ↓reduceIte]
            by_cases ho : Impl.strByteAt s 1 == 0x6f || Impl.strByteAt s 1 == 0x4f
            · simp only [ho, ↓reduceIte]
              exact option_map_pair_bounded (b := false)
                (scanDigits_bounded s 8 posLim 2 (s.utf8ByteSize - 2) 0 true k (Nat.zero_le posLim))
            · simp only [ho, Bool.false_eq_true, ↓reduceIte]
              by_cases hb : Impl.strByteAt s 1 == 0x62 || Impl.strByteAt s 1 == 0x42
              · simp only [hb, ↓reduceIte]
                exact option_map_pair_bounded (b := false)
                  (scanDigits_bounded s 2 posLim 2 (s.utf8ByteSize - 2) 0 true k (Nat.zero_le posLim))
              · simp [hb]
        · simp only [hz, Bool.false_eq_true, ↓reduceIte]
          exact option_map_pair_bounded (b := false) (parseDecFrom_bounded s posLim 0 s.utf8ByteSize k)

def isBaseDigit (base : Nat) (b : UInt8) (d : Nat) : Prop :=
  d < base ∧ ((0x30 ≤ b ∧ b ≤ 0x39 ∧ d = b.toNat - 0x30) ∨
    (0x41 ≤ b ∧ b ≤ 0x46 ∧ d = b.toNat - 0x41 + 10) ∨
    (0x61 ≤ b ∧ b ≤ 0x66 ∧ d = b.toNat - 0x61 + 10))

inductive DigitSeqBytes (base : Nat) : List UInt8 → List Nat → Prop where
  | single {b d} : isBaseDigit base b d → DigitSeqBytes base [b] [d]
  | consDigit {b d bs ds} : isBaseDigit base b d → DigitSeqBytes base bs ds → DigitSeqBytes base (b :: bs) (d :: ds)
  | consSep {b d bs ds} : isBaseDigit base b d → DigitSeqBytes base bs ds → DigitSeqBytes base (b :: 0x5f :: bs) (d :: ds)

def DecMagBytes (bs : List UInt8) (ds : List Nat) : Prop :=
  (bs = [0x30] ∧ ds = [0]) ∨ (∃ d0 rest, ds = d0 :: rest ∧ 1 ≤ d0 ∧ DigitSeqBytes 10 bs (d0 :: rest))

def evalDigits (base : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d * base ^ ds.length + evalDigits base ds

inductive ValidIntLitBytes : List UInt8 → Int → Prop where
  | decUnsigned {bs ds} : DecMagBytes bs ds → ValidIntLitBytes bs (Int.ofNat (evalDigits 10 ds))
  | decPlus {bs ds} : DecMagBytes bs ds → ValidIntLitBytes (0x2b :: bs) (Int.ofNat (evalDigits 10 ds))
  | decMinus {bs ds} : DecMagBytes bs ds → ValidIntLitBytes (0x2d :: bs) (-(Int.ofNat (evalDigits 10 ds)))
  | hex {p : UInt8} {bs ds} : (p = 0x78 ∨ p = 0x58) → DigitSeqBytes 16 bs ds → ValidIntLitBytes (0x30 :: p :: bs) (Int.ofNat (evalDigits 16 ds))
  | oct {p : UInt8} {bs ds} : (p = 0x6f ∨ p = 0x4f) → DigitSeqBytes 8 bs ds → ValidIntLitBytes (0x30 :: p :: bs) (Int.ofNat (evalDigits 8 ds))
  | bin {p : UInt8} {bs ds} : (p = 0x62 ∨ p = 0x42) → DigitSeqBytes 2 bs ds → ValidIntLitBytes (0x30 :: p :: bs) (Int.ofNat (evalDigits 2 ds))

def ValidIntLit (s : String) (n : Int) : Prop := ValidIntLitBytes s.toByteArray.data.toList n

def isAsciiWhitespace (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0a || b == 0x0d || b == 0x0b || b == 0x0c

private def sliceBytes (s : String) (i : Nat) : Nat → List UInt8
  | 0 => []
  | r + 1 => Impl.strByteAt s i :: sliceBytes s (i + 1) r

private theorem sliceBytes_eq_drop (s : String) (i r : Nat) (h : i + r = s.utf8ByteSize) :
    sliceBytes s i r = s.toByteArray.data.toList.drop i := by
  induction r generalizing i with
  | zero =>
    have hlen : s.toByteArray.data.toList.length = s.utf8ByteSize := by
      rw [← String.size_toByteArray]; rfl
    simp [sliceBytes, List.drop_eq_nil_of_le (show s.toByteArray.data.toList.length ≤ i by omega)]
  | succ r ih =>
    have hi : i < s.utf8ByteSize := by omega
    have hil : i < s.toByteArray.data.toList.length := by
      have : s.toByteArray.data.toList.length = s.utf8ByteSize := by
        rw [← String.size_toByteArray]; rfl
      omega
    rw [sliceBytes, ih (i + 1) (by omega), List.drop_eq_getElem_cons hil]
    congr 1
    rw [strByteAt_eq_getUTF8Byte s i hi, String.getUTF8Byte_eq_getElem]
    rfl

private theorem digitVal_eq_some_iff (base : Nat) (b : UInt8) (d : Nat) :
    Impl.digitVal base b = some d ↔ isBaseDigit base b d := by
  unfold Impl.digitVal Impl.rawDigit isBaseDigit
  by_cases h1 : 0x30 ≤ b ∧ b ≤ 0x39
  · have hb1 : 0x30 ≤ b.toNat := h1.1
    have hb2 : b.toNat ≤ 0x39 := h1.2
    have hsub : (b - 0x30).toNat = b.toNat - 0x30 := UInt8.toNat_sub_of_le b 0x30 h1.1
    have hnot2 : ¬(0x41 ≤ b ∧ b ≤ 0x46) := fun h => by have : 0x41 ≤ b.toNat := h.1; omega
    have hnot3 : ¬(0x61 ≤ b ∧ b ≤ 0x66) := fun h => by have : 0x61 ≤ b.toNat := h.1; omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, h1.1, h1.2, and_self, true_and, ↓reduceIte,
      hsub]
    by_cases hlt : b.toNat - 0x30 < base <;> simp only [hlt, ↓reduceIte, Option.some.injEq,
      reduceCtorEq, false_iff]
    · constructor
      · rintro rfl; exact ⟨hlt, Or.inl rfl⟩
      · rintro ⟨_, rfl | ⟨h2a, h2b, _⟩ | ⟨h3a, h3b, _⟩⟩
        · rfl
        · exact absurd ⟨h2a, h2b⟩ hnot2
        · exact absurd ⟨h3a, h3b⟩ hnot3
    · rintro ⟨hd, rfl | ⟨h2a, h2b, _⟩ | ⟨h3a, h3b, _⟩⟩
      · exact hlt hd
      · exact hnot2 ⟨h2a, h2b⟩
      · exact hnot3 ⟨h3a, h3b⟩
  · by_cases h2 : 0x41 ≤ b ∧ b ≤ 0x46
    · have hb1 : 0x41 ≤ b.toNat := h2.1
      have hb2 : b.toNat ≤ 0x46 := h2.2
      have hsub : (b - 0x41).toNat = b.toNat - 0x41 := UInt8.toNat_sub_of_le b 0x41 h2.1
      have hnot3 : ¬(0x61 ≤ b ∧ b ≤ 0x66) := fun h => by have : 0x61 ≤ b.toNat := h.1; omega
      simp only [Bool.and_eq_true, decide_eq_true_eq, h1, h2.1, h2.2, and_self, true_and,
        ↓reduceIte, hsub]
      by_cases hlt : b.toNat - 0x41 + 10 < base <;> simp only [hlt, ↓reduceIte, Option.some.injEq,
        reduceCtorEq, false_iff]
      · constructor
        · rintro rfl; exact ⟨hlt, Or.inr (Or.inl rfl)⟩
        · rintro ⟨_, ⟨h1a, h1b, _⟩ | rfl | ⟨h3a, h3b, _⟩⟩
          · exact absurd ⟨h1a, h1b⟩ h1
          · rfl
          · exact absurd ⟨h3a, h3b⟩ hnot3
      · rintro ⟨hd, ⟨h1a, h1b, _⟩ | rfl | ⟨h3a, h3b, _⟩⟩
        · exact h1 ⟨h1a, h1b⟩
        · exact hlt hd
        · exact hnot3 ⟨h3a, h3b⟩
    · by_cases h3 : 0x61 ≤ b ∧ b ≤ 0x66
      · have hsub : (b - 0x61).toNat = b.toNat - 0x61 := UInt8.toNat_sub_of_le b 0x61 h3.1
        simp only [Bool.and_eq_true, decide_eq_true_eq, h1, h2, h3.1, h3.2, and_self, true_and,
          ↓reduceIte, hsub]
        by_cases hlt : b.toNat - 0x61 + 10 < base <;> simp only [hlt, ↓reduceIte, Option.some.injEq,
          reduceCtorEq, false_iff]
        · constructor
          · rintro rfl; exact ⟨hlt, Or.inr (Or.inr rfl)⟩
          · rintro ⟨_, ⟨h1a, h1b, _⟩ | ⟨h2a, h2b, _⟩ | rfl⟩
            · exact absurd ⟨h1a, h1b⟩ h1
            · exact absurd ⟨h2a, h2b⟩ h2
            · rfl
        · rintro ⟨hd, ⟨h1a, h1b, _⟩ | ⟨h2a, h2b, _⟩ | rfl⟩
          · exact h1 ⟨h1a, h1b⟩
          · exact h2 ⟨h2a, h2b⟩
          · exact hlt hd
      · simp only [Bool.and_eq_true, decide_eq_true_eq, h1, h2, h3, ↓reduceIte, reduceCtorEq,
          false_iff]
        rintro ⟨_, ⟨h1a, h1b, _⟩ | ⟨h2a, h2b, _⟩ | ⟨h3a, h3b, _⟩⟩
        · exact h1 ⟨h1a, h1b⟩
        · exact h2 ⟨h2a, h2b⟩
        · exact h3 ⟨h3a, h3b⟩

private theorem digitSeqBytes_head {base : Nat} {b : UInt8} {bs : List UInt8} {ds : List Nat}
    (h : DigitSeqBytes base (b :: bs) ds) : ∃ d rest, ds = d :: rest ∧ isBaseDigit base b d := by
  generalize hbs : b :: bs = xs at h
  cases h with
  | single hd => rcases List.cons.inj hbs with ⟨rfl, _⟩; exact ⟨_, [], rfl, hd⟩
  | consDigit hd _ => rcases List.cons.inj hbs with ⟨rfl, _⟩; exact ⟨_, _, rfl, hd⟩
  | consSep hd _ => rcases List.cons.inj hbs with ⟨rfl, _⟩; exact ⟨_, _, rfl, hd⟩

private theorem isBaseDigit_ne_sep {base : Nat} {b : UInt8} {d : Nat}
    (h : isBaseDigit base b d) : b ≠ 0x5f := by
  intro heq; subst heq
  rcases h with ⟨_, ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩⟩
  · exact absurd h2 (by decide)
  · exact absurd h2 (by decide)
  · exact absurd h1 (by decide)

private theorem isBaseDigit_bounds {base : Nat} {b : UInt8} {d : Nat}
    (h : isBaseDigit base b d) : (0x2b : UInt8) ≤ b ∧ b ≤ 0x78 := by
  rcases h with ⟨_, ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩⟩
  · have : 0x30 ≤ b.toNat := h1; have : b.toNat ≤ 0x39 := h2
    exact ⟨show 0x2b ≤ b.toNat by omega, show b.toNat ≤ 0x78 by omega⟩
  · have : 0x41 ≤ b.toNat := h1; have : b.toNat ≤ 0x46 := h2
    exact ⟨show 0x2b ≤ b.toNat by omega, show b.toNat ≤ 0x78 by omega⟩
  · have : 0x61 ≤ b.toNat := h1; have : b.toNat ≤ 0x66 := h2
    exact ⟨show 0x2b ≤ b.toNat by omega, show b.toNat ≤ 0x78 by omega⟩

private def ScanSeq (base : Nat) (prevSep : Bool) (bs : List UInt8) (ds : List Nat) : Prop :=
  if prevSep then DigitSeqBytes base bs ds
  else (bs = [] ∧ ds = []) ∨ DigitSeqBytes base bs ds ∨
    (∃ rest, bs = 0x5f :: rest ∧ DigitSeqBytes base rest ds)

private theorem scanSeq_cons_ne_sep_iff {base : Nat} {prevSep : Bool} {c : UInt8}
    {tail : List UInt8} {ds : List Nat} (hne : c ≠ 0x5f) :
    ScanSeq base prevSep (c :: tail) ds ↔ DigitSeqBytes base (c :: tail) ds := by
  cases prevSep with
  | true => simp [ScanSeq]
  | false =>
    simp only [ScanSeq, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro (⟨h, _⟩ | h | ⟨_, h, _⟩)
      · cases h
      · exact h
      · exact absurd (List.cons.inj h).1 hne
    · exact fun h => Or.inr (Or.inl h)

private theorem digitSeqBytes_cons_iff {base : Nat} {c : UInt8} {tail : List UInt8}
    {d : Nat} {ds' : List Nat} (hd : isBaseDigit base c d) :
    DigitSeqBytes base (c :: tail) (d :: ds') ↔ ScanSeq base false tail ds' := by
  simp only [ScanSeq, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro h
    cases h with
    | single _ => exact Or.inl ⟨rfl, rfl⟩
    | consDigit _ ht => exact Or.inr (Or.inl ht)
    | consSep _ ht => exact Or.inr (Or.inr ⟨_, rfl, ht⟩)
  · rintro (⟨rfl, rfl⟩ | ht | ⟨_, rfl, ht⟩)
    · exact DigitSeqBytes.single hd
    · exact DigitSeqBytes.consDigit hd ht
    · exact DigitSeqBytes.consSep hd ht

private theorem scanDigits_eq_some_iff (s : String) (base i r acc : Nat) (prevSep : Bool) (v : Nat) :
    Impl.scanDigits s base none i r acc prevSep = some v ↔
      ∃ ds, ScanSeq base prevSep (sliceBytes s i r) ds ∧
        v = acc * base ^ ds.length + evalDigits base ds := by
  induction r generalizing i acc prevSep with
  | zero =>
    cases prevSep with
    | true =>
      simp only [Impl.scanDigits, ↓reduceIte, reduceCtorEq, false_iff, not_exists, not_and]
      intro ds hseq _
      simp only [ScanSeq, ↓reduceIte, sliceBytes] at hseq
      cases hseq
    | false =>
      simp only [Impl.scanDigits, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, sliceBytes,
        ScanSeq]
      constructor
      · intro h; subst h
        exact ⟨[], Or.inl ⟨trivial, rfl⟩, by simp [evalDigits]⟩
      · rintro ⟨ds, ⟨_, rfl⟩ | hseq | ⟨_, hcons, _⟩, hv⟩
        · simpa [evalDigits] using hv.symm
        · cases hseq
        · cases hcons
  | succ r ih =>
    unfold Impl.scanDigits sliceBytes
    by_cases hsep : Impl.strByteAt s i = 0x5f
    · simp only [hsep, beq_self_eq_true, ↓reduceIte]
      cases prevSep with
      | true =>
        simp only [↓reduceIte, reduceCtorEq, false_iff, not_exists, not_and]
        intro ds hseq _
        simp only [ScanSeq, ↓reduceIte] at hseq
        rcases digitSeqBytes_head hseq with ⟨_, _, _, hd⟩
        exact isBaseDigit_ne_sep hd rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih (i + 1) acc true]
        constructor
        · rintro ⟨ds, hseq, hv⟩
          simp only [ScanSeq, ↓reduceIte] at hseq
          exact ⟨ds, Or.inr (Or.inr ⟨_, rfl, hseq⟩), hv⟩
        · rintro ⟨ds, hseq, hv⟩
          simp only [ScanSeq, Bool.false_eq_true, ↓reduceIte] at hseq
          rcases hseq with ⟨h, _⟩ | h | ⟨_, heq, ht⟩
          · cases h
          · rcases digitSeqBytes_head h with ⟨_, _, _, hd⟩
            exact absurd rfl (isBaseDigit_ne_sep hd)
          · cases (List.cons.inj heq).2
            exact ⟨ds, by simpa [ScanSeq] using ht, hv⟩
    · have hsepb : (Impl.strByteAt s i == 0x5f) = false := beq_false_of_ne hsep
      simp only [hsepb, Bool.false_eq_true, ↓reduceIte]
      cases hdig : Impl.digitVal base (Impl.strByteAt s i) with
      | none =>
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro ds hseq _
        rcases digitSeqBytes_head ((scanSeq_cons_ne_sep_iff hsep).mp hseq) with ⟨_, _, _, hd⟩
        rw [(digitVal_eq_some_iff _ _ _).mpr hd] at hdig
        cases hdig
      | some d =>
        have hd : isBaseDigit base (Impl.strByteAt s i) d :=
          (digitVal_eq_some_iff base (Impl.strByteAt s i) d).mp hdig
        simp only [Impl.withinLimit, ↓reduceIte]
        rw [ih (i + 1) (acc * base + d) false]
        constructor
        · rintro ⟨ds', hseq, hv⟩
          refine ⟨d :: ds', (scanSeq_cons_ne_sep_iff hsep).mpr ((digitSeqBytes_cons_iff hd).mpr hseq), ?_⟩
          rw [hv, List.length_cons, evalDigits, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc,
            Nat.pow_succ']
        · rintro ⟨ds, hseq, hv⟩
          have hdseq := (scanSeq_cons_ne_sep_iff hsep).mp hseq
          rcases digitSeqBytes_head hdseq with ⟨d', ds', rfl, hd'⟩
          have heqd : d = d' :=
            Option.some.inj (hdig.symm.trans ((digitVal_eq_some_iff _ _ _).mpr hd'))
          subst heqd
          refine ⟨ds', (digitSeqBytes_cons_iff hd).mp hdseq, ?_⟩
          rw [hv, List.length_cons, evalDigits, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc,
            Nat.pow_succ']

private theorem decMagBytes_nil_false {ds : List Nat} (h : DecMagBytes [] ds) : False := by
  rcases h with ⟨h, _⟩ | ⟨_, _, _, _, hs⟩
  · cases h
  · cases hs

private theorem decMagBytes_head_digit {b : UInt8} {tail : List UInt8} {d0 : Nat}
    {rest : List Nat} (h : DigitSeqBytes 10 (b :: tail) (d0 :: rest)) : isBaseDigit 10 b d0 := by
  rcases digitSeqBytes_head h with ⟨_, _, heq, hd⟩
  cases (List.cons.inj heq).1
  exact hd

private theorem isBaseDigit_ten_iff (b : UInt8) (d : Nat) :
    isBaseDigit 10 b d ↔ 0x30 ≤ b ∧ b ≤ 0x39 ∧ d = b.toNat - 0x30 := by
  unfold isBaseDigit
  constructor
  · rintro ⟨hlt, h1 | ⟨h2a, h2b, rfl⟩ | ⟨h3a, h3b, rfl⟩⟩
    · exact h1
    · omega
    · omega
  · rintro ⟨h1, h2, rfl⟩
    have : 0x30 ≤ b.toNat := h1
    have : b.toNat ≤ 0x39 := h2
    exact ⟨by omega, Or.inl ⟨h1, h2, rfl⟩⟩

private theorem parseDecFrom_eq_some_iff (s : String) (start n v : Nat) :
    Impl.parseDecFrom s none start n = some v ↔
      ∃ ds, DecMagBytes (sliceBytes s start (n - start)) ds ∧ v = evalDigits 10 ds := by
  unfold Impl.parseDecFrom
  by_cases hlt : start < n
  · simp only [hlt, ↓reduceIte]
    have hrem : n - start = (n - (start + 1)) + 1 := by omega
    rw [hrem, sliceBytes]
    by_cases hd0 : Impl.strByteAt s start = 0x30
    · simp only [hd0, beq_self_eq_true, ↓reduceIte]
      by_cases h1 : start + 1 = n
      · have hz : n - (start + 1) = 0 := by omega
        rw [hz, sliceBytes]
        simp only [h1, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
        constructor
        · intro heq; subst heq; exact ⟨[0], Or.inl ⟨rfl, rfl⟩, rfl⟩
        · rintro ⟨ds, ⟨_, rfl⟩ | ⟨d0, rest, rfl, hge1, hseq⟩, hv⟩
          · exact hv.symm
          · have hbd := (isBaseDigit_ten_iff 0x30 d0).mp (decMagBytes_head_digit hseq)
            have : d0 = 0 := hbd.2.2
            omega
      · have hpos : n - (start + 1) = (n - (start + 2)) + 1 := by omega
        have h1b : (start + 1 == n) = false := beq_false_of_ne h1
        simp only [h1b, Bool.false_eq_true, ↓reduceIte, hpos, sliceBytes, reduceCtorEq, false_iff,
          not_exists, not_and]
        intro ds hm _
        rcases hm with ⟨heq, _⟩ | ⟨d0, rest, rfl, hge1, hseq⟩
        · cases (List.cons.inj heq).2
        · have hbd := (isBaseDigit_ten_iff 0x30 d0).mp (decMagBytes_head_digit hseq)
          have : d0 = 0 := hbd.2.2
          omega
    · have hd0b : (Impl.strByteAt s start == 0x30) = false := beq_false_of_ne hd0
      simp only [hd0b, Bool.false_eq_true, ↓reduceIte]
      by_cases hr : 0x31 ≤ Impl.strByteAt s start ∧ Impl.strByteAt s start ≤ 0x39
      · have hge0 : (0x30 : UInt8) ≤ Impl.strByteAt s start := by
          have : 0x31 ≤ (Impl.strByteAt s start).toNat := hr.1
          change 0x30 ≤ (Impl.strByteAt s start).toNat; omega
        have hsub : (Impl.strByteAt s start - 0x30).toNat = (Impl.strByteAt s start).toNat - 0x30 :=
          UInt8.toNat_sub_of_le _ 0x30 hge0
        have hd_ge1 : 1 ≤ (Impl.strByteAt s start - 0x30).toNat := by
          have : 0x31 ≤ (Impl.strByteAt s start).toNat := hr.1; omega
        have hd_bd : isBaseDigit 10 (Impl.strByteAt s start) (Impl.strByteAt s start - 0x30).toNat :=
          (isBaseDigit_ten_iff _ _).mpr ⟨hge0, hr.2, hsub⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, hr, and_self, ↓reduceIte, Impl.withinLimit]
        rw [scanDigits_eq_some_iff]
        constructor
        · rintro ⟨rest, hseq, hv⟩
          refine ⟨(Impl.strByteAt s start - 0x30).toNat :: rest,
            Or.inr ⟨_, rest, rfl, hd_ge1, (digitSeqBytes_cons_iff hd_bd).mpr hseq⟩, hv⟩
        · rintro ⟨ds, ⟨heq, _⟩ | ⟨d0, rest, rfl, _, hseq⟩, hv⟩
          · exact absurd (List.cons.inj heq).1 hd0
          · have hbd := (isBaseDigit_ten_iff _ d0).mp (decMagBytes_head_digit hseq)
            have heqd : d0 = (Impl.strByteAt s start - 0x30).toNat := by omega
            subst heqd
            exact ⟨rest, (digitSeqBytes_cons_iff hd_bd).mp hseq, hv⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, hr, ↓reduceIte, reduceCtorEq, false_iff,
          not_exists, not_and]
        intro ds hm _
        rcases hm with ⟨heq, _⟩ | ⟨d0, rest, rfl, hge1, hseq⟩
        · exact hd0 (List.cons.inj heq).1
        · have hbd := (isBaseDigit_ten_iff _ d0).mp (decMagBytes_head_digit hseq)
          have : 0x30 ≤ (Impl.strByteAt s start).toNat := hbd.1
          have : d0 = (Impl.strByteAt s start).toNat - 0x30 := hbd.2.2
          exact hr ⟨show 0x31 ≤ (Impl.strByteAt s start).toNat by omega, hbd.2.1⟩
  · have hz : n - start = 0 := by omega
    simp only [hlt, ↓reduceIte, hz, sliceBytes, reduceCtorEq, false_iff, not_exists, not_and]
    intro ds hm _
    exact decMagBytes_nil_false hm

private theorem digitSeqBytes_byte_bounds {base : Nat} {bs : List UInt8} {ds : List Nat}
    (h : DigitSeqBytes base bs ds) : ∀ b ∈ bs, (0x2b : UInt8) ≤ b ∧ b ≤ 0x78 := by
  induction h with
  | single hd =>
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact isBaseDigit_bounds hd
  | consDigit hd _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hr
    · exact isBaseDigit_bounds hd
    · exact ih b hr
  | consSep hd _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hr
    · exact isBaseDigit_bounds hd
    · rcases List.mem_cons.mp hr with rfl | hr2
      · decide
      · exact ih b hr2

private theorem decMagBytes_byte_bounds {bs : List UInt8} {ds : List Nat}
    (h : DecMagBytes bs ds) : ∀ b ∈ bs, (0x2b : UInt8) ≤ b ∧ b ≤ 0x78 := by
  rcases h with ⟨rfl, _⟩ | ⟨_, _, _, _, hs⟩
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb; decide
  · exact digitSeqBytes_byte_bounds hs

private theorem validIntLitBytes_byte_bounds {bs : List UInt8} {n : Int}
    (hv : ValidIntLitBytes bs n) : ∀ b ∈ bs, (0x2b : UInt8) ≤ b ∧ b ≤ 0x78 := by
  intro b hb
  cases hv with
  | decUnsigned hm => exact decMagBytes_byte_bounds hm b hb
  | decPlus hm =>
    rcases List.mem_cons.mp hb with rfl | hr
    · decide
    · exact decMagBytes_byte_bounds hm b hr
  | decMinus hm =>
    rcases List.mem_cons.mp hb with rfl | hr
    · decide
    · exact decMagBytes_byte_bounds hm b hr
  | hex hp hs =>
    rcases List.mem_cons.mp hb with rfl | hr
    · decide
    · rcases List.mem_cons.mp hr with rfl | hr2
      · rcases hp with rfl | rfl <;> decide
      · exact digitSeqBytes_byte_bounds hs b hr2
  | oct hp hs =>
    rcases List.mem_cons.mp hb with rfl | hr
    · decide
    · rcases List.mem_cons.mp hr with rfl | hr2
      · rcases hp with rfl | rfl <;> decide
      · exact digitSeqBytes_byte_bounds hs b hr2
  | bin hp hs =>
    rcases List.mem_cons.mp hb with rfl | hr
    · decide
    · rcases List.mem_cons.mp hr with rfl | hr2
      · rcases hp with rfl | rfl <;> decide
      · exact digitSeqBytes_byte_bounds hs b hr2

private theorem validIntLit_byte_bounds {s : String} {n : Int} (hv : ValidIntLit s n)
    (i : Nat) (h : i < s.utf8ByteSize) :
    (0x2b : UInt8) ≤ s.getUTF8Byte ⟨i⟩ h ∧ s.getUTF8Byte ⟨i⟩ h ≤ 0x78 := by
  have hil : i < s.toByteArray.data.toList.length := by
    have : s.toByteArray.data.toList.length = s.utf8ByteSize := by
      rw [← String.size_toByteArray]; rfl
    omega
  have hmem : s.getUTF8Byte ⟨i⟩ h ∈ s.toByteArray.data.toList := by
    rw [String.getUTF8Byte_eq_getElem]
    exact List.getElem_mem hil
  exact validIntLitBytes_byte_bounds hv _ hmem

theorem parseInt_empty : parseInt "" = none := by
  decide +kernel

theorem parseInt64_empty : parseInt64 "" = none := by
  decide +kernel

theorem formatInt_zero : formatInt 0 = "0" := by
  decide +kernel

theorem formatInt_nonempty (n : Int) : 0 < (formatInt n).utf8ByteSize := by
  rcases formatInt_chars_ascii n with ⟨cs, heq, hpos, hascii⟩
  rw [heq, utf8ByteSize_ofList_ascii cs hascii]
  exact hpos

theorem formatInt_ascii (n : Int) (i : Nat) (h : i < (formatInt n).utf8ByteSize) :
    (formatInt n).getUTF8Byte ⟨i⟩ h < 0x80 := by
  rcases formatInt_chars_ascii n with ⟨cs, heq, _, hascii⟩
  rw [← strByteAt_eq_getUTF8Byte (formatInt n) i h]
  have hi : i < cs.length := by
    rw [heq, utf8ByteSize_ofList_ascii cs hascii] at h
    exact h
  rw [heq, strByteAt_ofList_ascii cs hascii i hi]
  have hc : (cs[i]'hi).val.toNat < 0x80 := hascii (cs[i]'hi) (List.getElem_mem hi)
  change (cs[i]'hi).val.toUInt8.toNat < 0x80
  rw [UInt32.toNat_toUInt8]
  omega

theorem formatInt_length_eq_utf8ByteSize (n : Int) :
    (formatInt n).length = (formatInt n).utf8ByteSize := by
  rcases formatInt_chars_ascii n with ⟨cs, heq, _, hascii⟩
  rw [heq, String.length_ofList, utf8ByteSize_ofList_ascii cs hascii]

theorem formatInt_isCanonicalDecimal (n : Int) : isCanonicalDecimal (formatInt n) = true := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => decide +kernel
    | succ m =>
      have hascii := formatNatAux_ascii (m + 1)
      have hne := formatNatAux_nonempty (m + 1)
      have hsz : (formatInt (Int.ofNat (m + 1))).utf8ByteSize =
          (Impl.formatNatAux (m + 1) []).length :=
        utf8ByteSize_ofList_ascii _ hascii
      rcases formatNatAux_head_pos (m + 1) (by omega) with ⟨d0, hd0pos, hd0lt, hhd⟩
      have hb0 : Impl.strByteAt (formatInt (Int.ofNat (m + 1))) 0 =
          (Impl.digitChar d0).val.toUInt8 := by
        change Impl.strByteAt (String.ofList (Impl.formatNatAux (m + 1) [])) 0 = _
        rw [strByteAt_ofList_ascii _ hascii 0 hne, hhd]
      have hbn0 := digitChar_byte_toNat hd0lt
      have hne0 : Impl.strByteAt (formatInt (Int.ofNat (m + 1))) 0 ≠ 0x30 := by
        rw [hb0]; intro heq
        have := congrArg UInt8.toNat heq; rw [hbn0] at this; change d0 + 48 = 48 at this; omega
      have hnem : Impl.strByteAt (formatInt (Int.ofNat (m + 1))) 0 ≠ 0x2d := by
        rw [hb0]; intro heq
        have := congrArg UInt8.toNat heq; rw [hbn0] at this; change d0 + 48 = 45 at this; omega
      have hge1 : (0x31 : UInt8) ≤ Impl.strByteAt (formatInt (Int.ofNat (m + 1))) 0 := by
        rw [hb0]; change 49 ≤ (Impl.digitChar d0).val.toUInt8.toNat; omega
      have hle9 : Impl.strByteAt (formatInt (Int.ofNat (m + 1))) 0 ≤ 0x39 := by
        rw [hb0]; change (Impl.digitChar d0).val.toUInt8.toNat ≤ 57; omega
      unfold isCanonicalDecimal isPosDecFrom
      simp only [hsz, beq_iff_eq, show (Impl.formatNatAux (m + 1) []).length ≠ 0 by omega,
        hne0, hnem, ↓reduceIte, hne, Bool.and_eq_true, decide_eq_true_eq, hge1, hle9, and_self,
        true_and]
      rw [allDecBytes_iff]
      intro j hj
      have hij : 1 + j < (Impl.formatNatAux (m + 1) []).length := by omega
      change (0x30 : UInt8) ≤ Impl.strByteAt (String.ofList (Impl.formatNatAux (m + 1) [])) (1 + j) ∧
        Impl.strByteAt (String.ofList (Impl.formatNatAux (m + 1) [])) (1 + j) ≤ 0x39
      rw [strByteAt_ofList_ascii _ hascii (1 + j) hij]
      rcases formatNatAux_digits (m + 1) _ (List.getElem_mem hij) with ⟨d, hd, hceq⟩
      rw [hceq]
      exact digitChar_byte_bounds hd
  | negSucc m =>
    let cs := '-' :: Impl.formatNatAux (m + 1) []
    have hascii : ∀ c ∈ cs, c.val < 0x80 := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hr
      · decide
      · exact formatNatAux_ascii (m + 1) c hr
    have hne := formatNatAux_nonempty (m + 1)
    have hsz : (formatInt (Int.negSucc m)).utf8ByteSize =
        (Impl.formatNatAux (m + 1) []).length + 1 := by
      change (String.ofList cs).utf8ByteSize = _
      rw [utf8ByteSize_ofList_ascii cs hascii]
      simp [cs]
    have hb0 : Impl.strByteAt (formatInt (Int.negSucc m)) 0 = 0x2d := by
      change Impl.strByteAt (String.ofList cs) 0 = 0x2d
      rw [strByteAt_ofList_ascii cs hascii 0 (by simp [cs])]
      rfl
    rcases formatNatAux_head_pos (m + 1) (by omega) with ⟨d0, hd0pos, hd0lt, hhd⟩
    have hb1 : Impl.strByteAt (formatInt (Int.negSucc m)) 1 =
        (Impl.digitChar d0).val.toUInt8 := by
      change Impl.strByteAt (String.ofList cs) 1 = _
      rw [strByteAt_ofList_ascii cs hascii 1 (by simp [cs]; omega)]
      simpa [cs] using congrArg (fun c : Char => c.val.toUInt8) hhd
    have hbn0 := digitChar_byte_toNat hd0lt
    have hge1 : (0x31 : UInt8) ≤ Impl.strByteAt (formatInt (Int.negSucc m)) 1 := by
      rw [hb1]; change 49 ≤ (Impl.digitChar d0).val.toUInt8.toNat; omega
    have hle9 : Impl.strByteAt (formatInt (Int.negSucc m)) 1 ≤ 0x39 := by
      rw [hb1]; change (Impl.digitChar d0).val.toUInt8.toNat ≤ 57; omega
    unfold isCanonicalDecimal isPosDecFrom
    simp only [hsz, hb0, beq_iff_eq, show (Impl.formatNatAux (m + 1) []).length + 1 ≠ 0 by omega,
      show (0x2d : UInt8) ≠ 0x30 by decide, ↓reduceIte,
      show 1 < (Impl.formatNatAux (m + 1) []).length + 1 by omega,
      Bool.and_eq_true, decide_eq_true_eq, hge1, hle9, and_self, true_and]
    rw [allDecBytes_iff]
    intro j hj
    have hij : 2 + j < cs.length := by simp [cs]; omega
    change (0x30 : UInt8) ≤ Impl.strByteAt (String.ofList cs) (2 + j) ∧
      Impl.strByteAt (String.ofList cs) (2 + j) ≤ 0x39
    rw [strByteAt_ofList_ascii cs hascii (2 + j) hij]
    have hmem : cs[2 + j]'hij ∈ Impl.formatNatAux (m + 1) [] := by
      have : cs[2 + j]'hij = (Impl.formatNatAux (m + 1) [])[1 + j]'(by omega) := by
        simp [cs, show 2 + j = (1 + j) + 1 by omega]
      rw [this]
      exact List.getElem_mem _
    rcases formatNatAux_digits (m + 1) _ hmem with ⟨d, hd, hceq⟩
    rw [hceq]
    exact digitChar_byte_bounds hd

theorem parseInt_formatInt (n : Int) : parseInt (formatInt n) = some n := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => decide +kernel
    | succ m =>
      let cs := Impl.formatNatAux (m + 1) []
      have hascii := formatNatAux_ascii (m + 1)
      have hne := formatNatAux_nonempty (m + 1)
      have hsz : (String.ofList cs).utf8ByteSize = cs.length :=
        utf8ByteSize_ofList_ascii cs hascii
      rcases formatNatAux_head_pos (m + 1) (by omega) with ⟨d0, hd0pos, hd0lt, hhd⟩
      have hb0 : Impl.strByteAt (String.ofList cs) 0 = (Impl.digitChar d0).val.toUInt8 := by
        rw [strByteAt_ofList_ascii cs hascii 0 hne, hhd]
      have hbn0 := digitChar_byte_toNat hd0lt
      have hnep : Impl.strByteAt (String.ofList cs) 0 ≠ 0x2b := by
        rw [hb0]; intro heq
        have := congrArg UInt8.toNat heq; rw [hbn0] at this; change d0 + 48 = 43 at this; omega
      have hnem : Impl.strByteAt (String.ofList cs) 0 ≠ 0x2d := by
        rw [hb0]; intro heq
        have := congrArg UInt8.toNat heq; rw [hbn0] at this; change d0 + 48 = 45 at this; omega
      have hne0 : Impl.strByteAt (String.ofList cs) 0 ≠ 0x30 := by
        rw [hb0]; intro heq
        have := congrArg UInt8.toNat heq; rw [hbn0] at this; change d0 + 48 = 48 at this; omega
      have hcsne : cs.length ≠ 0 := Nat.ne_of_gt hne
      have hne0b : (Impl.strByteAt (String.ofList cs) 0 == 0x30) = false := beq_false_of_ne hne0
      change Impl.parseInt (String.ofList cs) = some (Int.ofNat (m + 1))
      unfold Impl.parseInt Impl.parseSigned
      simp only [hsz, beq_iff_eq, hcsne, hnep, hnem, hne0b,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hpd := parseDecFrom_formatNatAux (String.ofList cs) 0 (m + 1) fun j hj => by
        simpa [cs] using strByteAt_ofList_ascii cs hascii j hj
      simp only [Nat.zero_add] at hpd
      rw [show Impl.parseDecFrom (String.ofList cs) none 0 cs.length = some (m + 1) from hpd]
      rfl
  | negSucc m =>
    let cs := '-' :: Impl.formatNatAux (m + 1) []
    have hascii : ∀ c ∈ cs, c.val < 0x80 := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hr
      · decide
      · exact formatNatAux_ascii (m + 1) c hr
    have hsz : (String.ofList cs).utf8ByteSize = 1 + (Impl.formatNatAux (m + 1) []).length := by
      rw [utf8ByteSize_ofList_ascii cs hascii]
      simp [cs, Nat.add_comm]
    have hb0 : Impl.strByteAt (String.ofList cs) 0 = 0x2d := by
      rw [strByteAt_ofList_ascii cs hascii 0 (by simp [cs])]
      rfl
    change Impl.parseInt (String.ofList cs) = some (Int.negSucc m)
    unfold Impl.parseInt Impl.parseSigned
    simp only [hsz, hb0, beq_iff_eq,
      show 1 + (Impl.formatNatAux (m + 1) []).length ≠ 0 by omega,
      show (0x2d : UInt8) ≠ 0x2b by decide, ↓reduceIte]
    have hpd := parseDecFrom_formatNatAux (String.ofList cs) 1 (m + 1) fun j hj => by
      rw [strByteAt_ofList_ascii cs hascii (1 + j) (by simp [cs]; omega)]
      simp [cs, Nat.add_comm]
    rw [hpd]
    rfl

theorem formatInt_injective : Function.Injective formatInt := by
  intro a b h
  have hp := congrArg parseInt h
  rw [parseInt_formatInt a, parseInt_formatInt b] at hp
  exact Option.some.inj hp

theorem formatInt_parseInt_canonical (s : String) (n : Int)
    (hc : isCanonicalDecimal s = true) (hp : parseInt s = some n) : formatInt n = s := by
  unfold isCanonicalDecimal at hc
  change Impl.parseInt s = some n at hp
  unfold Impl.parseInt Impl.parseSigned at hp
  by_cases hlen0 : s.utf8ByteSize == 0
  · simp [hlen0] at hc
  · simp only [hlen0, Bool.false_eq_true, ↓reduceIte] at hc hp
    have hszpos : 0 < s.utf8ByteSize := by
      have : s.utf8ByteSize ≠ 0 := by simpa using hlen0
      omega
    by_cases hb0_zero : Impl.strByteAt s 0 == 0x30
    · simp only [hb0_zero, ↓reduceIte, beq_iff_eq] at hc
      have hb0_eq : Impl.strByteAt s 0 = 0x30 := by simpa using hb0_zero
      simp only [hc, hb0_eq, beq_iff_eq,
        show (0x30 : UInt8) ≠ 0x2b by decide,
        show (0x30 : UInt8) ≠ 0x2d by decide,
        show ¬(2 ≤ 1) by omega,
        ↓reduceIte, Impl.parseDecFrom] at hp
      have hn : n = 0 := by simpa using hp.symm
      subst hn
      rw [formatInt_zero]
      apply string_ext_strByteAt
      · rw [hc]; rfl
      · intro i hi
        have hi0 : i = 0 := by
          have : ("0").utf8ByteSize = 1 := rfl
          omega
        subst hi0
        rw [hb0_eq]
        decide
    · by_cases hb0_neg : Impl.strByteAt s 0 == 0x2d
      · simp only [hb0_zero, hb0_neg, Bool.false_eq_true, ↓reduceIte] at hc
        have hb0_eq : Impl.strByteAt s 0 = 0x2d := by simpa using hb0_neg
        simp only [hb0_eq, beq_iff_eq, show (0x2d : UInt8) ≠ 0x2b by decide, ↓reduceIte] at hp
        rcases parseDecFrom_isPosDecFrom_format s 1 s.utf8ByteSize hc with ⟨v, hpd, hvpos, hvfmt⟩
        rw [hpd] at hp
        simp only [Option.map_some, ↓reduceIte, Option.some.injEq] at hp
        cases v with
        | zero => omega
        | succ k =>
          have hn : n = Int.negSucc k := by rw [← hp]; rfl
          subst hn
          let cs := '-' :: Impl.formatNatAux (k + 1) []
          have hascii : ∀ c ∈ cs, c.val < 0x80 := by
            intro c hmem
            rcases List.mem_cons.mp hmem with rfl | hr
            · decide
            · exact formatNatAux_ascii (k + 1) c hr
          have hfmt_len : (Impl.formatNatAux (k + 1) []).length = s.utf8ByteSize - 1 := by
            rw [hvfmt]; simp
          have hsz : (String.ofList cs).utf8ByteSize = s.utf8ByteSize := by
            rw [utf8ByteSize_ofList_ascii cs hascii]
            simp only [cs, List.length_cons, hfmt_len]
            omega
          apply string_ext_strByteAt hsz
          intro i hi
          have hics : i < cs.length := by
            rw [utf8ByteSize_ofList_ascii cs hascii] at hi; exact hi
          change Impl.strByteAt (String.ofList cs) i = Impl.strByteAt s i
          rw [strByteAt_ofList_ascii cs hascii i hics]
          cases i with
          | zero =>
            rw [hb0_eq]; rfl
          | succ j =>
            have hj : j < (Impl.formatNatAux (k + 1) []).length := by
              simp only [cs, List.length_cons] at hics; omega
            have hget : cs[j + 1]'hics = (Impl.formatNatAux (k + 1) [])[j]'hj := rfl
            rw [hget]
            have hch : (Impl.formatNatAux (k + 1) [])[j]'hj =
                Char.ofNat (Impl.strByteAt s (1 + j)).toNat := by
              have h1 : (Impl.formatNatAux (k + 1) [])[j]'hj =
                  ((List.range (s.utf8ByteSize - 1)).map
                    fun t => Char.ofNat (Impl.strByteAt s (1 + t)).toNat)[j]'(by simp; omega) := by
                congr 1
              rw [h1]
              simp
            have hblt : (Impl.strByteAt s (1 + j)).toNat < 0x80 := by
              unfold isPosDecFrom at hc
              split at hc
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                cases j with
                | zero =>
                  have : (Impl.strByteAt s 1).toNat ≤ 57 := hc.1.2
                  simp only [Nat.add_zero]
                  omega
                | succ j' =>
                  have hall := (allDecBytes_iff s 2 (s.utf8ByteSize - 2)).mp hc.2 j' (by omega)
                  have : (Impl.strByteAt s (2 + j')).toNat ≤ 57 := hall.2
                  rw [show 1 + (j' + 1) = 2 + j' by omega]
                  omega
              · simp at hc
            rw [hch]
            apply UInt8.toNat_inj.mp
            rw [char_ofNat_toUInt8 _ hblt]
            rw [show 1 + j = j + 1 by omega]
      · simp only [hb0_zero, hb0_neg, Bool.false_eq_true, ↓reduceIte] at hc
        have hb0_ne_plus : Impl.strByteAt s 0 ≠ 0x2b := by
          unfold isPosDecFrom at hc
          simp only [hszpos, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
          intro heq
          have : 49 ≤ (Impl.strByteAt s 0).toNat := hc.1.1
          rw [heq] at this
          change 49 ≤ 43 at this
          omega
        have hb0_zerob : (Impl.strByteAt s 0 == 0x30) = false := Bool.eq_false_iff.mpr hb0_zero
        simp only [beq_iff_eq, hb0_ne_plus,
          show Impl.strByteAt s 0 ≠ 0x2d by simpa using hb0_neg,
          hb0_zerob,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hp
        rcases parseDecFrom_isPosDecFrom_format s 0 s.utf8ByteSize hc with ⟨v, hpd, _, hvfmt⟩
        rw [hpd] at hp
        simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hp
        subst hp
        let cs := Impl.formatNatAux v []
        have hascii := formatNatAux_ascii v
        have hfmt_len : cs.length = s.utf8ByteSize := by
          change (Impl.formatNatAux v []).length = s.utf8ByteSize
          rw [hvfmt]; simp
        have hsz : (String.ofList cs).utf8ByteSize = s.utf8ByteSize := by
          rw [utf8ByteSize_ofList_ascii cs hascii, hfmt_len]
        apply string_ext_strByteAt hsz
        intro i hi
        have hics : i < cs.length := by
          rw [utf8ByteSize_ofList_ascii cs hascii] at hi; exact hi
        change Impl.strByteAt (String.ofList cs) i = Impl.strByteAt s i
        rw [strByteAt_ofList_ascii cs hascii i hics]
        have hch : cs[i]'hics = Char.ofNat (Impl.strByteAt s i).toNat := by
          have h1 : (Impl.formatNatAux v [])[i]'hics =
              ((List.range (s.utf8ByteSize - 0)).map
                fun t => Char.ofNat (Impl.strByteAt s (0 + t)).toNat)[i]'(by simp; omega) := by
            congr 1
          simpa [cs] using h1
        have hblt : (Impl.strByteAt s i).toNat < 0x80 := by
          unfold isPosDecFrom at hc
          simp only [hszpos, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
          cases i with
          | zero =>
            have : (Impl.strByteAt s 0).toNat ≤ 57 := hc.1.2
            omega
          | succ j =>
            have hall := (allDecBytes_iff s 1 (s.utf8ByteSize - 1)).mp hc.2 j (by omega)
            have : (Impl.strByteAt s (1 + j)).toNat ≤ 57 := hall.2
            rw [show j + 1 = 1 + j by omega]
            omega
        rw [hch]
        apply UInt8.toNat_inj.mp
        exact char_ofNat_toUInt8 _ hblt

theorem parseInt_iff_formatInt_of_canonical (s : String) (n : Int)
    (hc : isCanonicalDecimal s = true) : parseInt s = some n ↔ formatInt n = s := by
  constructor
  · exact formatInt_parseInt_canonical s n hc
  · intro h
    rw [← h]
    exact parseInt_formatInt n

theorem parseInt64_iff_parseInt (s : String) (x : Int64) :
    parseInt64 s = some x ↔ parseInt s = some x.toInt := by
  change Impl.parseInt64 s = some x ↔ Impl.parseInt s = some x.toInt
  unfold Impl.parseInt64 Impl.parseInt
  constructor
  · intro h
    rcases Option.map_eq_some_iff.mp h with ⟨⟨neg, k⟩, hs, hx⟩
    rcases (parseSigned_bounded s Impl.int64MaxMag Impl.int64MinMag neg k).mp hs with ⟨hu, hk⟩
    rw [hu, Option.map_some, Option.some.injEq]
    subst hx
    cases neg with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hk ⊢
      have hlt : k < 2 ^ 63 := by change k ≤ 9223372036854775807 at hk; omega
      exact (Int64.toInt_ofNat_of_lt hlt).symm
    | true =>
      simp only [↓reduceIte] at hk ⊢
      have hle : k ≤ 2 ^ 63 := by change k ≤ 9223372036854775808 at hk; omega
      exact (Int64.toInt_neg_ofNat_of_le hle).symm
  · intro h
    rcases Option.map_eq_some_iff.mp h with ⟨⟨neg, k⟩, hu, hto⟩
    rcases int64_toInt_bounds x with ⟨hlo, hhi⟩
    cases neg with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hto
      have hto' : (k : Int) = x.toInt := hto
      have hk : k ≤ Impl.int64MaxMag := by change k ≤ 9223372036854775807; omega
      have hs := (parseSigned_bounded s Impl.int64MaxMag Impl.int64MinMag false k).mpr ⟨hu, hk⟩
      rw [hs, Option.map_some, Option.some.injEq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply Int64.toInt.inj
      have hlt : k < 2 ^ 63 := by change k ≤ 9223372036854775807 at hk; omega
      rw [Int64.toInt_ofNat_of_lt hlt]
      exact hto
    | true =>
      simp only [↓reduceIte] at hto
      have hto' : -(k : Int) = x.toInt := hto
      have hk : k ≤ Impl.int64MinMag := by change k ≤ 9223372036854775808; omega
      have hs := (parseSigned_bounded s Impl.int64MaxMag Impl.int64MinMag true k).mpr ⟨hu, hk⟩
      rw [hs, Option.map_some, Option.some.injEq]
      simp only [↓reduceIte]
      apply Int64.toInt.inj
      have hle : k ≤ 2 ^ 63 := by change k ≤ 9223372036854775808 at hk; omega
      rw [Int64.toInt_neg_ofNat_of_le hle]
      exact hto

theorem parseInt64_formatInt (x : Int64) : parseInt64 (formatInt x.toInt) = some x := by
  rw [parseInt64_iff_parseInt]
  exact parseInt_formatInt x.toInt

theorem parseInt64_bounds (s : String) (x : Int64) (_h : parseInt64 s = some x) :
    (-9223372036854775808 : Int) ≤ x.toInt ∧ x.toInt ≤ 9223372036854775807 :=
  int64_toInt_bounds x

theorem parseInt64_of_out_of_bounds (s : String) (n : Int) (h : parseInt s = some n)
    (ho : n < -9223372036854775808 ∨ 9223372036854775807 < n) : parseInt64 s = none := by
  cases h64 : parseInt64 s with
  | none => rfl
  | some x =>
    have hx := (parseInt64_iff_parseInt s x).mp h64
    have heq : n = x.toInt := Option.some.inj (h.symm.trans hx)
    rcases int64_toInt_bounds x with ⟨hlo, hhi⟩
    omega

theorem parseInt_eq_some_iff (s : String) (n : Int) : parseInt s = some n ↔ ValidIntLit s n := by
  have hbytes : s.toByteArray.data.toList = sliceBytes s 0 s.utf8ByteSize := by
    simpa using (sliceBytes_eq_drop s 0 s.utf8ByteSize (Nat.zero_add _)).symm
  unfold ValidIntLit
  rw [hbytes]
  change Impl.parseInt s = some n ↔ _
  unfold Impl.parseInt Impl.parseSigned
  by_cases h0 : s.utf8ByteSize = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.map_none, reduceCtorEq, sliceBytes,
      false_iff]
    intro hv
    cases hv with
    | decUnsigned hm => exact decMagBytes_nil_false hm
  · have h0b : (s.utf8ByteSize == 0) = false := beq_false_of_ne h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte]
    have hsplit1 : sliceBytes s 0 s.utf8ByteSize =
        Impl.strByteAt s 0 :: sliceBytes s 1 (s.utf8ByteSize - 1) := by
      have : s.utf8ByteSize = (s.utf8ByteSize - 1) + 1 := by omega
      conv => lhs; rw [this, sliceBytes]
    by_cases hp : Impl.strByteAt s 0 = 0x2b
    · simp only [hp, beq_self_eq_true, ↓reduceIte, Option.map_map]
      rw [hsplit1, hp]
      constructor
      · intro h
        rcases Option.map_eq_some_iff.mp h with ⟨k, hk, rfl⟩
        rcases (parseDecFrom_eq_some_iff s 1 s.utf8ByteSize k).mp hk with ⟨ds, hmag, rfl⟩
        exact ValidIntLitBytes.decPlus hmag
      · intro hv
        cases hv with
        | decUnsigned hm =>
          rcases hm with ⟨heq, _⟩ | ⟨d0, rest, rfl, _, hseq⟩
          · exact absurd (List.cons.inj heq).1 (by decide)
          · have hbd := (isBaseDigit_ten_iff 0x2b d0).mp (decMagBytes_head_digit hseq)
            exact absurd hbd.1 (by decide)
        | decPlus hm =>
          have hk := (parseDecFrom_eq_some_iff s 1 s.utf8ByteSize (evalDigits 10 _)).mpr
            ⟨_, hm, rfl⟩
          simp [hk]
    · have hpb : (Impl.strByteAt s 0 == 0x2b) = false := beq_false_of_ne hp
      simp only [hpb, Bool.false_eq_true, ↓reduceIte]
      by_cases hm : Impl.strByteAt s 0 = 0x2d
      · simp only [hm, beq_self_eq_true, ↓reduceIte, Option.map_map]
        rw [hsplit1, hm]
        constructor
        · intro h
          rcases Option.map_eq_some_iff.mp h with ⟨k, hk, rfl⟩
          rcases (parseDecFrom_eq_some_iff s 1 s.utf8ByteSize k).mp hk with ⟨ds, hmag, rfl⟩
          exact ValidIntLitBytes.decMinus hmag
        · intro hv
          cases hv with
          | decUnsigned hmag =>
            rcases hmag with ⟨heq, _⟩ | ⟨d0, rest, rfl, _, hseq⟩
            · exact absurd (List.cons.inj heq).1 (by decide)
            · have hbd := (isBaseDigit_ten_iff 0x2d d0).mp (decMagBytes_head_digit hseq)
              exact absurd hbd.1 (by decide)
          | decMinus hmag =>
            have hk := (parseDecFrom_eq_some_iff s 1 s.utf8ByteSize (evalDigits 10 _)).mpr
              ⟨_, hmag, rfl⟩
            simp [hk]
      · have hmb : (Impl.strByteAt s 0 == 0x2d) = false := beq_false_of_ne hm
        simp only [hmb, Bool.false_eq_true, ↓reduceIte]
        by_cases hz : Impl.strByteAt s 0 = 0x30 ∧ 2 ≤ s.utf8ByteSize
        · rcases hz with ⟨hz0, hge2⟩
          have hsplit2 : sliceBytes s 0 s.utf8ByteSize =
              0x30 :: Impl.strByteAt s 1 :: sliceBytes s 2 (s.utf8ByteSize - 2) := by
            have : s.utf8ByteSize - 1 = (s.utf8ByteSize - 2) + 1 := by omega
            rw [hsplit1, hz0, this, sliceBytes]
          have hnoDec : ∀ ds, ¬DecMagBytes
              (0x30 :: Impl.strByteAt s 1 :: sliceBytes s 2 (s.utf8ByteSize - 2)) ds := by
            intro ds hmag
            rcases hmag with ⟨heq, _⟩ | ⟨d0, rest, rfl, hge1, hseq⟩
            · cases (List.cons.inj heq).2
            · have hbd := (isBaseDigit_ten_iff 0x30 d0).mp (decMagBytes_head_digit hseq)
              have : d0 = 0 := hbd.2.2
              omega
          simp only [hz0, beq_self_eq_true, decide_eq_true hge2, Bool.and_true, ↓reduceIte]
          rw [hsplit2]
          by_cases hx : Impl.strByteAt s 1 = 0x78 ∨ Impl.strByteAt s 1 = 0x58
          · have hxb : (Impl.strByteAt s 1 == 0x78 || Impl.strByteAt s 1 == 0x58) = true := by
              rcases hx with h | h <;> simp [h]
            simp only [hxb, ↓reduceIte, Option.map_map]
            constructor
            · intro h
              rcases Option.map_eq_some_iff.mp h with ⟨k, hk, rfl⟩
              rcases (scanDigits_eq_some_iff s 16 2 (s.utf8ByteSize - 2) 0 true k).mp hk with
                ⟨ds, hseq, rfl⟩
              simp only [ScanSeq, ↓reduceIte] at hseq
              simpa [Nat.zero_mul, Nat.zero_add] using ValidIntLitBytes.hex hx hseq
            · intro hv
              cases hv with
              | decUnsigned hmag => exact absurd hmag (hnoDec _)
              | @hex _ _ ds _ hseq =>
                have hk := (scanDigits_eq_some_iff s 16 2 (s.utf8ByteSize - 2) 0 true
                  (evalDigits 16 ds)).mpr ⟨ds, by simpa [ScanSeq] using hseq, by simp⟩
                simp [hk]
              | oct h _ => rcases hx with hx | hx <;> rcases h with h | h <;>
                  exact absurd (hx.symm.trans h) (by decide)
              | bin h _ => rcases hx with hx | hx <;> rcases h with h | h <;>
                  exact absurd (hx.symm.trans h) (by decide)
          · have hxb : (Impl.strByteAt s 1 == 0x78 || Impl.strByteAt s 1 == 0x58) = false := by
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
              exact ⟨fun h => hx (Or.inl h), fun h => hx (Or.inr h)⟩
            simp only [hxb, Bool.false_eq_true, ↓reduceIte]
            by_cases ho : Impl.strByteAt s 1 = 0x6f ∨ Impl.strByteAt s 1 = 0x4f
            · have hob : (Impl.strByteAt s 1 == 0x6f || Impl.strByteAt s 1 == 0x4f) = true := by
                rcases ho with h | h <;> simp [h]
              simp only [hob, ↓reduceIte, Option.map_map]
              constructor
              · intro h
                rcases Option.map_eq_some_iff.mp h with ⟨k, hk, rfl⟩
                rcases (scanDigits_eq_some_iff s 8 2 (s.utf8ByteSize - 2) 0 true k).mp hk with
                  ⟨ds, hseq, rfl⟩
                simp only [ScanSeq, ↓reduceIte] at hseq
                simpa [Nat.zero_mul, Nat.zero_add] using ValidIntLitBytes.oct ho hseq
              · intro hv
                cases hv with
                | decUnsigned hmag => exact absurd hmag (hnoDec _)
                | hex h _ => exact absurd h hx
                | @oct _ _ ds _ hseq =>
                  have hk := (scanDigits_eq_some_iff s 8 2 (s.utf8ByteSize - 2) 0 true
                    (evalDigits 8 ds)).mpr ⟨ds, by simpa [ScanSeq] using hseq, by simp⟩
                  simp [hk]
                | bin h _ => rcases ho with ho | ho <;> rcases h with h | h <;>
                    exact absurd (ho.symm.trans h) (by decide)
            · have hob : (Impl.strByteAt s 1 == 0x6f || Impl.strByteAt s 1 == 0x4f) = false := by
                simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                exact ⟨fun h => ho (Or.inl h), fun h => ho (Or.inr h)⟩
              simp only [hob, Bool.false_eq_true, ↓reduceIte]
              by_cases hb : Impl.strByteAt s 1 = 0x62 ∨ Impl.strByteAt s 1 = 0x42
              · have hbb : (Impl.strByteAt s 1 == 0x62 || Impl.strByteAt s 1 == 0x42) = true := by
                  rcases hb with h | h <;> simp [h]
                simp only [hbb, ↓reduceIte, Option.map_map]
                constructor
                · intro h
                  rcases Option.map_eq_some_iff.mp h with ⟨k, hk, rfl⟩
                  rcases (scanDigits_eq_some_iff s 2 2 (s.utf8ByteSize - 2) 0 true k).mp hk with
                    ⟨ds, hseq, rfl⟩
                  simp only [ScanSeq, ↓reduceIte] at hseq
                  simpa [Nat.zero_mul, Nat.zero_add] using ValidIntLitBytes.bin hb hseq
                · intro hv
                  cases hv with
                  | decUnsigned hmag => exact absurd hmag (hnoDec _)
                  | hex h _ => exact absurd h hx
                  | oct h _ => exact absurd h ho
                  | @bin _ _ ds _ hseq =>
                    have hk := (scanDigits_eq_some_iff s 2 2 (s.utf8ByteSize - 2) 0 true
                      (evalDigits 2 ds)).mpr ⟨ds, by simpa [ScanSeq] using hseq, by simp⟩
                    simp [hk]
              · have hbb : (Impl.strByteAt s 1 == 0x62 || Impl.strByteAt s 1 == 0x42) = false := by
                  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                  exact ⟨fun h => hb (Or.inl h), fun h => hb (Or.inr h)⟩
                simp only [hbb, Bool.false_eq_true, ↓reduceIte, Option.map_none, reduceCtorEq,
                  false_iff]
                intro hv
                cases hv with
                | decUnsigned hmag => exact hnoDec _ hmag
                | hex h _ => exact hx h
                | oct h _ => exact ho h
                | bin h _ => exact hb h
        · have hzb : (Impl.strByteAt s 0 == 0x30 && decide (2 ≤ s.utf8ByteSize)) = false := by
            by_cases hc : Impl.strByteAt s 0 = 0x30
            · have : ¬(2 ≤ s.utf8ByteSize) := fun h => hz ⟨hc, h⟩
              simp [hc, this]
            · simp [beq_false_of_ne hc]
          simp only [hzb, Bool.false_eq_true, ↓reduceIte, Option.map_map]
          have hlen_slice : ∀ i r, (sliceBytes s i r).length = r := by
            intro i r; induction r generalizing i with
            | zero => rfl
            | succ r ih => simp [sliceBytes, ih]
          constructor
          · intro h
            rcases Option.map_eq_some_iff.mp h with ⟨k, hk, rfl⟩
            rcases (parseDecFrom_eq_some_iff s 0 s.utf8ByteSize k).mp hk with ⟨ds, hmag, rfl⟩
            simpa only [Nat.sub_zero, Function.comp_def, Bool.false_eq_true, ↓reduceIte] using
              ValidIntLitBytes.decUnsigned hmag
          · intro hv
            generalize hxs : sliceBytes s 0 s.utf8ByteSize = xs at hv
            cases hv with
            | @decUnsigned _ ds hmag =>
              subst hxs
              have hk := (parseDecFrom_eq_some_iff s 0 s.utf8ByteSize (evalDigits 10 ds)).mpr
                ⟨ds, by simpa only [Nat.sub_zero] using hmag, rfl⟩
              simp [hk]
            | decPlus _ =>
              rw [hsplit1] at hxs
              exact absurd (List.cons.inj hxs).1 hp
            | decMinus _ =>
              rw [hsplit1] at hxs
              exact absurd (List.cons.inj hxs).1 hm
            | hex _ _ =>
              have hlen := congrArg List.length hxs
              rw [hlen_slice] at hlen
              rw [hsplit1] at hxs
              exact absurd ⟨(List.cons.inj hxs).1, by simp at hlen; omega⟩ hz
            | oct _ _ =>
              have hlen := congrArg List.length hxs
              rw [hlen_slice] at hlen
              rw [hsplit1] at hxs
              exact absurd ⟨(List.cons.inj hxs).1, by simp at hlen; omega⟩ hz
            | bin _ _ =>
              have hlen := congrArg List.length hxs
              rw [hlen_slice] at hlen
              rw [hsplit1] at hxs
              exact absurd ⟨(List.cons.inj hxs).1, by simp at hlen; omega⟩ hz

theorem parseInt64_eq_some_iff (s : String) (x : Int64) :
    parseInt64 s = some x ↔ ValidIntLit s x.toInt :=
  (parseInt64_iff_parseInt s x).trans (parseInt_eq_some_iff s x.toInt)

theorem validIntLit_det {s : String} {n₁ n₂ : Int}
    (h1 : ValidIntLit s n₁) (h2 : ValidIntLit s n₂) : n₁ = n₂ := by
  have e1 := (parseInt_eq_some_iff s n₁).mpr h1
  exact Option.some.inj (e1.symm.trans ((parseInt_eq_some_iff s n₂).mpr h2))

theorem parseInt_rejects_non_ascii (s : String) (i : Nat) (h : i < s.utf8ByteSize)
    (hb : 0x80 ≤ s.getUTF8Byte ⟨i⟩ h) : parseInt s = none := by
  cases hp : parseInt s with
  | none => rfl
  | some n =>
    have ⟨_, hhi⟩ := validIntLit_byte_bounds ((parseInt_eq_some_iff s n).mp hp) i h
    have : 0x80 ≤ (s.getUTF8Byte ⟨i⟩ h).toNat := hb
    have : (s.getUTF8Byte ⟨i⟩ h).toNat ≤ 0x78 := hhi
    omega

theorem parseInt_rejects_whitespace (s : String) (i : Nat) (h : i < s.utf8ByteSize)
    (hb : isAsciiWhitespace (s.getUTF8Byte ⟨i⟩ h) = true) : parseInt s = none := by
  cases hp : parseInt s with
  | none => rfl
  | some n =>
    have ⟨hlo, _⟩ := validIntLit_byte_bounds ((parseInt_eq_some_iff s n).mp hp) i h
    unfold isAsciiWhitespace at hb
    simp only [Bool.or_eq_true, beq_iff_eq] at hb
    rcases hb with (((((heq | heq) | heq) | heq) | heq) | heq) <;>
      · rw [heq] at hlo; exact absurd hlo (by decide)

theorem vec_parseInt_zero : parseInt "0" = some 0 := by decide +kernel
theorem vec_parseInt_plus_zero : parseInt "+0" = some 0 := by decide +kernel
theorem vec_parseInt_minus_zero : parseInt "-0" = some 0 := by decide +kernel
theorem vec_parseInt_plus_42 : parseInt "+42" = some 42 := by decide +kernel
theorem vec_parseInt_minus_1000 : parseInt "-1_000" = some (-1000) := by decide +kernel
theorem vec_parseInt_hex_lower : parseInt "0xdead_beef" = some 0xdeadbeef := by decide +kernel
theorem vec_parseInt_hex_upper : parseInt "0X00_FF" = some 255 := by decide +kernel
theorem vec_parseInt_oct_lower : parseInt "0o755" = some 493 := by decide +kernel
theorem vec_parseInt_oct_upper : parseInt "0O0_07" = some 7 := by decide +kernel
theorem vec_parseInt_bin_lower : parseInt "0b1101_0" = some 26 := by decide +kernel
theorem vec_parseInt_bin_upper : parseInt "0B0" = some 0 := by decide +kernel

theorem vec_parseInt64_min : parseInt64 "-9223372036854775808" = some Int64.minValue := by
  decide +kernel
theorem vec_parseInt64_max : parseInt64 "9223372036854775807" = some Int64.maxValue := by
  decide +kernel
theorem vec_parseInt64_underflow : parseInt64 "-9223372036854775809" = none := by
  decide +kernel
theorem vec_parseInt64_overflow : parseInt64 "9223372036854775808" = none := by
  decide +kernel
theorem vec_parseInt64_hex_overflow : parseInt64 "0x8000000000000000" = none := by
  decide +kernel

theorem vec_parseInt_underflow_exact : parseInt "-9223372036854775809" = some (-9223372036854775809) := by
  decide +kernel
theorem vec_parseInt_overflow_exact : parseInt "9223372036854775808" = some 9223372036854775808 := by
  decide +kernel
theorem vec_parseInt_hex_overflow_exact : parseInt "0x8000000000000000" = some 9223372036854775808 := by
  decide +kernel

theorem vec_formatInt_minus_1000 : formatInt (-1000) = "-1000" := by decide +kernel
theorem vec_formatInt_int64_min : formatInt Int64.minValue.toInt = "-9223372036854775808" := by
  decide +kernel
theorem vec_formatInt_int64_max : formatInt Int64.maxValue.toInt = "9223372036854775807" := by
  decide +kernel

theorem vec_reject_plus : parseInt "+" = none := by decide +kernel
theorem vec_reject_minus : parseInt "-" = none := by decide +kernel
theorem vec_reject_00 : parseInt "00" = none := by decide +kernel
theorem vec_reject_01 : parseInt "01" = none := by decide +kernel
theorem vec_reject_minus_00 : parseInt "-00" = none := by decide +kernel
theorem vec_reject_plus_01 : parseInt "+01" = none := by decide +kernel
theorem vec_reject_0_0 : parseInt "0_0" = none := by decide +kernel
theorem vec_reject_0_1 : parseInt "0_1" = none := by decide +kernel
theorem vec_reject_0_trail : parseInt "0_" = none := by decide +kernel
theorem vec_reject_1_trail : parseInt "1_" = none := by decide +kernel
theorem vec_reject_lead_sep : parseInt "_1" = none := by decide +kernel
theorem vec_reject_double_sep : parseInt "1__0" = none := by decide +kernel
theorem vec_reject_plus_sep : parseInt "+_1" = none := by decide +kernel
theorem vec_reject_minus_sep : parseInt "-_1" = none := by decide +kernel
theorem vec_reject_plus_hex : parseInt "+0x1" = none := by decide +kernel
theorem vec_reject_minus_hex : parseInt "-0x1" = none := by decide +kernel
theorem vec_reject_minus_oct : parseInt "-0o7" = none := by decide +kernel
theorem vec_reject_plus_bin : parseInt "+0b1" = none := by decide +kernel
theorem vec_reject_empty_hex : parseInt "0x" = none := by decide +kernel
theorem vec_reject_empty_oct : parseInt "0o" = none := by decide +kernel
theorem vec_reject_empty_bin : parseInt "0b" = none := by decide +kernel
theorem vec_reject_hex_lead_sep : parseInt "0x_1" = none := by decide +kernel
theorem vec_reject_hex_trail_sep : parseInt "0x1_" = none := by decide +kernel
theorem vec_reject_sep_before_x : parseInt "0_x1" = none := by decide +kernel
theorem vec_reject_oct_8 : parseInt "0o8" = none := by decide +kernel
theorem vec_reject_bin_2 : parseInt "0b2" = none := by decide +kernel
theorem vec_reject_lead_space : parseInt " 1" = none := by decide +kernel
theorem vec_reject_trail_space : parseInt "1 " = none := by decide +kernel
theorem vec_reject_trail_newline : parseInt "1\n" = none := by decide +kernel
theorem vec_reject_dec_alpha : parseInt "1a" = none := by decide +kernel
theorem vec_reject_float : parseInt "1.0" = none := by decide +kernel
theorem vec_reject_non_ascii : parseInt "é" = none := by decide +kernel

end LeanSweProofs.Pure.NumParse
