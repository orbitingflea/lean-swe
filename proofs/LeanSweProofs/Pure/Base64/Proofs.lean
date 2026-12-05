import LeanSwe.Pure.Base64.Interface

namespace LeanSweProofs.Pure.Base64

open LeanSwe.Pure.Base64

theorem encode_eq (data : ByteArray) : encode data = encodeWith .standard data := rfl

theorem decode_eq (s : String) : decode s = decodeWith .standard s := rfl

theorem encodeUrl_eq (data : ByteArray) : encodeUrl data = encodeWith .urlSafe data := rfl

theorem decodeUrl_eq (s : String) : decodeUrl s = decodeWith .urlSafe s := rfl

theorem encodeWith_empty (v : Variant) : encodeWith v ByteArray.empty = "" := by
  cases v <;> rfl

theorem decodeWith_empty (v : Variant) : decodeWith v "" = some ByteArray.empty := by
  cases v <;> rfl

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

private theorem byteArray_getElem_push (bs : ByteArray) (b : UInt8) (i : Nat)
    (hi : i < (bs.push b).size) :
    (bs.push b)[i] = if h : i < bs.size then bs[i] else b := by
  cases bs with
  | mk data =>
    exact Array.getElem_push hi

private theorem byteAt_push (bs : ByteArray) (b : UInt8) (i : Nat) :
    Impl.byteAt (bs.push b) i =
      if i < bs.size then Impl.byteAt bs i
      else if i = bs.size then b
      else 0 := by
  unfold Impl.byteAt
  by_cases h1 : i < bs.size
  · have h2 : i < (bs.push b).size := by rw [ByteArray.size_push]; omega
    simp only [h1, h2, ↓reduceDIte, ↓reduceIte, byteArray_getElem_push]
  · by_cases h2 : i = bs.size
    · subst h2
      have h3 : bs.size < (bs.push b).size := by rw [ByteArray.size_push]; omega
      simp only [h3, ↓reduceDIte, h1, ↓reduceIte, byteArray_getElem_push]
    · have h3 : ¬(i < (bs.push b).size) := by rw [ByteArray.size_push]; omega
      simp only [h3, ↓reduceDIte, h1, h2, ↓reduceIte]

private theorem byteAt_eq_getElem (bs : ByteArray) (i : Nat) (h : i < bs.size) :
    Impl.byteAt bs i = bs[i] := by
  simp [Impl.byteAt, h]

private theorem strByteAt_eq_getUTF8Byte (s : String) (i : Nat) (h : i < s.utf8ByteSize) :
    Impl.strByteAt s i = s.getUTF8Byte ⟨i⟩ h := by
  simp [Impl.strByteAt, h]

private theorem toByteArray_push_ascii (s : String) (c : Char) (hc : c.val < 0x80) :
    (s.push c).toByteArray = s.toByteArray.push c.val.toUInt8 := by
  have hle : c.val.toNat ≤ 127 := Nat.le_of_lt_succ (show c.val.toNat < 128 from hc)
  have hbyte : UInt8.ofNat c.val.toNat = c.val.toUInt8 :=
    UInt8.toNat_inj.mp (by change c.val.toNat % 256 = c.val.toNat % 256; rfl)
  rw [String.toByteArray_push]
  cases hba : s.toByteArray with
  | mk d =>
    cases d with
    | mk l =>
      have happ : ByteArray.mk ⟨l⟩ ++ [c].utf8Encode =
          ByteArray.mk ⟨l ++ List.flatMap String.utf8EncodeChar [c]⟩ := rfl
      have hpush : (ByteArray.mk ⟨l⟩).push c.val.toUInt8 = ByteArray.mk ⟨l ++ [c.val.toUInt8]⟩ := by
        show ByteArray.mk ((Array.mk l).push c.val.toUInt8) = ByteArray.mk ⟨l ++ [c.val.toUInt8]⟩
        congr 1
        apply Array.ext'
        simp
      rw [happ, hpush]
      congr 1
      apply Array.ext'
      change l ++ (String.utf8EncodeChar c ++ []) = l ++ [c.val.toUInt8]
      simp only [List.append_nil, String.utf8EncodeChar, hle, ↓reduceIte, hbyte]

private theorem utf8ByteSize_push_ascii (s : String) (c : Char) (hc : c.val < 0x80) :
    (s.push c).utf8ByteSize = s.utf8ByteSize + 1 := by
  rw [← String.size_toByteArray, toByteArray_push_ascii s c hc,
      ByteArray.size_push, String.size_toByteArray]

private theorem strByteAt_push_ascii (s : String) (c : Char) (hc : c.val < 0x80) (i : Nat) :
    Impl.strByteAt (s.push c) i =
      if i < s.utf8ByteSize then Impl.strByteAt s i
      else if i = s.utf8ByteSize then c.val.toUInt8
      else 0 := by
  have hsz : (s.push c).utf8ByteSize = s.utf8ByteSize + 1 := utf8ByteSize_push_ascii s c hc
  have hba : (s.push c).toByteArray = s.toByteArray.push c.val.toUInt8 :=
    toByteArray_push_ascii s c hc
  unfold Impl.strByteAt
  by_cases h1 : i < s.utf8ByteSize
  · have h2 : i < (s.push c).utf8ByteSize := by omega
    simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
    rw [String.getUTF8Byte_eq_getElem, String.getUTF8Byte_eq_getElem]
    have hidx : ∀ (ba : ByteArray) (heq : (s.push c).toByteArray = ba) (hi : i < ba.size),
        (s.push c).toByteArray[i]'(by rw [String.size_toByteArray]; exact h2) = ba[i]'hi := by
      intro ba heq _; subst heq; rfl
    rw [hidx _ hba (by rw [ByteArray.size_push, String.size_toByteArray]; omega),
        byteArray_getElem_push]
    simp [String.size_toByteArray, h1]
  · by_cases h2 : i = s.utf8ByteSize
    · subst h2
      have h3 : s.utf8ByteSize < (s.push c).utf8ByteSize := by omega
      simp only [h1, h3, ↓reduceDIte, ↓reduceIte]
      rw [String.getUTF8Byte_eq_getElem]
      have hidx : ∀ (ba : ByteArray) (heq : (s.push c).toByteArray = ba)
          (hi : s.utf8ByteSize < ba.size),
          (s.push c).toByteArray[s.utf8ByteSize]'(by rw [String.size_toByteArray]; exact h3) =
            ba[s.utf8ByteSize]'hi := by
        intro ba heq _; subst heq; rfl
      rw [hidx _ hba (by rw [ByteArray.size_push, String.size_toByteArray]; omega),
          byteArray_getElem_push]
      simp [String.size_toByteArray]
    · have h3 : ¬(i < (s.push c).utf8ByteSize) := by omega
      simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]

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
  have hv : n.isValidChar := by
    unfold Nat.isValidChar
    exact Or.inl (by omega)
  simp [Char.ofNat, Char.ofNatAux, hv]

private theorem char_ofNat_toUInt8 (n : Nat) (hn : n < 0x80) :
    (Char.ofNat n).val.toUInt8.toNat = n := by
  rw [UInt32.toNat_toUInt8, char_ofNat_val_lt n hn]
  omega

private theorem encodeChar_ascii (v : Variant) (x : UInt8) :
    (Impl.encodeChar v x).val < 0x80 := by
  change (Impl.encodeChar v x).val.toNat < 0x80
  unfold Impl.encodeChar
  by_cases h1 : x < 26
  · have : x.toNat < 26 := h1
    simp only [h1, ↓reduceIte]; rw [char_ofNat_val_lt _ (by omega)]; omega
  · by_cases h2 : x < 52
    · have : x.toNat < 52 := h2
      simp only [h1, h2, ↓reduceIte]; rw [char_ofNat_val_lt _ (by omega)]; omega
    · by_cases h3 : x < 62
      · have : ¬(x.toNat < 52) := h2; have : x.toNat < 62 := h3
        simp only [h1, h2, h3, ↓reduceIte]; rw [char_ofNat_val_lt _ (by omega)]; omega
      · by_cases h4 : x == 62
        · simp only [h1, h2, h3, h4, ↓reduceIte]; cases v <;> decide
        · simp only [h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true]; cases v <;> decide

private theorem encodeChar_byte_lt_0x80 (v : Variant) (x : UInt8) :
    (Impl.encodeChar v x).val.toUInt8 < 0x80 := by
  change (Impl.encodeChar v x).val.toUInt8.toNat < 0x80
  have h : (Impl.encodeChar v x).val.toNat < 0x80 := encodeChar_ascii v x
  rw [UInt32.toNat_toUInt8]
  omega

private theorem encodeChar_ne_pad (v : Variant) (x : UInt8) :
    (Impl.encodeChar v x).val.toUInt8 ≠ 0x3d := by
  intro heq
  have hn : (Impl.encodeChar v x).val.toUInt8.toNat = 0x3d := congrArg UInt8.toNat heq
  unfold Impl.encodeChar at hn
  by_cases h1 : x < 26
  · have : x.toNat < 26 := h1
    simp only [h1, ↓reduceIte] at hn; rw [char_ofNat_toUInt8 _ (by omega)] at hn; omega
  · by_cases h2 : x < 52
    · have : ¬(x.toNat < 26) := h1; have : x.toNat < 52 := h2
      simp only [h1, h2, ↓reduceIte] at hn; rw [char_ofNat_toUInt8 _ (by omega)] at hn; omega
    · by_cases h3 : x < 62
      · have : ¬(x.toNat < 52) := h2; have : x.toNat < 62 := h3
        simp only [h1, h2, h3, ↓reduceIte] at hn; rw [char_ofNat_toUInt8 _ (by omega)] at hn; omega
      · by_cases h4 : x == 62
        · simp only [h1, h2, h3, h4, ↓reduceIte] at hn; cases v <;> simp at hn
        · simp only [h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true] at hn; cases v <;> simp at hn

private theorem decodeByte_encodeChar (v : Variant) (x : UInt8) (hx : x < 64) :
    Impl.decodeByte v (Impl.encodeChar v x).val.toUInt8 = some x := by
  have hxn : x.toNat < 64 := hx
  unfold Impl.encodeChar
  by_cases h1 : x < 26
  · have : x.toNat < 26 := h1
    simp only [h1, ↓reduceIte]
    unfold Impl.decodeByte
    have hb : (Char.ofNat (x.toNat + 65)).val.toUInt8.toNat = x.toNat + 65 :=
      char_ofNat_toUInt8 _ (by omega)
    have hc1 : (0x41 <= (Char.ofNat (x.toNat + 65)).val.toUInt8 &&
        (Char.ofNat (x.toNat + 65)).val.toUInt8 <= 0x5a) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb]
      change 65 ≤ x.toNat + 65 ∧ x.toNat + 65 ≤ 90; omega
    simp only [hc1, ↓reduceIte]
    congr 1
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, hb]; change 65 ≤ _; omega), hb]
    change x.toNat + 65 - 65 = x.toNat; omega
  · by_cases h2 : x < 52
    · have : ¬(x.toNat < 26) := h1; have : x.toNat < 52 := h2
      simp only [h1, h2, ↓reduceIte]
      unfold Impl.decodeByte
      have hb : (Char.ofNat (x.toNat + 71)).val.toUInt8.toNat = x.toNat + 71 :=
        char_ofNat_toUInt8 _ (by omega)
      have hc1 : (0x41 <= (Char.ofNat (x.toNat + 71)).val.toUInt8 &&
          (Char.ofNat (x.toNat + 71)).val.toUInt8 <= 0x5a) = false := by
        simp only [Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not,
          UInt8.le_iff_toNat_le, hb]
        intro _; change ¬(x.toNat + 71 ≤ 90); omega
      have hc2 : (0x61 <= (Char.ofNat (x.toNat + 71)).val.toUInt8 &&
          (Char.ofNat (x.toNat + 71)).val.toUInt8 <= 0x7a) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb]
        change 97 ≤ x.toNat + 71 ∧ x.toNat + 71 ≤ 122; omega
      simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte]
      congr 1
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, hb]; change 71 ≤ _; omega), hb]
      change x.toNat + 71 - 71 = x.toNat; omega
    · by_cases h3 : x < 62
      · have : ¬(x.toNat < 52) := h2; have : x.toNat < 62 := h3
        simp only [h1, h2, h3, ↓reduceIte]
        unfold Impl.decodeByte
        have hb : (Char.ofNat (x.toNat - 4)).val.toUInt8.toNat = x.toNat - 4 :=
          char_ofNat_toUInt8 _ (by omega)
        have hc1 : (0x41 <= (Char.ofNat (x.toNat - 4)).val.toUInt8 &&
            (Char.ofNat (x.toNat - 4)).val.toUInt8 <= 0x5a) = false := by
          simp only [Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not,
            UInt8.le_iff_toNat_le, hb]
          intro hge; change 65 ≤ x.toNat - 4 at hge; omega
        have hc2 : (0x61 <= (Char.ofNat (x.toNat - 4)).val.toUInt8 &&
            (Char.ofNat (x.toNat - 4)).val.toUInt8 <= 0x7a) = false := by
          simp only [Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not,
            UInt8.le_iff_toNat_le, hb]
          intro hge; change 97 ≤ x.toNat - 4 at hge; omega
        have hc3 : (0x30 <= (Char.ofNat (x.toNat - 4)).val.toUInt8 &&
            (Char.ofNat (x.toNat - 4)).val.toUInt8 <= 0x39) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, hb]
          change 48 ≤ x.toNat - 4 ∧ x.toNat - 4 ≤ 57; omega
        simp only [hc1, hc2, hc3, Bool.false_eq_true, ↓reduceIte]
        congr 1
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_add, hb]
        change (x.toNat - 4 + 4) % 256 = x.toNat; omega
      · have : ¬(x.toNat < 62) := h3
        by_cases h4 : x = 62
        · subst h4; cases v <;> decide
        · have h5 : x = 63 := by
            apply UInt8.toNat_inj.mp
            have : x.toNat ≠ 62 := fun hc => h4 (UInt8.toNat_inj.mp hc)
            change x.toNat = 63; omega
          subst h5; cases v <;> decide

private theorem decodeByte_some (v : Variant) (b x : UInt8)
    (h : Impl.decodeByte v b = some x) :
    x < 64 ∧ (Impl.encodeChar v x).val.toUInt8 = b := by
  unfold Impl.decodeByte at h
  by_cases hc1 : (0x41 <= b && b <= 0x5a) = true
  · simp only [hc1, ↓reduceIte] at h
    injection h with hx; subst hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hc1
    have hb1 : 65 ≤ b.toNat := hc1.1
    have hb2 : b.toNat ≤ 90 := hc1.2
    have hsub : (b - 0x41).toNat = b.toNat - 65 :=
      UInt8.toNat_sub_of_le b 0x41 (by rw [UInt8.le_iff_toNat_le]; exact hb1)
    refine ⟨by change (b - 0x41).toNat < 64; omega, ?_⟩
    unfold Impl.encodeChar
    have hlt : b - 0x41 < 26 := by change (b - 0x41).toNat < 26; omega
    simp only [hlt, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [char_ofNat_toUInt8 _ (by omega), hsub]; omega
  · simp only [hc1] at h
    by_cases hc2 : (0x61 <= b && b <= 0x7a) = true
    · simp only [hc2, ↓reduceIte] at h
      injection h with hx; subst hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hc2
      have hb1 : 97 ≤ b.toNat := hc2.1
      have hb2 : b.toNat ≤ 122 := hc2.2
      have hsub : (b - 0x47).toNat = b.toNat - 71 :=
        UInt8.toNat_sub_of_le b 0x47 (by rw [UInt8.le_iff_toNat_le]; change 71 ≤ b.toNat; omega)
      refine ⟨by change (b - 0x47).toNat < 64; omega, ?_⟩
      unfold Impl.encodeChar
      have hlt1 : ¬(b - 0x47 < 26) := by change ¬((b - 0x47).toNat < 26); omega
      have hlt2 : b - 0x47 < 52 := by change (b - 0x47).toNat < 52; omega
      simp only [hlt1, hlt2, ↓reduceIte]
      apply UInt8.toNat_inj.mp
      rw [char_ofNat_toUInt8 _ (by omega), hsub]; omega
    · simp only [hc2] at h
      by_cases hc3 : (0x30 <= b && b <= 0x39) = true
      · simp only [hc3, ↓reduceIte] at h
        injection h with hx; subst hx
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hc3
        have hb1 : 48 ≤ b.toNat := hc3.1
        have hb2 : b.toNat ≤ 57 := hc3.2
        have hadd : (b + 0x04).toNat = b.toNat + 4 := by
          rw [UInt8.toNat_add]; change (b.toNat + 4) % 256 = b.toNat + 4; omega
        refine ⟨by change (b + 0x04).toNat < 64; omega, ?_⟩
        unfold Impl.encodeChar
        have hlt1 : ¬(b + 0x04 < 26) := by change ¬((b + 0x04).toNat < 26); omega
        have hlt2 : ¬(b + 0x04 < 52) := by change ¬((b + 0x04).toNat < 52); omega
        have hlt3 : b + 0x04 < 62 := by change (b + 0x04).toNat < 62; omega
        simp only [hlt1, hlt2, hlt3, ↓reduceIte]
        apply UInt8.toNat_inj.mp
        rw [char_ofNat_toUInt8 _ (by omega), hadd]; omega
      · simp only [hc3] at h
        cases v
        · by_cases hb1 : b = 0x2b
          · subst hb1; simp at h; subst h; decide
          · by_cases hb2 : b = 0x2f
            · subst hb2; simp at h; subst h; decide
            · simp [hb1, hb2] at h
        · by_cases hb1 : b = 0x2d
          · subst hb1; simp at h; subst h; decide
          · by_cases hb2 : b = 0x5f
            · subst hb2; simp at h; subst h; decide
            · simp [hb1, hb2] at h

private theorem u8_shl_bit (x k : UInt8) (hk : k.toNat < 8) (i : Nat) :
    (x <<< k).toBitVec.getLsbD i =
      (decide (i < 8) && !decide (i < k.toNat) && x.toBitVec.getLsbD (i - k.toNat)) := by
  rw [UInt8.toBitVec_shiftLeft, BitVec.shiftLeft_eq']
  have hmod : (k.toBitVec % (8 : BitVec 8)).toNat = k.toNat := by
    simp [BitVec.toNat_umod]; omega
  rw [hmod, BitVec.getLsbD_shiftLeft]

private theorem u8_shr_bit (x k : UInt8) (hk : k.toNat < 8) (i : Nat) :
    (x >>> k).toBitVec.getLsbD i = x.toBitVec.getLsbD (k.toNat + i) := by
  rw [UInt8.toBitVec_shiftRight, BitVec.ushiftRight_eq']
  have hmod : (k.toBitVec % (8 : BitVec 8)).toNat = k.toNat := by
    simp [BitVec.toNat_umod]; omega
  rw [hmod, BitVec.getLsbD_ushiftRight]

private theorem u8_eq_of_bits {a b : UInt8}
    (h : ∀ i : Fin 8, a.toBitVec.getLsbD i.val = b.toBitVec.getLsbD i.val) : a = b := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h ⟨i, hi⟩

private theorem u8_lt64_bit {x : UInt8} (hx : x < 64) {i : Nat} (hi : 6 ≤ i) (hlt : i < 8) :
    x.toBitVec[i] = false := by
  rw [← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, UInt8.toNat_toBitVec]
  have hxn : x.toNat < 64 := hx
  have hpow : 64 ≤ 2 ^ i := show 2 ^ 6 ≤ 2 ^ i from Nat.pow_le_pow_right (by omega) hi
  have hdiv : x.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hxn hpow)
  rw [hdiv]
  rfl

private theorem u8_and_mask_bit {x m : UInt8} (h : x &&& m = 0) {i : Nat} (hlt : i < 8)
    (hm : m.toBitVec[i] = true) : x.toBitVec[i] = false := by
  have hb := congrArg (fun y => y.toBitVec[i]) h
  simp [UInt8.toBitVec_and, hm] at hb
  exact hb

private theorem u8_lt_64_of_bits (x : UInt8)
    (h6 : x.toBitVec.getLsbD 6 = false) (h7 : x.toBitVec.getLsbD 7 = false) : x < 64 := by
  change x.toNat < 64
  have h6' : x.toNat / 64 % 2 = 0 := by
    simpa [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, UInt8.toNat_toBitVec] using h6
  have h7' : x.toNat / 128 % 2 = 0 := by
    simpa [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, UInt8.toNat_toBitVec] using h7
  have hlt : x.toNat < 256 := x.toBitVec.isLt
  omega

private theorem sextet0_lt (b0 : UInt8) : b0 >>> 2 < 64 := by
  apply u8_lt_64_of_bits <;> simp

private theorem sextet1_lt (b0 b1 : UInt8) :
    ((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4) < 64 := by
  apply u8_lt_64_of_bits <;> simp

private theorem sextet2_lt (b1 b2 : UInt8) :
    ((b1 &&& 0x0f) <<< 2) ||| (b2 >>> 6) < 64 := by
  apply u8_lt_64_of_bits <;> simp

private theorem sextet3_lt (b2 : UInt8) : b2 &&& 0x3f < 64 := by
  apply u8_lt_64_of_bits <;> simp

private theorem tail2_sextet1_lt (b0 : UInt8) : (b0 &&& 0x03) <<< 4 < 64 := by
  apply u8_lt_64_of_bits <;> simp

private theorem tail3_sextet2_lt (b1 : UInt8) : (b1 &&& 0x0f) <<< 2 < 64 := by
  apply u8_lt_64_of_bits <;> simp

private theorem tail2_pad_zero (b0 : UInt8) : ((b0 &&& 0x03) <<< 4) &&& 0x0f = 0 := by
  apply u8_eq_of_bits; intro ⟨i, hi⟩
  simp only [UInt8.toBitVec_and, BitVec.getLsbD_and, u8_shl_bit _ 4 (by decide)]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

private theorem tail3_pad_zero (b1 : UInt8) : ((b1 &&& 0x0f) <<< 2) &&& 0x03 = 0 := by
  apply u8_eq_of_bits; intro ⟨i, hi⟩
  simp only [UInt8.toBitVec_and, BitVec.getLsbD_and, u8_shl_bit _ 2 (by decide)]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

private theorem pack_unpack_b0 (b0 b1 : UInt8) :
    ((b0 >>> 2) <<< 2) ||| ((((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)) >>> 4) = b0 := by
  apply u8_eq_of_bits; intro ⟨i, hi⟩
  simp only [UInt8.toBitVec_or, UInt8.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and,
    u8_shl_bit _ 2 (by decide), u8_shl_bit _ 4 (by decide),
    u8_shr_bit _ 2 (by decide), u8_shr_bit _ 4 (by decide)]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [BitVec.getLsbD_of_ge]

private theorem pack_unpack_b1 (b0 b1 b2 : UInt8) :
    (((((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)) &&& 0x0f) <<< 4) |||
      ((((b1 &&& 0x0f) <<< 2) ||| (b2 >>> 6)) >>> 2) = b1 := by
  apply u8_eq_of_bits; intro ⟨i, hi⟩
  simp only [UInt8.toBitVec_or, UInt8.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and,
    u8_shl_bit _ 2 (by decide), u8_shl_bit _ 4 (by decide),
    u8_shr_bit _ 2 (by decide), u8_shr_bit _ 4 (by decide), u8_shr_bit _ 6 (by decide)]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [BitVec.getLsbD_of_ge]

private theorem pack_unpack_b2 (b1 b2 : UInt8) :
    (((((b1 &&& 0x0f) <<< 2) ||| (b2 >>> 6)) &&& 0x03) <<< 6) ||| (b2 &&& 0x3f) = b2 := by
  apply u8_eq_of_bits; intro ⟨i, hi⟩
  simp only [UInt8.toBitVec_or, UInt8.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and,
    u8_shl_bit _ 2 (by decide), u8_shl_bit _ 6 (by decide), u8_shr_bit _ 6 (by decide)]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

private theorem pack_unpack_tail2_b0 (b0 : UInt8) :
    ((b0 >>> 2) <<< 2) ||| (((b0 &&& 0x03) <<< 4) >>> 4) = b0 := by
  apply u8_eq_of_bits; intro ⟨i, hi⟩
  simp only [UInt8.toBitVec_or, UInt8.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and,
    u8_shl_bit _ 2 (by decide), u8_shl_bit _ 4 (by decide),
    u8_shr_bit _ 2 (by decide), u8_shr_bit _ 4 (by decide)]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

private theorem pack_unpack_tail3_b1 (b0 b1 : UInt8) :
    (((((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)) &&& 0x0f) <<< 4) |||
      (((b1 &&& 0x0f) <<< 2) >>> 2) = b1 := by
  apply u8_eq_of_bits; intro ⟨i, hi⟩
  simp only [UInt8.toBitVec_or, UInt8.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and,
    u8_shl_bit _ 2 (by decide), u8_shl_bit _ 4 (by decide),
    u8_shr_bit _ 2 (by decide), u8_shr_bit _ 4 (by decide)]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

private theorem unpack_pack_v0 (v0 v1 : UInt8) (hv0 : v0 < 64) (hv1 : v1 < 64) :
    ((v0 <<< 2) ||| (v1 >>> 4)) >>> 2 = v0 := by
  apply u8_eq_of_bits; intro ⟨i, hi⟩
  have h06 := u8_lt64_bit hv0 (i := 6) (by omega) (by omega)
  have h07 := u8_lt64_bit hv0 (i := 7) (by omega) (by omega)
  have h16 := u8_lt64_bit hv1 (i := 6) (by omega) (by omega)
  have h17 := u8_lt64_bit hv1 (i := 7) (by omega) (by omega)
  simp only [UInt8.toBitVec_or, BitVec.getLsbD_or,
    u8_shl_bit _ 2 (by decide), u8_shr_bit _ 2 (by decide), u8_shr_bit _ 4 (by decide)]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp [h06, h07, h16, h17]

private theorem unpack_pack_v1 (v0 v1 v2 : UInt8) (hv1 : v1 < 64) (hv2 : v2 < 64) :
    ((((v0 <<< 2) ||| (v1 >>> 4)) &&& 0x03) <<< 4) |||
      ((((v1 &&& 0x0f) <<< 4) ||| (v2 >>> 2)) >>> 4) = v1 := by
  apply u8_eq_of_bits; intro ⟨i, hi⟩
  have h16 := u8_lt64_bit hv1 (i := 6) (by omega) (by omega)
  have h17 := u8_lt64_bit hv1 (i := 7) (by omega) (by omega)
  have h26 := u8_lt64_bit hv2 (i := 6) (by omega) (by omega)
  have h27 := u8_lt64_bit hv2 (i := 7) (by omega) (by omega)
  simp only [UInt8.toBitVec_or, UInt8.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and,
    u8_shl_bit _ 2 (by decide), u8_shl_bit _ 4 (by decide),
    u8_shr_bit _ 2 (by decide), u8_shr_bit _ 4 (by decide)]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp [h16, h17, h26, h27]

private theorem unpack_pack_v2 (v1 v2 v3 : UInt8) (hv2 : v2 < 64) (hv3 : v3 < 64) :
    (((((v1 &&& 0x0f) <<< 4) ||| (v2 >>> 2)) &&& 0x0f) <<< 2) |||
      ((((v2 &&& 0x03) <<< 6) ||| v3) >>> 6) = v2 := by
  apply u8_eq_of_bits; intro ⟨i, hi⟩
  have h26 := u8_lt64_bit hv2 (i := 6) (by omega) (by omega)
  have h27 := u8_lt64_bit hv2 (i := 7) (by omega) (by omega)
  have h36 := u8_lt64_bit hv3 (i := 6) (by omega) (by omega)
  have h37 := u8_lt64_bit hv3 (i := 7) (by omega) (by omega)
  simp only [UInt8.toBitVec_or, UInt8.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and,
    u8_shl_bit _ 2 (by decide), u8_shl_bit _ 4 (by decide), u8_shl_bit _ 6 (by decide),
    u8_shr_bit _ 2 (by decide), u8_shr_bit _ 6 (by decide)]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp [h26, h27, h36, h37]

private theorem unpack_pack_v3 (v2 v3 : UInt8) (hv3 : v3 < 64) :
    (((v2 &&& 0x03) <<< 6) ||| v3) &&& 0x3f = v3 := by
  apply u8_eq_of_bits; intro ⟨i, hi⟩
  have h36 := u8_lt64_bit hv3 (i := 6) (by omega) (by omega)
  have h37 := u8_lt64_bit hv3 (i := 7) (by omega) (by omega)
  simp only [UInt8.toBitVec_or, UInt8.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and,
    u8_shl_bit _ 6 (by decide)]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp [h36, h37]

private theorem unpack_pack_tail2_v1 (v0 v1 : UInt8) (hv1 : v1 < 64) (hp : v1 &&& 0x0f = 0) :
    (((v0 <<< 2) ||| (v1 >>> 4)) &&& 0x03) <<< 4 = v1 := by
  apply u8_eq_of_bits; intro ⟨i, hi⟩
  have h0 := u8_and_mask_bit hp (i := 0) (by decide) (by decide)
  have h1 := u8_and_mask_bit hp (i := 1) (by decide) (by decide)
  have h2 := u8_and_mask_bit hp (i := 2) (by decide) (by decide)
  have h3 := u8_and_mask_bit hp (i := 3) (by decide) (by decide)
  have h6 := u8_lt64_bit hv1 (i := 6) (by omega) (by omega)
  have h7 := u8_lt64_bit hv1 (i := 7) (by omega) (by omega)
  simp only [UInt8.toBitVec_or, UInt8.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and,
    u8_shl_bit _ 2 (by decide), u8_shl_bit _ 4 (by decide), u8_shr_bit _ 4 (by decide)]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp [h0, h1, h2, h3, h6, h7]

private theorem unpack_pack_tail3_v2 (v1 v2 : UInt8) (hv2 : v2 < 64) (hp : v2 &&& 0x03 = 0) :
    ((((v1 &&& 0x0f) <<< 4) ||| (v2 >>> 2)) &&& 0x0f) <<< 2 = v2 := by
  apply u8_eq_of_bits; intro ⟨i, hi⟩
  have h0 := u8_and_mask_bit hp (i := 0) (by decide) (by decide)
  have h1 := u8_and_mask_bit hp (i := 1) (by decide) (by decide)
  have h6 := u8_lt64_bit hv2 (i := 6) (by omega) (by omega)
  have h7 := u8_lt64_bit hv2 (i := 7) (by omega) (by omega)
  simp only [UInt8.toBitVec_or, UInt8.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and,
    u8_shl_bit _ 2 (by decide), u8_shl_bit _ 4 (by decide), u8_shr_bit _ 2 (by decide)]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp [h0, h1, h6, h7]

private theorem pad_ascii : ('=' : Char).val < 0x80 := by decide

private theorem encodeLoop_utf8ByteSize (v : Variant) (data : ByteArray) (i rem : Nat)
    (acc : String) :
    (Impl.encodeLoop v data i rem acc).utf8ByteSize = acc.utf8ByteSize + 4 * rem := by
  induction rem generalizing i acc with
  | zero => simp [Impl.encodeLoop]
  | succ r ih =>
    unfold Impl.encodeLoop
    rw [ih]
    simp only [utf8ByteSize_push_ascii _ _ (encodeChar_ascii _ _)]
    omega

private theorem encodeLoop_length (v : Variant) (data : ByteArray) (i rem : Nat) (acc : String) :
    (Impl.encodeLoop v data i rem acc).length = acc.length + 4 * rem := by
  induction rem generalizing i acc with
  | zero => simp [Impl.encodeLoop]
  | succ r ih =>
    unfold Impl.encodeLoop
    rw [ih]
    simp only [String.length_push]
    omega

private theorem strByteAt_push4 (acc : String) (c0 c1 c2 c3 : Char)
    (h0 : c0.val < 0x80) (h1 : c1.val < 0x80) (h2 : c2.val < 0x80) (h3 : c3.val < 0x80)
    (k : Nat) :
    Impl.strByteAt ((((acc.push c0).push c1).push c2).push c3) k =
      if k < acc.utf8ByteSize then Impl.strByteAt acc k
      else if k = acc.utf8ByteSize then c0.val.toUInt8
      else if k = acc.utf8ByteSize + 1 then c1.val.toUInt8
      else if k = acc.utf8ByteSize + 2 then c2.val.toUInt8
      else if k = acc.utf8ByteSize + 3 then c3.val.toUInt8
      else 0 := by
  simp only [strByteAt_push_ascii _ _ h3, strByteAt_push_ascii _ _ h2,
    strByteAt_push_ascii _ _ h1, strByteAt_push_ascii _ _ h0,
    utf8ByteSize_push_ascii _ _ h2, utf8ByteSize_push_ascii _ _ h1,
    utf8ByteSize_push_ascii _ _ h0]
  by_cases ha : k < acc.utf8ByteSize
  · simp [ha, show k < acc.utf8ByteSize + 1 by omega,
      show k < acc.utf8ByteSize + 1 + 1 by omega,
      show k < acc.utf8ByteSize + 1 + 1 + 1 by omega]
  · by_cases hb : k = acc.utf8ByteSize
    · subst hb; simp [show acc.utf8ByteSize < acc.utf8ByteSize + 1 by omega,
        show acc.utf8ByteSize < acc.utf8ByteSize + 1 + 1 by omega,
        show acc.utf8ByteSize < acc.utf8ByteSize + 1 + 1 + 1 by omega]
    · by_cases hc : k = acc.utf8ByteSize + 1
      · subst hc; simp [ha, show acc.utf8ByteSize + 1 < acc.utf8ByteSize + 1 + 1 by omega,
          show acc.utf8ByteSize + 1 < acc.utf8ByteSize + 1 + 1 + 1 by omega]
      · by_cases hd : k = acc.utf8ByteSize + 2
        · subst hd
          simp only [show ¬(acc.utf8ByteSize + 2 < acc.utf8ByteSize + 1 + 1) by omega,
            show acc.utf8ByteSize + 2 < acc.utf8ByteSize + 1 + 1 + 1 by omega,
            show acc.utf8ByteSize + 2 = acc.utf8ByteSize + 1 + 1 by omega,
            ha, hb, hc, ↓reduceIte]
        · by_cases he : k = acc.utf8ByteSize + 3
          · subst he
            simp only [show ¬(acc.utf8ByteSize + 3 < acc.utf8ByteSize + 1 + 1 + 1) by omega,
              show acc.utf8ByteSize + 3 = acc.utf8ByteSize + 1 + 1 + 1 by omega,
              ha, hb, hc, hd, ↓reduceIte]
          · simp [show ¬(k < acc.utf8ByteSize + 1 + 1 + 1) by omega,
              show k ≠ acc.utf8ByteSize + 1 + 1 + 1 by omega, ha, hb, hc, hd]

private theorem byteAt_push3 (acc : ByteArray) (b0 b1 b2 : UInt8) (k : Nat) :
    Impl.byteAt (((acc.push b0).push b1).push b2) k =
      if k < acc.size then Impl.byteAt acc k
      else if k = acc.size then b0
      else if k = acc.size + 1 then b1
      else if k = acc.size + 2 then b2
      else 0 := by
  simp only [byteAt_push, ByteArray.size_push]
  by_cases ha : k < acc.size
  · simp [ha, show k < acc.size + 1 by omega, show k < acc.size + 1 + 1 by omega]
  · by_cases hb : k = acc.size
    · subst hb; simp [show acc.size < acc.size + 1 by omega,
        show acc.size < acc.size + 1 + 1 by omega]
    · by_cases hc : k = acc.size + 1
      · subst hc; simp [ha, show acc.size + 1 < acc.size + 1 + 1 by omega]
      · by_cases hd : k = acc.size + 2
        · subst hd
          simp only [show ¬(acc.size + 2 < acc.size + 1 + 1) by omega,
            show acc.size + 2 = acc.size + 1 + 1 by omega,
            ha, hb, hc, ↓reduceIte]
        · simp [show ¬(k < acc.size + 1 + 1) by omega,
            show k ≠ acc.size + 1 + 1 by omega, ha, hb, hc]

private theorem encodeLoop_strByteAt_prefix (v : Variant) (data : ByteArray) (i rem : Nat)
    (acc : String) (k : Nat) (hk : k < acc.utf8ByteSize) :
    Impl.strByteAt (Impl.encodeLoop v data i rem acc) k = Impl.strByteAt acc k := by
  induction rem generalizing i acc with
  | zero => rfl
  | succ r ih =>
    unfold Impl.encodeLoop
    have hsz : acc.utf8ByteSize <
        ((((acc.push (Impl.encodeChar v (Impl.byteAt data i >>> 2))).push
          (Impl.encodeChar v (((Impl.byteAt data i &&& 0x03) <<< 4) |||
            (Impl.byteAt data (i + 1) >>> 4)))).push
          (Impl.encodeChar v (((Impl.byteAt data (i + 1) &&& 0x0f) <<< 2) |||
            (Impl.byteAt data (i + 2) >>> 6)))).push
          (Impl.encodeChar v (Impl.byteAt data (i + 2) &&& 0x3f))).utf8ByteSize := by
      simp only [utf8ByteSize_push_ascii _ _ (encodeChar_ascii _ _)]; omega
    rw [ih _ _ (by omega), strByteAt_push4 _ _ _ _ _ (encodeChar_ascii _ _)
      (encodeChar_ascii _ _) (encodeChar_ascii _ _) (encodeChar_ascii _ _)]
    simp [hk]

private theorem encodeLoop_strByteAt_block (v : Variant) (data : ByteArray) (i rem : Nat)
    (acc : String) (j : Nat) (hj : j < rem) :
    let b0 := Impl.byteAt data (i + 3 * j)
    let b1 := Impl.byteAt data (i + 3 * j + 1)
    let b2 := Impl.byteAt data (i + 3 * j + 2)
    Impl.strByteAt (Impl.encodeLoop v data i rem acc) (acc.utf8ByteSize + 4 * j) =
      (Impl.encodeChar v (b0 >>> 2)).val.toUInt8 ∧
    Impl.strByteAt (Impl.encodeLoop v data i rem acc) (acc.utf8ByteSize + 4 * j + 1) =
      (Impl.encodeChar v (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4))).val.toUInt8 ∧
    Impl.strByteAt (Impl.encodeLoop v data i rem acc) (acc.utf8ByteSize + 4 * j + 2) =
      (Impl.encodeChar v (((b1 &&& 0x0f) <<< 2) ||| (b2 >>> 6))).val.toUInt8 ∧
    Impl.strByteAt (Impl.encodeLoop v data i rem acc) (acc.utf8ByteSize + 4 * j + 3) =
      (Impl.encodeChar v (b2 &&& 0x3f)).val.toUInt8 := by
  induction rem generalizing i acc j with
  | zero => omega
  | succ r ih =>
    unfold Impl.encodeLoop
    let c0 := Impl.encodeChar v (Impl.byteAt data i >>> 2)
    let c1 := Impl.encodeChar v
      (((Impl.byteAt data i &&& 0x03) <<< 4) ||| (Impl.byteAt data (i + 1) >>> 4))
    let c2 := Impl.encodeChar v
      (((Impl.byteAt data (i + 1) &&& 0x0f) <<< 2) ||| (Impl.byteAt data (i + 2) >>> 6))
    let c3 := Impl.encodeChar v (Impl.byteAt data (i + 2) &&& 0x3f)
    let acc' := (((acc.push c0).push c1).push c2).push c3
    have hsz : acc'.utf8ByteSize = acc.utf8ByteSize + 4 := by
      simp only [acc', c0, c1, c2, c3, utf8ByteSize_push_ascii _ _ (encodeChar_ascii _ _)]
    cases j with
    | zero =>
      dsimp only
      simp only [Nat.mul_zero, Nat.add_zero]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [encodeLoop_strByteAt_prefix _ _ _ _ acc' _ (by omega),
            strByteAt_push4 _ _ _ _ _ (encodeChar_ascii _ _) (encodeChar_ascii _ _)
              (encodeChar_ascii _ _) (encodeChar_ascii _ _)]
        simp
      · rw [encodeLoop_strByteAt_prefix _ _ _ _ acc' _ (by omega),
            strByteAt_push4 _ _ _ _ _ (encodeChar_ascii _ _) (encodeChar_ascii _ _)
              (encodeChar_ascii _ _) (encodeChar_ascii _ _)]
        simp [show ¬(acc.utf8ByteSize + 1 < acc.utf8ByteSize) by omega]
      · rw [encodeLoop_strByteAt_prefix _ _ _ _ acc' _ (by omega),
            strByteAt_push4 _ _ _ _ _ (encodeChar_ascii _ _) (encodeChar_ascii _ _)
              (encodeChar_ascii _ _) (encodeChar_ascii _ _)]
        simp [show ¬(acc.utf8ByteSize + 2 < acc.utf8ByteSize) by omega]
      · rw [encodeLoop_strByteAt_prefix _ _ _ _ acc' _ (by omega),
            strByteAt_push4 _ _ _ _ _ (encodeChar_ascii _ _) (encodeChar_ascii _ _)
              (encodeChar_ascii _ _) (encodeChar_ascii _ _)]
        simp [show ¬(acc.utf8ByteSize + 3 < acc.utf8ByteSize) by omega]
    | succ j' =>
      have hrec := ih (i + 3) acc' j' (by omega)
      dsimp only at hrec ⊢
      rw [show i + 3 * (j' + 1) = i + 3 + 3 * j' by omega,
          show i + 3 + 3 * j' + 1 = i + 3 + 3 * j' + 1 from rfl,
          show acc.utf8ByteSize + 4 * (j' + 1) = acc'.utf8ByteSize + 4 * j' by omega]
      exact hrec

private theorem encodeLoop_bytes_prop (v : Variant) (data : ByteArray) (i rem : Nat)
    (acc : String) (P : UInt8 → Prop)
    (hacc : ∀ k, k < acc.utf8ByteSize → P (Impl.strByteAt acc k))
    (hchar : ∀ x, P (Impl.encodeChar v x).val.toUInt8) :
    ∀ k, k < (Impl.encodeLoop v data i rem acc).utf8ByteSize →
      P (Impl.strByteAt (Impl.encodeLoop v data i rem acc) k) := by
  intro k hk
  rw [encodeLoop_utf8ByteSize] at hk
  by_cases hlt : k < acc.utf8ByteSize
  · rw [encodeLoop_strByteAt_prefix v data i rem acc k hlt]
    exact hacc k hlt
  · let off := k - acc.utf8ByteSize
    let j := off / 4
    have hblk := encodeLoop_strByteAt_block v data i rem acc j (by omega)
    dsimp only at hblk
    have hmod : off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm
    · rw [show k = acc.utf8ByteSize + 4 * j by omega, hblk.1]; exact hchar _
    · rw [show k = acc.utf8ByteSize + 4 * j + 1 by omega, hblk.2.1]; exact hchar _
    · rw [show k = acc.utf8ByteSize + 4 * j + 2 by omega, hblk.2.2.1]; exact hchar _
    · rw [show k = acc.utf8ByteSize + 4 * j + 3 by omega, hblk.2.2.2]; exact hchar _

private theorem strByteAt_push_prop {s : String} {c : Char} (P : UInt8 → Prop)
    (hc : c.val < 0x80) (hp : P c.val.toUInt8)
    (hs : ∀ k, k < s.utf8ByteSize → P (Impl.strByteAt s k)) :
    ∀ k, k < (s.push c).utf8ByteSize → P (Impl.strByteAt (s.push c) k) := by
  intro k hk
  rw [utf8ByteSize_push_ascii s c hc] at hk
  rw [strByteAt_push_ascii s c hc]
  by_cases h1 : k < s.utf8ByteSize
  · simp only [h1, ↓reduceIte]; exact hs k h1
  · have h2 : k = s.utf8ByteSize := by omega
    subst h2
    simp only [Nat.lt_irrefl, ↓reduceIte]
    exact hp

theorem encodeWith_utf8ByteSize (v : Variant) (data : ByteArray) :
    (encodeWith v data).utf8ByteSize =
      match v with
      | .standard => 4 * ((data.size + 2) / 3)
      | .urlSafe => (4 * data.size + 2) / 3 := by
  change (Impl.encodeWith v data).utf8ByteSize = _
  unfold Impl.encodeWith
  have hmod : data.size % 3 = 0 ∨ data.size % 3 = 1 ∨ data.size % 3 = 2 := by omega
  rcases hmod with hm | hm | hm <;> simp only [hm]
  · rw [encodeLoop_utf8ByteSize]; cases v <;> simp <;> omega
  · cases v <;>
      simp only [utf8ByteSize_push_ascii _ _ (encodeChar_ascii _ _),
        utf8ByteSize_push_ascii _ _ pad_ascii, encodeLoop_utf8ByteSize] <;>
      simp <;> omega
  · cases v <;>
      simp only [utf8ByteSize_push_ascii _ _ (encodeChar_ascii _ _),
        utf8ByteSize_push_ascii _ _ pad_ascii, encodeLoop_utf8ByteSize] <;>
      simp <;> omega

theorem encodeWith_length_eq_utf8ByteSize (v : Variant) (data : ByteArray) :
    (encodeWith v data).length = (encodeWith v data).utf8ByteSize := by
  change (Impl.encodeWith v data).length = (Impl.encodeWith v data).utf8ByteSize
  unfold Impl.encodeWith
  have hmod : data.size % 3 = 0 ∨ data.size % 3 = 1 ∨ data.size % 3 = 2 := by omega
  rcases hmod with hm | hm | hm <;> simp only [hm]
  · rw [encodeLoop_length, encodeLoop_utf8ByteSize]; simp
  · cases v <;>
      simp only [String.length_push, utf8ByteSize_push_ascii _ _ (encodeChar_ascii _ _),
        utf8ByteSize_push_ascii _ _ pad_ascii, encodeLoop_length, encodeLoop_utf8ByteSize] <;>
      simp
  · cases v <;>
      simp only [String.length_push, utf8ByteSize_push_ascii _ _ (encodeChar_ascii _ _),
        utf8ByteSize_push_ascii _ _ pad_ascii, encodeLoop_length, encodeLoop_utf8ByteSize] <;>
      simp

theorem encodeWith_ascii (v : Variant) (data : ByteArray) (i : Nat)
    (h : i < (encodeWith v data).utf8ByteSize) :
    (encodeWith v data).getUTF8Byte ⟨i⟩ h < 0x80 := by
  rw [← strByteAt_eq_getUTF8Byte _ i h]
  change Impl.strByteAt (Impl.encodeWith v data) i < 0x80
  have h' : i < (Impl.encodeWith v data).utf8ByteSize := h
  unfold Impl.encodeWith at h' ⊢
  have hbase := encodeLoop_bytes_prop v data 0 (data.size / 3) "" (· < 0x80)
    (fun _ hk => by simp at hk) (encodeChar_byte_lt_0x80 v)
  have hpad : ('=' : Char).val.toUInt8 < 0x80 := by decide
  have hmod : data.size % 3 = 0 ∨ data.size % 3 = 1 ∨ data.size % 3 = 2 := by omega
  rcases hmod with hm | hm | hm <;> simp only [hm] at h' ⊢
  · exact hbase i h'
  · cases v
    · exact strByteAt_push_prop (· < 0x80) pad_ascii hpad
        (strByteAt_push_prop (· < 0x80) pad_ascii hpad
          (strByteAt_push_prop (· < 0x80) (encodeChar_ascii .standard _) (encodeChar_byte_lt_0x80 .standard _)
            (strByteAt_push_prop (· < 0x80) (encodeChar_ascii .standard _) (encodeChar_byte_lt_0x80 .standard _) hbase))) i h'
    · exact strByteAt_push_prop (· < 0x80) (encodeChar_ascii .urlSafe _) (encodeChar_byte_lt_0x80 .urlSafe _)
        (strByteAt_push_prop (· < 0x80) (encodeChar_ascii .urlSafe _) (encodeChar_byte_lt_0x80 .urlSafe _) hbase) i h'
  · cases v
    · exact strByteAt_push_prop (· < 0x80) pad_ascii hpad
        (strByteAt_push_prop (· < 0x80) (encodeChar_ascii .standard _) (encodeChar_byte_lt_0x80 .standard _)
          (strByteAt_push_prop (· < 0x80) (encodeChar_ascii .standard _) (encodeChar_byte_lt_0x80 .standard _)
            (strByteAt_push_prop (· < 0x80) (encodeChar_ascii .standard _) (encodeChar_byte_lt_0x80 .standard _) hbase))) i h'
    · exact strByteAt_push_prop (· < 0x80) (encodeChar_ascii .urlSafe _) (encodeChar_byte_lt_0x80 .urlSafe _)
        (strByteAt_push_prop (· < 0x80) (encodeChar_ascii .urlSafe _) (encodeChar_byte_lt_0x80 .urlSafe _)
          (strByteAt_push_prop (· < 0x80) (encodeChar_ascii .urlSafe _) (encodeChar_byte_lt_0x80 .urlSafe _) hbase)) i h'

theorem encodeWith_urlSafe_no_pad (data : ByteArray) (i : Nat)
    (h : i < (encodeWith .urlSafe data).utf8ByteSize) :
    (encodeWith .urlSafe data).getUTF8Byte ⟨i⟩ h ≠ 0x3d := by
  rw [← strByteAt_eq_getUTF8Byte _ i h]
  change Impl.strByteAt (Impl.encodeWith .urlSafe data) i ≠ 0x3d
  have h' : i < (Impl.encodeWith .urlSafe data).utf8ByteSize := h
  unfold Impl.encodeWith at h' ⊢
  have hbase := encodeLoop_bytes_prop .urlSafe data 0 (data.size / 3) "" (· ≠ 0x3d)
    (fun _ hk => by simp at hk) (encodeChar_ne_pad .urlSafe)
  have hmod : data.size % 3 = 0 ∨ data.size % 3 = 1 ∨ data.size % 3 = 2 := by omega
  rcases hmod with hm | hm | hm <;> simp only [hm] at h' ⊢
  · exact hbase i h'
  · exact (strByteAt_push_prop (· ≠ 0x3d) (encodeChar_ascii .urlSafe _) (encodeChar_ne_pad .urlSafe _)
      (strByteAt_push_prop (· ≠ 0x3d) (encodeChar_ascii .urlSafe _) (encodeChar_ne_pad .urlSafe _)
        hbase)) i h'
  · exact (strByteAt_push_prop (· ≠ 0x3d) (encodeChar_ascii .urlSafe _) (encodeChar_ne_pad .urlSafe _)
      (strByteAt_push_prop (· ≠ 0x3d) (encodeChar_ascii .urlSafe _) (encodeChar_ne_pad .urlSafe _)
        (strByteAt_push_prop (· ≠ 0x3d) (encodeChar_ascii .urlSafe _) (encodeChar_ne_pad .urlSafe _)
          hbase))) i h'

private theorem encodeWith_strByteAt_block (v : Variant) (data : ByteArray) (j : Nat)
    (hj : j < data.size / 3) :
    let s := Impl.encodeWith v data
    let b0 := Impl.byteAt data (3 * j)
    let b1 := Impl.byteAt data (3 * j + 1)
    let b2 := Impl.byteAt data (3 * j + 2)
    Impl.strByteAt s (4 * j) = (Impl.encodeChar v (b0 >>> 2)).val.toUInt8 ∧
    Impl.strByteAt s (4 * j + 1) =
      (Impl.encodeChar v (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4))).val.toUInt8 ∧
    Impl.strByteAt s (4 * j + 2) =
      (Impl.encodeChar v (((b1 &&& 0x0f) <<< 2) ||| (b2 >>> 6))).val.toUInt8 ∧
    Impl.strByteAt s (4 * j + 3) =
      (Impl.encodeChar v (b2 &&& 0x3f)).val.toUInt8 := by
  let baseStr := Impl.encodeLoop v data 0 (data.size / 3) ""
  have hbaseSz : baseStr.utf8ByteSize = 4 * (data.size / 3) := by
    simp [baseStr, encodeLoop_utf8ByteSize]
  have hblk := encodeLoop_strByteAt_block v data 0 (data.size / 3) "" j hj
  simp only [String.utf8ByteSize_empty, Nat.zero_add] at hblk
  have hpre : ∀ k, k < baseStr.utf8ByteSize →
      Impl.strByteAt (Impl.encodeWith v data) k = Impl.strByteAt baseStr k := by
    intro k hk
    unfold Impl.encodeWith
    have hmod : data.size % 3 = 0 ∨ data.size % 3 = 1 ∨ data.size % 3 = 2 := by omega
    rcases hmod with hm | hm | hm <;> simp only [hm]
    · rfl
    · cases v
      · rw [strByteAt_push4 _ _ _ _ _ (encodeChar_ascii _ _) (encodeChar_ascii _ _)
          pad_ascii pad_ascii]; simp [baseStr, hk]
      · simp only [strByteAt_push_ascii _ _ (encodeChar_ascii _ _),
          utf8ByteSize_push_ascii _ _ (encodeChar_ascii _ _)]
        simp [baseStr, hk, show k < baseStr.utf8ByteSize + 1 by omega]
    · cases v
      · rw [strByteAt_push4 _ _ _ _ _ (encodeChar_ascii _ _) (encodeChar_ascii _ _)
          (encodeChar_ascii _ _) pad_ascii]; simp [baseStr, hk]
      · simp only [strByteAt_push_ascii _ _ (encodeChar_ascii _ _),
          utf8ByteSize_push_ascii _ _ (encodeChar_ascii _ _)]
        simp [baseStr, hk, show k < baseStr.utf8ByteSize + 1 by omega,
          show k < baseStr.utf8ByteSize + 1 + 1 by omega]
  dsimp only
  rw [hpre (4 * j) (by omega), hpre (4 * j + 1) (by omega),
      hpre (4 * j + 2) (by omega), hpre (4 * j + 3) (by omega)]
  exact hblk

private theorem encodeWith_tail1_bytes (v : Variant) (data : ByteArray)
    (hm : data.size % 3 = 1) :
    let s := Impl.encodeWith v data
    let base := 3 * (data.size / 3)
    let tail := 4 * (data.size / 3)
    let b0 := Impl.byteAt data base
    Impl.strByteAt s tail = (Impl.encodeChar v (b0 >>> 2)).val.toUInt8 ∧
    Impl.strByteAt s (tail + 1) = (Impl.encodeChar v ((b0 &&& 0x03) <<< 4)).val.toUInt8 ∧
    (v = .standard → Impl.strByteAt s (tail + 2) = 0x3d ∧ Impl.strByteAt s (tail + 3) = 0x3d) := by
  have hbaseSz : (Impl.encodeLoop v data 0 (data.size / 3) "").utf8ByteSize =
      4 * (data.size / 3) := by
    simp [encodeLoop_utf8ByteSize]
  dsimp only
  unfold Impl.encodeWith
  simp only [hm]
  cases v
  · simp only [strByteAt_push4 _ _ _ _ _ (encodeChar_ascii _ _) (encodeChar_ascii _ _)
      pad_ascii pad_ascii, hbaseSz]
    refine ⟨by simp,
      by simp [show ¬(4 * (data.size / 3) + 1 < 4 * (data.size / 3)) by omega],
      fun _ => ⟨by simp [show ¬(4 * (data.size / 3) + 2 < 4 * (data.size / 3)) by omega],
        by simp [show ¬(4 * (data.size / 3) + 3 < 4 * (data.size / 3)) by omega]⟩⟩
  · simp only [strByteAt_push_ascii _ _ (encodeChar_ascii _ _),
      utf8ByteSize_push_ascii _ _ (encodeChar_ascii _ _), hbaseSz]
    refine ⟨by simp, by simp, fun h => nomatch h⟩

private theorem encodeWith_tail2_bytes (v : Variant) (data : ByteArray)
    (hm : data.size % 3 = 2) :
    let s := Impl.encodeWith v data
    let base := 3 * (data.size / 3)
    let tail := 4 * (data.size / 3)
    let b0 := Impl.byteAt data base
    let b1 := Impl.byteAt data (base + 1)
    Impl.strByteAt s tail = (Impl.encodeChar v (b0 >>> 2)).val.toUInt8 ∧
    Impl.strByteAt s (tail + 1) =
      (Impl.encodeChar v (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4))).val.toUInt8 ∧
    Impl.strByteAt s (tail + 2) = (Impl.encodeChar v ((b1 &&& 0x0f) <<< 2)).val.toUInt8 ∧
    (v = .standard → Impl.strByteAt s (tail + 3) = 0x3d) := by
  have hbaseSz : (Impl.encodeLoop v data 0 (data.size / 3) "").utf8ByteSize =
      4 * (data.size / 3) := by
    simp [encodeLoop_utf8ByteSize]
  dsimp only
  unfold Impl.encodeWith
  simp only [hm]
  cases v
  · simp only [strByteAt_push4 _ _ _ _ _ (encodeChar_ascii _ _) (encodeChar_ascii _ _)
      (encodeChar_ascii _ _) pad_ascii, hbaseSz]
    refine ⟨by simp,
      by simp [show ¬(4 * (data.size / 3) + 1 < 4 * (data.size / 3)) by omega],
      by simp [show ¬(4 * (data.size / 3) + 2 < 4 * (data.size / 3)) by omega],
      fun _ => by simp [show ¬(4 * (data.size / 3) + 3 < 4 * (data.size / 3)) by omega]⟩
  · simp only [strByteAt_push_ascii _ _ (encodeChar_ascii _ _),
      utf8ByteSize_push_ascii _ _ (encodeChar_ascii _ _), hbaseSz]
    refine ⟨by simp [show 4 * (data.size / 3) < 4 * (data.size / 3) + 1 + 1 by omega],
      by simp [show 4 * (data.size / 3) + 1 < 4 * (data.size / 3) + 1 + 1 by omega],
      by simp [show ¬(4 * (data.size / 3) + 2 < 4 * (data.size / 3) + 1 + 1) by omega,
        show 4 * (data.size / 3) + 2 = 4 * (data.size / 3) + 1 + 1 by omega],
      fun h => nomatch h⟩

private theorem decodeLoop_of_encoded (v : Variant) (s : String) (data : ByteArray)
    (sOff dOff rem : Nat) (acc : ByteArray)
    (hmatch : ∀ j, j < rem →
      let b0 := Impl.byteAt data (dOff + 3 * j)
      let b1 := Impl.byteAt data (dOff + 3 * j + 1)
      let b2 := Impl.byteAt data (dOff + 3 * j + 2)
      Impl.strByteAt s (sOff + 4 * j) = (Impl.encodeChar v (b0 >>> 2)).val.toUInt8 ∧
      Impl.strByteAt s (sOff + 4 * j + 1) =
        (Impl.encodeChar v (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4))).val.toUInt8 ∧
      Impl.strByteAt s (sOff + 4 * j + 2) =
        (Impl.encodeChar v (((b1 &&& 0x0f) <<< 2) ||| (b2 >>> 6))).val.toUInt8 ∧
      Impl.strByteAt s (sOff + 4 * j + 3) =
        (Impl.encodeChar v (b2 &&& 0x3f)).val.toUInt8) :
    ∃ out, Impl.decodeLoop v s sOff rem acc = some out ∧
      out.size = acc.size + 3 * rem ∧
      (∀ k, k < acc.size → Impl.byteAt out k = Impl.byteAt acc k) ∧
      (∀ k, k < 3 * rem → Impl.byteAt out (acc.size + k) = Impl.byteAt data (dOff + k)) := by
  induction rem generalizing sOff dOff acc with
  | zero => exact ⟨acc, rfl, by omega, fun _ _ => rfl, fun _ hk => by omega⟩
  | succ r ih =>
    have h0 := hmatch 0 (by omega)
    dsimp only at h0
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    let b0 := Impl.byteAt data dOff
    let b1 := Impl.byteAt data (dOff + 1)
    let b2 := Impl.byteAt data (dOff + 2)
    let acc' := ((acc.push b0).push b1).push b2
    have hstep : Impl.decodeLoop v s sOff (r + 1) acc = Impl.decodeLoop v s (sOff + 4) r acc' := by
      conv => lhs; unfold Impl.decodeLoop
      rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2,
          decodeByte_encodeChar v _ (sextet0_lt b0),
          decodeByte_encodeChar v _ (sextet1_lt b0 b1),
          decodeByte_encodeChar v _ (sextet2_lt b1 b2),
          decodeByte_encodeChar v _ (sextet3_lt b2)]
      dsimp only
      simp only [acc', b0, b1, b2, pack_unpack_b0, pack_unpack_b1, pack_unpack_b2]
    have hmatch' : ∀ j, j < r →
        let b0' := Impl.byteAt data (dOff + 3 + 3 * j)
        let b1' := Impl.byteAt data (dOff + 3 + 3 * j + 1)
        let b2' := Impl.byteAt data (dOff + 3 + 3 * j + 2)
        Impl.strByteAt s (sOff + 4 + 4 * j) = (Impl.encodeChar v (b0' >>> 2)).val.toUInt8 ∧
        Impl.strByteAt s (sOff + 4 + 4 * j + 1) =
          (Impl.encodeChar v (((b0' &&& 0x03) <<< 4) ||| (b1' >>> 4))).val.toUInt8 ∧
        Impl.strByteAt s (sOff + 4 + 4 * j + 2) =
          (Impl.encodeChar v (((b1' &&& 0x0f) <<< 2) ||| (b2' >>> 6))).val.toUInt8 ∧
        Impl.strByteAt s (sOff + 4 + 4 * j + 3) =
          (Impl.encodeChar v (b2' &&& 0x3f)).val.toUInt8 := by
      intro j hj
      have hm := hmatch (j + 1) (by omega)
      dsimp only at hm ⊢
      rwa [show sOff + 4 * (j + 1) = sOff + 4 + 4 * j by omega,
           show dOff + 3 * (j + 1) = dOff + 3 + 3 * j by omega] at hm
    rcases ih (sOff + 4) (dOff + 3) acc' hmatch' with ⟨out, hdec, hsz, hpre, hbody⟩
    have hacc'Sz : acc'.size = acc.size + 3 := by simp [acc', ByteArray.size_push]
    refine ⟨out, hstep.trans hdec, by omega, ?_, ?_⟩
    · intro k hk
      rw [hpre k (by omega), byteAt_push3]; simp [hk]
    · intro k hk
      by_cases hk0 : k = 0
      · subst hk0; rw [Nat.add_zero, Nat.add_zero, hpre acc.size (by omega), byteAt_push3]; simp [b0]
      · by_cases hk1 : k = 1
        · subst hk1; rw [hpre (acc.size + 1) (by omega), byteAt_push3]
          simp [show ¬(acc.size + 1 < acc.size) by omega, b1]
        · by_cases hk2 : k = 2
          · subst hk2; rw [hpre (acc.size + 2) (by omega), byteAt_push3]
            simp [show ¬(acc.size + 2 < acc.size) by omega, b2]
          · have hb := hbody (k - 3) (by omega)
            rwa [show acc'.size + (k - 3) = acc.size + k by omega,
                 show dOff + 3 + (k - 3) = dOff + k by omega] at hb

private theorem decodeLoop_spec (v : Variant) (s : String) (sOff rem : Nat)
    (acc out : ByteArray) (hdec : Impl.decodeLoop v s sOff rem acc = some out) :
    out.size = acc.size + 3 * rem ∧
    (∀ k, k < acc.size → Impl.byteAt out k = Impl.byteAt acc k) ∧
    (∀ j, j < rem →
      ∃ v0 v1 v2 v3,
        Impl.decodeByte v (Impl.strByteAt s (sOff + 4 * j)) = some v0 ∧
        Impl.decodeByte v (Impl.strByteAt s (sOff + 4 * j + 1)) = some v1 ∧
        Impl.decodeByte v (Impl.strByteAt s (sOff + 4 * j + 2)) = some v2 ∧
        Impl.decodeByte v (Impl.strByteAt s (sOff + 4 * j + 3)) = some v3 ∧
        Impl.byteAt out (acc.size + 3 * j) = (v0 <<< 2) ||| (v1 >>> 4) ∧
        Impl.byteAt out (acc.size + 3 * j + 1) = ((v1 &&& 0x0f) <<< 4) ||| (v2 >>> 2) ∧
        Impl.byteAt out (acc.size + 3 * j + 2) = ((v2 &&& 0x03) <<< 6) ||| v3) := by
  induction rem generalizing sOff acc with
  | zero =>
    unfold Impl.decodeLoop at hdec
    injection hdec with heq; subst heq
    exact ⟨by omega, fun _ _ => rfl, fun _ hj => by omega⟩
  | succ r ih =>
    unfold Impl.decodeLoop at hdec
    cases hd0 : Impl.decodeByte v (Impl.strByteAt s sOff) with
    | none => simp [hd0] at hdec
    | some v0 =>
      cases hd1 : Impl.decodeByte v (Impl.strByteAt s (sOff + 1)) with
      | none => simp [hd0, hd1] at hdec
      | some v1 =>
        cases hd2 : Impl.decodeByte v (Impl.strByteAt s (sOff + 2)) with
        | none => simp [hd0, hd1, hd2] at hdec
        | some v2 =>
          cases hd3 : Impl.decodeByte v (Impl.strByteAt s (sOff + 3)) with
          | none => simp [hd0, hd1, hd2, hd3] at hdec
          | some v3 =>
            simp only [hd0, hd1, hd2, hd3] at hdec
            let b0 := (v0 <<< 2) ||| (v1 >>> 4)
            let b1 := ((v1 &&& 0x0f) <<< 4) ||| (v2 >>> 2)
            let b2 := ((v2 &&& 0x03) <<< 6) ||| v3
            let acc' := ((acc.push b0).push b1).push b2
            have hacc'Sz : acc'.size = acc.size + 3 := by simp [acc', ByteArray.size_push]
            rcases ih (sOff + 4) acc' hdec with ⟨hsz, hpre, hblk⟩
            refine ⟨by omega, ?_, ?_⟩
            · intro k hk; rw [hpre k (by omega), byteAt_push3]; simp [hk]
            · intro j hj
              cases j with
              | zero =>
                refine ⟨v0, v1, v2, v3, by simpa using hd0, by simpa using hd1,
                  by simpa using hd2, by simpa using hd3, ?_, ?_, ?_⟩
                · rw [Nat.mul_zero, Nat.add_zero, hpre acc.size (by omega), byteAt_push3]; simp [b0]
                · rw [Nat.mul_zero, Nat.add_zero, hpre (acc.size + 1) (by omega), byteAt_push3]
                  simp [show ¬(acc.size + 1 < acc.size) by omega, b1]
                · rw [Nat.mul_zero, Nat.add_zero, hpre (acc.size + 2) (by omega), byteAt_push3]
                  simp [show ¬(acc.size + 2 < acc.size) by omega, b2]
              | succ j' =>
                rcases hblk j' (by omega) with ⟨w0, w1, w2, w3, hw0, hw1, hw2, hw3, hb0, hb1, hb2⟩
                refine ⟨w0, w1, w2, w3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · rwa [show sOff + 4 + 4 * j' = sOff + 4 * (j' + 1) by omega] at hw0
                · rwa [show sOff + 4 + 4 * j' + 1 = sOff + 4 * (j' + 1) + 1 by omega] at hw1
                · rwa [show sOff + 4 + 4 * j' + 2 = sOff + 4 * (j' + 1) + 2 by omega] at hw2
                · rwa [show sOff + 4 + 4 * j' + 3 = sOff + 4 * (j' + 1) + 3 by omega] at hw3
                · rwa [show acc'.size + 3 * j' = acc.size + 3 * (j' + 1) by omega] at hb0
                · rwa [show acc'.size + 3 * j' + 1 = acc.size + 3 * (j' + 1) + 1 by omega] at hb1
                · rwa [show acc'.size + 3 * j' + 2 = acc.size + 3 * (j' + 1) + 2 by omega] at hb2

private theorem decodeTail2_of_encoded (v : Variant) (data acc : ByteArray)
    (hm : data.size % 3 = 1) (haccSz : acc.size = 3 * (data.size / 3))
    (haccBody : ∀ k, k < 3 * (data.size / 3) → Impl.byteAt acc k = Impl.byteAt data k) :
    Impl.decodeTail2 v (Impl.encodeWith v data) (4 * (data.size / 3)) acc = some data := by
  have ht := encodeWith_tail1_bytes v data hm
  dsimp only at ht
  unfold Impl.decodeTail2
  rw [ht.1, ht.2.1, decodeByte_encodeChar v _ (sextet0_lt _),
      decodeByte_encodeChar v _ (tail2_sextet1_lt _)]
  simp only [tail2_pad_zero, beq_self_eq_true, ↓reduceIte, pack_unpack_tail2_b0]
  congr 1
  exact byteArray_ext (by rw [ByteArray.size_push, haccSz]; omega) fun k hk => by
    have hk' : k < data.size := by rw [ByteArray.size_push, haccSz] at hk; omega
    rw [← byteAt_eq_getElem _ k hk, ← byteAt_eq_getElem data k hk', byteAt_push]
    by_cases hlt : k < acc.size
    · simp only [hlt, ↓reduceIte]; exact haccBody k (by omega)
    · have heq : k = acc.size := by rw [ByteArray.size_push] at hk; omega
      subst heq; simp [haccSz]

private theorem decodeTail3_of_encoded (v : Variant) (data acc : ByteArray)
    (hm : data.size % 3 = 2) (haccSz : acc.size = 3 * (data.size / 3))
    (haccBody : ∀ k, k < 3 * (data.size / 3) → Impl.byteAt acc k = Impl.byteAt data k) :
    Impl.decodeTail3 v (Impl.encodeWith v data) (4 * (data.size / 3)) acc = some data := by
  have ht := encodeWith_tail2_bytes v data hm
  dsimp only at ht
  unfold Impl.decodeTail3
  rw [ht.1, ht.2.1, ht.2.2.1, decodeByte_encodeChar v _ (sextet0_lt _),
      decodeByte_encodeChar v _ (sextet1_lt _ _),
      decodeByte_encodeChar v _ (tail3_sextet2_lt _)]
  simp only [tail3_pad_zero, beq_self_eq_true, ↓reduceIte, pack_unpack_b0, pack_unpack_tail3_b1]
  congr 1
  exact byteArray_ext (by simp [ByteArray.size_push, haccSz]; omega) fun k hk => by
    have hk' : k < data.size := by simp [ByteArray.size_push, haccSz] at hk; omega
    rw [← byteAt_eq_getElem _ k hk, ← byteAt_eq_getElem data k hk']
    simp only [byteAt_push, ByteArray.size_push]
    by_cases hlt : k < acc.size
    · simp only [hlt, show k < acc.size + 1 by omega, ↓reduceIte]; exact haccBody k (by omega)
    · by_cases heq : k = acc.size
      · subst heq; simp [haccSz]
      · have hk1 : k = acc.size + 1 := by simp [ByteArray.size_push] at hk; omega
        subst hk1; simp [haccSz]

theorem decodeWith_encodeWith (v : Variant) (data : ByteArray) :
    decodeWith v (encodeWith v data) = some data := by
  change Impl.decodeWith v (Impl.encodeWith v data) = some data
  by_cases hempty : data.size = 0
  · have hdata : data = ByteArray.empty := byteArray_ext hempty (fun _ ha => by omega)
    subst hdata
    exact decodeWith_empty v
  · have hlen : (Impl.encodeWith v data).utf8ByteSize = match v with
        | .standard => 4 * ((data.size + 2) / 3)
        | .urlSafe => (4 * data.size + 2) / 3 := encodeWith_utf8ByteSize v data
    have hmod : data.size % 3 = 0 ∨ data.size % 3 = 1 ∨ data.size % 3 = 2 := by omega
    have hcap : ∀ c, ByteArray.emptyWithCapacity c = ByteArray.empty := fun _ => rfl
    cases v
    · dsimp only at hlen
      have hnz : ((Impl.encodeWith .standard data).utf8ByteSize == 0) = false :=
        beq_false_of_ne (by omega)
      have hdiv : ((Impl.encodeWith .standard data).utf8ByteSize % 4 != 0) = false := by
        simp [show (Impl.encodeWith .standard data).utf8ByteSize % 4 = 0 by omega]
      unfold Impl.decodeWith
      simp only [hnz, hdiv, Bool.false_eq_true, ↓reduceIte, hcap]
      rcases hmod with hm | hm | hm
      · have hfull : (Impl.encodeWith .standard data).utf8ByteSize / 4 - 1 =
            data.size / 3 - 1 := by omega
        rw [hfull]
        rcases decodeLoop_of_encoded .standard (Impl.encodeWith .standard data) data 0 0
          (data.size / 3 - 1) ByteArray.empty
          (fun j hj => by simpa using encodeWith_strByteAt_block .standard data j (by omega))
          with ⟨acc, hdec, haccSz, _, haccBody⟩
        simp only [ByteArray.size_empty, Nat.zero_add] at haccSz haccBody
        have hlast := encodeWith_strByteAt_block .standard data (data.size / 3 - 1) (by omega)
        dsimp only at hlast
        have hx3 : Impl.strByteAt (Impl.encodeWith .standard data)
            (4 * (data.size / 3 - 1) + 3) ≠ 0x3d := by
          rw [hlast.2.2.2]; exact encodeChar_ne_pad .standard _
        rw [hdec]
        simp only [beq_false_of_ne hx3, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rcases decodeLoop_of_encoded .standard (Impl.encodeWith .standard data) data
          (4 * (data.size / 3 - 1)) (3 * (data.size / 3 - 1)) 1 acc
          (fun j hj => by
            have hj0 : j = 0 := by omega
            subst hj0; dsimp only; simp only [Nat.mul_zero, Nat.add_zero]; exact hlast)
          with ⟨out, hdec2, houtSz, houtPre, houtBody⟩
        rw [hdec2]
        congr 1
        exact byteArray_ext (by omega) fun k hk => by
          rw [← byteAt_eq_getElem out k hk, ← byteAt_eq_getElem data k (by omega)]
          by_cases hklt : k < acc.size
          · rw [houtPre k hklt]; exact haccBody k (by omega)
          · have hb := houtBody (k - acc.size) (by omega)
            rwa [show acc.size + (k - acc.size) = k by omega,
                 show 3 * (data.size / 3 - 1) + (k - acc.size) = k by omega] at hb
      · have hfull : (Impl.encodeWith .standard data).utf8ByteSize / 4 - 1 =
            data.size / 3 := by omega
        rw [hfull]
        rcases decodeLoop_of_encoded .standard (Impl.encodeWith .standard data) data 0 0
          (data.size / 3) ByteArray.empty
          (fun j hj => by simpa using encodeWith_strByteAt_block .standard data j hj)
          with ⟨acc, hdec, haccSz, _, haccBody⟩
        simp only [ByteArray.size_empty, Nat.zero_add] at haccSz haccBody
        have hpad := (encodeWith_tail1_bytes .standard data hm).2.2 rfl
        rw [hdec]
        simp only [hpad.1, hpad.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        exact decodeTail2_of_encoded .standard data acc hm haccSz haccBody
      · have hfull : (Impl.encodeWith .standard data).utf8ByteSize / 4 - 1 =
            data.size / 3 := by omega
        rw [hfull]
        rcases decodeLoop_of_encoded .standard (Impl.encodeWith .standard data) data 0 0
          (data.size / 3) ByteArray.empty
          (fun j hj => by simpa using encodeWith_strByteAt_block .standard data j hj)
          with ⟨acc, hdec, haccSz, _, haccBody⟩
        simp only [ByteArray.size_empty, Nat.zero_add] at haccSz haccBody
        have ht := encodeWith_tail2_bytes .standard data hm
        dsimp only at ht
        have hx2ne : Impl.strByteAt (Impl.encodeWith .standard data)
            (4 * (data.size / 3) + 2) ≠ 0x3d := by
          rw [ht.2.2.1]; exact encodeChar_ne_pad .standard _
        rw [hdec]
        simp only [beq_false_of_ne hx2ne, ht.2.2.2 rfl, beq_self_eq_true, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        exact decodeTail3_of_encoded .standard data acc hm haccSz haccBody
    · dsimp only at hlen
      have hnz : ((Impl.encodeWith .urlSafe data).utf8ByteSize == 0) = false :=
        beq_false_of_ne (by omega)
      have hne1 : ((Impl.encodeWith .urlSafe data).utf8ByteSize % 4 == 1) = false :=
        beq_false_of_ne (by omega)
      unfold Impl.decodeWith
      simp only [hnz, hne1, Bool.false_eq_true, ↓reduceIte, hcap]
      have hfull : (Impl.encodeWith .urlSafe data).utf8ByteSize / 4 = data.size / 3 := by omega
      rw [hfull]
      rcases decodeLoop_of_encoded .urlSafe (Impl.encodeWith .urlSafe data) data 0 0
        (data.size / 3) ByteArray.empty
        (fun j hj => by simpa using encodeWith_strByteAt_block .urlSafe data j hj)
        with ⟨acc, hdec, haccSz, _, haccBody⟩
      simp only [ByteArray.size_empty, Nat.zero_add] at haccSz haccBody
      rw [hdec]
      rcases hmod with hm | hm | hm
      · simp only [show (Impl.encodeWith .urlSafe data).utf8ByteSize % 4 = 0 by omega]
        congr 1
        exact byteArray_ext (by omega) fun k hk => by
          rw [← byteAt_eq_getElem acc k hk, ← byteAt_eq_getElem data k (by omega)]
          exact haccBody k (by omega)
      · simp only [show (Impl.encodeWith .urlSafe data).utf8ByteSize % 4 = 2 by omega]
        exact decodeTail2_of_encoded .urlSafe data acc hm haccSz haccBody
      · simp only [show (Impl.encodeWith .urlSafe data).utf8ByteSize % 4 = 3 by omega]
        exact decodeTail3_of_encoded .urlSafe data acc hm haccSz haccBody

theorem decode_encode (data : ByteArray) : decode (encode data) = some data :=
  decodeWith_encodeWith .standard data

theorem decodeUrl_encodeUrl (data : ByteArray) : decodeUrl (encodeUrl data) = some data :=
  decodeWith_encodeWith .urlSafe data

private theorem encoded_prefix_eq_of_decodeLoop (v : Variant) (s : String) (full : Nat)
    (acc data : ByteArray)
    (hdec : Impl.decodeLoop v s 0 full ByteArray.empty = some acc)
    (hfull : full ≤ data.size / 3)
    (hpre : ∀ k, k < acc.size → Impl.byteAt data k = Impl.byteAt acc k)
    (k : Nat) (hk : k < 4 * full) :
    Impl.strByteAt (Impl.encodeWith v data) k = Impl.strByteAt s k := by
  rcases decodeLoop_spec v s 0 full ByteArray.empty acc hdec with ⟨haccSz, _, hblk⟩
  simp only [ByteArray.size_empty, Nat.zero_add] at haccSz hblk
  let j := k / 4
  rcases hblk j (by omega) with ⟨v0, v1, v2, v3, hd0, hd1, hd2, hd3, hb0, hb1, hb2⟩
  rcases decodeByte_some v _ v0 hd0 with ⟨hv0, he0⟩
  rcases decodeByte_some v _ v1 hd1 with ⟨hv1, he1⟩
  rcases decodeByte_some v _ v2 hd2 with ⟨hv2, he2⟩
  rcases decodeByte_some v _ v3 hd3 with ⟨hv3, he3⟩
  have henc := encodeWith_strByteAt_block v data j (by omega)
  dsimp only at henc
  rw [hpre (3 * j) (by omega), hpre (3 * j + 1) (by omega), hpre (3 * j + 2) (by omega),
      hb0, hb1, hb2] at henc
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · rw [show k = 4 * j by omega, henc.1, unpack_pack_v0 v0 v1 hv0 hv1, he0]
  · rw [show k = 4 * j + 1 by omega, henc.2.1, unpack_pack_v1 v0 v1 v2 hv1 hv2, he1]
  · rw [show k = 4 * j + 2 by omega, henc.2.2.1, unpack_pack_v2 v1 v2 v3 hv2 hv3, he2]
  · rw [show k = 4 * j + 3 by omega, henc.2.2.2, unpack_pack_v3 v2 v3 hv3, he3]

private theorem decodeTail2_spec (v : Variant) (s : String) (tail : Nat) (acc data : ByteArray)
    (ht : Impl.decodeTail2 v s tail acc = some data) :
    ∃ v0 v1,
      Impl.decodeByte v (Impl.strByteAt s tail) = some v0 ∧
      Impl.decodeByte v (Impl.strByteAt s (tail + 1)) = some v1 ∧
      v1 &&& 0x0f = 0 ∧
      data = acc.push ((v0 <<< 2) ||| (v1 >>> 4)) := by
  unfold Impl.decodeTail2 at ht
  cases hd0 : Impl.decodeByte v (Impl.strByteAt s tail) with
  | none => simp [hd0] at ht
  | some v0 =>
    cases hd1 : Impl.decodeByte v (Impl.strByteAt s (tail + 1)) with
    | none => simp [hd0, hd1] at ht
    | some v1 =>
      simp only [hd0, hd1] at ht
      split at ht
      · rename_i hp
        injection ht with heq
        exact ⟨v0, v1, rfl, rfl, eq_of_beq hp, heq.symm⟩
      · cases ht

private theorem decodeTail3_spec (v : Variant) (s : String) (tail : Nat) (acc data : ByteArray)
    (ht : Impl.decodeTail3 v s tail acc = some data) :
    ∃ v0 v1 v2,
      Impl.decodeByte v (Impl.strByteAt s tail) = some v0 ∧
      Impl.decodeByte v (Impl.strByteAt s (tail + 1)) = some v1 ∧
      Impl.decodeByte v (Impl.strByteAt s (tail + 2)) = some v2 ∧
      v2 &&& 0x03 = 0 ∧
      data = (acc.push ((v0 <<< 2) ||| (v1 >>> 4))).push
        (((v1 &&& 0x0f) <<< 4) ||| (v2 >>> 2)) := by
  unfold Impl.decodeTail3 at ht
  cases hd0 : Impl.decodeByte v (Impl.strByteAt s tail) with
  | none => simp [hd0] at ht
  | some v0 =>
    cases hd1 : Impl.decodeByte v (Impl.strByteAt s (tail + 1)) with
    | none => simp [hd0, hd1] at ht
    | some v1 =>
      cases hd2 : Impl.decodeByte v (Impl.strByteAt s (tail + 2)) with
      | none => simp [hd0, hd1, hd2] at ht
      | some v2 =>
        simp only [hd0, hd1, hd2] at ht
        split at ht
        · rename_i hp
          injection ht with heq
          exact ⟨v0, v1, v2, rfl, rfl, rfl, eq_of_beq hp, heq.symm⟩
        · cases ht

private theorem encodeWith_eq_of_tail2 (v : Variant) (s : String) (full : Nat)
    (acc data : ByteArray)
    (hloop : Impl.decodeLoop v s 0 full ByteArray.empty = some acc)
    (ht : Impl.decodeTail2 v s (4 * full) acc = some data)
    (hszS : s.utf8ByteSize = match v with | .standard => 4 * full + 4 | .urlSafe => 4 * full + 2)
    (hpad : v = .standard →
      Impl.strByteAt s (4 * full + 2) = 0x3d ∧ Impl.strByteAt s (4 * full + 3) = 0x3d) :
    Impl.encodeWith v data = s := by
  have haccSz : acc.size = 3 * full := by
    simpa using (decodeLoop_spec v s 0 full ByteArray.empty acc hloop).1
  rcases decodeTail2_spec v s (4 * full) acc data ht with ⟨v0, v1, hd0, hd1, hpad0, hdata⟩
  subst hdata
  rcases decodeByte_some v _ v0 hd0 with ⟨hv0, he0⟩
  rcases decodeByte_some v _ v1 hd1 with ⟨hv1, he1⟩
  have hdSz : (acc.push ((v0 <<< 2) ||| (v1 >>> 4))).size = 3 * full + 1 := by
    rw [ByteArray.size_push, haccSz]
  have hsz : (Impl.encodeWith v (acc.push ((v0 <<< 2) ||| (v1 >>> 4)))).utf8ByteSize =
      s.utf8ByteSize := by
    have he := encodeWith_utf8ByteSize v (acc.push ((v0 <<< 2) ||| (v1 >>> 4)))
    change (Impl.encodeWith v _).utf8ByteSize = _ at he
    rw [he, hdSz, hszS]; cases v <;> dsimp only <;> omega
  apply string_ext_strByteAt hsz
  intro k hk
  rw [hsz] at hk
  by_cases hlt : k < 4 * full
  · exact encoded_prefix_eq_of_decodeLoop v s full acc _ hloop
      (by omega) (fun m hm => by simp [byteAt_push, hm]) k hlt
  · have het := encodeWith_tail1_bytes v (acc.push ((v0 <<< 2) ||| (v1 >>> 4))) (by omega)
    dsimp only at het
    rw [show (acc.push ((v0 <<< 2) ||| (v1 >>> 4))).size / 3 = full by omega,
        show Impl.byteAt (acc.push ((v0 <<< 2) ||| (v1 >>> 4))) (3 * full) =
          (v0 <<< 2) ||| (v1 >>> 4) by simp [byteAt_push, haccSz]] at het
    cases v
    · simp only at hszS
      have hcases : k = 4 * full ∨ k = 4 * full + 1 ∨ k = 4 * full + 2 ∨ k = 4 * full + 3 := by
        omega
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [het.1, unpack_pack_v0 v0 v1 hv0 hv1, he0]
      · rw [het.2.1, unpack_pack_tail2_v1 v0 v1 hv1 hpad0, he1]
      · rw [(het.2.2 rfl).1, (hpad rfl).1]
      · rw [(het.2.2 rfl).2, (hpad rfl).2]
    · simp only at hszS
      have hcases : k = 4 * full ∨ k = 4 * full + 1 := by omega
      rcases hcases with rfl | rfl
      · rw [het.1, unpack_pack_v0 v0 v1 hv0 hv1, he0]
      · rw [het.2.1, unpack_pack_tail2_v1 v0 v1 hv1 hpad0, he1]

private theorem encodeWith_eq_of_tail3 (v : Variant) (s : String) (full : Nat)
    (acc data : ByteArray)
    (hloop : Impl.decodeLoop v s 0 full ByteArray.empty = some acc)
    (ht : Impl.decodeTail3 v s (4 * full) acc = some data)
    (hszS : s.utf8ByteSize = match v with | .standard => 4 * full + 4 | .urlSafe => 4 * full + 3)
    (hpad : v = .standard → Impl.strByteAt s (4 * full + 3) = 0x3d) :
    Impl.encodeWith v data = s := by
  have haccSz : acc.size = 3 * full := by
    simpa using (decodeLoop_spec v s 0 full ByteArray.empty acc hloop).1
  rcases decodeTail3_spec v s (4 * full) acc data ht with
    ⟨v0, v1, v2, hd0, hd1, hd2, hpad0, hdata⟩
  subst hdata
  rcases decodeByte_some v _ v0 hd0 with ⟨hv0, he0⟩
  rcases decodeByte_some v _ v1 hd1 with ⟨hv1, he1⟩
  rcases decodeByte_some v _ v2 hd2 with ⟨hv2, he2⟩
  let b0 := (v0 <<< 2) ||| (v1 >>> 4)
  let b1 := ((v1 &&& 0x0f) <<< 4) ||| (v2 >>> 2)
  have hdSz : ((acc.push b0).push b1).size = 3 * full + 2 := by
    simp [ByteArray.size_push, haccSz]
  have hsz : (Impl.encodeWith v ((acc.push b0).push b1)).utf8ByteSize = s.utf8ByteSize := by
    have he := encodeWith_utf8ByteSize v ((acc.push b0).push b1)
    change (Impl.encodeWith v _).utf8ByteSize = _ at he
    rw [he, hdSz, hszS]; cases v <;> dsimp only <;> omega
  apply string_ext_strByteAt hsz
  intro k hk
  rw [hsz] at hk
  by_cases hlt : k < 4 * full
  · exact encoded_prefix_eq_of_decodeLoop v s full acc _ hloop
      (by omega)
      (fun m hm => by simp [byteAt_push, ByteArray.size_push, hm, show m < acc.size + 1 by omega])
      k hlt
  · have het := encodeWith_tail2_bytes v ((acc.push b0).push b1) (by omega)
    dsimp only at het
    rw [show ((acc.push b0).push b1).size / 3 = full by omega,
        show Impl.byteAt ((acc.push b0).push b1) (3 * full) = b0 by
          simp [byteAt_push, ByteArray.size_push, haccSz],
        show Impl.byteAt ((acc.push b0).push b1) (3 * full + 1) = b1 by
          simp [byteAt_push, ByteArray.size_push, haccSz]] at het
    cases v
    · simp only at hszS
      have hcases : k = 4 * full ∨ k = 4 * full + 1 ∨ k = 4 * full + 2 ∨ k = 4 * full + 3 := by
        omega
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [het.1, unpack_pack_v0 v0 v1 hv0 hv1, he0]
      · rw [het.2.1, unpack_pack_v1 v0 v1 v2 hv1 hv2, he1]
      · rw [het.2.2.1, unpack_pack_tail3_v2 v1 v2 hv2 hpad0, he2]
      · rw [het.2.2.2 rfl, hpad rfl]
    · simp only at hszS
      have hcases : k = 4 * full ∨ k = 4 * full + 1 ∨ k = 4 * full + 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · rw [het.1, unpack_pack_v0 v0 v1 hv0 hv1, he0]
      · rw [het.2.1, unpack_pack_v1 v0 v1 v2 hv1 hv2, he1]
      · rw [het.2.2.1, unpack_pack_tail3_v2 v1 v2 hv2 hpad0, he2]

theorem encodeWith_decodeWith (v : Variant) (s : String) (data : ByteArray)
    (h : decodeWith v s = some data) : encodeWith v data = s := by
  change Impl.encodeWith v data = s
  change Impl.decodeWith v s = some data at h
  have hcap : ∀ c, ByteArray.emptyWithCapacity c = ByteArray.empty := fun _ => rfl
  unfold Impl.decodeWith at h
  by_cases hn0 : s.utf8ByteSize = 0
  · simp only [hn0, beq_self_eq_true, ↓reduceIte] at h
    injection h with heq; subst heq
    apply string_ext_strByteAt
    · change (encodeWith v ByteArray.empty).utf8ByteSize = s.utf8ByteSize
      rw [encodeWith_empty, String.utf8ByteSize_empty, hn0]
    · intro i hi
      change i < (encodeWith v ByteArray.empty).utf8ByteSize at hi
      rw [encodeWith_empty] at hi; simp at hi
  · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte, hcap] at h
    cases v
    · by_cases hdiv : s.utf8ByteSize % 4 = 0
      · have hdivb : (s.utf8ByteSize % 4 != 0) = false := by simp [hdiv]
        simp only [hdivb, Bool.false_eq_true, ↓reduceIte] at h
        let full := s.utf8ByteSize / 4 - 1
        cases hloop : Impl.decodeLoop .standard s 0 full ByteArray.empty with
        | none => simp [full, hloop] at h
        | some acc =>
          simp only [full, hloop] at h
          by_cases hp2 : (Impl.strByteAt s (4 * full + 2) == 0x3d &&
              Impl.strByteAt s (4 * full + 3) == 0x3d) = true
          · simp only [full, hp2, ↓reduceIte] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at hp2
            exact encodeWith_eq_of_tail2 .standard s full acc data hloop h
              (by dsimp only; omega) (fun _ => hp2)
          · simp only [full] at hp2
            simp only [hp2] at h
            by_cases hp3 : (Impl.strByteAt s (4 * full + 3) == 0x3d) = true
            · simp only [full] at hp3
              simp only [hp3, ↓reduceIte] at h
              exact encodeWith_eq_of_tail3 .standard s full acc data hloop h
                (by dsimp only; omega) (fun _ => eq_of_beq hp3)
            · simp only [full] at hp3
              simp only [hp3] at h
              have haccSz : acc.size = 3 * full := by
                simpa using (decodeLoop_spec .standard s 0 full ByteArray.empty acc hloop).1
              rcases decodeLoop_spec .standard s (4 * full) 1 acc data h with
                ⟨hdSz, hdPre, hdBlk⟩
              rcases hdBlk 0 (by omega) with
                ⟨v0, v1, v2, v3, hd0, hd1, hd2, hd3, hb0, hb1, hb2⟩
              simp only [Nat.mul_zero, Nat.add_zero] at hd0 hd1 hd2 hd3 hb0 hb1 hb2
              rcases decodeByte_some .standard _ v0 hd0 with ⟨hv0, he0⟩
              rcases decodeByte_some .standard _ v1 hd1 with ⟨hv1, he1⟩
              rcases decodeByte_some .standard _ v2 hd2 with ⟨hv2, he2⟩
              rcases decodeByte_some .standard _ v3 hd3 with ⟨hv3, he3⟩
              have hsz : (Impl.encodeWith .standard data).utf8ByteSize = s.utf8ByteSize := by
                have he := encodeWith_utf8ByteSize .standard data
                change (Impl.encodeWith .standard data).utf8ByteSize = _ at he
                dsimp only at he; rw [he]; omega
              apply string_ext_strByteAt hsz
              intro k hk
              rw [hsz] at hk
              by_cases hlt : k < 4 * full
              · exact encoded_prefix_eq_of_decodeLoop .standard s full acc data hloop
                  (by omega) hdPre k hlt
              · have henc := encodeWith_strByteAt_block .standard data full (by omega)
                dsimp only at henc
                rw [← haccSz, hb0, hb1, hb2] at henc
                have hcases : k = 4 * full ∨ k = 4 * full + 1 ∨ k = 4 * full + 2 ∨
                    k = 4 * full + 3 := by omega
                rcases hcases with rfl | rfl | rfl | rfl
                · rw [henc.1, unpack_pack_v0 v0 v1 hv0 hv1, he0]
                · rw [henc.2.1, unpack_pack_v1 v0 v1 v2 hv1 hv2, he1]
                · rw [henc.2.2.1, unpack_pack_v2 v1 v2 v3 hv2 hv3, he2]
                · rw [henc.2.2.2, unpack_pack_v3 v2 v3 hv3, he3]
      · have hdivb : (s.utf8ByteSize % 4 != 0) = true := by simp [hdiv]
        simp [hdivb] at h
    · by_cases hmod1 : s.utf8ByteSize % 4 = 1
      · simp [hmod1] at h
      · simp only [beq_false_of_ne hmod1, Bool.false_eq_true, ↓reduceIte] at h
        let full := s.utf8ByteSize / 4
        cases hloop : Impl.decodeLoop .urlSafe s 0 full ByteArray.empty with
        | none => simp [full, hloop] at h
        | some acc =>
          simp only [full, hloop] at h
          have hmods : s.utf8ByteSize % 4 = 0 ∨ s.utf8ByteSize % 4 = 2 ∨
              s.utf8ByteSize % 4 = 3 := by omega
          rcases hmods with hm | hm | hm
          · simp only [hm] at h
            injection h with heq; subst heq
            have haccSz : acc.size = 3 * full := by
              simpa using (decodeLoop_spec .urlSafe s 0 full ByteArray.empty acc hloop).1
            have hsz : (Impl.encodeWith .urlSafe acc).utf8ByteSize = s.utf8ByteSize := by
              have he := encodeWith_utf8ByteSize .urlSafe acc
              change (Impl.encodeWith .urlSafe acc).utf8ByteSize = _ at he
              dsimp only at he; rw [he, haccSz]; omega
            apply string_ext_strByteAt hsz
            intro k hk; rw [hsz] at hk
            exact encoded_prefix_eq_of_decodeLoop .urlSafe s full acc acc hloop
              (by omega) (fun _ _ => rfl) k (by omega)
          · simp only [hm] at h
            exact encodeWith_eq_of_tail2 .urlSafe s full acc data hloop h
              (by dsimp only; omega) (fun hc => nomatch hc)
          · simp only [hm] at h
            exact encodeWith_eq_of_tail3 .urlSafe s full acc data hloop h
              (by dsimp only; omega) (fun hc => nomatch hc)

theorem encode_decode (s : String) (data : ByteArray)
    (h : decode s = some data) : encode data = s :=
  encodeWith_decodeWith .standard s data h

theorem encodeUrl_decodeUrl (s : String) (data : ByteArray)
    (h : decodeUrl s = some data) : encodeUrl data = s :=
  encodeWith_decodeWith .urlSafe s data h

theorem decodeWith_iff_encodeWith (v : Variant) (s : String) (data : ByteArray) :
    decodeWith v s = some data ↔ encodeWith v data = s :=
  ⟨encodeWith_decodeWith v s data, fun h => h ▸ decodeWith_encodeWith v data⟩

theorem encodeWith_injective (v : Variant) : Function.Injective (encodeWith v) := by
  intro d1 d2 h
  have h1 := decodeWith_encodeWith v d1
  rw [h, decodeWith_encodeWith] at h1
  exact Option.some.inj h1.symm

theorem decodeWith_injective (v : Variant) (s1 s2 : String) (data : ByteArray)
    (h1 : decodeWith v s1 = some data) (h2 : decodeWith v s2 = some data) : s1 = s2 := by
  rw [← encodeWith_decodeWith v s1 data h1, encodeWith_decodeWith v s2 data h2]

theorem decodeWith_utf8ByteSize (v : Variant) (s : String) (data : ByteArray)
    (h : decodeWith v s = some data) :
    s.utf8ByteSize =
      match v with
      | .standard => 4 * ((data.size + 2) / 3)
      | .urlSafe => (4 * data.size + 2) / 3 := by
  have heq := encodeWith_decodeWith v s data h
  cases v
  · dsimp only; rw [← heq, encodeWith_utf8ByteSize]
  · dsimp only; rw [← heq, encodeWith_utf8ByteSize]

theorem decodeWith_urlSafe_size (s : String) (data : ByteArray)
    (h : decodeWith .urlSafe s = some data) : data.size = (3 * s.utf8ByteSize) / 4 := by
  have hlen := decodeWith_utf8ByteSize .urlSafe s data h
  simp only at hlen
  omega

theorem decodeWith_size_le (v : Variant) (s : String) (data : ByteArray)
    (h : decodeWith v s = some data) : data.size ≤ (3 * s.utf8ByteSize) / 4 := by
  have hlen := decodeWith_utf8ByteSize v s data h
  cases v <;> simp only at hlen <;> omega

theorem decodeWith_standard_bad_len (s : String) (h : s.utf8ByteSize % 4 ≠ 0) :
    decodeWith .standard s = none := by
  change Impl.decodeWith .standard s = none
  unfold Impl.decodeWith
  have hnz : (s.utf8ByteSize == 0) = false := by
    simp; intro h0; exact h (by simp [h0])
  have hne : (s.utf8ByteSize % 4 != 0) = true := by
    simp [h]
  simp [hnz, hne]

theorem decodeWith_urlSafe_bad_len (s : String) (h : s.utf8ByteSize % 4 = 1) :
    decodeWith .urlSafe s = none := by
  change Impl.decodeWith .urlSafe s = none
  unfold Impl.decodeWith
  have hnz : (s.utf8ByteSize == 0) = false := by
    simp; intro h0; rw [h0] at h; simp at h
  simp [hnz, h]

theorem decodeWith_rejects_non_ascii (v : Variant) (s : String) (i : Nat)
    (h : i < s.utf8ByteSize) (hb : 0x80 ≤ s.getUTF8Byte ⟨i⟩ h) :
    decodeWith v s = none := by
  cases hdec : decodeWith v s with
  | none => rfl
  | some data =>
    have heq := encodeWith_decodeWith v s data hdec
    subst heq
    have h1 : ((encodeWith v data).getUTF8Byte ⟨i⟩ h).toNat < 0x80 := encodeWith_ascii v data i h
    have h2 : 0x80 ≤ ((encodeWith v data).getUTF8Byte ⟨i⟩ h).toNat := hb
    omega

theorem decodeWith_urlSafe_rejects_pad (s : String) (i : Nat)
    (h : i < s.utf8ByteSize) (hb : s.getUTF8Byte ⟨i⟩ h = 0x3d) :
    decodeWith .urlSafe s = none := by
  cases hdec : decodeWith .urlSafe s with
  | none => rfl
  | some data =>
    have heq := encodeWith_decodeWith .urlSafe s data hdec
    subst heq
    exact absurd hb (encodeWith_urlSafe_no_pad data i h)

theorem rfc4648_encode_empty : encode (ByteArray.mk #[]) = "" := by decide +kernel
theorem rfc4648_encode_f : encode (ByteArray.mk #[0x66]) = "Zg==" := by decide +kernel
theorem rfc4648_encode_fo : encode (ByteArray.mk #[0x66, 0x6f]) = "Zm8=" := by decide +kernel
theorem rfc4648_encode_foo : encode (ByteArray.mk #[0x66, 0x6f, 0x6f]) = "Zm9v" := by decide +kernel
theorem rfc4648_encode_foob :
    encode (ByteArray.mk #[0x66, 0x6f, 0x6f, 0x62]) = "Zm9vYg==" := by decide +kernel
theorem rfc4648_encode_fooba :
    encode (ByteArray.mk #[0x66, 0x6f, 0x6f, 0x62, 0x61]) = "Zm9vYmE=" := by decide +kernel
theorem rfc4648_encode_foobar :
    encode (ByteArray.mk #[0x66, 0x6f, 0x6f, 0x62, 0x61, 0x72]) = "Zm9vYmFy" := by decide +kernel

theorem rfc4648_decode_empty : decode "" = some (ByteArray.mk #[]) := by decide +kernel
theorem rfc4648_decode_f : decode "Zg==" = some (ByteArray.mk #[0x66]) := by decide +kernel
theorem rfc4648_decode_fo : decode "Zm8=" = some (ByteArray.mk #[0x66, 0x6f]) := by decide +kernel
theorem rfc4648_decode_foo :
    decode "Zm9v" = some (ByteArray.mk #[0x66, 0x6f, 0x6f]) := by decide +kernel
theorem rfc4648_decode_foob :
    decode "Zm9vYg==" = some (ByteArray.mk #[0x66, 0x6f, 0x6f, 0x62]) := by decide +kernel
theorem rfc4648_decode_fooba :
    decode "Zm9vYmE=" = some (ByteArray.mk #[0x66, 0x6f, 0x6f, 0x62, 0x61]) := by decide +kernel
theorem rfc4648_decode_foobar :
    decode "Zm9vYmFy" = some (ByteArray.mk #[0x66, 0x6f, 0x6f, 0x62, 0x61, 0x72]) := by decide +kernel

theorem rfc4648_encodeUrl_empty : encodeUrl (ByteArray.mk #[]) = "" := by decide +kernel
theorem rfc4648_encodeUrl_f : encodeUrl (ByteArray.mk #[0x66]) = "Zg" := by decide +kernel
theorem rfc4648_encodeUrl_fo : encodeUrl (ByteArray.mk #[0x66, 0x6f]) = "Zm8" := by decide +kernel
theorem rfc4648_encodeUrl_foo :
    encodeUrl (ByteArray.mk #[0x66, 0x6f, 0x6f]) = "Zm9v" := by decide +kernel
theorem rfc4648_encodeUrl_foob :
    encodeUrl (ByteArray.mk #[0x66, 0x6f, 0x6f, 0x62]) = "Zm9vYg" := by decide +kernel
theorem rfc4648_encodeUrl_fooba :
    encodeUrl (ByteArray.mk #[0x66, 0x6f, 0x6f, 0x62, 0x61]) = "Zm9vYmE" := by decide +kernel
theorem rfc4648_encodeUrl_foobar :
    encodeUrl (ByteArray.mk #[0x66, 0x6f, 0x6f, 0x62, 0x61, 0x72]) = "Zm9vYmFy" := by decide +kernel

theorem rfc4648_decodeUrl_empty : decodeUrl "" = some (ByteArray.mk #[]) := by decide +kernel
theorem rfc4648_decodeUrl_f : decodeUrl "Zg" = some (ByteArray.mk #[0x66]) := by decide +kernel
theorem rfc4648_decodeUrl_fo :
    decodeUrl "Zm8" = some (ByteArray.mk #[0x66, 0x6f]) := by decide +kernel
theorem rfc4648_decodeUrl_foo :
    decodeUrl "Zm9v" = some (ByteArray.mk #[0x66, 0x6f, 0x6f]) := by decide +kernel
theorem rfc4648_decodeUrl_foob :
    decodeUrl "Zm9vYg" = some (ByteArray.mk #[0x66, 0x6f, 0x6f, 0x62]) := by decide +kernel
theorem rfc4648_decodeUrl_fooba :
    decodeUrl "Zm9vYmE" = some (ByteArray.mk #[0x66, 0x6f, 0x6f, 0x62, 0x61]) := by decide +kernel
theorem rfc4648_decodeUrl_foobar :
    decodeUrl "Zm9vYmFy" = some (ByteArray.mk #[0x66, 0x6f, 0x6f, 0x62, 0x61, 0x72]) := by
  decide +kernel

theorem alphabet_encode_standard :
    encode (ByteArray.mk #[0xfb, 0xff, 0xbf]) = "+/+/" := by decide +kernel
theorem alphabet_decode_standard :
    decode "+/+/" = some (ByteArray.mk #[0xfb, 0xff, 0xbf]) := by decide +kernel
theorem alphabet_encode_urlSafe :
    encodeUrl (ByteArray.mk #[0xfb, 0xff, 0xbf]) = "-_-_" := by decide +kernel
theorem alphabet_decode_urlSafe :
    decodeUrl "-_-_" = some (ByteArray.mk #[0xfb, 0xff, 0xbf]) := by decide +kernel

theorem reject_noncanonical_pad_standard :
    decode "Zh==" = none ∧ decode "Zi==" = none ∧
    decode "AB==" = none ∧ decode "AAB=" = none := by decide +kernel

theorem reject_noncanonical_pad_urlSafe :
    decodeUrl "Zh" = none ∧ decodeUrl "AAB" = none := by decide +kernel

theorem reject_misplaced_pad_standard :
    decode "AA=A" = none ∧ decode "=AAA" = none ∧
    decode "====" = none ∧ decode "A===" = none ∧
    decode "AA==AAAA" = none := by decide +kernel

theorem reject_misplaced_pad_urlSafe :
    decodeUrl "AA=A" = none ∧ decodeUrl "=AAA" = none ∧
    decodeUrl "====" = none ∧ decodeUrl "A===" = none ∧
    decodeUrl "AA==AAAA" = none := by decide +kernel

theorem reject_padded_urlSafe :
    decodeUrl "Zg==" = none ∧ decodeUrl "Zm8=" = none := by decide +kernel

theorem reject_cross_alphabet :
    decodeUrl "+/+/" = none ∧ decode "-_-_" = none := by decide +kernel

theorem reject_whitespace :
    decode "Zm9v\n" = none ∧ decode " Zm9v" = none ∧
    decode "Zm 9" = none ∧ decode "Zm\nv" = none ∧
    decode "Zm\r9" = none ∧ decode "Zm\t9" = none ∧
    decodeUrl "Zm9v\n" = none ∧ decodeUrl " Zm9v" = none ∧
    decodeUrl "Zm 9" = none ∧ decodeUrl "Zm\nv" = none ∧
    decodeUrl "Zm\r9" = none ∧ decodeUrl "Zm\t9" = none ∧
    decodeUrl "Z " = none ∧ decodeUrl "Zm " = none := by decide +kernel

theorem reject_non_ascii :
    decode "é" = none ∧ decode "Zmé" = none ∧ decode "Zm9é" = none ∧
    decodeUrl "é" = none ∧ decodeUrl "Zmé" = none ∧ decodeUrl "Zm9é" = none := by decide +kernel

theorem reject_bad_len_standard :
    decode "!" = none ∧ decode "!!" = none ∧ decode "A" = none ∧ decode "AAAAA" = none ∧
    decode "AA" = none ∧ decode "AAA" = none := by decide +kernel

theorem reject_bad_len_urlSafe :
    decodeUrl "!" = none ∧ decodeUrl "A" = none ∧
    decodeUrl "AAAAA" = none := by decide +kernel

theorem reject_invalid_char_urlSafe :
    decodeUrl "!!" = none ∧ decodeUrl "!!!" = none ∧
    decodeUrl "!!!!" = none := by decide +kernel

end LeanSweProofs.Pure.Base64
