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

def standardAlphabet : String :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

def urlSafeAlphabet : String :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"

def alphabet : Variant → String
  | .standard => standardAlphabet
  | .urlSafe => urlSafeAlphabet

theorem alphabet_utf8ByteSize (v : Variant) : (alphabet v).utf8ByteSize = 64 := by
  cases v <;> rfl

def specByte (v : Variant) (i : Fin 64) : UInt8 :=
  (alphabet v).getUTF8Byte ⟨i.val⟩
    (show i.val < (alphabet v).utf8ByteSize by rw [alphabet_utf8ByteSize]; exact i.isLt)

def specChar (v : Variant) (i : Fin 64) : Char :=
  Char.ofNat (specByte v i).toNat

private def findByte (b : UInt8) (idx : Nat) : List UInt8 → Option UInt8
  | [] => none
  | x :: xs => if x == b then some (UInt8.ofNat idx) else findByte b (idx + 1) xs

def specDecodeByte (v : Variant) (b : UInt8) : Option UInt8 :=
  findByte b 0 (alphabet v).toByteArray.data.toList

private theorem findByte_some (b x : UInt8) (idx : Nat) (xs : List UInt8)
    (hlen : idx + xs.length ≤ 256) (h : findByte b idx xs = some x) :
    ∃ (k : Nat) (hk : k < xs.length), x.toNat = idx + k ∧ xs[k] = b := by
  induction xs generalizing idx with
  | nil => simp [findByte] at h
  | cons y ys ih =>
    unfold findByte at h
    by_cases hy : (y == b) = true
    · simp only [hy, ↓reduceIte, Option.some.injEq] at h; subst h
      refine ⟨0, Nat.zero_lt_succ _, ?_, beq_iff_eq.mp hy⟩
      simp only [Nat.add_zero]
      exact Nat.mod_eq_of_lt (by simp at hlen; omega)
    · simp only [hy, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨k, hk, hxk, hget⟩ := ih (idx + 1) (by simp at hlen; omega) h
      exact ⟨k + 1, Nat.succ_lt_succ hk, by omega, hget⟩

theorem specDecodeByte_some (v : Variant) (b x : UInt8)
    (h : specDecodeByte v b = some x) :
    ∃ hlt : x.toNat < 64, specByte v ⟨x.toNat, hlt⟩ = b := by
  have hlen : (alphabet v).toByteArray.data.toList.length = 64 := by
    change (alphabet v).toByteArray.size = 64
    rw [String.size_toByteArray, alphabet_utf8ByteSize]
  obtain ⟨k, hk, hxk, hget⟩ := findByte_some b x 0 _ (by omega) h
  have hlt : x.toNat < 64 := by omega
  refine ⟨hlt, ?_⟩
  unfold specByte; rw [String.getUTF8Byte_eq_getElem]
  have hkx : x.toNat = k := by omega
  subst hkx; exact hget

private theorem spec64_ok (v : Variant) (i : Fin 64) :
    specByte v i < 0x80 ∧ specByte v i ≠ 0x3d ∧
    (specChar v i).val < 0x80 ∧ (specChar v i).val.toUInt8 = specByte v i ∧
    Impl.encodeChar v (UInt8.ofNat i.val) = specChar v i ∧
    specDecodeByte v (specByte v i) = some (UInt8.ofNat i.val) := by
  cases v <;> (revert i; decide +kernel)

theorem specByte_lt_0x80 (v : Variant) (i : Fin 64) : specByte v i < 0x80 :=
  (spec64_ok v i).1

theorem specByte_ne_pad (v : Variant) (i : Fin 64) : specByte v i ≠ 0x3d :=
  (spec64_ok v i).2.1

theorem specChar_val_toUInt8 (v : Variant) (i : Fin 64) :
    (specChar v i).val.toUInt8 = specByte v i :=
  (spec64_ok v i).2.2.2.1

theorem encodeChar_eq_specChar (v : Variant) (x : UInt8) (hx : x < 64) :
    Impl.encodeChar v x = specChar v ⟨x.toNat, hx⟩ := by
  simpa [UInt8.ofNat_toNat] using (spec64_ok v ⟨x.toNat, hx⟩).2.2.2.2.1

theorem specDecodeByte_specByte (v : Variant) (i : Fin 64) :
    specDecodeByte v (specByte v i) = some (UInt8.ofNat i.val) :=
  (spec64_ok v i).2.2.2.2.2

theorem decodeByte_eq_specDecodeByte (v : Variant) (b : UInt8) :
    Impl.decodeByte v b = specDecodeByte v b := by
  have h : ∀ i : Fin 256,
      Impl.decodeByte v (UInt8.ofNat i.val) = specDecodeByte v (UInt8.ofNat i.val) := by
    cases v <;> decide +kernel
  simpa [UInt8.ofNat_toNat] using h ⟨b.toNat, b.toBitVec.isLt⟩

private theorem encodeChar_clamp (v : Variant) (x : UInt8) (hx : ¬x < 64) :
    Impl.encodeChar v x = specChar v ⟨63, by decide⟩ := by
  have hx' : ¬x.toNat < 64 := hx
  have h1 : ¬x < 26 := by change ¬x.toNat < 26; omega
  have h2 : ¬x < 52 := by change ¬x.toNat < 52; omega
  have h3 : ¬x < 62 := by change ¬x.toNat < 62; omega
  have h4 : (x == 62) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; rintro rfl; exact hx (by decide)
  unfold Impl.encodeChar
  simp only [h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true]
  cases v <;> decide +kernel

private theorem encodeChar_ascii (v : Variant) (x : UInt8) :
    (Impl.encodeChar v x).val < 0x80 := by
  by_cases hx : x < 64
  · rw [encodeChar_eq_specChar v x hx]; exact (spec64_ok v _).2.2.1
  · rw [encodeChar_clamp v x hx]; exact (spec64_ok v _).2.2.1

private theorem encodeChar_byte_lt_0x80 (v : Variant) (x : UInt8) :
    (Impl.encodeChar v x).val.toUInt8 < 0x80 := by
  by_cases hx : x < 64
  · rw [encodeChar_eq_specChar v x hx, specChar_val_toUInt8]; exact specByte_lt_0x80 v _
  · rw [encodeChar_clamp v x hx, specChar_val_toUInt8]; exact specByte_lt_0x80 v _

private theorem encodeChar_ne_pad (v : Variant) (x : UInt8) :
    (Impl.encodeChar v x).val.toUInt8 ≠ 0x3d := by
  by_cases hx : x < 64
  · rw [encodeChar_eq_specChar v x hx, specChar_val_toUInt8]; exact specByte_ne_pad v _
  · rw [encodeChar_clamp v x hx, specChar_val_toUInt8]; exact specByte_ne_pad v _

private theorem decodeByte_encodeChar (v : Variant) (x : UInt8) (hx : x < 64) :
    Impl.decodeByte v (Impl.encodeChar v x).val.toUInt8 = some x := by
  rw [decodeByte_eq_specDecodeByte, encodeChar_eq_specChar v x hx, specChar_val_toUInt8,
      specDecodeByte_specByte]
  simp [UInt8.ofNat_toNat]

private theorem decodeByte_some (v : Variant) (b x : UInt8)
    (h : Impl.decodeByte v b = some x) :
    x < 64 ∧ (Impl.encodeChar v x).val.toUInt8 = b := by
  rw [decodeByte_eq_specDecodeByte] at h
  obtain ⟨hlt, hsb⟩ := specDecodeByte_some v b x h
  exact ⟨hlt, by rw [encodeChar_eq_specChar v x hlt, specChar_val_toUInt8, hsb]⟩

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

private def sextet (v : Variant) (n : Nat) : Char :=
  specChar v ⟨n % 64, Nat.mod_lt n (by decide)⟩

def specEncodeBytes (v : Variant) : List UInt8 → List Char
  | [] => []
  | [b0] =>
    let w := b0.toNat
    let c0 := sextet v (w / 4)
    let c1 := sextet v ((w % 4) * 16)
    match v with
    | .standard => [c0, c1, '=', '=']
    | .urlSafe => [c0, c1]
  | [b0, b1] =>
    let w := b0.toNat * 256 + b1.toNat
    let c0 := sextet v (w / 1024)
    let c1 := sextet v (w / 16)
    let c2 := sextet v ((w % 16) * 4)
    match v with
    | .standard => [c0, c1, c2, '=']
    | .urlSafe => [c0, c1, c2]
  | b0 :: b1 :: b2 :: rest =>
    let w := b0.toNat * 65536 + b1.toNat * 256 + b2.toNat
    sextet v (w / 262144) :: sextet v (w / 4096) :: sextet v (w / 64) :: sextet v w ::
      specEncodeBytes v rest

def specEncode (v : Variant) (data : ByteArray) : String :=
  String.ofList (specEncodeBytes v data.data.toList)

private theorem u8_ofNat_toNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := rfl

private theorem u8_mod2 (b : UInt8) : (b &&& 0x03).toNat = b.toNat % 4 := by
  rw [UInt8.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 2

private theorem u8_mod4 (b : UInt8) : (b &&& 0x0f).toNat = b.toNat % 16 := by
  rw [UInt8.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 4

private theorem u8_mod6 (b : UInt8) : (b &&& 0x3f).toNat = b.toNat % 64 := by
  rw [UInt8.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6

private theorem or_shift4 (a b : Nat) (ha : a < 4) (hb : b < 16) :
    (a * 16) ||| b = a * 16 + b :=
  (show ∀ (x : Fin 4) (y : Fin 16), (x.val * 16) ||| y.val = x.val * 16 + y.val by decide +kernel)
    ⟨a, ha⟩ ⟨b, hb⟩

private theorem or_shift2 (a b : Nat) (ha : a < 16) (hb : b < 4) :
    (a * 4) ||| b = a * 4 + b :=
  (show ∀ (x : Fin 16) (y : Fin 4), (x.val * 4) ||| y.val = x.val * 4 + y.val by decide +kernel)
    ⟨a, ha⟩ ⟨b, hb⟩

private theorem u8_s0 (b0 : UInt8) : (b0 >>> 2).toNat = b0.toNat / 4 := by
  simp [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

private theorem u8_s1 (b0 b1 : UInt8) :
    (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)).toNat = (b0.toNat % 4) * 16 + b1.toNat / 16 := by
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have hl : ((b0 &&& 0x03) <<< 4).toNat = (b0.toNat % 4) * 16 := by
    rw [UInt8.toNat_shiftLeft, u8_mod2, Nat.shiftLeft_eq]
    change (b0.toNat % 4) * 16 % 256 = _; omega
  have hr : (b1 >>> 4).toNat = b1.toNat / 16 := by
    simp [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rw [UInt8.toNat_or, hl, hr, or_shift4 _ _ (by omega) (by omega)]

private theorem u8_s2 (b1 b2 : UInt8) :
    (((b1 &&& 0x0f) <<< 2) ||| (b2 >>> 6)).toNat = (b1.toNat % 16) * 4 + b2.toNat / 64 := by
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have hl : ((b1 &&& 0x0f) <<< 2).toNat = (b1.toNat % 16) * 4 := by
    rw [UInt8.toNat_shiftLeft, u8_mod4, Nat.shiftLeft_eq]
    change (b1.toNat % 16) * 4 % 256 = _; omega
  have hr : (b2 >>> 6).toNat = b2.toNat / 64 := by
    simp [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rw [UInt8.toNat_or, hl, hr, or_shift2 _ _ (by omega) (by omega)]

private theorem encodeChar_eq_sextet (v : Variant) (x : UInt8) (n : Nat)
    (hx : x < 64) (heq : x.toNat = n % 64) : Impl.encodeChar v x = sextet v n := by
  rw [encodeChar_eq_specChar v x hx]; exact congrArg (specChar v) (Fin.ext heq)

private theorem encodeBlock_chars (v : Variant) (b0 b1 b2 : UInt8) :
    let w := b0.toNat * 65536 + b1.toNat * 256 + b2.toNat
    Impl.encodeChar v (b0 >>> 2) = sextet v (w / 262144) ∧
    Impl.encodeChar v (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)) = sextet v (w / 4096) ∧
    Impl.encodeChar v (((b1 &&& 0x0f) <<< 2) ||| (b2 >>> 6)) = sextet v (w / 64) ∧
    Impl.encodeChar v (b2 &&& 0x3f) = sextet v w := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  refine ⟨encodeChar_eq_sextet v _ _ (sextet0_lt b0) (by rw [u8_s0]; omega),
          encodeChar_eq_sextet v _ _ (sextet1_lt b0 b1) (by rw [u8_s1]; omega),
          encodeChar_eq_sextet v _ _ (sextet2_lt b1 b2) (by rw [u8_s2]; omega),
          encodeChar_eq_sextet v _ _ (sextet3_lt b2) (by rw [u8_mod6]; omega)⟩

private theorem encodeTail1_chars (v : Variant) (b0 : UInt8) :
    Impl.encodeChar v (b0 >>> 2) = sextet v (b0.toNat / 4) ∧
    Impl.encodeChar v ((b0 &&& 0x03) <<< 4) = sextet v ((b0.toNat % 4) * 16) := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  refine ⟨encodeChar_eq_sextet v _ _ (sextet0_lt b0) (by rw [u8_s0]; omega),
          encodeChar_eq_sextet v _ _ (tail2_sextet1_lt b0) ?_⟩
  rw [UInt8.toNat_shiftLeft, u8_mod2, Nat.shiftLeft_eq]
  change (b0.toNat % 4) * 16 % 256 = _; omega

private theorem encodeTail2_chars (v : Variant) (b0 b1 : UInt8) :
    let w := b0.toNat * 256 + b1.toNat
    Impl.encodeChar v (b0 >>> 2) = sextet v (w / 1024) ∧
    Impl.encodeChar v (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)) = sextet v (w / 16) ∧
    Impl.encodeChar v ((b1 &&& 0x0f) <<< 2) = sextet v ((w % 16) * 4) := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  refine ⟨encodeChar_eq_sextet v _ _ (sextet0_lt b0) (by rw [u8_s0]; omega),
          encodeChar_eq_sextet v _ _ (sextet1_lt b0 b1) (by rw [u8_s1]; omega),
          encodeChar_eq_sextet v _ _ (tail3_sextet2_lt b1) ?_⟩
  rw [UInt8.toNat_shiftLeft, u8_mod4, Nat.shiftLeft_eq]
  change (b1.toNat % 16) * 4 % 256 = _; omega

private theorem byteArray_toList_length (data : ByteArray) :
    data.data.toList.length = data.size := by
  cases data; rfl

private theorem byteAt_eq_list_getElem (data : ByteArray) (i : Nat) (h : i < data.size) :
    Impl.byteAt data i = data.data.toList[i]'(byteArray_toList_length data ▸ h) := by
  rw [byteAt_eq_getElem data i h]; rfl

private theorem string_push_append_ofList (acc : String) (c : Char) (cs : List Char) :
    acc.push c ++ String.ofList cs = acc ++ String.ofList (c :: cs) := by
  apply String.toList_inj.mp; simp

private theorem drop_take_three_succ (l : List UInt8) (i r : Nat) (h : i + 3 * (r + 1) ≤ l.length) :
    (l.drop i).take (3 * (r + 1)) =
      l[i] :: l[i + 1] :: l[i + 2] :: (l.drop (i + 3)).take (3 * r) := by
  rw [List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons (by omega),
      show 3 * (r + 1) = 3 * r + 3 by omega]
  rfl

private theorem encodeLoop_eq_specEncodeBytes (v : Variant) (data : ByteArray) (i rem : Nat)
    (acc : String) (h : i + 3 * rem ≤ data.size) :
    Impl.encodeLoop v data i rem acc =
      acc ++ String.ofList (specEncodeBytes v ((data.data.toList.drop i).take (3 * rem))) := by
  induction rem generalizing i acc with
  | zero => simp [Impl.encodeLoop, specEncodeBytes]
  | succ r ih =>
    unfold Impl.encodeLoop
    have hlen := byteArray_toList_length data
    rw [drop_take_three_succ data.data.toList i r (by omega),
        byteAt_eq_list_getElem data i (by omega),
        byteAt_eq_list_getElem data (i + 1) (by omega),
        byteAt_eq_list_getElem data (i + 2) (by omega),
        ih (i + 3) _ (by omega)]
    have hc := encodeBlock_chars v
      (data.data.toList[i]'(by omega))
      (data.data.toList[i + 1]'(by omega))
      (data.data.toList[i + 2]'(by omega))
    dsimp only at hc
    simp only [specEncodeBytes, string_push_append_ofList, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]

private theorem specEncodeBytes_append_block (v : Variant) (xs ys : List UInt8)
    (h : xs.length % 3 = 0) :
    specEncodeBytes v (xs ++ ys) = specEncodeBytes v xs ++ specEncodeBytes v ys := by
  match xs with
  | [] => rfl
  | [_] => simp at h
  | [_, _] => simp at h
  | _ :: _ :: _ :: rest =>
    simp only [List.cons_append, specEncodeBytes]
    rw [specEncodeBytes_append_block v rest ys (by simp at h; omega)]

theorem encodeWith_eq_specEncode (v : Variant) (data : ByteArray) :
    encodeWith v data = specEncode v data := by
  change Impl.encodeWith v data = String.ofList (specEncodeBytes v data.data.toList)
  unfold Impl.encodeWith
  dsimp only
  have hlen := byteArray_toList_length data
  let blocks := data.size / 3
  let base := 3 * blocks
  have htake_mod : (data.data.toList.take base).length % 3 = 0 := by rw [List.length_take]; omega
  conv => rhs; rw [← List.take_append_drop base data.data.toList]
  rw [specEncodeBytes_append_block v _ _ htake_mod, String.ofList_append]
  have hloop := encodeLoop_eq_specEncodeBytes v data 0 blocks "" (by omega)
  simp only [List.drop_zero, String.empty_append] at hloop
  rw [show Impl.encodeLoop v data 0 (data.size / 3) "" =
      String.ofList (specEncodeBytes v (data.data.toList.take base)) from hloop]
  have hmod : data.size % 3 = 0 ∨ data.size % 3 = 1 ∨ data.size % 3 = 2 := by omega
  rcases hmod with hm | hm | hm <;> simp only [hm]
  · rw [List.drop_eq_nil_of_le (by omega)]; simp [specEncodeBytes]
  · have hdrop : data.data.toList.drop base = [data.data.toList[base]'(by omega)] := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    rw [hdrop, byteAt_eq_list_getElem data base (by omega)]
    have hc := encodeTail1_chars v (data.data.toList[base]'(by omega))
    rw [hc.1, hc.2]
    cases v <;> (apply String.toList_inj.mp; simp [specEncodeBytes])
  · have hdrop : data.data.toList.drop base =
        [data.data.toList[base]'(by omega), data.data.toList[base + 1]'(by omega)] := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
          List.drop_eq_nil_of_le (by omega)]
    rw [hdrop, byteAt_eq_list_getElem data base (by omega),
        byteAt_eq_list_getElem data (base + 1) (by omega)]
    have hc := encodeTail2_chars v
      (data.data.toList[base]'(by omega)) (data.data.toList[base + 1]'(by omega))
    dsimp only at hc
    rw [hc.1, hc.2.1, hc.2.2]
    cases v <;> (apply String.toList_inj.mp; simp [specEncodeBytes])

inductive ValidBase64Chars (v : Variant) : List Char → Prop where
  | empty : ValidBase64Chars v []
  | block (i0 i1 i2 i3 : Fin 64) {rest : List Char}
      (hrest : ValidBase64Chars v rest) :
      ValidBase64Chars v
        (specChar v i0 :: specChar v i1 :: specChar v i2 :: specChar v i3 :: rest)
  | tail1 (i0 i1 : Fin 64) (hpad : i1.val % 16 = 0) :
      ValidBase64Chars v
        (match v with
         | .standard => [specChar v i0, specChar v i1, '=', '=']
         | .urlSafe => [specChar v i0, specChar v i1])
  | tail2 (i0 i1 i2 : Fin 64) (hpad : i2.val % 4 = 0) :
      ValidBase64Chars v
        (match v with
         | .standard => [specChar v i0, specChar v i1, specChar v i2, '=']
         | .urlSafe => [specChar v i0, specChar v i1, specChar v i2])

def IsValidBase64 (v : Variant) (s : String) : Prop :=
  ValidBase64Chars v s.toList

private theorem sextet_eq_specChar (v : Variant) (n : Nat) (i : Fin 64) (h : n % 64 = i.val) :
    sextet v n = specChar v i :=
  congrArg (specChar v) (Fin.ext h)

private theorem specEncodeBytes_valid (v : Variant) (bs : List UInt8) :
    ValidBase64Chars v (specEncodeBytes v bs) := by
  match bs with
  | [] => exact .empty
  | [b0] => exact .tail1 _ _ (show ((b0.toNat % 4) * 16 % 64) % 16 = 0 by omega)
  | [b0, b1] =>
    exact .tail2 _ _ _ (show (((b0.toNat * 256 + b1.toNat) % 16) * 4 % 64) % 4 = 0 by omega)
  | _ :: _ :: _ :: rest => exact .block _ _ _ _ (specEncodeBytes_valid v rest)

private theorem exists_specEncodeBytes_of_valid (v : Variant) (cs : List Char)
    (h : ValidBase64Chars v cs) : ∃ bs : List UInt8, specEncodeBytes v bs = cs := by
  induction h with
  | empty => exact ⟨[], rfl⟩
  | block i0 i1 i2 i3 _ ih =>
    obtain ⟨rest, rfl⟩ := ih
    let w := i0.val * 262144 + i1.val * 4096 + i2.val * 64 + i3.val
    refine ⟨[UInt8.ofNat (w / 65536), UInt8.ofNat (w / 256), UInt8.ofNat w] ++ rest, ?_⟩
    have hi0 := i0.isLt; have hi1 := i1.isLt; have hi2 := i2.isLt; have hi3 := i3.isLt
    simp only [List.cons_append, List.nil_append, specEncodeBytes]
    rw [sextet_eq_specChar _ _ i0 (by simp only [u8_ofNat_toNat, w]; omega),
        sextet_eq_specChar _ _ i1 (by simp only [u8_ofNat_toNat, w]; omega),
        sextet_eq_specChar _ _ i2 (by simp only [u8_ofNat_toNat, w]; omega),
        sextet_eq_specChar _ _ i3 (by simp only [u8_ofNat_toNat, w]; omega)]
  | tail1 i0 i1 hpad =>
    refine ⟨[UInt8.ofNat (i0.val * 4 + i1.val / 16)], ?_⟩
    have hi0 := i0.isLt; have hi1 := i1.isLt
    cases v <;> simp only [specEncodeBytes] <;>
      rw [sextet_eq_specChar _ _ i0 (by simp only [u8_ofNat_toNat]; omega),
          sextet_eq_specChar _ _ i1 (by simp only [u8_ofNat_toNat]; omega)]
  | tail2 i0 i1 i2 hpad =>
    let w := i0.val * 1024 + i1.val * 16 + i2.val / 4
    refine ⟨[UInt8.ofNat (w / 256), UInt8.ofNat w], ?_⟩
    have hi0 := i0.isLt; have hi1 := i1.isLt; have hi2 := i2.isLt
    cases v <;> simp only [specEncodeBytes] <;>
      rw [sextet_eq_specChar _ _ i0 (by simp only [u8_ofNat_toNat, w]; omega),
          sextet_eq_specChar _ _ i1 (by simp only [u8_ofNat_toNat, w]; omega),
          sextet_eq_specChar _ _ i2 (by simp only [u8_ofNat_toNat, w]; omega)]

theorem specEncode_valid (v : Variant) (data : ByteArray) :
    IsValidBase64 v (specEncode v data) := by
  unfold IsValidBase64 specEncode
  rw [String.toList_ofList]
  exact specEncodeBytes_valid v data.data.toList

theorem encodeWith_valid (v : Variant) (data : ByteArray) :
    IsValidBase64 v (encodeWith v data) := by
  rw [encodeWith_eq_specEncode]; exact specEncode_valid v data

theorem valid_iff_exists_specEncode (v : Variant) (s : String) :
    IsValidBase64 v s ↔ ∃ data : ByteArray, specEncode v data = s := by
  constructor
  · intro h
    obtain ⟨bs, hbs⟩ := exists_specEncodeBytes_of_valid v s.toList h
    refine ⟨ByteArray.mk ⟨bs⟩, ?_⟩
    unfold specEncode
    change String.ofList (specEncodeBytes v bs) = s
    rw [hbs, String.ofList_toList]
  · rintro ⟨data, rfl⟩
    exact specEncode_valid v data

theorem decodeWith_iff_specEncode (v : Variant) (s : String) (data : ByteArray) :
    decodeWith v s = some data ↔ specEncode v data = s := by
  rw [decodeWith_iff_encodeWith, encodeWith_eq_specEncode]

theorem decodeWith_isSome_iff_valid (v : Variant) (s : String) :
    (decodeWith v s).isSome = true ↔ IsValidBase64 v s := by
  rw [Option.isSome_iff_exists, valid_iff_exists_specEncode]
  exact exists_congr fun data => decodeWith_iff_specEncode v s data

theorem decodeWith_eq_none_iff_not_valid (v : Variant) (s : String) :
    decodeWith v s = none ↔ ¬IsValidBase64 v s := by
  rw [← Option.not_isSome_iff_eq_none, ← decodeWith_isSome_iff_valid]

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

private def fullAlphabetBytes : ByteArray := ByteArray.mk #[
  0x00, 0x10, 0x83, 0x10, 0x51, 0x87, 0x20, 0x92, 0x8b, 0x30, 0xd3, 0x8f,
  0x41, 0x14, 0x93, 0x51, 0x55, 0x97, 0x61, 0x96, 0x9b, 0x71, 0xd7, 0x9f,
  0x82, 0x18, 0xa3, 0x92, 0x59, 0xa7, 0xa2, 0x9a, 0xab, 0xb2, 0xdb, 0xaf,
  0xc3, 0x1c, 0xb3, 0xd3, 0x5d, 0xb7, 0xe3, 0x9e, 0xbb, 0xf3, 0xdf, 0xbf]

theorem full_alphabet_roundtrip :
    encode fullAlphabetBytes = standardAlphabet ∧
    decode standardAlphabet = some fullAlphabetBytes ∧
    encodeUrl fullAlphabetBytes = urlSafeAlphabet ∧
    decodeUrl urlSafeAlphabet = some fullAlphabetBytes := by decide +kernel

theorem extreme_bytes_roundtrip :
    encode (ByteArray.mk #[0x00]) = "AA==" ∧
    decode "AA==" = some (ByteArray.mk #[0x00]) ∧
    encode (ByteArray.mk #[0x00, 0x00]) = "AAA=" ∧
    decode "AAA=" = some (ByteArray.mk #[0x00, 0x00]) ∧
    encode (ByteArray.mk #[0x00, 0x00, 0x00]) = "AAAA" ∧
    decode "AAAA" = some (ByteArray.mk #[0x00, 0x00, 0x00]) ∧
    encode (ByteArray.mk #[0xff]) = "/w==" ∧
    decode "/w==" = some (ByteArray.mk #[0xff]) ∧
    encode (ByteArray.mk #[0xff, 0xff]) = "//8=" ∧
    decode "//8=" = some (ByteArray.mk #[0xff, 0xff]) ∧
    encode (ByteArray.mk #[0xff, 0xff, 0xff]) = "////" ∧
    decode "////" = some (ByteArray.mk #[0xff, 0xff, 0xff]) ∧
    encodeUrl (ByteArray.mk #[0x00]) = "AA" ∧
    decodeUrl "AA" = some (ByteArray.mk #[0x00]) ∧
    encodeUrl (ByteArray.mk #[0x00, 0x00]) = "AAA" ∧
    decodeUrl "AAA" = some (ByteArray.mk #[0x00, 0x00]) ∧
    encodeUrl (ByteArray.mk #[0x00, 0x00, 0x00]) = "AAAA" ∧
    decodeUrl "AAAA" = some (ByteArray.mk #[0x00, 0x00, 0x00]) ∧
    encodeUrl (ByteArray.mk #[0xff]) = "_w" ∧
    decodeUrl "_w" = some (ByteArray.mk #[0xff]) ∧
    encodeUrl (ByteArray.mk #[0xff, 0xff]) = "__8" ∧
    decodeUrl "__8" = some (ByteArray.mk #[0xff, 0xff]) ∧
    encodeUrl (ByteArray.mk #[0xff, 0xff, 0xff]) = "____" ∧
    decodeUrl "____" = some (ByteArray.mk #[0xff, 0xff, 0xff]) := by decide +kernel

theorem multiblock_zero_tails_roundtrip :
    encode (ByteArray.mk #[0x00, 0x00, 0x00, 0x00]) = "AAAAAA==" ∧
    decode "AAAAAA==" = some (ByteArray.mk #[0x00, 0x00, 0x00, 0x00]) ∧
    encode (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00]) = "AAAAAAA=" ∧
    decode "AAAAAAA=" = some (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00]) ∧
    encode (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00]) = "AAAAAAAA" ∧
    decode "AAAAAAAA" = some (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00]) ∧
    encodeUrl (ByteArray.mk #[0x00, 0x00, 0x00, 0x00]) = "AAAAAA" ∧
    decodeUrl "AAAAAA" = some (ByteArray.mk #[0x00, 0x00, 0x00, 0x00]) ∧
    encodeUrl (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00]) = "AAAAAAA" ∧
    decodeUrl "AAAAAAA" = some (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00]) := by decide +kernel

theorem reject_all_noncanonical_pad_residues :
    (["AR==", "AS==", "AT==", "AU==", "AV==", "AW==", "AX==", "AY==",
      "AZ==", "Aa==", "Ab==", "Ac==", "Ad==", "Ae==", "Af==",
      "AAF=", "AAG=", "AAH="].all fun s => (decode s).isNone) = true ∧
    (["AR", "AS", "AT", "AU", "AV", "AW", "AX", "AY",
      "AZ", "Aa", "Ab", "Ac", "Ad", "Ae", "Af",
      "AAF", "AAG", "AAH"].all fun s => (decodeUrl s).isNone) = true := by decide +kernel

theorem reject_extra_and_misplaced_pad :
    (["AAA=AAAA", "AA====", "AAA===", "==", "=", "AAA==", "A=AA", "AAAA===="].all
      fun s => (decode s).isNone && (decodeUrl s).isNone) = true := by decide +kernel

theorem reject_control_and_nul :
    (["\x00AAA", "A\x00AA", "AA\x00A", "AAA\x00", "AA\x00=", "A\x00==",
      "\x01AAA", "\x0bAAA", "\x0cAAA", "\x1fAAA", "\x7fAAA"].all
      fun s => (decode s).isNone && (decodeUrl s).isNone) = true ∧
    (["\x00A", "A\x00", "AA\x00", "\x7fA"].all
      fun s => (decodeUrl s).isNone) = true := by decide +kernel

theorem reject_ascii_neighbors :
    (['*', ',', '.', ':', '<', '>', '@', '[', '^', '`', '{'].all fun c =>
      let s := String.ofList ['A', 'A', 'A', c]
      (decode s).isNone && (decodeUrl s).isNone) = true := by decide +kernel

theorem reject_invalid_char_all_standard_positions :
    (["!AAA", "A!AA", "AA!A", "AAA!", "!A==", "A!==", "!AA=", "A!A=", "AA!="].all
      fun s => (decode s).isNone) = true := by decide +kernel

theorem reject_valid_modulus_utf8 :
    (["\u00e9\u00e9", "\u00e9AA", "AA\u00e9", "A\u20ac", "\u20acA",
      String.ofList [Char.ofNat 0x1f600]].all
      fun s => (decode s).isNone && (decodeUrl s).isNone) = true ∧
    (["\u00f1", "\u20ac", "A\u00e9"].all
      fun s => (decodeUrl s).isNone) = true := by decide +kernel

end LeanSweProofs.Pure.Base64
