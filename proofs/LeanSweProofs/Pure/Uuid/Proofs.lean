import LeanSwe.Pure.Uuid.Interface

namespace LeanSweProofs.Pure.Uuid

open LeanSwe.Pure.Uuid

private theorem getLsbD_false_of_lt_pow {w : Nat} (x : BitVec w) {k i : Nat}
    (hx : x.toNat < 2 ^ k) (hi : k ≤ i) : x.getLsbD i = false := by
  simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have : x.toNat / 2 ^ i = 0 :=
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi))
  simp [this]

private theorem getLsbD_false_of_dvd {w : Nat} (x : BitVec w) {k i : Nat}
    (hd : 2 ^ k ∣ x.toNat) (hi : i < k) : x.getLsbD i = false := by
  simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  rcases Nat.dvd_trans (Nat.pow_dvd_pow 2 (show i + 1 ≤ k by omega)) hd with ⟨q, hq⟩
  rw [hq, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
  simp

private theorem u64_getLsbD_shiftLeft (x : UInt64) (k : Nat) (hk : k < 64) (i : Nat) :
    (x <<< k.toUInt64).toBitVec.getLsbD i =
      (decide (i < 64) && !decide (i < k) && x.toBitVec.getLsbD (i - k)) := by
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq']
  have hmod : (k.toUInt64.toBitVec % (64 : BitVec 64)).toNat = k := by
    simp [BitVec.toNat_umod]
    omega
  rw [hmod, BitVec.getLsbD_shiftLeft]

private theorem u64_getLsbD_shiftRight (x : UInt64) (k : Nat) (hk : k < 64) (i : Nat) :
    (x >>> k.toUInt64).toBitVec.getLsbD i = x.toBitVec.getLsbD (k + i) := by
  rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq']
  have hmod : (k.toUInt64.toBitVec % (64 : BitVec 64)).toNat = k := by
    simp [BitVec.toNat_umod]
    omega
  rw [hmod, BitVec.getLsbD_ushiftRight]

private theorem u8_shift_getLsbD (b : UInt8) (s : Nat) (hs : s < 64) (i : Nat) (hi : i < 64) :
    (b.toUInt64 <<< s.toUInt64).toBitVec.getLsbD i =
      if s ≤ i ∧ i < s + 8 then b.toBitVec.getLsbD (i - s) else false := by
  rw [u64_getLsbD_shiftLeft _ s hs, UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  by_cases h : s ≤ i ∧ i < s + 8
  · simp [h, hi, show ¬(i < s) by omega, show i - s < 64 by omega]
  · simp only [h, ↓reduceIte]
    by_cases hlt : i < s
    · simp [hlt]
    · simp [BitVec.getLsbD_of_ge b.toBitVec (i - s) (by omega)]

private theorem bytesToU64_getLsbD (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (i : Nat) (hi : i < 64) :
    (Impl.bytesToU64 b0 b1 b2 b3 b4 b5 b6 b7).toBitVec.getLsbD i =
      if i < 8 then b7.toBitVec.getLsbD i
      else if i < 16 then b6.toBitVec.getLsbD (i - 8)
      else if i < 24 then b5.toBitVec.getLsbD (i - 16)
      else if i < 32 then b4.toBitVec.getLsbD (i - 24)
      else if i < 40 then b3.toBitVec.getLsbD (i - 32)
      else if i < 48 then b2.toBitVec.getLsbD (i - 40)
      else if i < 56 then b1.toBitVec.getLsbD (i - 48)
      else b0.toBitVec.getLsbD (i - 56) := by
  unfold Impl.bytesToU64
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or]
  change ((((((((b0.toUInt64 <<< (56 : Nat).toUInt64).toBitVec.getLsbD i ||
    (b1.toUInt64 <<< (48 : Nat).toUInt64).toBitVec.getLsbD i) ||
    (b2.toUInt64 <<< (40 : Nat).toUInt64).toBitVec.getLsbD i) ||
    (b3.toUInt64 <<< (32 : Nat).toUInt64).toBitVec.getLsbD i) ||
    (b4.toUInt64 <<< (24 : Nat).toUInt64).toBitVec.getLsbD i) ||
    (b5.toUInt64 <<< (16 : Nat).toUInt64).toBitVec.getLsbD i) ||
    (b6.toUInt64 <<< (8 : Nat).toUInt64).toBitVec.getLsbD i) ||
    b7.toUInt64.toBitVec.getLsbD i) = _
  rw [u8_shift_getLsbD b0 56 (by omega) i hi, u8_shift_getLsbD b1 48 (by omega) i hi,
    u8_shift_getLsbD b2 40 (by omega) i hi, u8_shift_getLsbD b3 32 (by omega) i hi,
    u8_shift_getLsbD b4 24 (by omega) i hi, u8_shift_getLsbD b5 16 (by omega) i hi,
    u8_shift_getLsbD b6 8 (by omega) i hi, UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  by_cases h8 : i < 8
  · simp [h8, hi, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
      show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
      show ¬(56 ≤ i) by omega]
  by_cases h16 : i < 16
  · simp [h8, h16, show 8 ≤ i ∧ i < 16 by omega,
      show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega,
      show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
  by_cases h24 : i < 24
  · simp [h8, h16, h24, BitVec.getLsbD_of_ge b7.toBitVec i (by omega),
      show 16 ≤ i ∧ i < 24 by omega, show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega,
      show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
  by_cases h32 : i < 32
  · simp [h8, h16, h24, h32, BitVec.getLsbD_of_ge b7.toBitVec i (by omega),
      show 24 ≤ i ∧ i < 32 by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega,
      show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
  by_cases h40 : i < 40
  · simp [h8, h16, h24, h32, h40, BitVec.getLsbD_of_ge b7.toBitVec i (by omega),
      show 32 ≤ i ∧ i < 40 by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
      show ¬(56 ≤ i) by omega]
  by_cases h48 : i < 48
  · simp [h8, h16, h24, h32, h40, h48, BitVec.getLsbD_of_ge b7.toBitVec i (by omega),
      show 40 ≤ i ∧ i < 48 by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
  by_cases h56 : i < 56
  · simp [h8, h16, h24, h32, h40, h48, h56, BitVec.getLsbD_of_ge b7.toBitVec i (by omega),
      show 48 ≤ i ∧ i < 56 by omega, show ¬(56 ≤ i) by omega]
  · simp [h8, h16, h24, h32, h40, h48, h56, BitVec.getLsbD_of_ge b7.toBitVec i (by omega),
      show 56 ≤ i ∧ i < 64 by omega]

private theorem u64_byte_getLsbD (x : UInt64) (s : Nat) (hs : s < 64) {j : Nat} (hj : j < 8) :
    (x >>> s.toUInt64).toUInt8.toBitVec.getLsbD j = x.toBitVec.getLsbD (s + j) := by
  rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, u64_getLsbD_shiftRight x s hs]
  simp [hj]

private theorem bytesToU64_of_bytes (x : UInt64) :
    Impl.bytesToU64 (x >>> 56).toUInt8 (x >>> 48).toUInt8 (x >>> 40).toUInt8 (x >>> 32).toUInt8
      (x >>> 24).toUInt8 (x >>> 16).toUInt8 (x >>> 8).toUInt8 x.toUInt8 = x := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bytesToU64_getLsbD _ _ _ _ _ _ _ _ i hi]
  split
  · rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth]; simp [*]
  split
  · simpa [show 8 + (i - 8) = i by omega] using
      u64_byte_getLsbD x 8 (by omega) (j := i - 8) (by omega)
  split
  · simpa [show 16 + (i - 16) = i by omega] using
      u64_byte_getLsbD x 16 (by omega) (j := i - 16) (by omega)
  split
  · simpa [show 24 + (i - 24) = i by omega] using
      u64_byte_getLsbD x 24 (by omega) (j := i - 24) (by omega)
  split
  · simpa [show 32 + (i - 32) = i by omega] using
      u64_byte_getLsbD x 32 (by omega) (j := i - 32) (by omega)
  split
  · simpa [show 40 + (i - 40) = i by omega] using
      u64_byte_getLsbD x 40 (by omega) (j := i - 40) (by omega)
  split
  · simpa [show 48 + (i - 48) = i by omega] using
      u64_byte_getLsbD x 48 (by omega) (j := i - 48) (by omega)
  · simpa [show 56 + (i - 56) = i by omega] using
      u64_byte_getLsbD x 56 (by omega) (j := i - 56) (by omega)

private theorem byte_of_bytesToU64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (k : Fin 8) :
    (Impl.bytesToU64 b0 b1 b2 b3 b4 b5 b6 b7 >>> (8 * (7 - k.val)).toUInt64).toUInt8 =
      #[b0, b1, b2, b3, b4, b5, b6, b7][k.val] := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [u64_byte_getLsbD _ _ (by omega) hi, bytesToU64_getLsbD _ _ _ _ _ _ _ _ _ (by omega)]
  rcases k with ⟨k, hk⟩
  match k with
  | 0 => simp [show ¬(56 + i < 8) by omega, show ¬(56 + i < 16) by omega,
    show ¬(56 + i < 24) by omega, show ¬(56 + i < 32) by omega,
    show ¬(56 + i < 40) by omega, show ¬(56 + i < 48) by omega,
    show ¬(56 + i < 56) by omega]
  | 1 => simp [show ¬(48 + i < 8) by omega, show ¬(48 + i < 16) by omega,
    show ¬(48 + i < 24) by omega, show ¬(48 + i < 32) by omega,
    show ¬(48 + i < 40) by omega, show ¬(48 + i < 48) by omega,
    show 48 + i < 56 by omega]
  | 2 => simp [show ¬(40 + i < 8) by omega, show ¬(40 + i < 16) by omega,
    show ¬(40 + i < 24) by omega, show ¬(40 + i < 32) by omega,
    show ¬(40 + i < 40) by omega, show 40 + i < 48 by omega]
  | 3 => simp [show ¬(32 + i < 8) by omega, show ¬(32 + i < 16) by omega,
    show ¬(32 + i < 24) by omega, show ¬(32 + i < 32) by omega,
    show 32 + i < 40 by omega]
  | 4 => simp [show ¬(24 + i < 8) by omega, show ¬(24 + i < 16) by omega,
    show ¬(24 + i < 24) by omega, show 24 + i < 32 by omega]
  | 5 => simp [show ¬(16 + i < 8) by omega, show ¬(16 + i < 16) by omega,
    show 16 + i < 24 by omega]
  | 6 => simp [show ¬(8 + i < 8) by omega, show 8 + i < 16 by omega]
  | 7 => simp [hi]

theorem toBytes_size (u : Uuid) : u.toBytes.size = 16 := rfl

theorem fromBytes_toBytes (u : Uuid) : Uuid.fromBytes u.toBytes = some u := by
  cases u with
  | mk hi lo =>
    rw [Uuid.fromBytes, Impl.fromBytes]
    simp only [toBytes_size, ↓reduceDIte]
    exact congrArg some (Uuid.mk.injEq .. |>.mpr ⟨bytesToU64_of_bytes hi, bytesToU64_of_bytes lo⟩)

theorem toBytes_fromBytes {bs : ByteArray} {u : Uuid} (h : Uuid.fromBytes bs = some u) :
    u.toBytes = bs := by
  simp only [Uuid.fromBytes, Impl.fromBytes] at h
  split at h
  · rename_i hs
    cases h
    apply ByteArray.ext
    apply Array.ext
    · simpa [Uuid.toBytes, Impl.toBytes] using hs.symm
    · intro i hi1 _
      have hi16 : i < 16 := by simpa [Uuid.toBytes, Impl.toBytes] using hi1
      have h0 := byte_of_bytesToU64 bs[0] bs[1] bs[2] bs[3] bs[4] bs[5] bs[6] bs[7]
      have h1 := byte_of_bytesToU64 bs[8] bs[9] bs[10] bs[11] bs[12] bs[13] bs[14] bs[15]
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
          i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0 ⟨0, by omega⟩
      · exact h0 ⟨1, by omega⟩
      · exact h0 ⟨2, by omega⟩
      · exact h0 ⟨3, by omega⟩
      · exact h0 ⟨4, by omega⟩
      · exact h0 ⟨5, by omega⟩
      · exact h0 ⟨6, by omega⟩
      · have ht := h0 ⟨7, by omega⟩; simp at ht; exact ht
      · exact h1 ⟨0, by omega⟩
      · exact h1 ⟨1, by omega⟩
      · exact h1 ⟨2, by omega⟩
      · exact h1 ⟨3, by omega⟩
      · exact h1 ⟨4, by omega⟩
      · exact h1 ⟨5, by omega⟩
      · exact h1 ⟨6, by omega⟩
      · have ht := h1 ⟨7, by omega⟩; simp at ht; exact ht
  · cases h

theorem fromBytes_eq_some_iff {bs : ByteArray} {u : Uuid} :
    Uuid.fromBytes bs = some u ↔ u.toBytes = bs :=
  ⟨toBytes_fromBytes, fun h => h ▸ fromBytes_toBytes u⟩

theorem toBytes_injective : Function.Injective Uuid.toBytes :=
  fun _ _ h => Option.some.inj ((fromBytes_toBytes _).symm.trans (h ▸ fromBytes_toBytes _))

theorem fromBytes_injective {bs1 bs2 : ByteArray} {u : Uuid}
    (h1 : Uuid.fromBytes bs1 = some u) (h2 : Uuid.fromBytes bs2 = some u) :
    bs1 = bs2 :=
  (toBytes_fromBytes h1).symm.trans (toBytes_fromBytes h2)

theorem fromBytes_eq_none_iff {bs : ByteArray} : Uuid.fromBytes bs = none ↔ bs.size ≠ 16 := by
  by_cases h : bs.size = 16 <;> simp [Uuid.fromBytes, Impl.fromBytes, h]

theorem v4FromBytes_eq_none_iff {bs : ByteArray} :
    Uuid.v4FromBytes bs = none ↔ bs.size ≠ 16 := by
  by_cases h : bs.size = 16 <;> simp [Uuid.v4FromBytes, Impl.v4FromBytes, Impl.fromBytes, h]

private theorem masked_u64_byte (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (mask set : UInt64) (k : Fin 8) :
    (((Impl.bytesToU64 b0 b1 b2 b3 b4 b5 b6 b7 &&& mask) ||| set) >>>
      (8 * (7 - k.val)).toUInt64).toUInt8 =
    (#[b0, b1, b2, b3, b4, b5, b6, b7][k.val] &&&
      (mask >>> (8 * (7 - k.val)).toUInt64).toUInt8) |||
    (set >>> (8 * (7 - k.val)).toUInt64).toUInt8 := by
  rw [← byte_of_bytesToU64 b0 b1 b2 b3 b4 b5 b6 b7 k]
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [UInt8.toBitVec_or, UInt8.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and]
  rw [u64_byte_getLsbD _ _ (by omega) hj, u64_byte_getLsbD _ _ (by omega) hj,
    u64_byte_getLsbD _ _ (by omega) hj, u64_byte_getLsbD _ _ (by omega) hj]
  simp [UInt64.toBitVec_or, UInt64.toBitVec_and]

private theorem u8_mask_keep {b m s : UInt8} (hm : m = 0xff) (hs : s = 0x00) :
    (b &&& m) ||| s = b := by
  subst hm; subst hs; exact UInt8.or_zero.trans UInt8.and_neg_one

private theorem u8_mask_eq {b m m' s s' : UInt8} (hm : m = m') (hs : s = s') :
    (b &&& m) ||| s = (b &&& m') ||| s' := by
  subst hm; subst hs; rfl

theorem toBytes_v4FromBytes {bs : ByteArray} (h : bs.size = 16) :
    ∃ u, Uuid.v4FromBytes bs = some u ∧
      ∀ (i : Fin 16),
        u.toBytes[i.val]'(by simp [toBytes_size]) =
          if i.val = 6 then (bs[6] &&& 0x0f) ||| 0x40
          else if i.val = 8 then (bs[8] &&& 0x3f) ||| 0x80
          else bs[i.val] := by
  let x := Impl.bytesToU64 bs[0] bs[1] bs[2] bs[3] bs[4] bs[5] bs[6] bs[7]
  let y := Impl.bytesToU64 bs[8] bs[9] bs[10] bs[11] bs[12] bs[13] bs[14] bs[15]
  refine ⟨{
    hi := (x &&& 0xffffffffffff0fff) ||| 0x0000000000004000
    lo := (y &&& 0x3fffffffffffffff) ||| 0x8000000000000000
  }, by simp [Uuid.v4FromBytes, Impl.v4FromBytes, Impl.fromBytes, h, x, y], ?_⟩
  have h0 := masked_u64_byte bs[0] bs[1] bs[2] bs[3] bs[4] bs[5] bs[6] bs[7]
    0xffffffffffff0fff 0x0000000000004000
  have h1 := masked_u64_byte bs[8] bs[9] bs[10] bs[11] bs[12] bs[13] bs[14] bs[15]
    0x3fffffffffffffff 0x8000000000000000
  intro ⟨i, hi⟩
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h0 ⟨0, by decide⟩).trans (u8_mask_keep (by decide) (by decide))
  · exact (h0 ⟨1, by decide⟩).trans (u8_mask_keep (by decide) (by decide))
  · exact (h0 ⟨2, by decide⟩).trans (u8_mask_keep (by decide) (by decide))
  · exact (h0 ⟨3, by decide⟩).trans (u8_mask_keep (by decide) (by decide))
  · exact (h0 ⟨4, by decide⟩).trans (u8_mask_keep (by decide) (by decide))
  · exact (h0 ⟨5, by decide⟩).trans (u8_mask_keep (by decide) (by decide))
  · exact (h0 ⟨6, by decide⟩).trans (u8_mask_eq (by decide) (by decide))
  · have ht := (h0 ⟨7, by decide⟩).trans (u8_mask_keep (by decide) (by decide))
    rw [show (8 * (7 - (⟨7, by decide⟩ : Fin 8).val)).toUInt64 = 0 from rfl,
      UInt64.shiftRight_zero] at ht
    exact ht
  · exact (h1 ⟨0, by decide⟩).trans (u8_mask_eq (by decide) (by decide))
  · exact (h1 ⟨1, by decide⟩).trans (u8_mask_keep (by decide) (by decide))
  · exact (h1 ⟨2, by decide⟩).trans (u8_mask_keep (by decide) (by decide))
  · exact (h1 ⟨3, by decide⟩).trans (u8_mask_keep (by decide) (by decide))
  · exact (h1 ⟨4, by decide⟩).trans (u8_mask_keep (by decide) (by decide))
  · exact (h1 ⟨5, by decide⟩).trans (u8_mask_keep (by decide) (by decide))
  · exact (h1 ⟨6, by decide⟩).trans (u8_mask_keep (by decide) (by decide))
  · have ht := (h1 ⟨7, by decide⟩).trans (u8_mask_keep (by decide) (by decide))
    rw [show (8 * (7 - (⟨7, by decide⟩ : Fin 8).val)).toUInt64 = 0 from rfl,
      UInt64.shiftRight_zero] at ht
    exact ht

theorem v4FromBytes_isV4 {bs : ByteArray} {u : Uuid} (h : Uuid.v4FromBytes bs = some u) :
    u.isV4 = true := by
  simp only [Uuid.v4FromBytes, Impl.v4FromBytes, Impl.fromBytes] at h
  split at h
  · simp only [Option.map_some, Option.some.injEq] at h
    cases h
    simp only [Uuid.isV4, Impl.isV4, Bool.and_eq_true, beq_iff_eq]
    constructor
    · apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [UInt64.toBitVec_and, BitVec.getLsbD_and]
      change (((( _ &&& 0xffffffffffff0fff) ||| 0x0000000000004000) >>>
        (12 : Nat).toUInt64).toBitVec.getLsbD i && (0xf : UInt64).toBitVec.getLsbD i) = _
      rw [u64_getLsbD_shiftRight _ 12 (by omega)]
      simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and]
      by_cases h4 : i < 4
      · match i with
        | 0 | 1 | 2 | 3 => simp
      · have hf := getLsbD_false_of_lt_pow (0xf : UInt64).toBitVec (k := 4) (i := i)
          (by decide) (by omega)
        have h4f := getLsbD_false_of_lt_pow (0x4 : UInt64).toBitVec (k := 4) (i := i)
          (by decide) (by omega)
        rw [hf, h4f, Bool.and_false]
    · apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      change (((_ &&& 0x3fffffffffffffff) ||| 0x8000000000000000) >>>
        (62 : Nat).toUInt64).toBitVec.getLsbD i = _
      rw [u64_getLsbD_shiftRight _ 62 (by omega)]
      simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and]
      by_cases h2 : i < 2
      · match i with
        | 0 | 1 => simp
      · have h2f := getLsbD_false_of_lt_pow (0x2 : UInt64).toBitVec (k := 2) (i := i)
          (by decide) (by omega)
        rw [BitVec.getLsbD_of_ge _ (62 + i) (by omega),
          BitVec.getLsbD_of_ge _ (62 + i) (by omega),
          BitVec.getLsbD_of_ge _ (62 + i) (by omega), h2f]
        rfl
  · cases h

theorem v4FromBytes_idempotent {u : Uuid} (h : u.isV4 = true) :
    Uuid.v4FromBytes u.toBytes = some u := by
  simp only [Uuid.isV4, Impl.isV4, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hhi, hlo⟩ := h
  unfold Uuid.v4FromBytes Impl.v4FromBytes
  have hfb : Impl.fromBytes u.toBytes = some u := fromBytes_toBytes u
  rw [hfb]
  simp only [Option.map_some, Option.some.injEq]
  cases u with
  | mk hi lo =>
    simp only [Uuid.mk.injEq] at *
    constructor
    · apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hlt
      simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and]
      by_cases hmid : 12 ≤ i ∧ i < 16
      · have hb := congrArg (fun x : UInt64 => x.toBitVec.getLsbD (i - 12)) hhi
        simp only [UInt64.toBitVec_and, BitVec.getLsbD_and] at hb
        have : i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
        rcases this with rfl | rfl | rfl | rfl <;>
          (rw [show (hi >>> 12) = hi >>> (12 : Nat).toUInt64 from rfl,
            u64_getLsbD_shiftRight hi 12 (by omega)] at hb
           simpa using hb.symm)
      · have hcomp : (0xffffffffffff0fff : UInt64).toBitVec =
            ~~~(0x000000000000f000 : BitVec 64) := by decide
        have hzeroF : (0x000000000000f000 : BitVec 64).getLsbD i = false := by
          by_cases h12 : i < 12
          · exact getLsbD_false_of_dvd _ (k := 12) (by decide) h12
          · exact getLsbD_false_of_lt_pow _ (k := 16) (by decide) (by omega)
        have hzero4 : (0x0000000000004000 : UInt64).toBitVec.getLsbD i = false := by
          by_cases h14 : i < 14
          · exact getLsbD_false_of_dvd _ (k := 14) (by decide) h14
          · exact getLsbD_false_of_lt_pow _ (k := 16) (by decide) (by omega)
        rw [hcomp, BitVec.getLsbD_not, decide_eq_true hlt, hzeroF, hzero4]
        simp
    · apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hlt
      simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and]
      by_cases htop : 62 ≤ i
      · have hb := congrArg (fun x : UInt64 => x.toBitVec.getLsbD (i - 62)) hlo
        have : i = 62 ∨ i = 63 := by omega
        rcases this with rfl | rfl <;>
          (rw [show (lo >>> 62) = lo >>> (62 : Nat).toUInt64 from rfl,
            u64_getLsbD_shiftRight lo 62 (by omega)] at hb
           simpa using hb.symm)
      · have hcomp : (0x3fffffffffffffff : UInt64).toBitVec =
            ~~~(0xc000000000000000 : BitVec 64) := by decide
        have hzeroC : (0xc000000000000000 : BitVec 64).getLsbD i = false :=
          getLsbD_false_of_dvd _ (k := 62) (by decide) (by omega)
        have hzero8 : (0x8000000000000000 : UInt64).toBitVec.getLsbD i = false :=
          getLsbD_false_of_dvd _ (k := 63) (by decide) (by omega)
        rw [hcomp, BitVec.getLsbD_not, decide_eq_true hlt, hzeroC, hzero8]
        simp

theorem isV4_iff_bytes (u : Uuid) :
    u.isV4 = true ↔
      u.toBytes[6]'(by simp [toBytes_size]) >>> 4 = 0x4 ∧
      u.toBytes[8]'(by simp [toBytes_size]) >>> 6 = 0x2 := by
  cases u with
  | mk hi lo =>
    change (((hi >>> 12) &&& 0xf == 0x4) && (lo >>> 62 == 0x2)) = true ↔
      (hi >>> 8).toUInt8 >>> 4 = 0x4 ∧ (lo >>> 56).toUInt8 >>> 6 = 0x2
    have hlt : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
    simp [← UInt64.toNat_inj, ← UInt8.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight,
      UInt64.toNat_toUInt8, UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      show ∀ n : Nat, n &&& 15 = n % 16 from fun n => Nat.and_two_pow_sub_one_eq_mod n 4]
    omega

theorem isV4_iff_v4FromBytes (u : Uuid) :
    u.isV4 = true ↔ Uuid.v4FromBytes u.toBytes = some u :=
  ⟨v4FromBytes_idempotent, v4FromBytes_isV4⟩

private theorem u64_and_15_lt (n : UInt64) : (n &&& 0xf).toNat < 16 := by
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem hexDigit_val_le (n : UInt64) : (Impl.hexDigit n).val ≤ 127 := by
  unfold Impl.hexDigit
  split <;> decide

private theorem hexN_length (x : UInt64) (n : Nat) : (Impl.hexN x n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [Impl.hexN, ih]

private theorem hexN_ascii (x : UInt64) (n : Nat) : ∀ c ∈ Impl.hexN x n, c.val ≤ 127 := by
  induction n with
  | zero => intro c hc; cases hc
  | succ k ih =>
    intro c hc
    simp only [Impl.hexN, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hexDigit_val_le _
    · exact ih c hc

private theorem toChars_length (u : Uuid) : (Impl.toChars u).length = 36 := by
  simp [Impl.toChars, hexN_length]

private theorem toChars_ascii (u : Uuid) : ∀ c ∈ Impl.toChars u, c.val ≤ 127 := by
  intro c hc
  simp only [Impl.toChars, List.mem_append, List.mem_singleton] at hc
  rcases hc with (((((((h | rfl) | h) | rfl) | h) | rfl) | h) | rfl) | h
  · exact hexN_ascii _ _ c h
  · decide
  · exact hexN_ascii _ _ c h
  · decide
  · exact hexN_ascii _ _ c h
  · decide
  · exact hexN_ascii _ _ c h
  · decide
  · exact hexN_ascii _ _ c h

private theorem utf8ByteSize_ofList_ascii (cs : List Char) (h : ∀ c ∈ cs, c.val ≤ 127) :
    (String.ofList cs).utf8ByteSize = cs.length := by
  induction cs with
  | nil => simp [String.ofList_nil, String.utf8ByteSize_empty]
  | cons c rest ih =>
    rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton]
    have hc : c.utf8Size = 1 := Char.utf8Size_eq_one_iff.mpr (h c (by simp))
    have hrest := ih fun x hx => h x (by simp [hx])
    simp [hc, hrest]
    omega

theorem toString_ascii (u : Uuid) : ∀ c ∈ u.toString.toList, c.val ≤ 127 := by
  simpa [Uuid.toString, Impl.toString, String.toList_ofList] using toChars_ascii u

theorem toString_length (u : Uuid) : u.toString.length = 36 := by
  simp [Uuid.toString, Impl.toString, String.length_ofList, toChars_length]

theorem toString_utf8ByteSize (u : Uuid) : u.toString.utf8ByteSize = 36 := by
  simp [Uuid.toString, Impl.toString, utf8ByteSize_ofList_ascii _ (toChars_ascii u),
    toChars_length]

private theorem char_toLower_val_le {c : Char} (h : c.toLower.val ≤ 127) : c.val ≤ 127 := by
  unfold Char.toLower at h
  split at h
  · rename_i hr
    exact UInt32.le_iff_toNat_le.mpr (Nat.le_trans (UInt32.le_iff_toNat_le.mp hr.2) (by decide))
  · exact h

private theorem char_toLower_eq_dash {c : Char} : c.toLower = '-' ↔ c = '-' := by
  constructor
  · intro h
    have hv := congrArg (fun x : Char => x.val.toNat) h
    unfold Char.toLower at hv
    split at hv
    · rename_i hr
      have h1 : ('A'.val : UInt32).toNat ≤ c.val.toNat := UInt32.le_iff_toNat_le.mp hr.1
      have h2 : c.val.toNat ≤ ('Z'.val : UInt32).toNat := UInt32.le_iff_toNat_le.mp hr.2
      have ha : ('A'.val : UInt32).toNat = 65 := rfl
      have hz : ('Z'.val : UInt32).toNat = 90 := rfl
      have hd : ('-'.val : UInt32).toNat = 45 := rfl
      have hadd : (c.val + ('a'.val - 'A'.val)).toNat = c.val.toNat + 32 := by
        rw [UInt32.toNat_add]
        have : (('a'.val - 'A'.val : UInt32)).toNat = 32 := rfl
        omega
      change (c.val + ('a'.val - 'A'.val)).toNat = ('-'.val : UInt32).toNat at hv
      omega
    · exact Char.ext (UInt32.toNat_inj.mp hv)
  · rintro rfl; rfl

private theorem hexDigit_and_15 (d : UInt64) : Impl.hexDigit (d &&& 0xf) = Impl.hexDigit d := by
  unfold Impl.hexDigit
  have : (d &&& 0xf) &&& 0xf = d &&& 0xf := by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp [UInt64.toBitVec_and]
  rw [this]

private theorem hexDigit_val {d : UInt64} (hd : d.toNat < 16) :
    (Impl.hexDigit d).val.toNat = if d.toNat < 10 then 48 + d.toNat else 87 + d.toNat := by
  have hall : ∀ k : Fin 16,
      (Impl.hexDigit (UInt64.ofNat k.val)).val.toNat =
        if k.val < 10 then 48 + k.val else 87 + k.val := by
    decide
  simpa [UInt64.ofNat_toNat] using hall ⟨d.toNat, hd⟩

private theorem char_range_iff {c a b : Char} :
    (a ≤ c && c ≤ b) = true ↔ a.val.toNat ≤ c.val.toNat ∧ c.val.toNat ≤ b.val.toNat := by
  simp [Bool.and_eq_true, Char.le_def, UInt32.le_iff_toNat_le]

private theorem char_toLower_val (c : Char) :
    c.toLower.val.toNat =
      if 65 ≤ c.val.toNat ∧ c.val.toNat ≤ 90 then c.val.toNat + 32 else c.val.toNat := by
  unfold Char.toLower
  have ha : ('A'.val : UInt32).toNat = 65 := rfl
  have hz : ('Z'.val : UInt32).toNat = 90 := rfl
  have hd : (('a'.val - 'A'.val : UInt32)).toNat = 32 := rfl
  by_cases hr : 65 ≤ c.val.toNat ∧ c.val.toNat ≤ 90
  · have hcond : c.val ≥ 'A'.val ∧ c.val ≤ 'Z'.val :=
      ⟨UInt32.le_iff_toNat_le.mpr (by omega), UInt32.le_iff_toNat_le.mpr (by omega)⟩
    simp only [hcond, and_self, ↓reduceDIte, hr, ↓reduceIte]
    rw [UInt32.toNat_add]
    omega
  · have hcond : ¬(c.val ≥ 'A'.val ∧ c.val ≤ 'Z'.val) := by
      rintro ⟨h1, h2⟩
      exact hr ⟨by have := UInt32.le_iff_toNat_le.mp h1; omega,
        by have := UInt32.le_iff_toNat_le.mp h2; omega⟩
    simp only [hcond, ↓reduceDIte, hr, ↓reduceIte]

private theorem parseHexChar_eq_some_iff {c : Char} {d : UInt64} :
    Impl.parseHexChar c = some d ↔ d.toNat < 16 ∧ c.toLower = Impl.hexDigit d := by
  have c0 : ('0'.val : UInt32).toNat = 48 := rfl
  have c9 : ('9'.val : UInt32).toNat = 57 := rfl
  have ca : ('a'.val : UInt32).toNat = 97 := rfl
  have cf : ('f'.val : UInt32).toNat = 102 := rfl
  have cA : ('A'.val : UInt32).toNat = 65 := rfl
  have cF : ('F'.val : UInt32).toNat = 70 := rfl
  constructor
  · intro h
    unfold Impl.parseHexChar at h
    by_cases h0 : '0' ≤ c && c ≤ '9'
    · simp only [h0, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hr := char_range_iff.mp h0
      have hd : (c.val - '0'.val).toUInt64.toNat = c.val.toNat - 48 := by
        rw [UInt32.toNat_toUInt64,
          UInt32.toNat_sub_of_le c.val '0'.val (UInt32.le_iff_toNat_le.mpr (by omega))]
        omega
      refine ⟨by omega, Char.ext (UInt32.toNat_inj.mp ?_)⟩
      rw [char_toLower_val, hexDigit_val (by omega)]
      split <;> split <;> omega
    · by_cases ha : 'a' ≤ c && c ≤ 'f'
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, ha, Option.some.injEq] at h
        subst h
        have hr := char_range_iff.mp ha
        have hd : (c.val - 'a'.val + 10).toUInt64.toNat = c.val.toNat - 87 := by
          rw [UInt32.toNat_toUInt64, UInt32.toNat_add,
            UInt32.toNat_sub_of_le c.val 'a'.val (UInt32.le_iff_toNat_le.mpr (by omega))]
          have h10 : (10 : UInt32).toNat = 10 := rfl
          omega
        refine ⟨by omega, Char.ext (UInt32.toNat_inj.mp ?_)⟩
        rw [char_toLower_val, hexDigit_val (by omega)]
        split <;> split <;> omega
      · by_cases hA : 'A' ≤ c && c ≤ 'F'
        · simp only [h0, ha, Bool.false_eq_true, ↓reduceIte, hA, Option.some.injEq] at h
          subst h
          have hr := char_range_iff.mp hA
          have hd : (c.val - 'A'.val + 10).toUInt64.toNat = c.val.toNat - 55 := by
            rw [UInt32.toNat_toUInt64, UInt32.toNat_add,
              UInt32.toNat_sub_of_le c.val 'A'.val (UInt32.le_iff_toNat_le.mpr (by omega))]
            have h10 : (10 : UInt32).toNat = 10 := rfl
            omega
          refine ⟨by omega, Char.ext (UInt32.toNat_inj.mp ?_)⟩
          rw [char_toLower_val, hexDigit_val (by omega)]
          split <;> split <;> omega
        · simp [h0, ha, hA] at h
  · rintro ⟨hd, hl⟩
    have hv := congrArg (fun x : Char => x.val.toNat) hl
    rw [char_toLower_val, hexDigit_val hd] at hv
    unfold Impl.parseHexChar
    by_cases hup : 65 ≤ c.val.toNat ∧ c.val.toNat ≤ 90
    · simp only [hup, and_self, ↓reduceIte] at hv
      have h0 : ('0' ≤ c && c ≤ '9') = false :=
        Bool.eq_false_iff.mpr fun ht => by have := char_range_iff.mp ht; omega
      have ha : ('a' ≤ c && c ≤ 'f') = false :=
        Bool.eq_false_iff.mpr fun ht => by have := char_range_iff.mp ht; omega
      have hA : ('A' ≤ c && c ≤ 'F') = true := char_range_iff.mpr (by split at hv <;> omega)
      simp only [h0, ha, Bool.false_eq_true, ↓reduceIte, hA, Option.some.injEq]
      apply UInt64.toNat_inj.mp
      rw [UInt32.toNat_toUInt64, UInt32.toNat_add,
        UInt32.toNat_sub_of_le c.val 'A'.val (UInt32.le_iff_toNat_le.mpr (by omega))]
      have h10 : (10 : UInt32).toNat = 10 := rfl
      split at hv <;> omega
    · simp only [hup, ↓reduceIte] at hv
      by_cases hd10 : d.toNat < 10
      · simp only [hd10, ↓reduceIte] at hv
        have h0 : ('0' ≤ c && c ≤ '9') = true := char_range_iff.mpr (by omega)
        simp only [h0, ↓reduceIte, Option.some.injEq]
        apply UInt64.toNat_inj.mp
        rw [UInt32.toNat_toUInt64,
          UInt32.toNat_sub_of_le c.val '0'.val (UInt32.le_iff_toNat_le.mpr (by omega))]
        omega
      · simp only [hd10, ↓reduceIte] at hv
        have h0 : ('0' ≤ c && c ≤ '9') = false :=
          Bool.eq_false_iff.mpr fun ht => by have := char_range_iff.mp ht; omega
        have ha : ('a' ≤ c && c ≤ 'f') = true := char_range_iff.mpr (by omega)
        simp only [h0, Bool.false_eq_true, ↓reduceIte, ha, Option.some.injEq]
        apply UInt64.toNat_inj.mp
        rw [UInt32.toNat_toUInt64, UInt32.toNat_add,
          UInt32.toNat_sub_of_le c.val 'a'.val (UInt32.le_iff_toNat_le.mpr (by omega))]
        have h10 : (10 : UInt32).toNat = 10 := rfl
        omega

private theorem parseHexN_step_high {n : Nat} (hn : 4 * (n + 1) ≤ 64) {acc d : UInt64}
    (hacc : acc.toBitVec >>> (64 - 4 * (n + 1)) = 0#64) (hd : d.toNat < 16) :
    ((acc <<< 4) ||| d).toBitVec >>> (64 - 4 * n) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_ushiftRight, UInt64.toBitVec_or, BitVec.getLsbD_or,
    BitVec.getLsbD_zero]
  rw [show acc <<< 4 = acc <<< (4 : Nat).toUInt64 from rfl, u64_getLsbD_shiftLeft acc 4 (by omega)]
  have hge4 : ¬(64 - 4 * n + i < 4) := by omega
  have ha : acc.toBitVec.getLsbD (64 - 4 * n + i - 4) = false := by
    have := congrArg (fun bv : BitVec 64 => bv.getLsbD i) hacc
    simpa [BitVec.getLsbD_ushiftRight, show 64 - 4 * (n + 1) + i = 64 - 4 * n + i - 4 by omega]
      using this
  have hdz := getLsbD_false_of_lt_pow d.toBitVec (k := 4) (by simpa using hd)
    (i := 64 - 4 * n + i) (by omega)
  simp [hge4, ha, hdz]

private theorem parseHexN_eq_some_iff (n : Nat) (hn : 4 * n ≤ 64) (acc out : UInt64)
    (hacc : acc.toBitVec >>> (64 - 4 * n) = 0#64) (cs rest : List Char) :
    Impl.parseHexN n acc cs = some (out, rest) ↔
      out.toBitVec >>> (4 * n) = acc.toBitVec ∧
      (cs.take n).map Char.toLower = Impl.hexN out n ∧
      cs.drop n = rest ∧ n ≤ cs.length := by
  induction n generalizing acc cs with
  | zero =>
    simp only [Impl.parseHexN, Impl.hexN, List.take_zero, List.map_nil, List.drop_zero,
      Nat.zero_le, and_true, true_and, Nat.mul_zero, BitVec.ushiftRight_zero, Option.some.injEq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨h, rfl⟩; exact ⟨(UInt64.eq_of_toBitVec_eq h).symm, rfl⟩
  | succ k ih =>
    cases cs with
    | nil => simp [Impl.parseHexN]
    | cons c cs' =>
      simp only [Impl.parseHexN, Impl.hexN, List.take_succ_cons, List.map_cons, List.drop_succ_cons,
        List.cons.injEq, List.length_cons, Nat.succ_le_succ_iff]
      constructor
      · intro h
        cases hpc : Impl.parseHexChar c with
        | none => simp [hpc] at h
        | some d =>
          simp only [hpc] at h
          obtain ⟨hd, hcl⟩ := parseHexChar_eq_some_iff.mp hpc
          have hacc' := parseHexN_step_high hn hacc hd
          obtain ⟨hshift, hmap, hdrop, hlen⟩ := (ih (by omega) _ hacc' cs').mp h
          have hout_hi : out.toBitVec >>> (4 * (k + 1)) = acc.toBitVec := by
            apply BitVec.eq_of_getLsbD_eq
            intro i _
            by_cases hsmall : i < 60
            · have hb := congrArg (fun bv : BitVec 64 => bv.getLsbD (4 + i)) hshift
              simp only [BitVec.getLsbD_ushiftRight, UInt64.toBitVec_or, BitVec.getLsbD_or] at hb
              rw [show acc <<< 4 = acc <<< (4 : Nat).toUInt64 from rfl,
                u64_getLsbD_shiftLeft acc 4 (by omega)] at hb
              have hdz := getLsbD_false_of_lt_pow d.toBitVec (k := 4) (by simpa using hd)
                (i := 4 + i) (by omega)
              rw [BitVec.getLsbD_ushiftRight, show 4 * (k + 1) + i = 4 * k + (4 + i) by omega, hb,
                hdz]
              simp [show 4 + i < 64 by omega, show ¬(4 + i < 4) by omega]
            · have ha := congrArg (fun bv : BitVec 64 => bv.getLsbD (i - (64 - 4 * (k + 1)))) hacc
              simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero] at ha
              rw [show 64 - 4 * (k + 1) + (i - (64 - 4 * (k + 1))) = i by omega] at ha
              rw [BitVec.getLsbD_ushiftRight,
                BitVec.getLsbD_of_ge out.toBitVec (4 * (k + 1) + i) (by omega), ha]
          have hd_eq : (out >>> (4 * k).toUInt64) &&& 0xf = d := by
            apply UInt64.eq_of_toBitVec_eq
            apply BitVec.eq_of_getLsbD_eq
            intro i _
            simp only [UInt64.toBitVec_and, BitVec.getLsbD_and]
            rw [u64_getLsbD_shiftRight out (4 * k) (by omega)]
            by_cases h4 : i < 4
            · have hb := congrArg (fun bv : BitVec 64 => bv.getLsbD i) hshift
              simp only [BitVec.getLsbD_ushiftRight, UInt64.toBitVec_or, BitVec.getLsbD_or] at hb
              rw [show acc <<< 4 = acc <<< (4 : Nat).toUInt64 from rfl,
                u64_getLsbD_shiftLeft acc 4 (by omega)] at hb
              simp only [h4, decide_true, Bool.not_true, Bool.and_false, Bool.false_and,
                Bool.false_or] at hb
              rw [hb]
              match i with
              | 0 | 1 | 2 | 3 => simp
            · have hf := getLsbD_false_of_lt_pow (0xf : UInt64).toBitVec (k := 4) (i := i)
                (by decide) (by omega)
              have hdz := getLsbD_false_of_lt_pow d.toBitVec (k := 4) (i := i)
                (by simpa using hd) (by omega)
              rw [hf, hdz, Bool.and_false]
          refine ⟨hout_hi, ⟨?_, hmap⟩, hdrop, hlen⟩
          rw [hcl, ← hd_eq, hexDigit_and_15]
      · rintro ⟨hout_hi, ⟨hcl, hmap⟩, hdrop, hlen⟩
        let d : UInt64 := (out >>> (4 * k).toUInt64) &&& 0xf
        have hd : d.toNat < 16 := u64_and_15_lt _
        have hpc : Impl.parseHexChar c = some d :=
          parseHexChar_eq_some_iff.mpr ⟨hd, by rw [hcl, hexDigit_and_15]⟩
        simp only [hpc]
        have hacc' := parseHexN_step_high hn hacc hd
        apply (ih (by omega) _ hacc' cs').mpr
        refine ⟨?_, hmap, hdrop, hlen⟩
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_ushiftRight, UInt64.toBitVec_or, BitVec.getLsbD_or]
        rw [show acc <<< 4 = acc <<< (4 : Nat).toUInt64 from rfl,
          u64_getLsbD_shiftLeft acc 4 (by omega)]
        by_cases h4 : i < 4
        · simp only [d, UInt64.toBitVec_and, BitVec.getLsbD_and,
            u64_getLsbD_shiftRight out (4 * k) (by omega), h4, decide_true, Bool.not_true,
            Bool.and_false, Bool.false_and, Bool.false_or]
          match i with
          | 0 | 1 | 2 | 3 => simp
        · have hdz := getLsbD_false_of_lt_pow d.toBitVec (k := 4) (i := i)
            (by simpa using hd) (by omega)
          have hb := congrArg (fun bv : BitVec 64 => bv.getLsbD (i - 4)) hout_hi
          simp only [BitVec.getLsbD_ushiftRight] at hb
          rw [show 4 * (k + 1) + (i - 4) = 4 * k + i by omega] at hb
          rw [hdz, hb]
          simp [hi, h4]

private theorem u64_of_bv_shift {a b : UInt64} {k : Nat} (hk : k < 64)
    (h : a.toBitVec >>> k = b.toBitVec) : b = a >>> k.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  rw [← h]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_ushiftRight, u64_getLsbD_shiftRight a k hk]

private theorem u64_shift_add (x : UInt64) (a b : Nat) (ha : a < 64) (hb : b < 64)
    (hab : a + b < 64) : (x >>> a.toUInt64) >>> b.toUInt64 = x >>> (a + b).toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [u64_getLsbD_shiftRight _ b hb, u64_getLsbD_shiftRight _ a ha,
    u64_getLsbD_shiftRight _ (a + b) hab, Nat.add_assoc]

private theorem split_map_append {cs a b : List Char} (h : cs.map Char.toLower = a ++ b) :
    (cs.take a.length).map Char.toLower = a ∧
    (cs.drop a.length).map Char.toLower = b ∧
    a.length ≤ cs.length := by
  have hlen : cs.length = a.length + b.length := by
    have := congrArg List.length h
    simpa using this
  refine ⟨?_, ?_, by omega⟩
  · rw [List.map_take, h, List.take_left]
  · rw [List.map_drop, h, List.drop_left]

private theorem split_map_dash {cs b : List Char} (h : cs.map Char.toLower = '-' :: b) :
    ∃ rest, cs = '-' :: rest ∧ rest.map Char.toLower = b := by
  cases cs with
  | nil => simp at h
  | cons c rest =>
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨rest, congrArg (· :: rest) (char_toLower_eq_dash.mp h.1), h.2⟩

private theorem bind_dash_eq_some {α : Type} {m : Option (UInt64 × List Char)}
    {f : UInt64 → List Char → Option α} {v : α}
    (h : (m.bind fun x => match x with | (w, '-' :: r) => f w r | _ => none) = some v) :
    ∃ w r, m = some (w, '-' :: r) ∧ f w r = some v := by
  cases m with
  | none => cases h
  | some p =>
    rcases p with ⟨w, s⟩
    cases s with
    | nil => cases h
    | cons c r =>
      by_cases hc : c = '-'
      · subst hc; exact ⟨w, r, rfl, h⟩
      · simp [hc] at h

private theorem bv_shift_ge_zero (x : UInt64) {a b : Nat} (ha : a < 64) (hab : 64 ≤ a + b) :
    (x >>> a.toUInt64).toBitVec >>> b = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_ushiftRight, u64_getLsbD_shiftRight x a ha,
    BitVec.getLsbD_of_ge x.toBitVec (a + (b + i)) (by omega), BitVec.getLsbD_zero]

private theorem parseChars_eq_some_iff {cs : List Char} {u : Uuid} :
    Impl.parseChars cs = some u ↔ cs.map Char.toLower = Impl.toChars u := by
  constructor
  · intro h
    simp only [Impl.parseChars, bind] at h
    obtain ⟨h1, r1, hp1, h⟩ := bind_dash_eq_some h
    obtain ⟨h2, r2, hp2, h⟩ := bind_dash_eq_some h
    obtain ⟨hi, r3, hp3, h⟩ := bind_dash_eq_some h
    obtain ⟨l1, r4, hp4, h⟩ := bind_dash_eq_some h
    cases hp5 : Impl.parseHexN 12 l1 r4 with
    | none => simp [hp5] at h
    | some p5 =>
      rcases p5 with ⟨lo, s5⟩
      cases s5 with
      | cons _ _ => simp [hp5] at h
      | nil =>
        simp only [hp5, Option.bind_some, Option.some.injEq] at h
        subst h
        obtain ⟨hh1, hm1, hd1, _⟩ :=
          (parseHexN_eq_some_iff 8 (by omega) 0 h1 BitVec.zero_ushiftRight cs ('-' :: r1)).mp hp1
        have hh1_hi : h1.toBitVec >>> 48 = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq
          intro i _
          have := congrArg (fun bv : BitVec 64 => bv.getLsbD (16 + i)) hh1
          simpa [BitVec.getLsbD_ushiftRight, show 32 + (16 + i) = 48 + i by omega] using this
        obtain ⟨hh2, hm2, hd2, _⟩ :=
          (parseHexN_eq_some_iff 4 (by omega) h1 h2 hh1_hi r1 ('-' :: r2)).mp hp2
        have hh2_hi : h2.toBitVec >>> 48 = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq
          intro i _
          have := congrArg (fun bv : BitVec 64 => bv.getLsbD (32 + i)) hh2
          have hz := congrArg (fun bv : BitVec 64 => bv.getLsbD i) hh1
          simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero] at this hz ⊢
          rw [show 48 + i = 16 + (32 + i) by omega, this, hz]
          simp
        obtain ⟨hh3, hm3, hd3, _⟩ :=
          (parseHexN_eq_some_iff 4 (by omega) h2 hi hh2_hi r2 ('-' :: r3)).mp hp3
        obtain ⟨hl1, hm4, hd4, _⟩ :=
          (parseHexN_eq_some_iff 4 (by omega) 0 l1 BitVec.zero_ushiftRight r3 ('-' :: r4)).mp hp4
        obtain ⟨hl2, hm5, hd5, _⟩ :=
          (parseHexN_eq_some_iff 12 (by omega) l1 lo hl1 r4 []).mp hp5
        have eh2 : h2 = hi >>> (16 : Nat).toUInt64 := u64_of_bv_shift (by omega) hh3
        have eh1 : h1 = hi >>> (32 : Nat).toUInt64 := by
          rw [u64_of_bv_shift (by omega) hh2, eh2,
            u64_shift_add hi 16 16 (by omega) (by omega) (by omega)]
        have el1 : l1 = lo >>> (48 : Nat).toUInt64 := u64_of_bv_shift (by omega) hl2
        have hr4 : r4 = r4.take 12 := by
          have := List.take_append_drop 12 r4
          rw [hd5, List.append_nil] at this
          exact this.symm
        have hr3 : r3 = r3.take 4 ++ '-' :: r4 := by
          have := List.take_append_drop 4 r3; rw [hd4] at this; exact this.symm
        have hr2 : r2 = r2.take 4 ++ '-' :: r3 := by
          have := List.take_append_drop 4 r2; rw [hd3] at this; exact this.symm
        have hr1 : r1 = r1.take 4 ++ '-' :: r2 := by
          have := List.take_append_drop 4 r1; rw [hd2] at this; exact this.symm
        have hcs : cs = cs.take 8 ++ '-' :: r1 := by
          have := List.take_append_drop 8 cs; rw [hd1] at this; exact this.symm
        rw [hcs, hr1, hr2, hr3, hr4]
        simp only [List.map_append, List.map_cons, hm1, hm2, hm3, hm4, hm5,
          eh1, eh2, el1, Impl.toChars, List.append_assoc, List.cons_append, List.nil_append]
        rfl
  · intro h
    cases u with
    | mk hi lo =>
      simp only [Impl.toChars, List.append_assoc, List.singleton_append] at h
      obtain ⟨hm1, hrest1, hlen1⟩ := split_map_append h
      rw [hexN_length] at hm1 hrest1 hlen1
      obtain ⟨r1, hdr1, hrest1'⟩ := split_map_dash hrest1
      obtain ⟨hm2, hrest2, hlen2⟩ := split_map_append hrest1'
      rw [hexN_length] at hm2 hrest2 hlen2
      obtain ⟨r2, hdr2, hrest2'⟩ := split_map_dash hrest2
      obtain ⟨hm3, hrest3, hlen3⟩ := split_map_append hrest2'
      rw [hexN_length] at hm3 hrest3 hlen3
      obtain ⟨r3, hdr3, hrest3'⟩ := split_map_dash hrest3
      obtain ⟨hm4, hrest4, hlen4⟩ := split_map_append hrest3'
      rw [hexN_length] at hm4 hrest4 hlen4
      obtain ⟨r4, hdr4, hrest4'⟩ := split_map_dash hrest4
      have hlen5 : r4.length = 12 := by
        have := congrArg List.length hrest4'
        simpa [hexN_length] using this
      have hp1 : Impl.parseHexN 8 0 cs = some (hi >>> 32, '-' :: r1) :=
        (parseHexN_eq_some_iff 8 (by omega) 0 (hi >>> 32)
          BitVec.zero_ushiftRight cs ('-' :: r1)).mpr
          ⟨bv_shift_ge_zero hi (a := 32) (b := 32) (by omega) (by omega), hm1, hdr1, hlen1⟩
      have hsh2 : (hi >>> 16).toBitVec >>> 16 = (hi >>> 32).toBitVec := by
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        rw [BitVec.getLsbD_ushiftRight]
        change (hi >>> (16 : Nat).toUInt64).toBitVec.getLsbD (16 + i) =
          (hi >>> (32 : Nat).toUInt64).toBitVec.getLsbD i
        rw [u64_getLsbD_shiftRight hi 16 (by omega), u64_getLsbD_shiftRight hi 32 (by omega),
          show 16 + (16 + i) = 32 + i by omega]
      have hp2 : Impl.parseHexN 4 (hi >>> 32) r1 = some (hi >>> 16, '-' :: r2) :=
        (parseHexN_eq_some_iff 4 (by omega) (hi >>> 32) (hi >>> 16)
          (bv_shift_ge_zero hi (a := 32) (b := 48) (by omega) (by omega)) r1 ('-' :: r2)).mpr
          ⟨hsh2, hm2, hdr2, hlen2⟩
      have hsh3 : hi.toBitVec >>> 16 = (hi >>> 16).toBitVec := by
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        rw [BitVec.getLsbD_ushiftRight]
        change hi.toBitVec.getLsbD (16 + i) = (hi >>> (16 : Nat).toUInt64).toBitVec.getLsbD i
        rw [u64_getLsbD_shiftRight hi 16 (by omega)]
      have hp3 : Impl.parseHexN 4 (hi >>> 16) r2 = some (hi, '-' :: r3) :=
        (parseHexN_eq_some_iff 4 (by omega) (hi >>> 16) hi
          (bv_shift_ge_zero hi (a := 16) (b := 48) (by omega) (by omega)) r2 ('-' :: r3)).mpr
          ⟨hsh3, hm3, hdr3, hlen3⟩
      have hsh4 := bv_shift_ge_zero lo (a := 48) (b := 16) (by omega) (by omega)
      have hp4 : Impl.parseHexN 4 0 r3 = some (lo >>> 48, '-' :: r4) :=
        (parseHexN_eq_some_iff 4 (by omega) 0 (lo >>> 48)
          BitVec.zero_ushiftRight r3 ('-' :: r4)).mpr ⟨hsh4, hm4, hdr4, hlen4⟩
      have hsh5 : lo.toBitVec >>> 48 = (lo >>> 48).toBitVec := by
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        rw [BitVec.getLsbD_ushiftRight]
        change lo.toBitVec.getLsbD (48 + i) = (lo >>> (48 : Nat).toUInt64).toBitVec.getLsbD i
        rw [u64_getLsbD_shiftRight lo 48 (by omega)]
      have hp5 : Impl.parseHexN 12 (lo >>> 48) r4 = some (lo, []) :=
        (parseHexN_eq_some_iff 12 (by omega) (lo >>> 48) lo hsh4 r4 []).mpr
          ⟨hsh5, by simpa [List.take_of_length_le (by omega : r4.length ≤ 12)] using hrest4',
           List.drop_of_length_le (by omega : r4.length ≤ 12), by omega⟩
      simp [Impl.parseChars, hp1, hp2, hp3, hp4, hp5]

theorem parse_eq_some_iff {s : String} {u : Uuid} :
    Uuid.parse s = some u ↔ s.toLower = u.toString := by
  constructor
  · intro h
    simp only [Uuid.parse, Impl.parse] at h
    split at h
    · cases h
    · have hm := parseChars_eq_some_iff.mp h
      rw [← String.ofList_toList (s := s.toLower)]
      simp only [String.toLower, String.toList_map, hm, Uuid.toString, Impl.toString]
  · intro h
    have hm : s.toList.map Char.toLower = Impl.toChars u := by
      have ht := congrArg String.toList h
      simpa [String.toLower, String.toList_map, Uuid.toString, Impl.toString,
        String.toList_ofList] using ht
    have hascii : ∀ c ∈ s.toList, c.val ≤ 127 := by
      intro c hc
      apply char_toLower_val_le
      apply toChars_ascii u c.toLower
      rw [← hm]
      exact List.mem_map_of_mem hc
    have hlen : s.toList.length = 36 := by
      have := congrArg List.length hm
      simpa [toChars_length] using this
    have hsize : s.utf8ByteSize = 36 := by
      rw [← String.ofList_toList (s := s), utf8ByteSize_ofList_ascii s.toList hascii, hlen]
    simp [Uuid.parse, Impl.parse, hsize, parseChars_eq_some_iff.mpr hm]

theorem parse_toString (u : Uuid) : Uuid.parse u.toString = some u := by
  apply parse_eq_some_iff.mpr
  rw [← String.ofList_toList (s := u.toString.toLower)]
  simp only [String.toLower, String.toList_map, Uuid.toString, Impl.toString, String.toList_ofList]
  congr 1
  refine (List.map_congr_left ?_).trans (List.map_id' _)
  have hd : ∀ n : UInt64, (Impl.hexDigit n).toLower = Impl.hexDigit n := fun n => by
    unfold Impl.hexDigit
    split <;> decide
  have hn : ∀ (x : UInt64) (n : Nat), ∀ c ∈ Impl.hexN x n, c.toLower = c := by
    intro x n
    induction n with
    | zero => intro c hc; cases hc
    | succ k ih =>
      intro c hc
      simp only [Impl.hexN, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hd _
      · exact ih c hc
  intro c hc
  simp only [Impl.toChars, List.mem_append, List.mem_singleton] at hc
  rcases hc with (((((((h | rfl) | h) | rfl) | h) | rfl) | h) | rfl) | h
  · exact hn _ _ c h
  · rfl
  · exact hn _ _ c h
  · rfl
  · exact hn _ _ c h
  · rfl
  · exact hn _ _ c h
  · rfl
  · exact hn _ _ c h

theorem toString_injective : Function.Injective Uuid.toString :=
  fun _ _ h => Option.some.inj ((parse_toString _).symm.trans (h ▸ parse_toString _))

theorem parse_eq_some_toLower_eq {s1 s2 : String} {u : Uuid}
    (h1 : Uuid.parse s1 = some u) (h2 : Uuid.parse s2 = some u) :
    s1.toLower = s2.toLower :=
  (parse_eq_some_iff.mp h1).trans (parse_eq_some_iff.mp h2).symm

instance : LawfulBEq Uuid where
  eq_of_beq {a b} h := by
    cases a with
    | mk ah al =>
      cases b with
      | mk bh bl =>
        change (ah == bh && al == bl) = true at h
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
        exact congr (congrArg Uuid.mk h.1) h.2
  rfl {a} := by
    cases a with
    | mk ah al =>
      change (ah == ah && al == al) = true
      simp

instance : Std.TransOrd Uuid where
  eq_swap {a b} := by
    cases a with
    | mk ah al =>
      cases b with
      | mk bh bl =>
        change ((compare ah bh).then ((compare al bl).then .eq)) =
          ((compare bh ah).then ((compare bl al).then .eq)).swap
        simp only [Ordering.swap_then, Ordering.then_eq]
        rw [Std.OrientedOrd.eq_swap (a := ah) (b := bh),
          Std.OrientedOrd.eq_swap (a := al) (b := bl)]
  isLE_trans {a b c} hab hbc := by
    cases a with
    | mk ah al =>
      cases b with
      | mk bh bl =>
        cases c with
        | mk ch cl =>
          change ((compare ah bh).then ((compare al bl).then .eq)).isLE at hab
          change ((compare bh ch).then ((compare bl cl).then .eq)).isLE at hbc
          change ((compare ah ch).then ((compare al cl).then .eq)).isLE
          simp only [Ordering.then_eq] at hab hbc ⊢
          cases h1 : compare ah bh <;> cases h2 : compare bh ch
          · cases h3 : compare ah ch
            · rfl
            · have heq := Std.LawfulEqOrd.eq_of_compare h3
              subst heq
              have hsw := Std.OrientedOrd.eq_swap (a := ah) (b := bh)
              rw [h1, h2] at hsw
              cases hsw
            · have hle := Std.TransOrd.isLE_trans (a := ah) (b := bh) (c := ch)
                (by simp [h1]) (by simp [h2])
              simp [h3] at hle
          · have heq := Std.LawfulEqOrd.eq_of_compare h2
            subst heq
            simp [h1]
          · simp [h2] at hbc
          · have heq := Std.LawfulEqOrd.eq_of_compare h1
            subst heq
            simp [h2]
          · have heq1 := Std.LawfulEqOrd.eq_of_compare h1
            have heq2 := Std.LawfulEqOrd.eq_of_compare h2
            subst heq1
            subst heq2
            simp only [h1, Ordering.eq_then] at hab
            simp only [h2, Ordering.eq_then] at hbc
            simp only [Std.ReflOrd.compare_self, Ordering.eq_then]
            exact Std.TransOrd.isLE_trans hab hbc
          · simp [h2] at hbc
          · simp [h1] at hab
          · simp [h1] at hab
          · simp [h1] at hab

instance : Std.LawfulEqOrd Uuid where
  eq_of_compare {a b} h := by
    cases a with
    | mk ah al =>
      cases b with
      | mk bh bl =>
        change (compare ah bh).then ((compare al bl).then .eq) = .eq at h
        rw [Ordering.then_eq, Ordering.then_eq_eq] at h
        exact congr (congrArg Uuid.mk (Std.LawfulEqOrd.eq_of_compare h.1))
          (Std.LawfulEqOrd.eq_of_compare h.2)

private def rfc9562Input : ByteArray :=
  ByteArray.mk #[
    0x91, 0x91, 0x08, 0xf7, 0x52, 0xd1, 0x33, 0x20,
    0x5b, 0xac, 0xf8, 0x47, 0xdb, 0x41, 0x48, 0xa8
  ]

private def rfc9562Expected : Uuid :=
  { hi := 0x919108f752d14320, lo := 0x9bacf847db4148a8 }

private def rfc9562Bytes : ByteArray :=
  ByteArray.mk #[
    0x91, 0x91, 0x08, 0xf7, 0x52, 0xd1, 0x43, 0x20,
    0x9b, 0xac, 0xf8, 0x47, 0xdb, 0x41, 0x48, 0xa8
  ]

theorem vec_rfc9562_v4FromBytes :
    Uuid.v4FromBytes rfc9562Input = some rfc9562Expected := by decide

theorem vec_rfc9562_toBytes :
    rfc9562Expected.toBytes = rfc9562Bytes := by decide

theorem vec_rfc9562_toString :
    rfc9562Expected.toString = "919108f7-52d1-4320-9bac-f847db4148a8" := by decide

theorem vec_rfc9562_toString_inst :
    toString rfc9562Expected = "919108f7-52d1-4320-9bac-f847db4148a8" := by decide

theorem vec_rfc9562_isV4 :
    rfc9562Expected.isV4 = true := by decide

theorem vec_rfc9562_parse_lower :
    Uuid.parse "919108f7-52d1-4320-9bac-f847db4148a8" = some rfc9562Expected := by decide

theorem vec_rfc9562_parse_upper :
    Uuid.parse "919108F7-52D1-4320-9BAC-F847DB4148A8" = some rfc9562Expected := by decide

theorem vec_rfc9562_parse_mixed :
    Uuid.parse "919108f7-52D1-4320-9bAc-F847db4148A8" = some rfc9562Expected := by decide

theorem vec_all_hex_digits :
    Uuid.parse "01234567-89ab-cdef-0123-456789ABCDEF" =
      some { hi := 0x0123456789abcdef, lo := 0x0123456789abcdef } ∧
    Uuid.parse "01234567-89AB-CDEF-0123-456789abcdef" =
      some { hi := 0x0123456789abcdef, lo := 0x0123456789abcdef } ∧
    ({ hi := 0x0123456789abcdef, lo := 0x0123456789abcdef } : Uuid).toString =
      "01234567-89ab-cdef-0123-456789abcdef" := by decide

theorem vec_nil_and_max :
    Uuid.nil.toString = "00000000-0000-0000-0000-000000000000" ∧
    Uuid.nil.isV4 = false ∧
    ({ hi := 0xffffffffffffffff, lo := 0xffffffffffffffff } : Uuid).toString =
      "ffffffff-ffff-ffff-ffff-ffffffffffff" ∧
    ({ hi := 0xffffffffffffffff, lo := 0xffffffffffffffff } : Uuid).isV4 = false := by decide

theorem vec_v4_zero_and_ff :
    (Uuid.v4FromBytes (ByteArray.mk (Array.replicate 16 0x00))).map Uuid.toString =
      some "00000000-0000-4000-8000-000000000000" ∧
    (Uuid.v4FromBytes (ByteArray.mk (Array.replicate 16 0xff))).map Uuid.toString =
      some "ffffffff-ffff-4fff-bfff-ffffffffffff" := by decide

theorem vec_neg_fromBytes_lengths :
    Uuid.fromBytes (ByteArray.mk #[]) = none ∧
    Uuid.fromBytes (ByteArray.mk (Array.replicate 15 0x00)) = none ∧
    Uuid.fromBytes (ByteArray.mk (Array.replicate 17 0x00)) = none ∧
    Uuid.v4FromBytes (ByteArray.mk #[]) = none ∧
    Uuid.v4FromBytes (ByteArray.mk (Array.replicate 15 0x00)) = none ∧
    Uuid.v4FromBytes (ByteArray.mk (Array.replicate 17 0x00)) = none := by decide

theorem vec_neg_parse_lengths :
    Uuid.parse "" = none ∧
    Uuid.parse "919108f7-52d1-4320-9bac-f847db4148a" = none ∧
    Uuid.parse "919108f7-52d1-4320-9bac-f847db4148a80" = none := by decide

theorem vec_neg_parse_ascii_bounds :
    Uuid.parse "/19108f7-52d1-4320-9bac-f847db4148a8" = none ∧
    Uuid.parse ":19108f7-52d1-4320-9bac-f847db4148a8" = none ∧
    Uuid.parse "@19108f7-52d1-4320-9bac-f847db4148a8" = none ∧
    Uuid.parse "G19108f7-52d1-4320-9bac-f847db4148a8" = none ∧
    Uuid.parse "`19108f7-52d1-4320-9bac-f847db4148a8" = none ∧
    Uuid.parse "g19108f7-52d1-4320-9bac-f847db4148a8" = none := by decide

theorem vec_neg_parse_hyphens_and_spaces :
    Uuid.parse "919108f-752d1-4320-9bac-f847db4148a8" = none ∧
    Uuid.parse "919108f75-2d1-4320-9bac-f847db4148a8" = none ∧
    Uuid.parse "919108f7-52d14-320-9bac-f847db4148a8" = none ∧
    Uuid.parse "919108f7-52d1-43209-bac-f847db4148a8" = none ∧
    Uuid.parse "919108f7-52d1-4320-9bacf-847db4148a8" = none ∧
    Uuid.parse "919108f7052d1-4320-9bac-f847db4148a8" = none ∧
    Uuid.parse " 919108f7-52d1-4320-9bac-f847db4148a" = none ∧
    Uuid.parse "919108f7-52d1-4320-9bac-f847db4148a " = none ∧
    Uuid.parse " 919108f7-52d1-4320-9bac-f847db4148a8" = none ∧
    Uuid.parse "919108f7-52d1-4320-9bac-f847db4148a8 " = none := by decide

theorem vec_neg_parse_non_ascii :
    ("919108f7-52d1-4320-9bac-f847db4148aé").utf8ByteSize = 37 ∧
    Uuid.parse "919108f7-52d1-4320-9bac-f847db4148aé" = none ∧
    ("919108f7-52d1-4320-9bac-f847db4148a０").utf8ByteSize = 38 ∧
    Uuid.parse "919108f7-52d1-4320-9bac-f847db4148a０" = none ∧
    ("919108f7-52d1-4320-9bac-f847db4148é").utf8ByteSize = 36 ∧
    Uuid.parse "919108f7-52d1-4320-9bac-f847db4148é" = none ∧
    ("919108f7-52d1-4320-9bac-f847db414０").utf8ByteSize = 36 ∧
    Uuid.parse "919108f7-52d1-4320-9bac-f847db414０" = none := by decide

theorem vec_rfc9562_fromBytes :
    Uuid.fromBytes rfc9562Bytes = some rfc9562Expected ∧
    Uuid.fromBytes (ByteArray.mk (Array.replicate 16 0x00)) = some Uuid.nil ∧
    Uuid.v4FromBytes rfc9562Bytes = some rfc9562Expected := by decide

theorem vec_isV4_variant_digits :
    (Uuid.parse "919108f7-52d1-4320-8bac-f847db4148a8").map Uuid.isV4 = some true ∧
    (Uuid.parse "919108f7-52d1-4320-9bac-f847db4148a8").map Uuid.isV4 = some true ∧
    (Uuid.parse "919108f7-52d1-4320-abac-f847db4148a8").map Uuid.isV4 = some true ∧
    (Uuid.parse "919108f7-52d1-4320-bbac-f847db4148a8").map Uuid.isV4 = some true ∧
    (Uuid.parse "919108f7-52d1-4320-Abac-f847db4148a8").map Uuid.isV4 = some true ∧
    (Uuid.parse "919108f7-52d1-4320-Bbac-f847db4148a8").map Uuid.isV4 = some true := by decide

theorem vec_neg_isV4_version_variant :
    ({ rfc9562Expected with
      hi := (rfc9562Expected.hi &&& (0xffffffffffff0fff : UInt64)) ||| ((0x0 : UInt64) <<< 12)
    } : Uuid).isV4 = false ∧
    ({ rfc9562Expected with
      hi := (rfc9562Expected.hi &&& (0xffffffffffff0fff : UInt64)) ||| ((0x3 : UInt64) <<< 12)
    } : Uuid).isV4 = false ∧
    ({ rfc9562Expected with
      hi := (rfc9562Expected.hi &&& (0xffffffffffff0fff : UInt64)) ||| ((0x5 : UInt64) <<< 12)
    } : Uuid).isV4 = false ∧
    ({ rfc9562Expected with
      hi := (rfc9562Expected.hi &&& (0xffffffffffff0fff : UInt64)) ||| ((0xf : UInt64) <<< 12)
    } : Uuid).isV4 = false ∧
    ({ rfc9562Expected with
      lo := (rfc9562Expected.lo &&& (0x0fffffffffffffff : UInt64)) ||| ((0x0 : UInt64) <<< 60)
    } : Uuid).isV4 = false ∧
    ({ rfc9562Expected with
      lo := (rfc9562Expected.lo &&& (0x0fffffffffffffff : UInt64)) ||| ((0x7 : UInt64) <<< 60)
    } : Uuid).isV4 = false ∧
    ({ rfc9562Expected with
      lo := (rfc9562Expected.lo &&& (0x0fffffffffffffff : UInt64)) ||| ((0xc : UInt64) <<< 60)
    } : Uuid).isV4 = false ∧
    ({ rfc9562Expected with
      lo := (rfc9562Expected.lo &&& (0x0fffffffffffffff : UInt64)) ||| ((0xf : UInt64) <<< 60)
    } : Uuid).isV4 = false := by decide

theorem vec_neg_parse_non_hyphen_seps :
    Uuid.parse "919108f7-52d104320-9bac-f847db4148a8" = none ∧
    Uuid.parse "919108f7-52d1-432009bac-f847db4148a8" = none ∧
    Uuid.parse "919108f7-52d1-4320-9bac0f847db4148a8" = none := by decide

theorem vec_ord_lexicographic :
    compare ({ hi := 1, lo := 0xffffffffffffffff } : Uuid) { hi := 2, lo := 0 } = .lt ∧
    compare ({ hi := 2, lo := 0 } : Uuid) { hi := 1, lo := 0xffffffffffffffff } = .gt ∧
    compare ({ hi := 1, lo := 2 } : Uuid) { hi := 1, lo := 3 } = .lt ∧
    compare ({ hi := 1, lo := 3 } : Uuid) { hi := 1, lo := 2 } = .gt ∧
    compare rfc9562Expected rfc9562Expected = .eq ∧
    (rfc9562Expected == rfc9562Expected) = true ∧
    (rfc9562Expected == Uuid.nil) = false := by decide

section
open LeanSwe.Pure.Uuid.Uuid

theorem toString_open_unambiguous :
    toString (42 : Nat) = "42" ∧
    toString nil = nil.toString ∧
    Uuid.toString nil = nil.toString :=
  ⟨rfl, rfl, rfl⟩

end

end LeanSweProofs.Pure.Uuid
