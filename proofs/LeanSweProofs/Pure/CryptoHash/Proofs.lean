import LeanSwe.Pure.CryptoHash.Interface

namespace LeanSweProofs.Pure.CryptoHash

open LeanSwe.Pure.CryptoHash

theorem alg_sha256 (msg : ByteArray) : (sha256 msg).alg = .sha256 := rfl

theorem alg_sha512 (msg : ByteArray) : (sha512 msg).alg = .sha512 := rfl

theorem alg_hmacSha256 (key msg : ByteArray) : (hmacSha256 key msg).alg = .sha256 := rfl

theorem alg_digest (alg : HashAlg) (msg : ByteArray) : (digest alg msg).alg = alg := by
  cases alg <;> rfl

theorem toBytes_size (d : Digest) : d.toBytes.size = d.alg.digestSize := by
  cases d <;> rfl

private theorem byteAt_eq_getElem (bs : ByteArray) (i : Nat) (h : i < bs.size) :
    Impl.byteAt bs i = bs[i] := by
  simp [Impl.byteAt, h]

private theorem u8_shl32_bit (b : UInt8) (s : UInt32) (hs : s.toNat + 8 ≤ 32) (i : Nat) :
    (b.toUInt32 <<< s).toBitVec.getLsbD i =
      if s.toNat ≤ i ∧ i < s.toNat + 8 then b.toBitVec.getLsbD (i - s.toNat) else false := by
  have hmod : s.toNat % 32 = s.toNat := Nat.mod_eq_of_lt (by omega)
  by_cases h : s.toNat ≤ i ∧ i < s.toNat + 8
  · simp [h, hmod, show i < 32 by omega, show ¬(i < s.toNat) by omega,
      show i - s.toNat < 8 by omega]
  · simp only [h, ↓reduceIte]
    by_cases h1 : i < s.toNat
    · simp [hmod, h1]
    · by_cases h2 : i < 32
      · simp [hmod, h1, h2, BitVec.getLsbD_of_ge b.toBitVec (i - s.toNat) (by omega)]
      · simp [h2]

private theorem u8_shl64_bit (b : UInt8) (s : UInt64) (hs : s.toNat + 8 ≤ 64) (i : Nat) :
    (b.toUInt64 <<< s).toBitVec.getLsbD i =
      if s.toNat ≤ i ∧ i < s.toNat + 8 then b.toBitVec.getLsbD (i - s.toNat) else false := by
  have hmod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt (by omega)
  by_cases h : s.toNat ≤ i ∧ i < s.toNat + 8
  · simp [h, hmod, show i < 64 by omega, show ¬(i < s.toNat) by omega,
      show i - s.toNat < 8 by omega]
  · simp only [h, ↓reduceIte]
    by_cases h1 : i < s.toNat
    · simp [hmod, h1]
    · by_cases h2 : i < 64
      · simp [hmod, h1, h2, BitVec.getLsbD_of_ge b.toBitVec (i - s.toNat) (by omega)]
      · simp [h2]

private theorem u8_u32_bit (b : UInt8) (i : Nat) :
    b.toUInt32.toBitVec.getLsbD i = if i < 8 then b.toBitVec.getLsbD i else false := by
  simpa using u8_shl32_bit b 0 (by decide) i

private theorem u8_u64_bit (b : UInt8) (i : Nat) :
    b.toUInt64.toBitVec.getLsbD i = if i < 8 then b.toBitVec.getLsbD i else false := by
  simpa using u8_shl64_bit b 0 (by decide) i

private theorem u32Byte_bit (w s : UInt32) (hs : s.toNat + 8 ≤ 32) {i : Nat} (hi : i < 8) :
    (Impl.u32Byte w s).toBitVec.getLsbD i = w.toBitVec.getLsbD (s.toNat + i) := by
  have hmod : s.toNat % 32 = s.toNat := Nat.mod_eq_of_lt (by omega)
  simp [Impl.u32Byte, hmod, hi]

private theorem u64Byte_bit (w s : UInt64) (hs : s.toNat + 8 ≤ 64) {i : Nat} (hi : i < 8) :
    (Impl.u64Byte w s).toBitVec.getLsbD i = w.toBitVec.getLsbD (s.toNat + i) := by
  have hmod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt (by omega)
  simp [Impl.u64Byte, hmod, hi]

private theorem u32_of_bytes (w : UInt32) :
    ((Impl.u32Byte w 24).toUInt32 <<< 24) |||
    ((Impl.u32Byte w 16).toUInt32 <<< 16) |||
    ((Impl.u32Byte w 8).toUInt32 <<< 8) |||
    (Impl.u32Byte w 0).toUInt32 = w := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or,
    u8_shl32_bit _ 24 (by decide), u8_shl32_bit _ 16 (by decide),
    u8_shl32_bit _ 8 (by decide), u8_u32_bit]
  have hs : i / 8 < 4 := by omega
  have h24 : (24 : UInt32).toNat = 24 := rfl
  have h16 : (16 : UInt32).toNat = 16 := rfl
  have h8 : (8 : UInt32).toNat = 8 := rfl
  have h0 : (0 : UInt32).toNat = 0 := rfl
  match hq : i / 8, hs with
  | 0, _ =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    simpa [h0] using u32Byte_bit w 0 (by decide) (by omega : i < 8)
  | 1, _ =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega)]
    simpa [h8, show 8 + (i - 8) = i by omega] using
      u32Byte_bit w 8 (by decide) (by omega : i - 8 < 8)
  | 2, _ =>
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simpa [h16, show 16 + (i - 16) = i by omega] using
      u32Byte_bit w 16 (by decide) (by omega : i - 16 < 8)
  | 3, _ =>
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simpa [h24, show 24 + (i - 24) = i by omega] using
      u32Byte_bit w 24 (by decide) (by omega : i - 24 < 8)

private theorem u64_of_bytes (w : UInt64) :
    ((Impl.u64Byte w 56).toUInt64 <<< 56) |||
    ((Impl.u64Byte w 48).toUInt64 <<< 48) |||
    ((Impl.u64Byte w 40).toUInt64 <<< 40) |||
    ((Impl.u64Byte w 32).toUInt64 <<< 32) |||
    ((Impl.u64Byte w 24).toUInt64 <<< 24) |||
    ((Impl.u64Byte w 16).toUInt64 <<< 16) |||
    ((Impl.u64Byte w 8).toUInt64 <<< 8) |||
    (Impl.u64Byte w 0).toUInt64 = w := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or,
    u8_shl64_bit _ 56 (by decide), u8_shl64_bit _ 48 (by decide),
    u8_shl64_bit _ 40 (by decide), u8_shl64_bit _ 32 (by decide),
    u8_shl64_bit _ 24 (by decide), u8_shl64_bit _ 16 (by decide),
    u8_shl64_bit _ 8 (by decide), u8_u64_bit]
  have hs : i / 8 < 8 := by omega
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have h48 : (48 : UInt64).toNat = 48 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  match hq : i / 8, hs with
  | 0, _ =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
    simpa [h0] using u64Byte_bit w 0 (by decide) (by omega : i < 8)
  | 1, _ =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega)]
    simpa [h8, show 8 + (i - 8) = i by omega] using
      u64Byte_bit w 8 (by decide) (by omega : i - 8 < 8)
  | 2, _ =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simpa [h16, show 16 + (i - 16) = i by omega] using
      u64Byte_bit w 16 (by decide) (by omega : i - 16 < 8)
  | 3, _ =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simpa [h24, show 24 + (i - 24) = i by omega] using
      u64Byte_bit w 24 (by decide) (by omega : i - 24 < 8)
  | 4, _ =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simpa [h32, show 32 + (i - 32) = i by omega] using
      u64Byte_bit w 32 (by decide) (by omega : i - 32 < 8)
  | 5, _ =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simpa [h40, show 40 + (i - 40) = i by omega] using
      u64Byte_bit w 40 (by decide) (by omega : i - 40 < 8)
  | 6, _ =>
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simpa [h48, show 48 + (i - 48) = i by omega] using
      u64Byte_bit w 48 (by decide) (by omega : i - 48 < 8)
  | 7, _ =>
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simpa [h56, show 56 + (i - 56) = i by omega] using
      u64Byte_bit w 56 (by decide) (by omega : i - 56 < 8)

private theorem u32Byte_readU32 (b0 b1 b2 b3 : UInt8) :
    let w := (b0.toUInt32 <<< 24) ||| (b1.toUInt32 <<< 16) ||| (b2.toUInt32 <<< 8) ||| b3.toUInt32
    Impl.u32Byte w 24 = b0 ∧ Impl.u32Byte w 16 = b1 ∧
      Impl.u32Byte w 8 = b2 ∧ Impl.u32Byte w 0 = b3 := by
  have h24 : (24 : UInt32).toNat = 24 := rfl
  have h16 : (16 : UInt32).toNat = 16 := rfl
  have h8 : (8 : UInt32).toNat = 8 := rfl
  have h0 : (0 : UInt32).toNat = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [u32Byte_bit _ _ (by decide) hi]
    simp only [UInt32.toBitVec_or, BitVec.getLsbD_or,
      u8_shl32_bit _ 24 (by decide), u8_shl32_bit _ 16 (by decide),
      u8_shl32_bit _ 8 (by decide), u8_u32_bit, h24, h16, h8, h0])
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simp [Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simp [Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega)]
    simp [Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    simp

private theorem u64Byte_readU64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let w :=
      (b0.toUInt64 <<< 56) ||| (b1.toUInt64 <<< 48) |||
      (b2.toUInt64 <<< 40) ||| (b3.toUInt64 <<< 32) |||
      (b4.toUInt64 <<< 24) ||| (b5.toUInt64 <<< 16) |||
      (b6.toUInt64 <<< 8) ||| b7.toUInt64
    Impl.u64Byte w 56 = b0 ∧ Impl.u64Byte w 48 = b1 ∧
      Impl.u64Byte w 40 = b2 ∧ Impl.u64Byte w 32 = b3 ∧
      Impl.u64Byte w 24 = b4 ∧ Impl.u64Byte w 16 = b5 ∧
      Impl.u64Byte w 8 = b6 ∧ Impl.u64Byte w 0 = b7 := by
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have h48 : (48 : UInt64).toNat = 48 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [u64Byte_bit _ _ (by decide) hi]
    simp only [UInt64.toBitVec_or, BitVec.getLsbD_or,
      u8_shl64_bit _ 56 (by decide), u8_shl64_bit _ 48 (by decide),
      u8_shl64_bit _ 40 (by decide), u8_shl64_bit _ 32 (by decide),
      u8_shl64_bit _ 24 (by decide), u8_shl64_bit _ 16 (by decide),
      u8_shl64_bit _ 8 (by decide), u8_u64_bit, h56, h48, h40, h32, h24, h16, h8, h0])
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simp [Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simp [Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simp [Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simp [Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simp [Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simp [Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega)]
    simp [Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
    simp

private theorem u64_of_halves (w : UInt64) :
    ((w >>> 32).toUInt32.toUInt64 <<< 32) ||| w.toUInt32.toUInt64 = w := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_setWidth, UInt64.toBitVec_ofNat]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]

private theorem halves_of_u64 (hi lo : UInt32) :
    let w := (hi.toUInt64 <<< 32) ||| lo.toUInt64
    (w >>> 32).toUInt32 = hi ∧ w.toUInt32 = lo := by
  refine ⟨?_, ?_⟩
  · apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hii
    simp [hii, show ¬(32 + i < 32) by omega, show 32 + i - 32 = i by omega,
      show 32 + i < 64 by omega]
  · apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hii
    simp [hii]

theorem fromBytes_toBytes (d : Digest) : Digest.fromBytes d.alg d.toBytes = some d := by
  cases d with
  | sha256 h0 h1 h2 h3 h4 h5 h6 h7 =>
    change some (Digest.sha256 _ _ _ _ _ _ _ _) = _
    congr 1; congr 1 <;> exact u32_of_bytes _
  | sha512 h0 h1 h2 h3 h4 h5 h6 h7 =>
    change some (Digest.sha512 _ _ _ _ _ _ _ _) = _
    congr 1; congr 1 <;> exact u64_of_bytes _

theorem fromBytes_eq_none_iff (alg : HashAlg) (bs : ByteArray) :
    Digest.fromBytes alg bs = none ↔ bs.size ≠ alg.digestSize := by
  cases alg <;> simp [Digest.fromBytes, Impl.fromBytes, HashAlg.digestSize]

private theorem byteArray_toList_ofFn (bs : ByteArray) (n : Nat) (h : bs.size = n) :
    bs.data.toList = List.ofFn (fun i : Fin n => Impl.byteAt bs i.val) := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi1 _
    have hlt : i < bs.size := hi1
    simp only [List.getElem_ofFn]
    rw [byteAt_eq_getElem _ _ hlt]
    rfl

private theorem list_cons4_eq {α : Type} {a0 a1 a2 a3 b0 b1 b2 b3 : α} {r1 r2 : List α}
    (h : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3) (hr : r1 = r2) :
    a0 :: a1 :: a2 :: a3 :: r1 = b0 :: b1 :: b2 :: b3 :: r2 := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩; rw [hr]

private theorem list_cons8_eq {α : Type}
    {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : α} {r1 r2 : List α}
    (h : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7)
    (hr : r1 = r2) :
    a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r1 =
      b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r2 := by
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [hr]

theorem toBytes_fromBytes (alg : HashAlg) (bs : ByteArray) (d : Digest)
    (h : Digest.fromBytes alg bs = some d) : d.alg = alg ∧ d.toBytes = bs := by
  cases alg with
  | sha256 =>
    simp only [Digest.fromBytes, Impl.fromBytes] at h
    split at h
    · rename_i hsz
      have hsize : bs.size = 32 := eq_of_beq hsz
      injection h with hd; subst hd
      refine ⟨rfl, ByteArray.ext (Array.toList_inj.mp ?_)⟩
      rw [byteArray_toList_ofFn bs 32 hsize]
      have mk := fun off => u32Byte_readU32
        (Impl.byteAt bs off) (Impl.byteAt bs (off + 1))
        (Impl.byteAt bs (off + 2)) (Impl.byteAt bs (off + 3))
      exact list_cons4_eq (mk 0) (list_cons4_eq (mk 4) (list_cons4_eq (mk 8)
        (list_cons4_eq (mk 12) (list_cons4_eq (mk 16) (list_cons4_eq (mk 20)
        (list_cons4_eq (mk 24) (list_cons4_eq (mk 28) rfl)))))))
    · cases h
  | sha512 =>
    simp only [Digest.fromBytes, Impl.fromBytes] at h
    split at h
    · rename_i hsz
      have hsize : bs.size = 64 := eq_of_beq hsz
      injection h with hd; subst hd
      refine ⟨rfl, ByteArray.ext (Array.toList_inj.mp ?_)⟩
      rw [byteArray_toList_ofFn bs 64 hsize]
      have mk := fun off => u64Byte_readU64
        (Impl.byteAt bs off) (Impl.byteAt bs (off + 1))
        (Impl.byteAt bs (off + 2)) (Impl.byteAt bs (off + 3))
        (Impl.byteAt bs (off + 4)) (Impl.byteAt bs (off + 5))
        (Impl.byteAt bs (off + 6)) (Impl.byteAt bs (off + 7))
      exact list_cons8_eq (mk 0) (list_cons8_eq (mk 8) (list_cons8_eq (mk 16)
        (list_cons8_eq (mk 24) (list_cons8_eq (mk 32) (list_cons8_eq (mk 40)
        (list_cons8_eq (mk 48) (list_cons8_eq (mk 56) rfl)))))))
    · cases h

private theorem nibble_lt_16 (x : UInt8) : (x &&& 0x0f).toNat < 16 := by
  have h : x.toNat &&& 15 ≤ 15 := Nat.and_le_right
  have heq : (x &&& 0x0f).toNat = x.toNat &&& 15 := rfl
  omega

private theorem hexDigit_mask (n : UInt8) : Impl.hexDigit (n &&& 0x0f) = Impl.hexDigit n := by
  unfold Impl.hexDigit
  have : (n &&& 0x0f) &&& 0x0f = n &&& 0x0f := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _; simp
  rw [this]

private theorem hexDigit_val_lt_128 (n : UInt8) : (Impl.hexDigit n).val.toNat < 128 := by
  have hdec : ∀ k : Fin 16, (Impl.hexDigit (UInt8.ofNat k.val)).val.toNat < 128 := by decide
  rw [← hexDigit_mask n]
  simpa [UInt8.ofNat_toNat] using hdec ⟨(n &&& 0x0f).toNat, nibble_lt_16 n⟩

private theorem hexDigit_toLower (n : UInt8) : (Impl.hexDigit n).toLower = Impl.hexDigit n := by
  have hdec : ∀ k : Fin 16,
      (Impl.hexDigit (UInt8.ofNat k.val)).toLower = Impl.hexDigit (UInt8.ofNat k.val) := by
    decide
  rw [← hexDigit_mask n]
  simpa [UInt8.ofNat_toNat] using hdec ⟨(n &&& 0x0f).toNat, nibble_lt_16 n⟩

private theorem toByteArray_data_toList (s : String) :
    s.toByteArray.data.toList = s.toList.flatMap String.utf8EncodeChar := by
  have h : (String.ofList s.toList).toByteArray.data.toList =
      s.toList.flatMap String.utf8EncodeChar := by
    rw [String.toByteArray_ofList, List.utf8Encode_eq_toByteArray, List.toList_data_toByteArray]
  simpa [String.ofList_toList] using h

private theorem utf8EncodeChar_ascii (c : Char) (h : c.val.toNat < 128) :
    String.utf8EncodeChar c = [c.val.toUInt8] := by
  apply String.utf8EncodeChar_eq_singleton
  rw [Char.utf8Size_eq_one_iff]
  show c.val.toNat ≤ (127 : UInt32).toNat
  have h127 : (127 : UInt32).toNat = 127 := rfl
  omega

private theorem flatMap_utf8EncodeChar_of_ascii (l : List Char)
    (h : ∀ c ∈ l, c.val.toNat < 128) :
    l.flatMap String.utf8EncodeChar = l.map (fun c => c.val.toUInt8) := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    simp [List.flatMap_cons, utf8EncodeChar_ascii c (h c (by simp)),
      ih (fun x hx => h x (by simp [hx]))]

private theorem flatMap_utf8EncodeChar_all_lt_128 (l : List Char)
    (h : ∀ b ∈ l.flatMap String.utf8EncodeChar, b.toNat < 128) :
    l.flatMap String.utf8EncodeChar = l.map (fun c => c.val.toUInt8) ∧
      ∀ c ∈ l, c.val.toNat < 128 := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    have hc : ∀ b ∈ String.utf8EncodeChar c, b.toNat < 128 := fun b hb =>
      h b (List.mem_append_left _ hb)
    have hcv : c.val.toNat < 128 := by
      by_cases h1 : c.toNat ≤ 127
      · exact Nat.lt_succ_of_le h1
      · exfalso
        by_cases h2 : c.toNat ≤ 2047
        · have heq : String.utf8EncodeChar c =
              [UInt8.ofNat (c.toNat / 64 % 32 + 192),
                UInt8.ofNat (c.toNat % 64 + 128)] := by
            simp [String.utf8EncodeChar, h1, h2]
          have hb := hc _ (by rw [heq]; exact List.mem_cons_self)
          have hm : (UInt8.ofNat (c.toNat / 64 % 32 + 192)).toNat =
              (c.toNat / 64 % 32 + 192) % 256 := rfl
          omega
        · by_cases h3 : c.toNat ≤ 65535
          · have heq : String.utf8EncodeChar c =
                [UInt8.ofNat (c.toNat / 4096 % 16 + 224),
                  UInt8.ofNat (c.toNat / 64 % 64 + 128),
                  UInt8.ofNat (c.toNat % 64 + 128)] := by
              simp [String.utf8EncodeChar, h1, h2, h3]
            have hb := hc _ (by rw [heq]; exact List.mem_cons_self)
            have hm : (UInt8.ofNat (c.toNat / 4096 % 16 + 224)).toNat =
                (c.toNat / 4096 % 16 + 224) % 256 := rfl
            omega
          · have heq : String.utf8EncodeChar c =
                [UInt8.ofNat (c.toNat / 262144 % 8 + 240),
                  UInt8.ofNat (c.toNat / 4096 % 64 + 128),
                  UInt8.ofNat (c.toNat / 64 % 64 + 128),
                  UInt8.ofNat (c.toNat % 64 + 128)] := by
              simp [String.utf8EncodeChar, h1, h2, h3]
            have hb := hc _ (by rw [heq]; exact List.mem_cons_self)
            have hm : (UInt8.ofNat (c.toNat / 262144 % 8 + 240)).toNat =
                (c.toNat / 262144 % 8 + 240) % 256 := rfl
            omega
    have hcs := ih (fun b hb => h b (List.mem_append_right _ hb))
    refine ⟨?_, ?_⟩
    · simp [List.flatMap_cons, utf8EncodeChar_ascii c hcv, hcs.1]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hcv
      · exact hcs.2 x hmem

private theorem toHex_all_ascii (d : Digest) :
    ∀ c ∈ d.toHex.toList, c.val.toNat < 128 := by
  have hu32 : ∀ (w : UInt32) (rest : List Char),
      (∀ c ∈ rest, c.val.toNat < 128) →
      ∀ c ∈ Impl.u32HexChars w rest, c.val.toNat < 128 := by
    intro w rest hr c hc
    simp only [Impl.u32HexChars, List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
    · exact hexDigit_val_lt_128 _
    · exact hexDigit_val_lt_128 _
    · exact hexDigit_val_lt_128 _
    · exact hexDigit_val_lt_128 _
    · exact hexDigit_val_lt_128 _
    · exact hexDigit_val_lt_128 _
    · exact hexDigit_val_lt_128 _
    · exact hexDigit_val_lt_128 _
    · exact hr c hrest
  have hu64 : ∀ (w : UInt64) (rest : List Char),
      (∀ c ∈ rest, c.val.toNat < 128) →
      ∀ c ∈ Impl.u64HexChars w rest, c.val.toNat < 128 := fun w rest hr =>
    hu32 _ _ (hu32 _ _ hr)
  cases d <;> simp only [Digest.toHex, Impl.toHex, String.toList_ofList]
  · repeat apply hu32
    simp
  · repeat apply hu64
    simp

theorem toHex_length (d : Digest) : d.toHex.length = d.alg.hexLength := by
  cases d <;>
    simp [Digest.toHex, Impl.toHex, Digest.alg, HashAlg.hexLength,
      Impl.u64HexChars, Impl.u32HexChars]

theorem toHex_utf8ByteSize (d : Digest) : d.toHex.utf8ByteSize = d.alg.hexLength := by
  rw [← String.size_toByteArray]
  have hlen : d.toHex.toByteArray.size = d.toHex.toByteArray.data.toList.length := rfl
  rw [hlen, toByteArray_data_toList, flatMap_utf8EncodeChar_of_ascii _ (toHex_all_ascii d),
    List.length_map, String.length_toList]
  exact toHex_length d

private theorem char_toLower_lt_128 {c : Char} (h : c.toLower.val.toNat < 128) :
    c.val.toNat < 128 := by
  unfold Char.toLower at h
  split at h
  · rename_i hlu
    have hle : c.val.toNat ≤ 'Z'.val.toNat := hlu.2
    have hz : 'Z'.val.toNat = 90 := rfl
    omega
  · exact h

private theorem hexDigit_val_range (n : UInt8) (hn : n.toNat < 16) :
    let v := (Impl.hexDigit n).val.toNat
    (n.toNat < 10 ∧ v = 48 + n.toNat) ∨ (10 ≤ n.toNat ∧ v = 87 + n.toNat) := by
  have hdec : ∀ k : Fin 16,
      let v := (Impl.hexDigit (UInt8.ofNat k.val)).val.toNat
      (k.val < 10 ∧ v = 48 + k.val) ∨ (10 ≤ k.val ∧ v = 87 + k.val) := by
    decide
  simpa [UInt8.ofNat_toNat] using hdec ⟨n.toNat, hn⟩

private theorem char_ofNat_toLower_val {k : Nat} (hk : k < 128) :
    (Char.ofNat k).toLower.val.toNat =
      if 65 ≤ k ∧ k ≤ 90 then k + 32 else k := by
  have hvalid : k.isValidChar := Or.inl (by omega)
  have hval : (Char.ofNat k).val.toNat = k := by
    simp only [Char.ofNat, hvalid, ↓reduceDIte, Char.ofNatAux]; rfl
  unfold Char.toLower
  by_cases hlu : 65 ≤ k ∧ k ≤ 90
  · have hc : (Char.ofNat k).val ≥ 'A'.val ∧ (Char.ofNat k).val ≤ 'Z'.val := by
      have ha : 'A'.val.toNat = 65 := rfl
      have hz : 'Z'.val.toNat = 90 := rfl
      exact ⟨show 'A'.val.toNat ≤ (Char.ofNat k).val.toNat by omega,
             show (Char.ofNat k).val.toNat ≤ 'Z'.val.toNat by omega⟩
    simp only [hc, and_self, ↓reduceDIte, hlu, ↓reduceIte]
    have hd : ('a'.val - 'A'.val).toNat = 32 := rfl
    have hadd : ((Char.ofNat k).val + ('a'.val - 'A'.val)).toNat =
        ((Char.ofNat k).val.toNat + ('a'.val - 'A'.val).toNat) % 2 ^ 32 := rfl
    rw [hadd, hval, hd]
    exact Nat.mod_eq_of_lt (by omega)
  · have hc : ¬((Char.ofNat k).val ≥ 'A'.val ∧ (Char.ofNat k).val ≤ 'Z'.val) := by
      rintro ⟨h1, h2⟩
      have ha : 'A'.val.toNat = 65 := rfl
      have hz : 'Z'.val.toNat = 90 := rfl
      have h1' : 'A'.val.toNat ≤ (Char.ofNat k).val.toNat := h1
      have h2' : (Char.ofNat k).val.toNat ≤ 'Z'.val.toNat := h2
      omega
    simp only [hc, ↓reduceDIte, hlu, ↓reduceIte, hval]

private theorem parseHexByte_eq_some_iff (b n : UInt8) :
    Impl.parseHexByte b = some n ↔
      b.toNat < 128 ∧ n.toNat < 16 ∧ (Char.ofNat b.toNat).toLower = Impl.hexDigit n := by
  have hle_iff : ∀ x y : UInt8, (x ≤ y) ↔ x.toNat ≤ y.toNat := fun _ _ => Iff.rfl
  unfold Impl.parseHexByte
  constructor
  · intro h
    by_cases h1 : 0x30 ≤ b && b ≤ 0x39
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h
      subst h
      have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h1
      have hlo : 48 ≤ b.toNat := (hle_iff 0x30 b).mp (of_decide_eq_true ha)
      have hhi : b.toNat ≤ 57 := (hle_iff b 0x39).mp (of_decide_eq_true hb)
      have hsub : (b - 0x30).toNat = b.toNat - 48 := by
        rw [UInt8.toNat_sub_of_le b 0x30 (of_decide_eq_true ha)]; rfl
      have hlt16 : (b - 0x30).toNat < 16 := by omega
      have hdig := hexDigit_val_range (b - 0x30) hlt16
      refine ⟨by omega, hlt16, Char.ext (UInt32.toNat_inj.mp ?_)⟩
      rw [char_ofNat_toLower_val (by omega)]
      rcases hdig with ⟨_, hv⟩ | ⟨_, hv⟩ <;>
        simp only [show ¬(65 ≤ b.toNat ∧ b.toNat ≤ 90) by omega, ↓reduceIte] <;>
        omega
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : 0x61 ≤ b && b ≤ 0x66
      · simp only [h2, ↓reduceIte, Option.some.injEq] at h
        subst h
        have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h2
        have hlo : 97 ≤ b.toNat := (hle_iff 0x61 b).mp (of_decide_eq_true ha)
        have hhi : b.toNat ≤ 102 := (hle_iff b 0x66).mp (of_decide_eq_true hb)
        have hsub : (b - 0x57).toNat = b.toNat - 87 := by
          rw [UInt8.toNat_sub_of_le b 0x57 (show 87 ≤ b.toNat by omega)]; rfl
        have hlt16 : (b - 0x57).toNat < 16 := by omega
        have hdig := hexDigit_val_range (b - 0x57) hlt16
        refine ⟨by omega, hlt16, Char.ext (UInt32.toNat_inj.mp ?_)⟩
        rw [char_ofNat_toLower_val (by omega)]
        rcases hdig with ⟨_, hv⟩ | ⟨_, hv⟩ <;>
          simp only [show ¬(65 ≤ b.toNat ∧ b.toNat ≤ 90) by omega, ↓reduceIte] <;>
          omega
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : 0x41 ≤ b && b ≤ 0x46
        · simp only [h3, ↓reduceIte, Option.some.injEq] at h
          subst h
          have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h3
          have hlo : 65 ≤ b.toNat := (hle_iff 0x41 b).mp (of_decide_eq_true ha)
          have hhi : b.toNat ≤ 70 := (hle_iff b 0x46).mp (of_decide_eq_true hb)
          have hsub : (b - 0x37).toNat = b.toNat - 55 := by
            rw [UInt8.toNat_sub_of_le b 0x37 (show 55 ≤ b.toNat by omega)]; rfl
          have hlt16 : (b - 0x37).toNat < 16 := by omega
          have hdig := hexDigit_val_range (b - 0x37) hlt16
          refine ⟨by omega, hlt16, Char.ext (UInt32.toNat_inj.mp ?_)⟩
          rw [char_ofNat_toLower_val (by omega)]
          rcases hdig with ⟨_, hv⟩ | ⟨_, hv⟩ <;>
            simp only [show 65 ≤ b.toNat ∧ b.toNat ≤ 90 by omega, and_self, ↓reduceIte] <;>
            omega
        · simp [h3] at h
  · rintro ⟨hlt, hn, heq⟩
    have hval : (Char.ofNat b.toNat).toLower.val.toNat = (Impl.hexDigit n).val.toNat :=
      congrArg (fun c : Char => c.val.toNat) heq
    rw [char_ofNat_toLower_val hlt] at hval
    have hdig := hexDigit_val_range n hn
    dsimp only at hdig
    by_cases hup : 65 ≤ b.toNat ∧ b.toNat ≤ 90
    · simp only [hup, and_self, ↓reduceIte] at hval
      rcases hdig with ⟨_, hv⟩ | ⟨_, hv⟩
      · omega
      · have h1 : (0x30 ≤ b && b ≤ 0x39) = false := by simp [hle_iff]; omega
        have h2 : (0x61 ≤ b && b ≤ 0x66) = false := by simp [hle_iff]; omega
        have h3 : (0x41 ≤ b && b ≤ 0x46) = true := by simp [hle_iff]; omega
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_sub_of_le b 0x37 (show 55 ≤ b.toNat by omega)]
        change b.toNat - 55 = n.toNat; omega
    · simp only [hup, ↓reduceIte] at hval
      rcases hdig with ⟨_, hv⟩ | ⟨_, hv⟩
      · have h1 : (0x30 ≤ b && b ≤ 0x39) = true := by simp [hle_iff]; omega
        simp only [h1, ↓reduceIte, Option.some.injEq]
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_sub_of_le b 0x30 (show 48 ≤ b.toNat by omega)]
        change b.toNat - 48 = n.toNat; omega
      · have h1 : (0x30 ≤ b && b ≤ 0x39) = false := by simp [hle_iff]; omega
        have h2 : (0x61 ≤ b && b ≤ 0x66) = true := by simp [hle_iff]; omega
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_sub_of_le b 0x57 (show 87 ≤ b.toNat by omega)]
        change b.toNat - 87 = n.toNat; omega

private theorem u8_lt16_bit {x : UInt8} (hx : x.toNat < 16) {k : Nat} (hk : 4 ≤ k) :
    x.toBitVec.getLsbD k = false := by
  rw [← BitVec.testBit_toNat]
  apply Nat.testBit_lt_two_pow
  have h1 : x.toBitVec.toNat = x.toNat := rfl
  have h2 : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  omega

private theorem nib_shl32_bit {x : UInt8} (hx : x.toNat < 16) (s : UInt32) (hs : s.toNat + 4 ≤ 32)
    (i : Nat) :
    (x.toUInt32 <<< s).toBitVec.getLsbD i =
      if s.toNat ≤ i ∧ i < s.toNat + 4 then x.toBitVec.getLsbD (i - s.toNat) else false := by
  have hmod : s.toNat % 32 = s.toNat := Nat.mod_eq_of_lt (by omega)
  by_cases h : s.toNat ≤ i ∧ i < s.toNat + 4
  · simp [h, hmod, show i < 32 by omega, show ¬(i < s.toNat) by omega,
      show i - s.toNat < 8 by omega]
  · simp only [h, ↓reduceIte]
    by_cases h1 : i < s.toNat
    · simp [hmod, h1]
    · by_cases h2 : i < 32
      · simp [hmod, h1, h2, u8_lt16_bit hx (by omega : 4 ≤ i - s.toNat)]
      · simp [h2]

private theorem nib_u32_bit {x : UInt8} (hx : x.toNat < 16) (i : Nat) :
    x.toUInt32.toBitVec.getLsbD i = if i < 4 then x.toBitVec.getLsbD i else false := by
  simpa using nib_shl32_bit hx 0 (by decide) i

private theorem u32Nib_bit_mask : ∀ i : Fin 4, (15#8)[i.val]'(by omega) = true := by
  decide

private theorem u32Nib_bit (w s : UInt32) (hs : s.toNat + 4 ≤ 32) {i : Nat} (hi : i < 4) :
    ((w >>> s).toUInt8 &&& 0x0f).toBitVec.getLsbD i = w.toBitVec.getLsbD (s.toNat + i) := by
  have hmod : s.toNat % 32 = s.toNat := Nat.mod_eq_of_lt (by omega)
  have hf : (15#8)[i]'(by omega) = true := u32Nib_bit_mask ⟨i, hi⟩
  simp [hmod, hf, show i < 8 by omega]

private theorem u32_of_nibbles (w : UInt32) :
    let n0 := (w >>> 28).toUInt8 &&& 0x0f
    let n1 := (w >>> 24).toUInt8 &&& 0x0f
    let n2 := (w >>> 20).toUInt8 &&& 0x0f
    let n3 := (w >>> 16).toUInt8 &&& 0x0f
    let n4 := (w >>> 12).toUInt8 &&& 0x0f
    let n5 := (w >>> 8).toUInt8 &&& 0x0f
    let n6 := (w >>> 4).toUInt8 &&& 0x0f
    let n7 := w.toUInt8 &&& 0x0f
    (n0.toUInt32 <<< 28) ||| (n1.toUInt32 <<< 24) |||
    (n2.toUInt32 <<< 20) ||| (n3.toUInt32 <<< 16) |||
    (n4.toUInt32 <<< 12) ||| (n5.toUInt32 <<< 8) |||
    (n6.toUInt32 <<< 4) ||| n7.toUInt32 = w := by
  have hz : w = w >>> 0 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _; simp
  have hzw : w.toUInt8 &&& (0x0f : UInt8) = (w >>> 0).toUInt8 &&& (0x0f : UInt8) :=
    congrArg (fun x : UInt32 => x.toUInt8 &&& (0x0f : UInt8)) hz
  dsimp only; rw [hzw]
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or,
    nib_shl32_bit (nibble_lt_16 _) 28 (by decide), nib_shl32_bit (nibble_lt_16 _) 24 (by decide),
    nib_shl32_bit (nibble_lt_16 _) 20 (by decide), nib_shl32_bit (nibble_lt_16 _) 16 (by decide),
    nib_shl32_bit (nibble_lt_16 _) 12 (by decide), nib_shl32_bit (nibble_lt_16 _) 8 (by decide),
    nib_shl32_bit (nibble_lt_16 _) 4 (by decide), nib_u32_bit (nibble_lt_16 _)]
  have hs : i / 4 < 8 := by omega
  have s28 : (28 : UInt32).toNat = 28 := rfl
  have s24 : (24 : UInt32).toNat = 24 := rfl
  have s20 : (20 : UInt32).toNat = 20 := rfl
  have s16 : (16 : UInt32).toNat = 16 := rfl
  have s12 : (12 : UInt32).toNat = 12 := rfl
  have s8 : (8 : UInt32).toNat = 8 := rfl
  have s4 : (4 : UInt32).toNat = 4 := rfl
  have s0 : (0 : UInt32).toNat = 0 := rfl
  match hq : i / 4, hs with
  | 0, _ =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
    simpa [s0] using u32Nib_bit w 0 (by decide) (by omega : i < 4)
  | 1, _ =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega)]
    simpa [s4, show 4 + (i - 4) = i by omega] using
      u32Nib_bit w 4 (by decide) (by omega : i - 4 < 4)
  | 2, _ =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simpa [s8, show 8 + (i - 8) = i by omega] using
      u32Nib_bit w 8 (by decide) (by omega : i - 8 < 4)
  | 3, _ =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simpa [s12, show 12 + (i - 12) = i by omega] using
      u32Nib_bit w 12 (by decide) (by omega : i - 12 < 4)
  | 4, _ =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simpa [s16, show 16 + (i - 16) = i by omega] using
      u32Nib_bit w 16 (by decide) (by omega : i - 16 < 4)
  | 5, _ =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simpa [s20, show 20 + (i - 20) = i by omega] using
      u32Nib_bit w 20 (by decide) (by omega : i - 20 < 4)
  | 6, _ =>
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simpa [s24, show 24 + (i - 24) = i by omega] using
      u32Nib_bit w 24 (by decide) (by omega : i - 24 < 4)
  | 7, _ =>
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simpa [s28, show 28 + (i - 28) = i by omega] using
      u32Nib_bit w 28 (by decide) (by omega : i - 28 < 4)

private theorem nibbles_of_u32 (n0 n1 n2 n3 n4 n5 n6 n7 : UInt8)
    (h0 : n0.toNat < 16) (h1 : n1.toNat < 16) (h2 : n2.toNat < 16) (h3 : n3.toNat < 16)
    (h4 : n4.toNat < 16) (h5 : n5.toNat < 16) (h6 : n6.toNat < 16) (h7 : n7.toNat < 16) :
    let w :=
      (n0.toUInt32 <<< 28) ||| (n1.toUInt32 <<< 24) |||
      (n2.toUInt32 <<< 20) ||| (n3.toUInt32 <<< 16) |||
      (n4.toUInt32 <<< 12) ||| (n5.toUInt32 <<< 8) |||
      (n6.toUInt32 <<< 4) ||| n7.toUInt32
    ((w >>> 28).toUInt8 &&& 0x0f = n0) ∧ ((w >>> 24).toUInt8 &&& 0x0f = n1) ∧
    ((w >>> 20).toUInt8 &&& 0x0f = n2) ∧ ((w >>> 16).toUInt8 &&& 0x0f = n3) ∧
    ((w >>> 12).toUInt8 &&& 0x0f = n4) ∧ ((w >>> 8).toUInt8 &&& 0x0f = n5) ∧
    ((w >>> 4).toUInt8 &&& 0x0f = n6) ∧ (w.toUInt8 &&& 0x0f = n7) := by
  have hz : ∀ x : UInt32, x.toUInt8 &&& (0x0f : UInt8) = (x >>> 0).toUInt8 &&& (0x0f : UInt8) :=
    fun x => congrArg (fun y : UInt32 => y.toUInt8 &&& (0x0f : UInt8)) (by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _; simp)
  have s28 : (28 : UInt32).toNat = 28 := rfl
  have s24 : (24 : UInt32).toNat = 24 := rfl
  have s20 : (20 : UInt32).toNat = 20 := rfl
  have s16 : (16 : UInt32).toNat = 16 := rfl
  have s12 : (12 : UInt32).toNat = 12 := rfl
  have s8 : (8 : UInt32).toNat = 8 := rfl
  have s4 : (4 : UInt32).toNat = 4 := rfl
  have s0 : (0 : UInt32).toNat = 0 := rfl
  dsimp only; rw [hz]
  have go : ∀ (s : UInt32) (hs : s.toNat + 4 ≤ 32) (t : UInt8) (ht : t.toNat < 16),
      (∀ i < 4,
        ((n0.toUInt32 <<< 28) ||| (n1.toUInt32 <<< 24) |||
         (n2.toUInt32 <<< 20) ||| (n3.toUInt32 <<< 16) |||
         (n4.toUInt32 <<< 12) ||| (n5.toUInt32 <<< 8) |||
         (n6.toUInt32 <<< 4) ||| n7.toUInt32).toBitVec.getLsbD (s.toNat + i) =
        t.toBitVec.getLsbD i) →
      ((((n0.toUInt32 <<< 28) ||| (n1.toUInt32 <<< 24) |||
         (n2.toUInt32 <<< 20) ||| (n3.toUInt32 <<< 16) |||
         (n4.toUInt32 <<< 12) ||| (n5.toUInt32 <<< 8) |||
         (n6.toUInt32 <<< 4) ||| n7.toUInt32) >>> s).toUInt8 &&& 0x0f) = t := by
    intro s hs t ht hbits
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
    by_cases hi4 : i < 4
    · rw [u32Nib_bit _ s hs hi4, hbits i hi4]
    · rw [u8_lt16_bit (nibble_lt_16 _) (by omega), u8_lt16_bit ht (by omega)]
  refine ⟨go 28 (by decide) n0 h0 ?_, go 24 (by decide) n1 h1 ?_,
          go 20 (by decide) n2 h2 ?_, go 16 (by decide) n3 h3 ?_,
          go 12 (by decide) n4 h4 ?_, go 8 (by decide) n5 h5 ?_,
          go 4 (by decide) n6 h6 ?_, go 0 (by decide) n7 h7 ?_⟩ <;> (
    intro i hi
    simp only [UInt32.toBitVec_or, BitVec.getLsbD_or,
      nib_shl32_bit h0 28 (by decide), nib_shl32_bit h1 24 (by decide),
      nib_shl32_bit h2 20 (by decide), nib_shl32_bit h3 16 (by decide),
      nib_shl32_bit h4 12 (by decide), nib_shl32_bit h5 8 (by decide),
      nib_shl32_bit h6 4 (by decide), nib_u32_bit h7, s28, s24, s20, s16, s12, s8, s4, s0])
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simp [Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simp [Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simp [Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simp [Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simp [Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    simp [Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega)]
    simp [Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
    simp

private def loweredSlice8 (bs : ByteArray) (off : Nat) : List Char :=
  [ (Char.ofNat (Impl.byteAt bs off).toNat).toLower,
    (Char.ofNat (Impl.byteAt bs (off + 1)).toNat).toLower,
    (Char.ofNat (Impl.byteAt bs (off + 2)).toNat).toLower,
    (Char.ofNat (Impl.byteAt bs (off + 3)).toNat).toLower,
    (Char.ofNat (Impl.byteAt bs (off + 4)).toNat).toLower,
    (Char.ofNat (Impl.byteAt bs (off + 5)).toNat).toLower,
    (Char.ofNat (Impl.byteAt bs (off + 6)).toNat).toLower,
    (Char.ofNat (Impl.byteAt bs (off + 7)).toNat).toLower ]

private theorem readHexU32_eq_some_iff (bs : ByteArray) (off : Nat) (w : UInt32) :
    Impl.readHexU32 bs off = some w ↔
      (∀ k < 8, (Impl.byteAt bs (off + k)).toNat < 128) ∧
      loweredSlice8 bs off = Impl.u32HexChars w [] := by
  constructor
  · intro h
    simp only [Impl.readHexU32, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    rcases h with ⟨n0, hn0, n1, hn1, n2, hn2, n3, hn3, n4, hn4, n5, hn5, n6, hn6, n7, hn7, rfl⟩
    have p0 := (parseHexByte_eq_some_iff _ _).mp hn0
    have p1 := (parseHexByte_eq_some_iff _ _).mp hn1
    have p2 := (parseHexByte_eq_some_iff _ _).mp hn2
    have p3 := (parseHexByte_eq_some_iff _ _).mp hn3
    have p4 := (parseHexByte_eq_some_iff _ _).mp hn4
    have p5 := (parseHexByte_eq_some_iff _ _).mp hn5
    have p6 := (parseHexByte_eq_some_iff _ _).mp hn6
    have p7 := (parseHexByte_eq_some_iff _ _).mp hn7
    have hnib := nibbles_of_u32 n0 n1 n2 n3 n4 n5 n6 n7
      p0.2.1 p1.2.1 p2.2.1 p3.2.1 p4.2.1 p5.2.1 p6.2.1 p7.2.1
    refine ⟨?_, ?_⟩
    · intro k hk
      match k, hk with
      | 0, _ => simpa using p0.1
      | 1, _ => exact p1.1
      | 2, _ => exact p2.1
      | 3, _ => exact p3.1
      | 4, _ => exact p4.1
      | 5, _ => exact p5.1
      | 6, _ => exact p6.1
      | 7, _ => exact p7.1
    · unfold loweredSlice8 Impl.u32HexChars
      simp only [List.cons.injEq, and_true]
      have hd : ∀ (x y : UInt8), x &&& 0x0f = y → Impl.hexDigit y = Impl.hexDigit x := fun x y h =>
        (congrArg Impl.hexDigit h).symm.trans (hexDigit_mask x)
      exact ⟨p0.2.2.trans (hd _ _ hnib.1), p1.2.2.trans (hd _ _ hnib.2.1),
        p2.2.2.trans (hd _ _ hnib.2.2.1), p3.2.2.trans (hd _ _ hnib.2.2.2.1),
        p4.2.2.trans (hd _ _ hnib.2.2.2.2.1), p5.2.2.trans (hd _ _ hnib.2.2.2.2.2.1),
        p6.2.2.trans (hd _ _ hnib.2.2.2.2.2.2.1), p7.2.2.trans (hd _ _ hnib.2.2.2.2.2.2.2)⟩
  · rintro ⟨hlt, hchars⟩
    simp only [loweredSlice8, Impl.u32HexChars, List.cons.injEq, and_true] at hchars
    rcases hchars with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
    have p0 := (parseHexByte_eq_some_iff (Impl.byteAt bs off) ((w >>> 28).toUInt8 &&& 0x0f)).mpr
      ⟨by simpa using hlt 0 (by omega), nibble_lt_16 _, by rw [hexDigit_mask]; exact c0⟩
    have p1 := (parseHexByte_eq_some_iff (Impl.byteAt bs (off + 1))
      ((w >>> 24).toUInt8 &&& 0x0f)).mpr
      ⟨hlt 1 (by omega), nibble_lt_16 _, by rw [hexDigit_mask]; exact c1⟩
    have p2 := (parseHexByte_eq_some_iff (Impl.byteAt bs (off + 2))
      ((w >>> 20).toUInt8 &&& 0x0f)).mpr
      ⟨hlt 2 (by omega), nibble_lt_16 _, by rw [hexDigit_mask]; exact c2⟩
    have p3 := (parseHexByte_eq_some_iff (Impl.byteAt bs (off + 3))
      ((w >>> 16).toUInt8 &&& 0x0f)).mpr
      ⟨hlt 3 (by omega), nibble_lt_16 _, by rw [hexDigit_mask]; exact c3⟩
    have p4 := (parseHexByte_eq_some_iff (Impl.byteAt bs (off + 4))
      ((w >>> 12).toUInt8 &&& 0x0f)).mpr
      ⟨hlt 4 (by omega), nibble_lt_16 _, by rw [hexDigit_mask]; exact c4⟩
    have p5 := (parseHexByte_eq_some_iff (Impl.byteAt bs (off + 5))
      ((w >>> 8).toUInt8 &&& 0x0f)).mpr
      ⟨hlt 5 (by omega), nibble_lt_16 _, by rw [hexDigit_mask]; exact c5⟩
    have p6 := (parseHexByte_eq_some_iff (Impl.byteAt bs (off + 6))
      ((w >>> 4).toUInt8 &&& 0x0f)).mpr
      ⟨hlt 6 (by omega), nibble_lt_16 _, by rw [hexDigit_mask]; exact c6⟩
    have p7 := (parseHexByte_eq_some_iff (Impl.byteAt bs (off + 7)) (w.toUInt8 &&& 0x0f)).mpr
      ⟨hlt 7 (by omega), nibble_lt_16 _, by rw [hexDigit_mask]; exact c7⟩
    simp only [Impl.readHexU32, bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
    exact ⟨_, p0, _, p1, _, p2, _, p3, _, p4, _, p5, _, p6, _, p7, u32_of_nibbles w⟩

private theorem u32HexChars_cons_eq (w : UInt32) (rest : List Char) :
    Impl.u32HexChars w rest = Impl.u32HexChars w [] ++ rest := rfl

private theorem u64HexChars_cons_eq (w : UInt64) (rest : List Char) :
    Impl.u64HexChars w rest = Impl.u64HexChars w [] ++ rest := rfl

private theorem toHex_sha256_toList (h0 h1 h2 h3 h4 h5 h6 h7 : UInt32) :
    (Digest.sha256 h0 h1 h2 h3 h4 h5 h6 h7).toHex.toList =
      Impl.u32HexChars h0 [] ++ Impl.u32HexChars h1 [] ++
      Impl.u32HexChars h2 [] ++ Impl.u32HexChars h3 [] ++
      Impl.u32HexChars h4 [] ++ Impl.u32HexChars h5 [] ++
      Impl.u32HexChars h6 [] ++ Impl.u32HexChars h7 [] := by
  have h : Impl.u32HexChars h0 (Impl.u32HexChars h1 (Impl.u32HexChars h2 (Impl.u32HexChars h3
      (Impl.u32HexChars h4 (Impl.u32HexChars h5 (Impl.u32HexChars h6 (Impl.u32HexChars h7 [])))))))
      = Impl.u32HexChars h0 [] ++ (Impl.u32HexChars h1 [] ++ (Impl.u32HexChars h2 [] ++
        (Impl.u32HexChars h3 [] ++ (Impl.u32HexChars h4 [] ++ (Impl.u32HexChars h5 [] ++
        (Impl.u32HexChars h6 [] ++ Impl.u32HexChars h7 [])))))) :=
    (u32HexChars_cons_eq h0 _).trans (congrArg (Impl.u32HexChars h0 [] ++ ·)
    ((u32HexChars_cons_eq h1 _).trans (congrArg (Impl.u32HexChars h1 [] ++ ·)
    ((u32HexChars_cons_eq h2 _).trans (congrArg (Impl.u32HexChars h2 [] ++ ·)
    ((u32HexChars_cons_eq h3 _).trans (congrArg (Impl.u32HexChars h3 [] ++ ·)
    ((u32HexChars_cons_eq h4 _).trans (congrArg (Impl.u32HexChars h4 [] ++ ·)
    ((u32HexChars_cons_eq h5 _).trans (congrArg (Impl.u32HexChars h5 [] ++ ·)
      (u32HexChars_cons_eq h6 _))))))))))))
  unfold Digest.toHex Impl.toHex
  rw [String.toList_ofList, h]
  simp only [List.append_assoc]

private theorem toHex_sha512_toList (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64) :
    (Digest.sha512 h0 h1 h2 h3 h4 h5 h6 h7).toHex.toList =
      Impl.u64HexChars h0 [] ++ Impl.u64HexChars h1 [] ++
      Impl.u64HexChars h2 [] ++ Impl.u64HexChars h3 [] ++
      Impl.u64HexChars h4 [] ++ Impl.u64HexChars h5 [] ++
      Impl.u64HexChars h6 [] ++ Impl.u64HexChars h7 [] := by
  have h : Impl.u64HexChars h0 (Impl.u64HexChars h1 (Impl.u64HexChars h2 (Impl.u64HexChars h3
      (Impl.u64HexChars h4 (Impl.u64HexChars h5 (Impl.u64HexChars h6 (Impl.u64HexChars h7 [])))))))
      = Impl.u64HexChars h0 [] ++ (Impl.u64HexChars h1 [] ++ (Impl.u64HexChars h2 [] ++
        (Impl.u64HexChars h3 [] ++ (Impl.u64HexChars h4 [] ++ (Impl.u64HexChars h5 [] ++
        (Impl.u64HexChars h6 [] ++ Impl.u64HexChars h7 [])))))) :=
    (u64HexChars_cons_eq h0 _).trans (congrArg (Impl.u64HexChars h0 [] ++ ·)
    ((u64HexChars_cons_eq h1 _).trans (congrArg (Impl.u64HexChars h1 [] ++ ·)
    ((u64HexChars_cons_eq h2 _).trans (congrArg (Impl.u64HexChars h2 [] ++ ·)
    ((u64HexChars_cons_eq h3 _).trans (congrArg (Impl.u64HexChars h3 [] ++ ·)
    ((u64HexChars_cons_eq h4 _).trans (congrArg (Impl.u64HexChars h4 [] ++ ·)
    ((u64HexChars_cons_eq h5 _).trans (congrArg (Impl.u64HexChars h5 [] ++ ·)
      (u64HexChars_cons_eq h6 _))))))))))))
  unfold Digest.toHex Impl.toHex
  rw [String.toList_ofList, h]
  simp only [List.append_assoc]

private theorem u64HexChars_nil (w : UInt64) :
    Impl.u64HexChars w [] =
      Impl.u32HexChars (w >>> 32).toUInt32 [] ++ Impl.u32HexChars w.toUInt32 [] := rfl

private theorem readHexU64_eq_some_iff (bs : ByteArray) (off : Nat) (w : UInt64) :
    Impl.readHexU64 bs off = some w ↔
      (∀ k < 16, (Impl.byteAt bs (off + k)).toNat < 128) ∧
      loweredSlice8 bs off ++ loweredSlice8 bs (off + 8) = Impl.u64HexChars w [] := by
  constructor
  · intro h
    simp only [Impl.readHexU64, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    rcases h with ⟨hi, hhi, lo, hlo, rfl⟩
    have p1 := (readHexU32_eq_some_iff bs off hi).mp hhi
    have p2 := (readHexU32_eq_some_iff bs (off + 8) lo).mp hlo
    have hh := halves_of_u64 hi lo
    refine ⟨?_, ?_⟩
    · intro k hk
      by_cases hk8 : k < 8
      · exact p1.1 k hk8
      · have := p2.1 (k - 8) (by omega)
        rwa [show off + 8 + (k - 8) = off + k by omega] at this
    · rw [u64HexChars_nil, hh.1, hh.2, p1.2, p2.2]
  · rintro ⟨hlt, hchars⟩
    rw [u64HexChars_nil] at hchars
    have ⟨heq1, heq2⟩ := List.append_inj hchars rfl
    have p1 := (readHexU32_eq_some_iff bs off (w >>> 32).toUInt32).mpr
      ⟨fun k hk => hlt k (by omega), heq1⟩
    have p2 := (readHexU32_eq_some_iff bs (off + 8) w.toUInt32).mpr
      ⟨fun k hk => by
        have := hlt (8 + k) (by omega)
        rwa [show off + (8 + k) = off + 8 + k by omega] at this, heq2⟩
    simp only [Impl.readHexU64, bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
    exact ⟨_, p1, _, p2, u64_of_halves w⟩

private theorem char_ofNat_toUInt8 (c : Char) (h : c.val.toNat < 128) :
    Char.ofNat c.val.toUInt8.toNat = c := by
  apply Char.ext
  apply UInt32.toNat_inj.mp
  have hv : c.val.toUInt8.toNat = c.val.toNat := by
    have : c.val.toUInt8.toNat = c.val.toNat % 256 := rfl
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  rw [hv]
  have hvalid : c.val.toNat.isValidChar := Or.inl (by omega)
  simp only [Char.ofNat, hvalid, ↓reduceDIte, Char.ofNatAux]
  rfl

private theorem list_toLower_eq_slice8 (s : String)
    (hascii : ∀ c ∈ s.toList, c.val.toNat < 128)
    (off : Nat) (hoff : off + 8 ≤ s.toList.length) :
    (s.toLower.toList.drop off).take 8 = loweredSlice8 s.toByteArray off := by
  have hbytes : s.toByteArray.data.toList = s.toList.map (fun c => c.val.toUInt8) := by
    rw [toByteArray_data_toList, flatMap_utf8EncodeChar_of_ascii _ hascii]
  have hsz : s.toByteArray.size = s.toList.length := by
    have : s.toByteArray.size = s.toByteArray.data.toList.length := rfl
    rw [this, hbytes, List.length_map]
  have hlow : s.toLower.toList = s.toList.map Char.toLower := by
    unfold String.toLower; exact String.toList_map
  have hitem : ∀ k (hk : k < 8),
      (Char.ofNat (Impl.byteAt s.toByteArray (off + k)).toNat).toLower =
        (s.toList[off + k]'(by omega)).toLower := by
    intro k hk
    have hlt : off + k < s.toByteArray.size := by omega
    rw [byteAt_eq_getElem _ _ hlt]
    have hget : s.toByteArray[off + k]'hlt = s.toByteArray.data.toList[off + k]'hlt := rfl
    rw [hget]
    simp only [hbytes, List.getElem_map]
    rw [char_ofNat_toUInt8 _ (hascii _ (List.getElem_mem _))]
  apply List.ext_getElem
  · simp [loweredSlice8, hlow]; omega
  · intro k _ hk2
    have hk8 : k < 8 := by simpa [loweredSlice8] using hk2
    simp only [hlow, List.getElem_take, List.getElem_drop, List.getElem_map]
    match k, hk8 with
    | 0, _ => simpa [loweredSlice8] using (hitem 0 (by omega)).symm
    | 1, _ => simpa [loweredSlice8] using (hitem 1 (by omega)).symm
    | 2, _ => simpa [loweredSlice8] using (hitem 2 (by omega)).symm
    | 3, _ => simpa [loweredSlice8] using (hitem 3 (by omega)).symm
    | 4, _ => simpa [loweredSlice8] using (hitem 4 (by omega)).symm
    | 5, _ => simpa [loweredSlice8] using (hitem 5 (by omega)).symm
    | 6, _ => simpa [loweredSlice8] using (hitem 6 (by omega)).symm
    | 7, _ => simpa [loweredSlice8] using (hitem 7 (by omega)).symm

private theorem list_take_add {α : Type} (l : List α) (k n : Nat) :
    l.take (k + n) = l.take k ++ (l.drop k).take n := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 _
    by_cases hik : i < k
    · rw [List.getElem_append_left (by simp at hi1 ⊢; omega)]; simp
    · rw [List.getElem_append_right (by simp at hi1 ⊢; omega)]
      simp only [List.getElem_take, List.getElem_drop, List.length_take]
      congr 1; simp at hi1; omega

private theorem list_eq_chunks8 {α : Type} (l : List α) (h : l.length = 64) :
    l = (l.drop 0).take 8 ++ (l.drop 8).take 8 ++ (l.drop 16).take 8 ++ (l.drop 24).take 8 ++
        (l.drop 32).take 8 ++ (l.drop 40).take 8 ++ (l.drop 48).take 8 ++ (l.drop 56).take 8 := by
  have h0 : l.take 64 = l := List.take_of_length_le (by omega)
  have h1 : l.take 64 = (l.drop 0).take 8 ++ (l.drop 8).take 8 ++ (l.drop 16).take 8 ++
      (l.drop 24).take 8 ++ (l.drop 32).take 8 ++ (l.drop 40).take 8 ++
      (l.drop 48).take 8 ++ (l.drop 56).take 8 := by
    rw [list_take_add l 56 8, list_take_add l 48 8, list_take_add l 40 8, list_take_add l 32 8,
      list_take_add l 24 8, list_take_add l 16 8, list_take_add l 8 8]
    rfl
  exact h0.symm.trans h1

private theorem list_eq_chunks16 {α : Type} (l : List α) (h : l.length = 128) :
    l = (l.drop 0).take 8 ++ (l.drop 8).take 8 ++ (l.drop 16).take 8 ++ (l.drop 24).take 8 ++
        (l.drop 32).take 8 ++ (l.drop 40).take 8 ++ (l.drop 48).take 8 ++ (l.drop 56).take 8 ++
        (l.drop 64).take 8 ++ (l.drop 72).take 8 ++ (l.drop 80).take 8 ++ (l.drop 88).take 8 ++
        (l.drop 96).take 8 ++ (l.drop 104).take 8 ++ (l.drop 112).take 8 ++
        (l.drop 120).take 8 := by
  have h0 : l.take 128 = l := List.take_of_length_le (by omega)
  have h1 : l.take 128 =
      (l.drop 0).take 8 ++ (l.drop 8).take 8 ++ (l.drop 16).take 8 ++ (l.drop 24).take 8 ++
      (l.drop 32).take 8 ++ (l.drop 40).take 8 ++ (l.drop 48).take 8 ++ (l.drop 56).take 8 ++
      (l.drop 64).take 8 ++ (l.drop 72).take 8 ++ (l.drop 80).take 8 ++ (l.drop 88).take 8 ++
      (l.drop 96).take 8 ++ (l.drop 104).take 8 ++ (l.drop 112).take 8 ++
      (l.drop 120).take 8 := by
    rw [list_take_add l 120 8, list_take_add l 112 8, list_take_add l 104 8,
      list_take_add l 96 8, list_take_add l 88 8, list_take_add l 80 8, list_take_add l 72 8,
      list_take_add l 64 8, list_take_add l 56 8, list_take_add l 48 8, list_take_add l 40 8,
      list_take_add l 32 8, list_take_add l 24 8, list_take_add l 16 8, list_take_add l 8 8]
    rfl
  exact h0.symm.trans h1

private theorem string_ascii_of_bytes_lt_128 (s : String)
    (h : ∀ k < s.toByteArray.size, (Impl.byteAt s.toByteArray k).toNat < 128) :
    (∀ c ∈ s.toList, c.val.toNat < 128) ∧ s.toList.length = s.toByteArray.size := by
  have hall : ∀ b ∈ s.toList.flatMap String.utf8EncodeChar, b.toNat < 128 := by
    intro b hb
    rw [← toByteArray_data_toList] at hb
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have hlt : k < s.toByteArray.size := hk
    have := h k hlt
    rwa [byteAt_eq_getElem _ _ hlt] at this
  have ⟨hmap, hascii⟩ := flatMap_utf8EncodeChar_all_lt_128 s.toList hall
  refine ⟨hascii, ?_⟩
  have : s.toByteArray.size = s.toByteArray.data.toList.length := rfl
  rw [this, toByteArray_data_toList, hmap, List.length_map]

private theorem append_inj8 {α : Type} {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : List α}
    (h : a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 =
         b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7)
    (l0 : a0.length = b0.length) (l1 : a1.length = b1.length)
    (l2 : a2.length = b2.length) (l3 : a3.length = b3.length)
    (l4 : a4.length = b4.length) (l5 : a5.length = b5.length)
    (l6 : a6.length = b6.length) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 := by
  have ⟨h1, e7⟩ := List.append_inj h (by simp [l0, l1, l2, l3, l4, l5, l6])
  have ⟨h2, e6⟩ := List.append_inj h1 (by simp [l0, l1, l2, l3, l4, l5])
  have ⟨h3, e5⟩ := List.append_inj h2 (by simp [l0, l1, l2, l3, l4])
  have ⟨h4, e4⟩ := List.append_inj h3 (by simp [l0, l1, l2, l3])
  have ⟨h5, e3⟩ := List.append_inj h4 (by simp [l0, l1, l2])
  have ⟨h6, e2⟩ := List.append_inj h5 (by simp [l0, l1])
  have ⟨e0, e1⟩ := List.append_inj h6 l0
  exact ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩

private theorem append_pairs8 {α : Type}
    (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : List α) :
    a0 ++ b0 ++ a1 ++ b1 ++ a2 ++ b2 ++ a3 ++ b3 ++
      a4 ++ b4 ++ a5 ++ b5 ++ a6 ++ b6 ++ a7 ++ b7 =
    (a0 ++ b0) ++ (a1 ++ b1) ++ (a2 ++ b2) ++ (a3 ++ b3) ++
      (a4 ++ b4) ++ (a5 ++ b5) ++ (a6 ++ b6) ++ (a7 ++ b7) := by
  simp only [List.append_assoc]

private theorem len_loweredSlice8 (bs : ByteArray) (off : Nat) :
    (loweredSlice8 bs off).length = 8 := rfl

private theorem len_u32HexChars (w : UInt32) : (Impl.u32HexChars w []).length = 8 := rfl

private theorem len_u64HexChars (w : UInt64) : (Impl.u64HexChars w []).length = 16 := rfl

private theorem len_slice16_eq (bs : ByteArray) (off : Nat) (w : UInt64) :
    (loweredSlice8 bs off ++ loweredSlice8 bs (off + 8)).length =
      (Impl.u64HexChars w []).length := by
  rw [List.length_append, len_loweredSlice8, len_loweredSlice8, len_u64HexChars]

private theorem len_slice8_eq (bs : ByteArray) (off : Nat) (w : UInt32) :
    (loweredSlice8 bs off).length = (Impl.u32HexChars w []).length := by
  rw [len_loweredSlice8, len_u32HexChars]

private theorem fromHex_sha256_of_words (s : String) (h0 h1 h2 h3 h4 h5 h6 h7 : UInt32)
    (hutf8 : s.utf8ByteSize = 64)
    (r0 : Impl.readHexU32 s.toByteArray 0 = some h0)
    (r1 : Impl.readHexU32 s.toByteArray 8 = some h1)
    (r2 : Impl.readHexU32 s.toByteArray 16 = some h2)
    (r3 : Impl.readHexU32 s.toByteArray 24 = some h3)
    (r4 : Impl.readHexU32 s.toByteArray 32 = some h4)
    (r5 : Impl.readHexU32 s.toByteArray 40 = some h5)
    (r6 : Impl.readHexU32 s.toByteArray 48 = some h6)
    (r7 : Impl.readHexU32 s.toByteArray 56 = some h7) :
    Digest.fromHex .sha256 s = some (.sha256 h0 h1 h2 h3 h4 h5 h6 h7) := by
  unfold Digest.fromHex Impl.fromHex
  have hne : (s.utf8ByteSize != HashAlg.sha256.hexLength) = false := by
    simp [HashAlg.hexLength, hutf8]
  rw [hne]
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
  exact ⟨h0, r0, h1, r1, h2, r2, h3, r3, h4, r4, h5, r5, h6, r6, h7, r7, rfl⟩

private theorem fromHex_sha512_of_words (s : String) (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64)
    (hutf8 : s.utf8ByteSize = 128)
    (r0 : Impl.readHexU64 s.toByteArray 0 = some h0)
    (r1 : Impl.readHexU64 s.toByteArray 16 = some h1)
    (r2 : Impl.readHexU64 s.toByteArray 32 = some h2)
    (r3 : Impl.readHexU64 s.toByteArray 48 = some h3)
    (r4 : Impl.readHexU64 s.toByteArray 64 = some h4)
    (r5 : Impl.readHexU64 s.toByteArray 80 = some h5)
    (r6 : Impl.readHexU64 s.toByteArray 96 = some h6)
    (r7 : Impl.readHexU64 s.toByteArray 112 = some h7) :
    Digest.fromHex .sha512 s = some (.sha512 h0 h1 h2 h3 h4 h5 h6 h7) := by
  unfold Digest.fromHex Impl.fromHex
  have hne : (s.utf8ByteSize != HashAlg.sha512.hexLength) = false := by
    simp [HashAlg.hexLength, hutf8]
  rw [hne]
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
  exact ⟨h0, r0, h1, r1, h2, r2, h3, r3, h4, r4, h5, r5, h6, r6, h7, r7, rfl⟩

theorem fromHex_eq_some_iff (alg : HashAlg) (s : String) (d : Digest) :
    Digest.fromHex alg s = some d ↔ d.alg = alg ∧ s.toLower = d.toHex := by
  constructor
  · intro h
    simp only [Digest.fromHex, Impl.fromHex] at h
    split at h
    · cases h
    · rename_i hne
      have hsz : s.toByteArray.size = alg.hexLength := by
        rw [String.size_toByteArray]
        cases hb : (s.utf8ByteSize == alg.hexLength)
        · exfalso; exact hne (by simp [bne, hb])
        · exact eq_of_beq hb
      cases alg with
      | sha256 =>
        simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        rcases h with ⟨h0, r0, h1, r1, h2, r2, h3, r3, h4, r4, h5, r5, h6, r6, h7, r7, rfl⟩
        have p0 := (readHexU32_eq_some_iff _ 0 _).mp r0
        have p1 := (readHexU32_eq_some_iff _ 8 _).mp r1
        have p2 := (readHexU32_eq_some_iff _ 16 _).mp r2
        have p3 := (readHexU32_eq_some_iff _ 24 _).mp r3
        have p4 := (readHexU32_eq_some_iff _ 32 _).mp r4
        have p5 := (readHexU32_eq_some_iff _ 40 _).mp r5
        have p6 := (readHexU32_eq_some_iff _ 48 _).mp r6
        have p7 := (readHexU32_eq_some_iff _ 56 _).mp r7
        have hlt : ∀ k < s.toByteArray.size, (Impl.byteAt s.toByteArray k).toNat < 128 := by
          intro k hk; rw [hsz] at hk; change k < 64 at hk
          have hq : k / 8 < 8 := by omega
          match hm : k / 8, hq with
          | 0, _ => simpa [show 0 + k = k by omega] using p0.1 k (by omega)
          | 1, _ => simpa [show 8 + (k - 8) = k by omega] using p1.1 (k - 8) (by omega)
          | 2, _ => simpa [show 16 + (k - 16) = k by omega] using p2.1 (k - 16) (by omega)
          | 3, _ => simpa [show 24 + (k - 24) = k by omega] using p3.1 (k - 24) (by omega)
          | 4, _ => simpa [show 32 + (k - 32) = k by omega] using p4.1 (k - 32) (by omega)
          | 5, _ => simpa [show 40 + (k - 40) = k by omega] using p5.1 (k - 40) (by omega)
          | 6, _ => simpa [show 48 + (k - 48) = k by omega] using p6.1 (k - 48) (by omega)
          | 7, _ => simpa [show 56 + (k - 56) = k by omega] using p7.1 (k - 56) (by omega)
        have ⟨hascii, hslen⟩ := string_ascii_of_bytes_lt_128 s hlt
        have hslen64 : s.toList.length = 64 := by rw [hslen, hsz]; rfl
        have hlowlen : s.toLower.toList.length = 64 := by
          unfold String.toLower; rw [String.toList_map, List.length_map, hslen64]
        refine ⟨rfl, String.ext_iff.mpr ((list_eq_chunks8 s.toLower.toList hlowlen).trans ?_)⟩
        rw [list_toLower_eq_slice8 s hascii 0 (by omega),
          list_toLower_eq_slice8 s hascii 8 (by omega),
          list_toLower_eq_slice8 s hascii 16 (by omega),
          list_toLower_eq_slice8 s hascii 24 (by omega),
          list_toLower_eq_slice8 s hascii 32 (by omega),
          list_toLower_eq_slice8 s hascii 40 (by omega),
          list_toLower_eq_slice8 s hascii 48 (by omega),
          list_toLower_eq_slice8 s hascii 56 (by omega),
          p0.2, p1.2, p2.2, p3.2, p4.2, p5.2, p6.2, p7.2]
        rw [toHex_sha256_toList]
      | sha512 =>
        simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        rcases h with ⟨h0, r0, h1, r1, h2, r2, h3, r3, h4, r4, h5, r5, h6, r6, h7, r7, rfl⟩
        have p0 := (readHexU64_eq_some_iff _ 0 _).mp r0
        have p1 := (readHexU64_eq_some_iff _ 16 _).mp r1
        have p2 := (readHexU64_eq_some_iff _ 32 _).mp r2
        have p3 := (readHexU64_eq_some_iff _ 48 _).mp r3
        have p4 := (readHexU64_eq_some_iff _ 64 _).mp r4
        have p5 := (readHexU64_eq_some_iff _ 80 _).mp r5
        have p6 := (readHexU64_eq_some_iff _ 96 _).mp r6
        have p7 := (readHexU64_eq_some_iff _ 112 _).mp r7
        have hlt : ∀ k < s.toByteArray.size, (Impl.byteAt s.toByteArray k).toNat < 128 := by
          intro k hk; rw [hsz] at hk; change k < 128 at hk
          have hq : k / 16 < 8 := by omega
          match hm : k / 16, hq with
          | 0, _ => simpa [show 0 + k = k by omega] using p0.1 k (by omega)
          | 1, _ => simpa [show 16 + (k - 16) = k by omega] using p1.1 (k - 16) (by omega)
          | 2, _ => simpa [show 32 + (k - 32) = k by omega] using p2.1 (k - 32) (by omega)
          | 3, _ => simpa [show 48 + (k - 48) = k by omega] using p3.1 (k - 48) (by omega)
          | 4, _ => simpa [show 64 + (k - 64) = k by omega] using p4.1 (k - 64) (by omega)
          | 5, _ => simpa [show 80 + (k - 80) = k by omega] using p5.1 (k - 80) (by omega)
          | 6, _ => simpa [show 96 + (k - 96) = k by omega] using p6.1 (k - 96) (by omega)
          | 7, _ => simpa [show 112 + (k - 112) = k by omega] using p7.1 (k - 112) (by omega)
        have ⟨hascii, hslen⟩ := string_ascii_of_bytes_lt_128 s hlt
        have hslen128 : s.toList.length = 128 := by rw [hslen, hsz]; rfl
        have hlowlen : s.toLower.toList.length = 128 := by
          unfold String.toLower; rw [String.toList_map, List.length_map, hslen128]
        refine ⟨rfl, String.ext_iff.mpr ((list_eq_chunks16 s.toLower.toList hlowlen).trans ?_)⟩
        rw [list_toLower_eq_slice8 s hascii 0 (by omega),
          list_toLower_eq_slice8 s hascii 8 (by omega),
          list_toLower_eq_slice8 s hascii 16 (by omega),
          list_toLower_eq_slice8 s hascii 24 (by omega),
          list_toLower_eq_slice8 s hascii 32 (by omega),
          list_toLower_eq_slice8 s hascii 40 (by omega),
          list_toLower_eq_slice8 s hascii 48 (by omega),
          list_toLower_eq_slice8 s hascii 56 (by omega),
          list_toLower_eq_slice8 s hascii 64 (by omega),
          list_toLower_eq_slice8 s hascii 72 (by omega),
          list_toLower_eq_slice8 s hascii 80 (by omega),
          list_toLower_eq_slice8 s hascii 88 (by omega),
          list_toLower_eq_slice8 s hascii 96 (by omega),
          list_toLower_eq_slice8 s hascii 104 (by omega),
          list_toLower_eq_slice8 s hascii 112 (by omega),
          list_toLower_eq_slice8 s hascii 120 (by omega)]
        rw [toHex_sha512_toList, ← p0.2, ← p1.2, ← p2.2, ← p3.2, ← p4.2, ← p5.2, ← p6.2, ← p7.2]
        exact append_pairs8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · rintro ⟨halg, hlow⟩
    subst halg
    have hlowList : s.toLower.toList = d.toHex.toList := congrArg String.toList hlow
    have hascii : ∀ c ∈ s.toList, c.val.toNat < 128 := by
      intro c hc
      apply char_toLower_lt_128
      apply toHex_all_ascii d
      rw [← hlowList]
      unfold String.toLower
      rw [String.toList_map]
      exact List.mem_map.mpr ⟨c, hc, rfl⟩
    have hbytes : s.toByteArray.data.toList = s.toList.map (fun c => c.val.toUInt8) := by
      rw [toByteArray_data_toList, flatMap_utf8EncodeChar_of_ascii _ hascii]
    have hslen : s.toList.length = d.alg.hexLength := by
      have : s.toLower.toList.length = d.toHex.toList.length := congrArg List.length hlowList
      unfold String.toLower at this
      rw [String.toList_map, List.length_map, String.length_toList (s := d.toHex),
        toHex_length] at this
      exact this
    have hbsz : s.toByteArray.size = d.alg.hexLength := by
      have : s.toByteArray.size = s.toByteArray.data.toList.length := rfl
      rw [this, hbytes, List.length_map, hslen]
    have hutf8 : s.utf8ByteSize = d.alg.hexLength := by
      rw [← String.size_toByteArray, hbsz]
    have hblt : ∀ i, (Impl.byteAt s.toByteArray i).toNat < 128 := by
      intro i
      by_cases hi : i < s.toByteArray.size
      · rw [byteAt_eq_getElem _ _ hi]
        have hget : s.toByteArray[i]'hi = s.toByteArray.data.toList[i]'hi := rfl
        rw [hget]
        simp only [hbytes, List.getElem_map]
        have hli : i < s.toList.length := by omega
        have hc := hascii _ (List.getElem_mem hli)
        have hmod : (s.toList[i]'hli).val.toUInt8.toNat =
            (s.toList[i]'hli).val.toNat % 256 := rfl
        rw [hmod, Nat.mod_eq_of_lt (by omega)]
        exact hc
      · simp only [Impl.byteAt, hi, ↓reduceDIte]; decide
    cases d with
    | sha256 h0 h1 h2 h3 h4 h5 h6 h7 =>
      have hlen64 : s.toList.length = 64 := hslen
      have hlowlen : s.toLower.toList.length = 64 := by
        unfold String.toLower; rw [String.toList_map, List.length_map, hlen64]
      have hlowList' := (list_eq_chunks8 s.toLower.toList hlowlen).symm.trans hlowList
      rw [list_toLower_eq_slice8 s hascii 0 (by omega),
        list_toLower_eq_slice8 s hascii 8 (by omega),
        list_toLower_eq_slice8 s hascii 16 (by omega),
        list_toLower_eq_slice8 s hascii 24 (by omega),
        list_toLower_eq_slice8 s hascii 32 (by omega),
        list_toLower_eq_slice8 s hascii 40 (by omega),
        list_toLower_eq_slice8 s hascii 48 (by omega),
        list_toLower_eq_slice8 s hascii 56 (by omega)] at hlowList'
      rw [toHex_sha256_toList] at hlowList'
      have ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := append_inj8 hlowList'
        (len_slice8_eq _ 0 h0) (len_slice8_eq _ 8 h1) (len_slice8_eq _ 16 h2)
        (len_slice8_eq _ 24 h3) (len_slice8_eq _ 32 h4) (len_slice8_eq _ 40 h5)
        (len_slice8_eq _ 48 h6)
      exact fromHex_sha256_of_words s h0 h1 h2 h3 h4 h5 h6 h7 hutf8
        ((readHexU32_eq_some_iff _ 0 h0).mpr ⟨fun _ _ => hblt _, e0⟩)
        ((readHexU32_eq_some_iff _ 8 h1).mpr ⟨fun _ _ => hblt _, e1⟩)
        ((readHexU32_eq_some_iff _ 16 h2).mpr ⟨fun _ _ => hblt _, e2⟩)
        ((readHexU32_eq_some_iff _ 24 h3).mpr ⟨fun _ _ => hblt _, e3⟩)
        ((readHexU32_eq_some_iff _ 32 h4).mpr ⟨fun _ _ => hblt _, e4⟩)
        ((readHexU32_eq_some_iff _ 40 h5).mpr ⟨fun _ _ => hblt _, e5⟩)
        ((readHexU32_eq_some_iff _ 48 h6).mpr ⟨fun _ _ => hblt _, e6⟩)
        ((readHexU32_eq_some_iff _ 56 h7).mpr ⟨fun _ _ => hblt _, e7⟩)
    | sha512 h0 h1 h2 h3 h4 h5 h6 h7 =>
      have hlen128 : s.toList.length = 128 := hslen
      have hlowlen : s.toLower.toList.length = 128 := by
        unfold String.toLower; rw [String.toList_map, List.length_map, hlen128]
      have hlowList' := (list_eq_chunks16 s.toLower.toList hlowlen).symm.trans hlowList
      rw [list_toLower_eq_slice8 s hascii 0 (by omega),
        list_toLower_eq_slice8 s hascii 8 (by omega),
        list_toLower_eq_slice8 s hascii 16 (by omega),
        list_toLower_eq_slice8 s hascii 24 (by omega),
        list_toLower_eq_slice8 s hascii 32 (by omega),
        list_toLower_eq_slice8 s hascii 40 (by omega),
        list_toLower_eq_slice8 s hascii 48 (by omega),
        list_toLower_eq_slice8 s hascii 56 (by omega),
        list_toLower_eq_slice8 s hascii 64 (by omega),
        list_toLower_eq_slice8 s hascii 72 (by omega),
        list_toLower_eq_slice8 s hascii 80 (by omega),
        list_toLower_eq_slice8 s hascii 88 (by omega),
        list_toLower_eq_slice8 s hascii 96 (by omega),
        list_toLower_eq_slice8 s hascii 104 (by omega),
        list_toLower_eq_slice8 s hascii 112 (by omega),
        list_toLower_eq_slice8 s hascii 120 (by omega)] at hlowList'
      rw [toHex_sha512_toList, append_pairs8] at hlowList'
      have ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := append_inj8 hlowList'
        (len_slice16_eq _ 0 h0) (len_slice16_eq _ 16 h1) (len_slice16_eq _ 32 h2)
        (len_slice16_eq _ 48 h3) (len_slice16_eq _ 64 h4) (len_slice16_eq _ 80 h5)
        (len_slice16_eq _ 96 h6)
      exact fromHex_sha512_of_words s h0 h1 h2 h3 h4 h5 h6 h7 hutf8
        ((readHexU64_eq_some_iff _ 0 h0).mpr ⟨fun _ _ => hblt _, e0⟩)
        ((readHexU64_eq_some_iff _ 16 h1).mpr ⟨fun _ _ => hblt _, e1⟩)
        ((readHexU64_eq_some_iff _ 32 h2).mpr ⟨fun _ _ => hblt _, e2⟩)
        ((readHexU64_eq_some_iff _ 48 h3).mpr ⟨fun _ _ => hblt _, e3⟩)
        ((readHexU64_eq_some_iff _ 64 h4).mpr ⟨fun _ _ => hblt _, e4⟩)
        ((readHexU64_eq_some_iff _ 80 h5).mpr ⟨fun _ _ => hblt _, e5⟩)
        ((readHexU64_eq_some_iff _ 96 h6).mpr ⟨fun _ _ => hblt _, e6⟩)
        ((readHexU64_eq_some_iff _ 112 h7).mpr ⟨fun _ _ => hblt _, e7⟩)

theorem fromHex_toHex (d : Digest) : Digest.fromHex d.alg d.toHex = some d := by
  apply (fromHex_eq_some_iff d.alg d.toHex d).mpr
  refine ⟨rfl, String.ext_iff.mpr ?_⟩
  unfold String.toLower
  rw [String.toList_map]
  have hu32 : ∀ (w : UInt32) (rest : List Char),
      rest.map Char.toLower = rest →
      (Impl.u32HexChars w rest).map Char.toLower = Impl.u32HexChars w rest := by
    intro w rest hr; simp [Impl.u32HexChars, hexDigit_toLower, hr]
  have hu64 : ∀ (w : UInt64) (rest : List Char),
      rest.map Char.toLower = rest →
      (Impl.u64HexChars w rest).map Char.toLower = Impl.u64HexChars w rest :=
    fun w rest hr => hu32 _ _ (hu32 _ _ hr)
  cases d <;> simp only [Digest.toHex, Impl.toHex, String.toList_ofList]
  · repeat apply hu32
    rfl
  · repeat apply hu64
    rfl

private def u64ToBytesBE (x : UInt64) : ByteArray :=
  ByteArray.mk #[
    (x >>> 56).toUInt8, (x >>> 48).toUInt8, (x >>> 40).toUInt8, (x >>> 32).toUInt8,
    (x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, (x >>> 0).toUInt8]

private def zeroBytes (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n 0)

def textbookPad256 (prefixLen : Nat) (msg : ByteArray) : ByteArray :=
  let zeroCount := (55 + 64 - (msg.size % 64)) % 64
  msg ++ ByteArray.mk #[0x80] ++ zeroBytes zeroCount ++
    u64ToBytesBE (UInt64.ofNat ((prefixLen + msg.size) * 8))

def textbookPad512 (msg : ByteArray) : ByteArray :=
  let zeroCount := (111 + 128 - (msg.size % 128)) % 128
  msg ++ ByteArray.mk #[0x80] ++ zeroBytes zeroCount ++
    u64ToBytesBE (UInt64.ofNat ((msg.size * 8) / 2 ^ 64)) ++
    u64ToBytesBE (UInt64.ofNat (msg.size * 8))

private theorem byteAt_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    Impl.byteAt (a ++ b) i = Impl.byteAt a i := by
  have hab : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [byteAt_eq_getElem _ _ hab, byteAt_eq_getElem _ _ h, ByteArray.getElem_append_left h]

private theorem byteAt_append_right (a b : ByteArray) (i : Nat) (h : a.size ≤ i) :
    Impl.byteAt (a ++ b) i = Impl.byteAt b (i - a.size) := by
  by_cases hi : i < (a ++ b).size
  · have hb : i - a.size < b.size := by rw [ByteArray.size_append] at hi; omega
    rw [byteAt_eq_getElem _ _ hi, byteAt_eq_getElem _ _ hb, ByteArray.getElem_append_right h]
  · have hb : ¬(i - a.size < b.size) := by rw [ByteArray.size_append] at hi; omega
    simp only [Impl.byteAt, hi, hb, ↓reduceDIte]

private theorem readU32BEFn_congr (f g : Nat → UInt8) (off : Nat)
    (h : ∀ j < 4, f (off + j) = g (off + j)) :
    Impl.readU32BEFn f off = Impl.readU32BEFn g off := by
  unfold Impl.readU32BEFn
  rw [show f off = g off from by simpa using h 0 (by omega),
    h 1 (by omega), h 2 (by omega), h 3 (by omega)]

private theorem readU64BEFn_congr2 (f g : Nat → UInt8) (off1 off2 : Nat)
    (h : ∀ j < 8, f (off1 + j) = g (off2 + j)) :
    Impl.readU64BEFn f off1 = Impl.readU64BEFn g off2 := by
  unfold Impl.readU64BEFn
  rw [show f off1 = g off2 from by simpa using h 0 (by omega),
    h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

private theorem readU64BEFn_congr (f g : Nat → UInt8) (off : Nat)
    (h : ∀ j < 8, f (off + j) = g (off + j)) :
    Impl.readU64BEFn f off = Impl.readU64BEFn g off :=
  readU64BEFn_congr2 f g off off h

private theorem compressBlockFn256_congr (s : Impl.State256) (f g : Nat → UInt8)
    (h : ∀ j < 64, f j = g j) :
    Impl.compressBlockFn256 s f = Impl.compressBlockFn256 s g := by
  have hw : ∀ off, off + 4 ≤ 64 → Impl.readU32BEFn f off = Impl.readU32BEFn g off :=
    fun off ho => readU32BEFn_congr f g off fun j hj => h (off + j) (by omega)
  unfold Impl.compressBlockFn256
  rw [hw 0 (by omega), hw 4 (by omega), hw 8 (by omega), hw 12 (by omega),
    hw 16 (by omega), hw 20 (by omega), hw 24 (by omega), hw 28 (by omega),
    hw 32 (by omega), hw 36 (by omega), hw 40 (by omega), hw 44 (by omega),
    hw 48 (by omega), hw 52 (by omega), hw 56 (by omega), hw 60 (by omega)]

private theorem compressBlockFn512_congr (s : Impl.State512) (f g : Nat → UInt8)
    (h : ∀ j < 128, f j = g j) :
    Impl.compressBlockFn512 s f = Impl.compressBlockFn512 s g := by
  have hw : ∀ off, off + 8 ≤ 128 → Impl.readU64BEFn f off = Impl.readU64BEFn g off :=
    fun off ho => readU64BEFn_congr f g off fun j hj => h (off + j) (by omega)
  unfold Impl.compressBlockFn512
  rw [hw 0 (by omega), hw 8 (by omega), hw 16 (by omega), hw 24 (by omega),
    hw 32 (by omega), hw 40 (by omega), hw 48 (by omega), hw 56 (by omega),
    hw 64 (by omega), hw 72 (by omega), hw 80 (by omega), hw 88 (by omega),
    hw 96 (by omega), hw 104 (by omega), hw 112 (by omega), hw 120 (by omega)]

private theorem compressFull256_congr (a b : ByteArray) (rem offA offB : Nat) (st : Impl.State256)
    (h : ∀ k < rem * 64, Impl.byteAt a (offA + k) = Impl.byteAt b (offB + k)) :
    Impl.compressFull256 a rem offA st = Impl.compressFull256 b rem offB st := by
  induction rem generalizing offA offB st with
  | zero => rfl
  | succ r ih =>
    rw [Impl.compressFull256.eq_2, Impl.compressFull256.eq_2]
    rw [compressBlockFn256_congr st _ _ fun j hj => h j (by omega)]
    apply ih
    intro k hk
    simpa [Nat.add_assoc] using h (64 + k) (by omega)

private theorem compressFull512_congr (a b : ByteArray) (rem offA offB : Nat) (st : Impl.State512)
    (h : ∀ k < rem * 128, Impl.byteAt a (offA + k) = Impl.byteAt b (offB + k)) :
    Impl.compressFull512 a rem offA st = Impl.compressFull512 b rem offB st := by
  induction rem generalizing offA offB st with
  | zero => rfl
  | succ r ih =>
    rw [Impl.compressFull512.eq_2, Impl.compressFull512.eq_2]
    rw [compressBlockFn512_congr st _ _ fun j hj => h j (by omega)]
    apply ih
    intro k hk
    simpa [Nat.add_assoc] using h (128 + k) (by omega)

private theorem compressFull256_add (bs : ByteArray) (m n off : Nat) (st : Impl.State256) :
    Impl.compressFull256 bs (m + n) off st =
      Impl.compressFull256 bs n (off + m * 64) (Impl.compressFull256 bs m off st) := by
  induction m generalizing off st with
  | zero => simp [Impl.compressFull256.eq_1]
  | succ k ih =>
    rw [show k + 1 + n = (k + n) + 1 by omega, Impl.compressFull256.eq_2,
      Impl.compressFull256.eq_2, ih (off + 64),
      show off + 64 + k * 64 = off + (k + 1) * 64 by omega]

private theorem compressFull512_add (bs : ByteArray) (m n off : Nat) (st : Impl.State512) :
    Impl.compressFull512 bs (m + n) off st =
      Impl.compressFull512 bs n (off + m * 128) (Impl.compressFull512 bs m off st) := by
  induction m generalizing off st with
  | zero => simp [Impl.compressFull512.eq_1]
  | succ k ih =>
    rw [show k + 1 + n = (k + n) + 1 by omega, Impl.compressFull512.eq_2,
      Impl.compressFull512.eq_2, ih (off + 128),
      show off + 128 + k * 128 = off + (k + 1) * 128 by omega]

private theorem byteAt_u64ToBytesBE (x : UInt64) (k : Nat) (hk : k < 8) :
    Impl.byteAt (u64ToBytesBE x) k = (x >>> UInt64.ofNat (8 * (7 - k))).toUInt8 := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem size_zeroBytes (n : Nat) : (zeroBytes n).size = n := by
  unfold zeroBytes
  rw [ByteArray.size]
  exact Array.size_replicate

private theorem byteAt_zeroBytes (n i : Nat) : Impl.byteAt (zeroBytes n) i = 0 := by
  by_cases hi : i < (zeroBytes n).size
  · rw [byteAt_eq_getElem _ _ hi]
    have hi' : i < (Array.replicate n (0 : UInt8)).size := by simpa [size_zeroBytes] using hi
    change (Array.replicate n (0 : UInt8))[i]'hi' = 0
    exact Array.getElem_replicate hi'
  · simp [Impl.byteAt, hi]

private theorem size_u64ToBytesBE (x : UInt64) : (u64ToBytesBE x).size = 8 := rfl

private theorem size_mark80 : (ByteArray.mk #[0x80]).size = 1 := rfl

private theorem textbookPad256_size (prefixLen : Nat) (msg : ByteArray) :
    (textbookPad256 prefixLen msg).size =
      (msg.size / 64) * 64 + (if msg.size % 64 < 56 then 64 else 128) := by
  unfold textbookPad256
  simp only [ByteArray.size_append, size_zeroBytes, size_u64ToBytesBE, size_mark80]
  split <;> omega

private theorem textbookPad512_size (msg : ByteArray) :
    (textbookPad512 msg).size =
      (msg.size / 128) * 128 + (if msg.size % 128 < 112 then 128 else 256) := by
  unfold textbookPad512
  simp only [ByteArray.size_append, size_zeroBytes, size_u64ToBytesBE, size_mark80]
  split <;> omega

private theorem byteAt_textbookPad256_tail (prefixLen : Nat) (msg : ByteArray) (j : Nat)
    (hj : j < if msg.size % 64 < 56 then 64 else 128) :
    Impl.byteAt (textbookPad256 prefixLen msg) ((msg.size / 64) * 64 + j) =
      Impl.tailByte256 msg ((msg.size / 64) * 64) (msg.size % 64)
        (if msg.size % 64 < 56 then 64 else 128) ((prefixLen + msg.size) * 8) j := by
  have hzc : msg.size % 64 + 1 + (55 + 64 - msg.size % 64) % 64 =
      (if msg.size % 64 < 56 then 64 else 128) - 8 := by
    split <;> omega
  unfold textbookPad256 Impl.tailByte256
  dsimp only
  by_cases h1 : j < msg.size % 64
  · simp only [h1, ↓reduceIte]
    rw [byteAt_append_left _ _ _
        (by simp [ByteArray.size_append, size_mark80, size_zeroBytes]; omega),
      byteAt_append_left _ _ _ (by simp [ByteArray.size_append, size_mark80]; omega),
      byteAt_append_left _ _ _ (by omega)]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : j = msg.size % 64
    · simp only [h2, beq_self_eq_true, ↓reduceIte]
      rw [byteAt_append_left _ _ _
          (by simp [ByteArray.size_append, size_mark80, size_zeroBytes]; omega),
        byteAt_append_left _ _ _ (by simp [ByteArray.size_append, size_mark80]; omega),
        byteAt_append_right _ _ _ (by omega),
        show msg.size / 64 * 64 + msg.size % 64 - msg.size = 0 by omega]
      rfl
    · have hne : (j == msg.size % 64) = false := beq_false_of_ne h2
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (if msg.size % 64 < 56 then 64 else 128) - 8 ≤ j ∧
          j < (if msg.size % 64 < 56 then 64 else 128)
      · simp only [h3, and_self, ↓reduceIte]
        rw [byteAt_append_right _ _ _
          (by simp [ByteArray.size_append, size_mark80, size_zeroBytes]; omega)]
        have hidx : msg.size / 64 * 64 + j -
            (msg ++ ByteArray.mk #[0x80] ++
              zeroBytes ((55 + 64 - msg.size % 64) % 64)).size =
            j - ((if msg.size % 64 < 56 then 64 else 128) - 8) := by
          simp [ByteArray.size_append, size_mark80, size_zeroBytes]; omega
        rw [hidx, byteAt_u64ToBytesBE _ _ (by omega)]
        have hsh : 8 * (7 - (j - ((if msg.size % 64 < 56 then 64 else 128) - 8))) =
            8 * ((if msg.size % 64 < 56 then 64 else 128) - 1 - j) := by
          by_cases hr : msg.size % 64 < 56 <;> simp [hr] at h3 ⊢ <;> omega
        rw [hsh]
      · simp only [h3, ↓reduceIte]
        rw [byteAt_append_left _ _ _
            (by simp [ByteArray.size_append, size_mark80, size_zeroBytes]; omega),
          byteAt_append_right _ _ _ (by simp [ByteArray.size_append, size_mark80]; omega),
          byteAt_zeroBytes]

theorem pad256_eq_textbook (st : Impl.State256) (prefixLen : Nat) (msg : ByteArray) :
    Impl.sha256WithState st prefixLen msg =
      Impl.compressFull256 (textbookPad256 prefixLen msg)
        ((textbookPad256 prefixLen msg).size / 64) 0 st := by
  have hsz := textbookPad256_size prefixLen msg
  have hpref : Impl.compressFull256 msg (msg.size / 64) 0 st =
      Impl.compressFull256 (textbookPad256 prefixLen msg) (msg.size / 64) 0 st := by
    apply compressFull256_congr
    intro k hk
    simp only [Nat.zero_add]
    unfold textbookPad256
    rw [byteAt_append_left _ _ _ (by simp [ByteArray.size_append]; omega),
      byteAt_append_left _ _ _ (by simp [ByteArray.size_append]; omega),
      byteAt_append_left _ _ _ (by omega)]
  unfold Impl.sha256WithState
  dsimp only
  rw [hpref]
  by_cases hrem : msg.size % 64 < 56
  · have hdiv : (textbookPad256 prefixLen msg).size / 64 = msg.size / 64 + 1 := by
      simp [hrem] at hsz; omega
    rw [hdiv, compressFull256_add]
    simp only [hrem, ↓reduceIte, Impl.compressFull256, Nat.zero_add]
    apply compressBlockFn256_congr
    intro j hj
    simpa [hrem] using (byteAt_textbookPad256_tail prefixLen msg j (by simp [hrem]; exact hj)).symm
  · have hdiv : (textbookPad256 prefixLen msg).size / 64 = msg.size / 64 + 2 := by
      simp [hrem] at hsz; omega
    rw [hdiv, compressFull256_add]
    simp only [hrem, ↓reduceIte, Impl.compressFull256, Nat.zero_add]
    have hb1 : Impl.compressBlockFn256
        (Impl.compressFull256 (textbookPad256 prefixLen msg) (msg.size / 64) 0 st)
        (fun j => Impl.tailByte256 msg (msg.size / 64 * 64) (msg.size % 64) 128
          ((prefixLen + msg.size) * 8) j) =
        Impl.compressBlockFn256
          (Impl.compressFull256 (textbookPad256 prefixLen msg) (msg.size / 64) 0 st)
          (fun j => Impl.byteAt (textbookPad256 prefixLen msg) (msg.size / 64 * 64 + j)) := by
      apply compressBlockFn256_congr
      intro j hj
      simpa [hrem] using (byteAt_textbookPad256_tail prefixLen msg j (by simp [hrem]; omega)).symm
    rw [hb1]
    apply compressBlockFn256_congr
    intro j hj
    simpa [hrem, Nat.add_assoc] using
      (byteAt_textbookPad256_tail prefixLen msg (64 + j) (by simp [hrem]; omega)).symm

private theorem byteAt_textbookPad512_tail (msg : ByteArray) (j : Nat)
    (hj : j < if msg.size % 128 < 112 then 128 else 256) :
    Impl.byteAt (textbookPad512 msg) ((msg.size / 128) * 128 + j) =
      Impl.tailByte512 msg ((msg.size / 128) * 128) (msg.size % 128)
        (if msg.size % 128 < 112 then 128 else 256)
        (UInt64.ofNat ((msg.size * 8) / 2 ^ 64)) (UInt64.ofNat (msg.size * 8)) j := by
  have hzc : msg.size % 128 + 1 + (111 + 128 - msg.size % 128) % 128 =
      (if msg.size % 128 < 112 then 128 else 256) - 16 := by
    split <;> omega
  unfold textbookPad512 Impl.tailByte512
  dsimp only
  by_cases h1 : j < msg.size % 128
  · simp only [h1, ↓reduceIte]
    rw [byteAt_append_left _ _ _
        (by simp [ByteArray.size_append, size_mark80, size_zeroBytes, size_u64ToBytesBE]; omega),
      byteAt_append_left _ _ _
        (by simp [ByteArray.size_append, size_mark80, size_zeroBytes]; omega),
      byteAt_append_left _ _ _ (by simp [ByteArray.size_append, size_mark80]; omega),
      byteAt_append_left _ _ _ (by omega)]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : j = msg.size % 128
    · simp only [h2, beq_self_eq_true, ↓reduceIte]
      rw [byteAt_append_left _ _ _
          (by simp [ByteArray.size_append, size_mark80, size_zeroBytes, size_u64ToBytesBE]; omega),
        byteAt_append_left _ _ _
          (by simp [ByteArray.size_append, size_mark80, size_zeroBytes]; omega),
        byteAt_append_left _ _ _ (by simp [ByteArray.size_append, size_mark80]; omega),
        byteAt_append_right _ _ _ (by omega),
        show msg.size / 128 * 128 + msg.size % 128 - msg.size = 0 by omega]
      rfl
    · have hne : (j == msg.size % 128) = false := beq_false_of_ne h2
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (if msg.size % 128 < 112 then 128 else 256) - 16 ≤ j ∧
          j < (if msg.size % 128 < 112 then 128 else 256) - 8
      · simp only [h3, and_self, ↓reduceIte]
        rw [byteAt_append_left _ _ _
            (by simp [ByteArray.size_append, size_mark80, size_zeroBytes, size_u64ToBytesBE]
                omega),
          byteAt_append_right _ _ _
            (by simp [ByteArray.size_append, size_mark80, size_zeroBytes]; omega)]
        have hidx : msg.size / 128 * 128 + j -
            (msg ++ ByteArray.mk #[0x80] ++
              zeroBytes ((111 + 128 - msg.size % 128) % 128)).size =
            j - ((if msg.size % 128 < 112 then 128 else 256) - 16) := by
          simp [ByteArray.size_append, size_mark80, size_zeroBytes]; omega
        rw [hidx, byteAt_u64ToBytesBE _ _ (by omega)]
        have hsh : 8 * (7 - (j - ((if msg.size % 128 < 112 then 128 else 256) - 16))) =
            8 * ((if msg.size % 128 < 112 then 128 else 256) - 9 - j) := by
          by_cases hr : msg.size % 128 < 112 <;> simp [hr] at h3 ⊢ <;> omega
        rw [hsh]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : (if msg.size % 128 < 112 then 128 else 256) - 8 ≤ j ∧
            j < (if msg.size % 128 < 112 then 128 else 256)
        · simp only [h4, and_self, ↓reduceIte]
          rw [byteAt_append_right _ _ _
            (by simp [ByteArray.size_append, size_mark80, size_zeroBytes, size_u64ToBytesBE]
                omega)]
          have hidx : msg.size / 128 * 128 + j -
              (msg ++ ByteArray.mk #[0x80] ++ zeroBytes ((111 + 128 - msg.size % 128) % 128) ++
                u64ToBytesBE (UInt64.ofNat ((msg.size * 8) / 2 ^ 64))).size =
              j - ((if msg.size % 128 < 112 then 128 else 256) - 8) := by
            simp [ByteArray.size_append, size_mark80, size_zeroBytes, size_u64ToBytesBE]; omega
          rw [hidx, byteAt_u64ToBytesBE _ _ (by omega)]
          have hsh : 8 * (7 - (j - ((if msg.size % 128 < 112 then 128 else 256) - 8))) =
              8 * ((if msg.size % 128 < 112 then 128 else 256) - 1 - j) := by
            by_cases hr : msg.size % 128 < 112 <;> simp [hr] at h4 ⊢ <;> omega
          rw [hsh]
        · simp only [h4, ↓reduceIte]
          rw [byteAt_append_left _ _ _
              (by simp [ByteArray.size_append, size_mark80, size_zeroBytes, size_u64ToBytesBE]
                  omega),
            byteAt_append_left _ _ _
              (by simp [ByteArray.size_append, size_mark80, size_zeroBytes]; omega),
            byteAt_append_right _ _ _ (by simp [ByteArray.size_append, size_mark80]; omega),
            byteAt_zeroBytes]

theorem pad512_eq_textbook (msg : ByteArray) :
    Impl.sha512State msg =
      Impl.compressFull512 (textbookPad512 msg)
        ((textbookPad512 msg).size / 128) 0 Impl.init512 := by
  have hsz := textbookPad512_size msg
  have hpref : Impl.compressFull512 msg (msg.size / 128) 0 Impl.init512 =
      Impl.compressFull512 (textbookPad512 msg) (msg.size / 128) 0 Impl.init512 := by
    apply compressFull512_congr
    intro k hk
    simp only [Nat.zero_add]
    unfold textbookPad512
    rw [byteAt_append_left _ _ _ (by simp [ByteArray.size_append]; omega),
      byteAt_append_left _ _ _ (by simp [ByteArray.size_append]; omega),
      byteAt_append_left _ _ _ (by simp [ByteArray.size_append]; omega),
      byteAt_append_left _ _ _ (by omega)]
  unfold Impl.sha512State
  dsimp only
  rw [hpref]
  by_cases hrem : msg.size % 128 < 112
  · have hdiv : (textbookPad512 msg).size / 128 = msg.size / 128 + 1 := by
      simp [hrem] at hsz; omega
    rw [hdiv, compressFull512_add]
    simp only [hrem, ↓reduceIte, Impl.compressFull512, Nat.zero_add]
    apply compressBlockFn512_congr
    intro j hj
    simpa [hrem] using (byteAt_textbookPad512_tail msg j (by simp [hrem]; exact hj)).symm
  · have hdiv : (textbookPad512 msg).size / 128 = msg.size / 128 + 2 := by
      simp [hrem] at hsz; omega
    rw [hdiv, compressFull512_add]
    simp only [hrem, ↓reduceIte, Impl.compressFull512, Nat.zero_add]
    have hb1 : Impl.compressBlockFn512
        (Impl.compressFull512 (textbookPad512 msg) (msg.size / 128) 0 Impl.init512)
        (fun j => Impl.tailByte512 msg (msg.size / 128 * 128) (msg.size % 128) 256
          (UInt64.ofNat (msg.size * 8 / 2 ^ 64)) (UInt64.ofNat (msg.size * 8)) j) =
        Impl.compressBlockFn512
          (Impl.compressFull512 (textbookPad512 msg) (msg.size / 128) 0 Impl.init512)
          (fun j => Impl.byteAt (textbookPad512 msg) (msg.size / 128 * 128 + j)) := by
      apply compressBlockFn512_congr
      intro j hj
      simpa [hrem] using (byteAt_textbookPad512_tail msg j (by simp [hrem]; omega)).symm
    rw [hb1]
    apply compressBlockFn512_congr
    intro j hj
    simpa [hrem, Nat.add_assoc] using
      (byteAt_textbookPad512_tail msg (128 + j) (by simp [hrem]; omega)).symm

private theorem readU64BEFn_u64ToBytesBE (x : UInt64) :
    Impl.readU64BEFn (Impl.byteAt (u64ToBytesBE x)) 0 = x := by
  unfold Impl.readU64BEFn
  rw [byteAt_u64ToBytesBE x 0 (by omega), byteAt_u64ToBytesBE x 1 (by omega),
    byteAt_u64ToBytesBE x 2 (by omega), byteAt_u64ToBytesBE x 3 (by omega),
    byteAt_u64ToBytesBE x 4 (by omega), byteAt_u64ToBytesBE x 5 (by omega),
    byteAt_u64ToBytesBE x 6 (by omega), byteAt_u64ToBytesBE x 7 (by omega)]
  exact u64_of_bytes x

private theorem readU64BEFn_append_u64 (pre : ByteArray) (x : UInt64) :
    Impl.readU64BEFn (Impl.byteAt (pre ++ u64ToBytesBE x)) ((pre ++ u64ToBytesBE x).size - 8) =
      x := by
  have hsz : (pre ++ u64ToBytesBE x).size - 8 = pre.size := by
    rw [ByteArray.size_append, size_u64ToBytesBE]; omega
  rw [hsz]
  have hcongr : Impl.readU64BEFn (Impl.byteAt (pre ++ u64ToBytesBE x)) pre.size =
      Impl.readU64BEFn (Impl.byteAt (u64ToBytesBE x)) 0 :=
    readU64BEFn_congr2 _ _ pre.size 0 fun j _ => by
      rw [byteAt_append_right pre (u64ToBytesBE x) _ (by omega), Nat.add_sub_cancel_left,
        Nat.zero_add]
  rw [hcongr, readU64BEFn_u64ToBytesBE]

private theorem readU64BEFn_append_u64_hi (pre : ByteArray) (hi lo : UInt64) :
    Impl.readU64BEFn (Impl.byteAt (pre ++ u64ToBytesBE hi ++ u64ToBytesBE lo))
      ((pre ++ u64ToBytesBE hi ++ u64ToBytesBE lo).size - 16) = hi := by
  have hsz : (pre ++ u64ToBytesBE hi ++ u64ToBytesBE lo).size - 16 = pre.size := by
    simp only [ByteArray.size_append, size_u64ToBytesBE]; omega
  rw [hsz]
  have hcongr : Impl.readU64BEFn (Impl.byteAt (pre ++ u64ToBytesBE hi ++ u64ToBytesBE lo))
      pre.size = Impl.readU64BEFn (Impl.byteAt (u64ToBytesBE hi)) 0 :=
    readU64BEFn_congr2 _ _ pre.size 0 fun j hj => by
      rw [byteAt_append_left (pre ++ u64ToBytesBE hi) (u64ToBytesBE lo) _
          (by rw [ByteArray.size_append, size_u64ToBytesBE]; omega),
        byteAt_append_right pre (u64ToBytesBE hi) _ (by omega), Nat.add_sub_cancel_left,
        Nat.zero_add]
  rw [hcongr, readU64BEFn_u64ToBytesBE]

theorem pad256_bitLen_exact (prefixLen : Nat) (msg : ByteArray)
    (h : prefixLen + msg.size < 2 ^ 61) :
    (Impl.readU64BEFn (Impl.byteAt (textbookPad256 prefixLen msg))
      ((textbookPad256 prefixLen msg).size - 8)).toNat = (prefixLen + msg.size) * 8 := by
  unfold textbookPad256
  rw [readU64BEFn_append_u64]
  exact Nat.mod_eq_of_lt (by omega)

theorem sha256_bitLen_exact (msg : ByteArray) (h : msg.size < 2 ^ 61) :
    (Impl.readU64BEFn (Impl.byteAt (textbookPad256 0 msg))
      ((textbookPad256 0 msg).size - 8)).toNat = msg.size * 8 := by
  simpa using pad256_bitLen_exact 0 msg (by omega)

theorem hmacSha256_inner_bitLen_exact (msg : ByteArray) (h : msg.size < 2 ^ 61 - 64) :
    (Impl.readU64BEFn (Impl.byteAt (textbookPad256 64 msg))
      ((textbookPad256 64 msg).size - 8)).toNat = (64 + msg.size) * 8 :=
  pad256_bitLen_exact 64 msg (by omega)

theorem pad512_bitLen_exact (msg : ByteArray) (h : msg.size < 2 ^ 125) :
    let pad := textbookPad512 msg
    (Impl.readU64BEFn (Impl.byteAt pad) (pad.size - 16)).toNat * 2 ^ 64 +
      (Impl.readU64BEFn (Impl.byteAt pad) (pad.size - 8)).toNat = msg.size * 8 := by
  dsimp only
  unfold textbookPad512
  rw [readU64BEFn_append_u64_hi, readU64BEFn_append_u64]
  have hhi : (UInt64.ofNat (msg.size * 8 / 2 ^ 64)).toNat = msg.size * 8 / 2 ^ 64 :=
    Nat.mod_eq_of_lt (by omega)
  have hlo : (UInt64.ofNat (msg.size * 8)).toNat = msg.size * 8 % 2 ^ 64 := rfl
  rw [hhi, hlo]
  have := Nat.div_add_mod (msg.size * 8) (2 ^ 64)
  omega

def schedule256 (m : Nat → UInt32) : Nat → UInt32
  | t =>
    if _ : t < 16 then m t
    else
      Impl.smlS1_32 (schedule256 m (t - 2)) +
      schedule256 m (t - 7) +
      Impl.smlS0_32 (schedule256 m (t - 15)) +
      schedule256 m (t - 16)

def textbookRounds256 (m : Nat → UInt32) : Nat → Nat → Impl.State256 → Impl.State256
  | 0, _, s => s
  | rem + 1, idx, s =>
    let t1 := s.h7 + Impl.bigS1_32 s.h4 + Impl.ch32 s.h4 s.h5 s.h6 +
      Impl.k256 idx + schedule256 m idx
    let t2 := Impl.bigS0_32 s.h0 + Impl.maj32 s.h0 s.h1 s.h2
    textbookRounds256 m rem (idx + 1)
      { h0 := t1 + t2, h1 := s.h0, h2 := s.h1, h3 := s.h2
        h4 := s.h3 + t1, h5 := s.h4, h6 := s.h5, h7 := s.h6 }

private theorem schedule256_step (m : Nat → UInt32) (idx : Nat) :
    schedule256 m (idx + 16) =
      Impl.smlS1_32 (schedule256 m (idx + 14)) + schedule256 m (idx + 9) +
        Impl.smlS0_32 (schedule256 m (idx + 1)) + schedule256 m idx := by
  rw [schedule256]
  have hge : ¬(idx + 16 < 16) := by omega
  simp [hge]

theorem rounds256_schedule_eq (m : Nat → UInt32) (rem idx : Nat)
    (a b c d e f g h : UInt32) :
    Impl.rounds256 rem idx a b c d e f g h
      (schedule256 m idx) (schedule256 m (idx + 1))
      (schedule256 m (idx + 2)) (schedule256 m (idx + 3))
      (schedule256 m (idx + 4)) (schedule256 m (idx + 5))
      (schedule256 m (idx + 6)) (schedule256 m (idx + 7))
      (schedule256 m (idx + 8)) (schedule256 m (idx + 9))
      (schedule256 m (idx + 10)) (schedule256 m (idx + 11))
      (schedule256 m (idx + 12)) (schedule256 m (idx + 13))
      (schedule256 m (idx + 14)) (schedule256 m (idx + 15)) =
    textbookRounds256 m rem idx
      { h0 := a, h1 := b, h2 := c, h3 := d, h4 := e, h5 := f, h6 := g, h7 := h } := by
  induction rem generalizing idx a b c d e f g h with
  | zero => rfl
  | succ r ih =>
    unfold Impl.rounds256 textbookRounds256
    dsimp only
    rw [← schedule256_step m idx]
    simpa [Nat.add_assoc] using ih (idx + 1) _ _ _ _ _ _ _ _

def schedule512 (m : Nat → UInt64) : Nat → UInt64
  | t =>
    if _ : t < 16 then m t
    else
      Impl.smlS1_64 (schedule512 m (t - 2)) +
      schedule512 m (t - 7) +
      Impl.smlS0_64 (schedule512 m (t - 15)) +
      schedule512 m (t - 16)

def textbookRounds512 (m : Nat → UInt64) : Nat → Nat → Impl.State512 → Impl.State512
  | 0, _, s => s
  | rem + 1, idx, s =>
    let t1 := s.h7 + Impl.bigS1_64 s.h4 + Impl.ch64 s.h4 s.h5 s.h6 +
      Impl.k512 idx + schedule512 m idx
    let t2 := Impl.bigS0_64 s.h0 + Impl.maj64 s.h0 s.h1 s.h2
    textbookRounds512 m rem (idx + 1)
      { h0 := t1 + t2, h1 := s.h0, h2 := s.h1, h3 := s.h2
        h4 := s.h3 + t1, h5 := s.h4, h6 := s.h5, h7 := s.h6 }

private theorem schedule512_step (m : Nat → UInt64) (idx : Nat) :
    schedule512 m (idx + 16) =
      Impl.smlS1_64 (schedule512 m (idx + 14)) + schedule512 m (idx + 9) +
        Impl.smlS0_64 (schedule512 m (idx + 1)) + schedule512 m idx := by
  rw [schedule512]
  have hge : ¬(idx + 16 < 16) := by omega
  simp [hge]

theorem rounds512_schedule_eq (m : Nat → UInt64) (rem idx : Nat)
    (a b c d e f g h : UInt64) :
    Impl.rounds512 rem idx a b c d e f g h
      (schedule512 m idx) (schedule512 m (idx + 1))
      (schedule512 m (idx + 2)) (schedule512 m (idx + 3))
      (schedule512 m (idx + 4)) (schedule512 m (idx + 5))
      (schedule512 m (idx + 6)) (schedule512 m (idx + 7))
      (schedule512 m (idx + 8)) (schedule512 m (idx + 9))
      (schedule512 m (idx + 10)) (schedule512 m (idx + 11))
      (schedule512 m (idx + 12)) (schedule512 m (idx + 13))
      (schedule512 m (idx + 14)) (schedule512 m (idx + 15)) =
    textbookRounds512 m rem idx
      { h0 := a, h1 := b, h2 := c, h3 := d, h4 := e, h5 := f, h6 := g, h7 := h } := by
  induction rem generalizing idx a b c d e f g h with
  | zero => rfl
  | succ r ih =>
    unfold Impl.rounds512 textbookRounds512
    dsimp only
    rw [← schedule512_step m idx]
    simpa [Nat.add_assoc] using ih (idx + 1) _ _ _ _ _ _ _ _

theorem sha256_prepend_block (block msg : ByteArray) (h : block.size = 64) :
    sha256 (block ++ msg) =
      Impl.stateToDigest256
        (Impl.sha256WithState
          (Impl.compressBlockFn256 Impl.init256 (Impl.byteAt block)) 64 msg) := by
  unfold sha256 Impl.sha256 Impl.sha256WithState
  dsimp only
  congr 1
  have hsz : (block ++ msg).size = 64 + msg.size := by rw [ByteArray.size_append, h]
  have hdiv : (block ++ msg).size / 64 = msg.size / 64 + 1 := by omega
  have hmod : (block ++ msg).size % 64 = msg.size % 64 := by omega
  have hbase : (msg.size / 64 + 1) * 64 = 64 + msg.size / 64 * 64 := by omega
  have hbits : (0 + (block ++ msg).size) * 8 = (64 + msg.size) * 8 := by omega
  rw [hdiv, hmod, hbase, hbits]
  have hstep : Impl.compressFull256 (block ++ msg) (msg.size / 64 + 1) 0 Impl.init256 =
      Impl.compressFull256 msg (msg.size / 64) 0
        (Impl.compressBlockFn256 Impl.init256 (Impl.byteAt block)) := by
    rw [Impl.compressFull256.eq_2]
    rw [compressBlockFn256_congr Impl.init256 _ _ fun j hj => by
      simp only [Nat.zero_add]; exact byteAt_append_left block msg j (by omega)]
    apply compressFull256_congr
    intro k _
    rw [byteAt_append_right block msg _ (by omega)]
    congr 1; omega
  rw [hstep]
  have htail : ∀ j,
      Impl.tailByte256 (block ++ msg) (64 + msg.size / 64 * 64) (msg.size % 64)
        (if msg.size % 64 < 56 then 64 else 128) ((64 + msg.size) * 8) j =
      Impl.tailByte256 msg (msg.size / 64 * 64) (msg.size % 64)
        (if msg.size % 64 < 56 then 64 else 128) ((64 + msg.size) * 8) j := by
    intro j
    unfold Impl.tailByte256
    split
    · rw [byteAt_append_right block msg _ (by omega)]; congr 1; omega
    · rfl
  simp only [htail]

private def padKey64 (key : ByteArray) : ByteArray :=
  let k0 := if key.size > 64 then (sha256 key).toBytes else key
  ByteArray.mk (Array.ofFn fun i : Fin 64 => Impl.byteAt k0 i.val)

private def xorBytes64 (bs : ByteArray) (pad : UInt8) : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin 64 => Impl.byteAt bs i.val ^^^ pad)

def textbookHmacSha256 (key msg : ByteArray) : Digest :=
  let kp := padKey64 key
  let ipad := xorBytes64 kp 0x36
  let opad := xorBytes64 kp 0x5c
  sha256 (opad ++ (sha256 (ipad ++ msg)).toBytes)

private theorem size_mk_ofFn {n : Nat} (f : Fin n → UInt8) :
    (ByteArray.mk (Array.ofFn f)).size = n := by
  rw [ByteArray.size]
  exact Array.size_ofFn

private theorem byteAt_mk (arr : Array UInt8) (j : Nat) (hj : j < arr.size) :
    Impl.byteAt (ByteArray.mk arr) j = arr[j] := by
  have hlt : j < (ByteArray.mk arr).size := hj
  rw [byteAt_eq_getElem _ _ hlt]
  rfl

private theorem byteAt_mk_ofFn {n : Nat} (f : Fin n → UInt8) (j : Nat) (hj : j < n) :
    Impl.byteAt (ByteArray.mk (Array.ofFn f)) j = f ⟨j, hj⟩ :=
  (byteAt_mk (Array.ofFn f) j (by rw [Array.size_ofFn]; exact hj)).trans (Array.getElem_ofFn _)

private theorem size_xorBytes64 (bs : ByteArray) (pad : UInt8) : (xorBytes64 bs pad).size = 64 :=
  size_mk_ofFn _

private theorem byteAt_xorPadKey (key : ByteArray) (pad : UInt8) (j : Nat) (hj : j < 64) :
    Impl.byteAt (xorBytes64 (padKey64 key) pad) j =
      Impl.keyBlockByte
        (if key.size > 64 then Impl.stateToBytes256 (Impl.sha256WithState Impl.init256 0 key)
          else key)
        pad j := by
  unfold xorBytes64
  rw [byteAt_mk_ofFn _ j hj]
  unfold padKey64
  rw [byteAt_mk_ofFn _ j hj]
  rfl

theorem hmacSha256_eq_textbook (key msg : ByteArray) :
    hmacSha256 key msg = textbookHmacSha256 key msg := by
  unfold textbookHmacSha256
  dsimp only
  rw [sha256_prepend_block _ _ (size_xorBytes64 _ 0x36),
    sha256_prepend_block _ _ (size_xorBytes64 _ 0x5c)]
  unfold hmacSha256 Impl.hmacSha256
  dsimp only
  rw [compressBlockFn256_congr Impl.init256 _ _ (byteAt_xorPadKey key 0x36),
    compressBlockFn256_congr Impl.init256 _ _ (byteAt_xorPadKey key 0x5c)]
  rfl

private def repByte (n : Nat) (b : UInt8) : ByteArray :=
  ByteArray.mk (Array.replicate n b)

private def repChar (n : Nat) (c : Char) : String :=
  String.ofList (List.replicate n c)

theorem vec_sha256_empty :
    (sha256 ByteArray.empty).toHex =
      "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" := by
  decide +kernel

theorem vec_sha256_abc :
    (sha256 "abc".toByteArray).toHex =
      "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" := by
  decide +kernel

theorem vec_sha256_len55 :
    (sha256 (repByte 55 0x61)).toHex =
      "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318" := by
  decide +kernel

theorem vec_sha256_nist56 :
    (sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toByteArray).toHex =
      "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" := by
  decide +kernel

theorem vec_sha256_len64 :
    (sha256 (repByte 64 0x61)).toHex =
      "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb" := by
  decide +kernel

theorem vec_sha512_empty :
    (sha512 ByteArray.empty).toHex =
      "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce" ++
      "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e" := by
  decide +kernel

theorem vec_sha512_abc :
    (sha512 "abc".toByteArray).toHex =
      "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a" ++
      "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f" := by
  decide +kernel

theorem vec_sha512_len111 :
    (sha512 (repByte 111 0x61)).toHex =
      "fa9121c7b32b9e01733d034cfc78cbf67f926c7ed83e82200ef8681819692176" ++
      "0b4beff48404df811b953828274461673c68d04e297b0eb7b2b4d60fc6b566a2" := by
  decide +kernel

theorem vec_sha512_nist112 :
    (sha512
      ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno" ++
       "ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu").toByteArray).toHex =
      "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018" ++
      "501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909" := by
  decide +kernel

theorem vec_sha512_len128 :
    (sha512 (repByte 128 0x61)).toHex =
      "b73d1929aa615934e61a871596b3f3b33359f42b8175602e89f7e06e5f658a24" ++
      "3667807ed300314b95cacdd579f3e33abdfbe351909519a846d465c59582f321" := by
  decide +kernel

theorem vec_hmac_tc1 :
    (hmacSha256 (repByte 20 0x0b) "Hi There".toByteArray).toHex =
      "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7" := by
  decide +kernel

theorem vec_hmac_tc2 :
    (hmacSha256 "Jefe".toByteArray "what do ya want for nothing?".toByteArray).toHex =
      "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843" := by
  decide +kernel

theorem vec_hmac_tc3 :
    (hmacSha256 (repByte 20 0xaa) (repByte 50 0xdd)).toHex =
      "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe" := by
  decide +kernel

theorem vec_hmac_tc4 :
    (hmacSha256
      (ByteArray.mk #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
        17, 18, 19, 20, 21, 22, 23, 24, 25])
      (repByte 50 0xcd)).toHex =
      "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b" := by
  decide +kernel

theorem vec_hmac_key64 :
    (hmacSha256 (repByte 64 0xaa) "Test key of exact block size".toByteArray).toHex =
      "18f5037a2b325991da10c624743684a7a0b726e7e1a9591317c34685535f97a4" := by
  decide +kernel

theorem vec_hmac_key65 :
    (hmacSha256 (repByte 65 0xaa) "Test key of block size plus one".toByteArray).toHex =
      "a51276bb2bb0ab7357c8f0f24e4284e70b418c25a47eaa307bea9222e124b43c" := by
  decide +kernel

theorem vec_hmac_tc6 :
    (hmacSha256 (repByte 131 0xaa)
      "Test Using Larger Than Block-Size Key - Hash Key First".toByteArray).toHex =
      "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54" := by
  decide +kernel

theorem vec_hmac_tc7 :
    (hmacSha256 (repByte 131 0xaa)
      ("This is a test using a larger than block-size key and a larger than " ++
       "block-size data. The key needs to be hashed before being used by the " ++
       "HMAC algorithm.").toByteArray).toHex =
      "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2" := by
  decide +kernel

theorem vec_fromBytes_invalid :
    Digest.fromBytes .sha256 ByteArray.empty = none ∧
    Digest.fromBytes .sha256 (repByte 31 0) = none ∧
    Digest.fromBytes .sha256 (repByte 33 0) = none ∧
    Digest.fromBytes .sha256 (repByte 64 0) = none ∧
    Digest.fromBytes .sha512 ByteArray.empty = none ∧
    Digest.fromBytes .sha512 (repByte 32 0) = none ∧
    Digest.fromBytes .sha512 (repByte 63 0) = none ∧
    Digest.fromBytes .sha512 (repByte 65 0) = none := by
  decide +kernel

theorem vec_fromHex_invalid :
    Digest.fromHex .sha256 "" = none ∧
    Digest.fromHex .sha256 (repChar 63 '0') = none ∧
    Digest.fromHex .sha256 (repChar 65 '0') = none ∧
    Digest.fromHex .sha256 (repChar 128 '0') = none ∧
    Digest.fromHex .sha512 "" = none ∧
    Digest.fromHex .sha512 (repChar 64 '0') = none ∧
    Digest.fromHex .sha512 (repChar 127 '0') = none ∧
    Digest.fromHex .sha512 (repChar 129 '0') = none ∧
    Digest.fromHex .sha256 (repChar 63 '0' ++ "/") = none ∧
    Digest.fromHex .sha256 (repChar 63 '0' ++ ":") = none ∧
    Digest.fromHex .sha256 (repChar 63 '0' ++ "@") = none ∧
    Digest.fromHex .sha256 (repChar 63 '0' ++ "G") = none ∧
    Digest.fromHex .sha256 (repChar 63 '0' ++ "`") = none ∧
    Digest.fromHex .sha256 (repChar 63 '0' ++ "g") = none ∧
    Digest.fromHex .sha256 (repChar 63 '0' ++ "\x00") = none ∧
    Digest.fromHex .sha256 (repChar 63 '0' ++ " ") = none ∧
    Digest.fromHex .sha256 (repChar 63 '0' ++ "\x7f") = none ∧
    Digest.fromHex .sha512 (repChar 127 '0' ++ "/") = none ∧
    Digest.fromHex .sha512 (repChar 127 '0' ++ "G") = none ∧
    Digest.fromHex .sha512 (repChar 127 '0' ++ "g") = none ∧
    (repChar 32 'é').utf8ByteSize = 64 ∧
    Digest.fromHex .sha256 (repChar 32 'é') = none ∧
    (repChar 64 'é').utf8ByteSize = 128 ∧
    Digest.fromHex .sha512 (repChar 64 'é') = none ∧
    (repChar 61 '0' ++ "\u212A").utf8ByteSize = 64 ∧
    Digest.fromHex .sha256 (repChar 61 '0' ++ "\u212A") = none ∧
    (repChar 125 '0' ++ "\u212A").utf8ByteSize = 128 ∧
    Digest.fromHex .sha512 (repChar 125 '0' ++ "\u212A") = none ∧
    (repChar 61 '0' ++ "\uFF10").utf8ByteSize = 64 ∧
    Digest.fromHex .sha256 (repChar 61 '0' ++ "\uFF10") = none ∧
    (repChar 125 '0' ++ "\uFF10").utf8ByteSize = 128 ∧
    Digest.fromHex .sha512 (repChar 125 '0' ++ "\uFF10") = none := by
  decide +kernel

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬(p % d = 0)

private def noDivFrom (p d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if p < d * d then true
    else if p % d == 0 then false
    else noDivFrom p (d + 1) fuel

def isPrimeB (p : Nat) : Bool :=
  if p < 2 then false else noDivFrom p 2 p

private theorem noDivFrom_sound (p d fuel : Nat) (hd : 2 ≤ d) (hbound : p ≤ d + fuel)
    (h : noDivFrom p d fuel = true) :
    ∀ k, d ≤ k → k * k ≤ p → p % k ≠ 0 := by
  induction fuel generalizing d with
  | zero =>
    intro k hdk hkk
    have h2k : 2 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    omega
  | succ f ih =>
    unfold noDivFrom at h
    by_cases hlt : p < d * d
    · intro k hdk hkk
      have hsq : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hlt, ↓reduceIte] at h
      by_cases hdvd : p % d = 0
      · simp [hdvd] at h
      · have hne : (p % d == 0) = false := beq_false_of_ne hdvd
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        intro k hdk hkk
        by_cases heq : k = d
        · subst heq; exact hdvd
        · exact ih (d + 1) (by omega) (by omega) h k (by omega) hkk

private theorem noDivFrom_complete (p d fuel : Nat) (hd : 2 ≤ d)
    (h : ∀ k, d ≤ k → k < p → p % k ≠ 0) :
    noDivFrom p d fuel = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ f ih =>
    unfold noDivFrom
    by_cases hlt : p < d * d
    · simp [hlt]
    · have h2d : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
      have hdp : d < p := by omega
      have hne : (p % d == 0) = false := beq_false_of_ne (h d (Nat.le_refl d) hdp)
      simp only [hlt, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih (d + 1) (by omega) fun k hdk hkp => h k (by omega) hkp

theorem isPrimeB_eq_true_iff (p : Nat) : isPrimeB p = true ↔ IsPrime p := by
  unfold isPrimeB IsPrime
  constructor
  · intro h
    by_cases hp : p < 2
    · simp [hp] at h
    · simp only [hp, ↓reduceIte] at h
      refine ⟨by omega, fun d hd hdp hdvd => ?_⟩
      have hsq := noDivFrom_sound p 2 p (by omega) (by omega) h
      have hmul : d * (p / d) = p := by
        have := Nat.div_add_mod p d
        omega
      have hq2 : 2 ≤ p / d := by
        cases hq : p / d with
        | zero => rw [hq, Nat.mul_zero] at hmul; omega
        | succ m =>
          cases m with
          | zero => rw [hq, Nat.mul_one] at hmul; omega
          | succ _ => omega
      by_cases hdq : d ≤ p / d
      · exact hsq d hd (by calc d * d ≤ d * (p / d) := Nat.mul_le_mul_left d hdq
                               _ = p := hmul) hdvd
      · have hqmod : p % (p / d) = 0 := by
          have : p / d ∣ p := ⟨d, by rw [Nat.mul_comm]; exact hmul.symm⟩
          exact Nat.mod_eq_zero_of_dvd this
        exact hsq (p / d) hq2 (by calc p / d * (p / d) ≤ d * (p / d) := Nat.mul_le_mul_right (p / d) (by omega)
                                       _ = p := hmul) hqmod
  · rintro ⟨hp, hdiv⟩
    have hnot : ¬(p < 2) := by omega
    simp only [hnot, ↓reduceIte]
    exact noDivFrom_complete p 2 p (by omega) hdiv

def fipsPrimes80 : List Nat := (List.range 410).filter isPrimeB

def fipsPrimes64 : List Nat := fipsPrimes80.take 64

def fipsPrimes8 : List Nat := fipsPrimes80.take 8

private theorem primesRange_spec (bound : Nat) :
    ((List.range bound).filter isPrimeB).Pairwise (· < ·) ∧
      ∀ p, p ∈ (List.range bound).filter isPrimeB ↔ p < bound ∧ IsPrime p := by
  refine ⟨List.Pairwise.filter _ List.pairwise_lt_range, fun p => ?_⟩
  simp [List.mem_filter, List.mem_range, isPrimeB_eq_true_iff]

private theorem filter_range_take_eq {a b n : Nat} (hab : a ≤ b)
    (hlen : ((List.range a).filter isPrimeB).length = n) :
    ((List.range b).filter isPrimeB).take n = (List.range a).filter isPrimeB := by
  have hb : b = a + (b - a) := by omega
  rw [hb, List.range_add, List.filter_append, List.take_left' hlen]

private theorem fipsPrimes64_eq_range :
    fipsPrimes64 = (List.range 312).filter isPrimeB :=
  filter_range_take_eq (by omega) (by decide +kernel)

private theorem fipsPrimes8_eq_range :
    fipsPrimes8 = (List.range 20).filter isPrimeB :=
  filter_range_take_eq (by omega) (by decide +kernel)

theorem fipsPrimes80_spec :
    fipsPrimes80.length = 80 ∧
    fipsPrimes80.Pairwise (· < ·) ∧
    ∀ p, p ∈ fipsPrimes80 ↔ p < 410 ∧ IsPrime p :=
  ⟨by decide +kernel, (primesRange_spec 410).1, (primesRange_spec 410).2⟩

theorem fipsPrimes64_spec :
    fipsPrimes64.length = 64 ∧
    fipsPrimes64.Pairwise (· < ·) ∧
    ∀ p, p ∈ fipsPrimes64 ↔ p < 312 ∧ IsPrime p := by
  have hlen : fipsPrimes64.length = 64 := by
    simp [fipsPrimes64, List.length_take, fipsPrimes80_spec.1]
  rw [fipsPrimes64_eq_range] at hlen ⊢
  exact ⟨hlen, (primesRange_spec 312).1, (primesRange_spec 312).2⟩

theorem fipsPrimes8_spec :
    fipsPrimes8.length = 8 ∧
    fipsPrimes8.Pairwise (· < ·) ∧
    ∀ p, p ∈ fipsPrimes8 ↔ p < 20 ∧ IsPrime p := by
  have hlen : fipsPrimes8.length = 8 := by
    simp [fipsPrimes8, List.length_take, fipsPrimes80_spec.1]
  rw [fipsPrimes8_eq_range] at hlen ⊢
  exact ⟨hlen, (primesRange_spec 20).1, (primesRange_spec 20).2⟩

def FracRootBracket (r w p c : Nat) : Prop :=
  c < 2 ^ w ∧
    ∃ n, (n * 2 ^ w + c) ^ r < p * 2 ^ (r * w) ∧
      p * 2 ^ (r * w) < (n * 2 ^ w + c + 1) ^ r

theorem fracRootBracket_intPart {r w p c n : Nat} (hc : c < 2 ^ w)
    (hlo : (n * 2 ^ w + c) ^ r < p * 2 ^ (r * w))
    (hhi : p * 2 ^ (r * w) < (n * 2 ^ w + c + 1) ^ r) :
    n ^ r < p ∧ p < (n + 1) ^ r := by
  have hscale : ∀ k, (k * 2 ^ w) ^ r = k ^ r * 2 ^ (r * w) := by
    intro k
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm w r]
  have h1 : n ^ r * 2 ^ (r * w) < p * 2 ^ (r * w) := by
    rw [← hscale n]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_add_right _ _) r) hlo
  have h2 : p * 2 ^ (r * w) < (n + 1) ^ r * 2 ^ (r * w) := by
    rw [← hscale (n + 1)]
    have hstep : n * 2 ^ w + c + 1 ≤ (n + 1) * 2 ^ w := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_left hstep r)
  exact ⟨Nat.lt_of_mul_lt_mul_right h1, Nat.lt_of_mul_lt_mul_right h2⟩

theorem fracRootBracket_unique {r w p c1 c2 : Nat}
    (h1 : FracRootBracket r w p c1) (h2 : FracRootBracket r w p c2) :
    c1 = c2 := by
  rcases h1 with ⟨hc1, n1, hlo1, hhi1⟩
  rcases h2 with ⟨hc2, n2, hlo2, hhi2⟩
  have hm : n1 * 2 ^ w + c1 = n2 * 2 ^ w + c2 := by
    by_cases hlt : n1 * 2 ^ w + c1 < n2 * 2 ^ w + c2
    · have : (n1 * 2 ^ w + c1 + 1) ^ r ≤ (n2 * 2 ^ w + c2) ^ r :=
        Nat.pow_le_pow_left (by omega) r
      omega
    · by_cases hgt : n2 * 2 ^ w + c2 < n1 * 2 ^ w + c1
      · have : (n2 * 2 ^ w + c2 + 1) ^ r ≤ (n1 * 2 ^ w + c1) ^ r :=
          Nat.pow_le_pow_left (by omega) r
        omega
      · omega
  have hmod := congrArg (· % 2 ^ w) hm
  rw [Nat.add_comm (n1 * 2 ^ w) c1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc1,
    Nat.add_comm (n2 * 2 ^ w) c2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc2] at hmod
  exact hmod

private def bsearchRoot (r target lo hi : Nat) : Nat → Nat
  | 0 => lo
  | fuel + 1 =>
    if lo + 1 ≥ hi then lo
    else
      let mid := (lo + hi) / 2
      if mid ^ r ≤ target then bsearchRoot r target mid hi fuel
      else bsearchRoot r target lo mid fuel

private def fipsScaledRoot (r w p : Nat) : Nat :=
  bsearchRoot r (p * 2 ^ (r * w)) 0 (p * 2 ^ w + 1) (w + 16)

private def fipsFracRoot (r w p : Nat) : Nat :=
  fipsScaledRoot r w p % 2 ^ w

private def checkScaledRoot (r w p : Nat) : Bool :=
  let s := fipsScaledRoot r w p
  let target := p * 2 ^ (r * w)
  decide (s ^ r < target) && decide (target < (s + 1) ^ r)

private theorem fracRootBracket_of_scaled {r w p : Nat}
    (h : checkScaledRoot r w p = true) :
    FracRootBracket r w p (fipsFracRoot r w p) := by
  unfold checkScaledRoot at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨Nat.mod_lt _ (Nat.two_pow_pos w), fipsScaledRoot r w p / 2 ^ w, ?_⟩
  have hdm : fipsScaledRoot r w p / 2 ^ w * 2 ^ w + fipsFracRoot r w p = fipsScaledRoot r w p := by
    unfold fipsFracRoot
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  simpa [hdm] using h

structure FipsState (W : Type) where
  h0 : W
  h1 : W
  h2 : W
  h3 : W
  h4 : W
  h5 : W
  h6 : W
  h7 : W

def FipsState.toList {W : Type} (s : FipsState W) : List W :=
  [s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7]

private def stateOfList {W : Type} (d : W) : List W → FipsState W
  | [h0, h1, h2, h3, h4, h5, h6, h7] =>
    { h0 := h0, h1 := h1, h2 := h2, h3 := h3, h4 := h4, h5 := h5, h6 := h6, h7 := h7 }
  | _ =>
    { h0 := d, h1 := d, h2 := d, h3 := d, h4 := d, h5 := d, h6 := d, h7 := d }

private theorem stateOfList_toList {W : Type} (d : W) (xs : List W) (h : xs.length = 8) :
    (stateOfList d xs).toList = xs := by
  match xs, h with
  | [_, _, _, _, _, _, _, _], _ => rfl

def fipsInit256 : FipsState UInt32 :=
  stateOfList 0 (fipsPrimes8.map fun p => UInt32.ofNat (fipsFracRoot 2 32 p))

private def fipsK256List : List UInt32 :=
  fipsPrimes64.map fun p => UInt32.ofNat (fipsFracRoot 3 32 p)

def fipsK256 (i : Nat) : UInt32 :=
  fipsK256List.getD i 0

def fipsInit512 : FipsState UInt64 :=
  stateOfList 0 (fipsPrimes8.map fun p => UInt64.ofNat (fipsFracRoot 2 64 p))

private def fipsK512List : List UInt64 :=
  fipsPrimes80.map fun p => UInt64.ofNat (fipsFracRoot 3 64 p)

def fipsK512 (i : Nat) : UInt64 :=
  fipsK512List.getD i 0

private theorem checkScaledRoot_init256 :
    fipsPrimes8.all (checkScaledRoot 2 32) = true := by
  decide +kernel

private theorem checkScaledRoot_k256 :
    fipsPrimes64.all (checkScaledRoot 3 32) = true := by
  decide +kernel

private theorem checkScaledRoot_init512 :
    fipsPrimes8.all (checkScaledRoot 2 64) = true := by
  decide +kernel

private theorem checkScaledRoot_k512 :
    fipsPrimes80.all (checkScaledRoot 3 64) = true := by
  decide +kernel

private theorem u32_ofNat_toNat_of_lt {x : Nat} (h : x < 2 ^ 32) : (UInt32.ofNat x).toNat = x :=
  Nat.mod_eq_of_lt h

private theorem u64_ofNat_toNat_of_lt {x : Nat} (h : x < 2 ^ 64) : (UInt64.ofNat x).toNat = x :=
  Nat.mod_eq_of_lt h

private theorem list_map_bracket_32 (r : Nat) (ps : List Nat) (n i : Nat)
    (hlen : ps.length = n) (hi : i < n)
    (hall : ps.all (checkScaledRoot r 32) = true) :
    FracRootBracket r 32 (ps.getD i 0)
      ((ps.map fun p => UInt32.ofNat (fipsFracRoot r 32 p)).getD i 0).toNat := by
  have hil : i < ps.length := by omega
  simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hil, Option.map_some,
    Option.getD_some]
  have hbr := fracRootBracket_of_scaled (List.all_eq_true.mp hall ps[i] (List.getElem_mem hil))
  rw [u32_ofNat_toNat_of_lt hbr.1]
  exact hbr

private theorem list_map_bracket_64 (r : Nat) (ps : List Nat) (n i : Nat)
    (hlen : ps.length = n) (hi : i < n)
    (hall : ps.all (checkScaledRoot r 64) = true) :
    FracRootBracket r 64 (ps.getD i 0)
      ((ps.map fun p => UInt64.ofNat (fipsFracRoot r 64 p)).getD i 0).toNat := by
  have hil : i < ps.length := by omega
  simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hil, Option.map_some,
    Option.getD_some]
  have hbr := fracRootBracket_of_scaled (List.all_eq_true.mp hall ps[i] (List.getElem_mem hil))
  rw [u64_ofNat_toNat_of_lt hbr.1]
  exact hbr

theorem fipsInit256_root_brackets (i : Nat) (hi : i < 8) :
    FracRootBracket 2 32 (fipsPrimes8.getD i 0) (fipsInit256.toList.getD i 0).toNat := by
  have hmap : fipsInit256.toList = fipsPrimes8.map fun p => UInt32.ofNat (fipsFracRoot 2 32 p) :=
    stateOfList_toList 0 _ (by simp [fipsPrimes8_spec.1])
  rw [hmap]
  exact list_map_bracket_32 2 fipsPrimes8 8 i fipsPrimes8_spec.1 hi checkScaledRoot_init256

theorem fipsK256_root_brackets (i : Nat) (hi : i < 64) :
    FracRootBracket 3 32 (fipsPrimes64.getD i 0) (fipsK256 i).toNat :=
  list_map_bracket_32 3 fipsPrimes64 64 i fipsPrimes64_spec.1 hi checkScaledRoot_k256

theorem fipsInit512_root_brackets (i : Nat) (hi : i < 8) :
    FracRootBracket 2 64 (fipsPrimes8.getD i 0) (fipsInit512.toList.getD i 0).toNat := by
  have hmap : fipsInit512.toList = fipsPrimes8.map fun p => UInt64.ofNat (fipsFracRoot 2 64 p) :=
    stateOfList_toList 0 _ (by simp [fipsPrimes8_spec.1])
  rw [hmap]
  exact list_map_bracket_64 2 fipsPrimes8 8 i fipsPrimes8_spec.1 hi checkScaledRoot_init512

theorem fipsK512_root_brackets (i : Nat) (hi : i < 80) :
    FracRootBracket 3 64 (fipsPrimes80.getD i 0) (fipsK512 i).toNat :=
  list_map_bracket_64 3 fipsPrimes80 80 i fipsPrimes80_spec.1 hi checkScaledRoot_k512

theorem fipsK256_default (i : Nat) (hi : 64 ≤ i) : fipsK256 i = 0 := by
  unfold fipsK256 fipsK256List
  have hge : fipsPrimes64.length ≤ i := by rw [fipsPrimes64_spec.1]; exact hi
  simp only [List.getD, List.getElem?_map, List.getElem?_eq_none hge, Option.map_none,
    Option.getD_none]

theorem fipsK512_default (i : Nat) (hi : 80 ≤ i) : fipsK512 i = 0 := by
  unfold fipsK512 fipsK512List
  have hge : fipsPrimes80.length ≤ i := by rw [fipsPrimes80_spec.1]; exact hi
  simp only [List.getD, List.getElem?_map, List.getElem?_eq_none hge, Option.map_none,
    Option.getD_none]

def fipsRotr32 (x : UInt32) (n : Nat) : UInt32 :=
  UInt32.ofBitVec (x.toBitVec.rotateRight n)

def fipsRotr64 (x : UInt64) (n : Nat) : UInt64 :=
  UInt64.ofBitVec (x.toBitVec.rotateRight n)

def fipsCh32 (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def fipsMaj32 (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def fipsBigS0_32 (x : UInt32) : UInt32 :=
  fipsRotr32 x 2 ^^^ fipsRotr32 x 13 ^^^ fipsRotr32 x 22

def fipsBigS1_32 (x : UInt32) : UInt32 :=
  fipsRotr32 x 6 ^^^ fipsRotr32 x 11 ^^^ fipsRotr32 x 25

def fipsSmlS0_32 (x : UInt32) : UInt32 :=
  fipsRotr32 x 7 ^^^ fipsRotr32 x 18 ^^^ (x >>> 3)

def fipsSmlS1_32 (x : UInt32) : UInt32 :=
  fipsRotr32 x 17 ^^^ fipsRotr32 x 19 ^^^ (x >>> 10)

def fipsCh64 (x y z : UInt64) : UInt64 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def fipsMaj64 (x y z : UInt64) : UInt64 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def fipsBigS0_64 (x : UInt64) : UInt64 :=
  fipsRotr64 x 28 ^^^ fipsRotr64 x 34 ^^^ fipsRotr64 x 39

def fipsBigS1_64 (x : UInt64) : UInt64 :=
  fipsRotr64 x 14 ^^^ fipsRotr64 x 18 ^^^ fipsRotr64 x 41

def fipsSmlS0_64 (x : UInt64) : UInt64 :=
  fipsRotr64 x 1 ^^^ fipsRotr64 x 8 ^^^ (x >>> 7)

def fipsSmlS1_64 (x : UInt64) : UInt64 :=
  fipsRotr64 x 19 ^^^ fipsRotr64 x 61 ^^^ (x >>> 6)

private def fipsByteAt (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs[i] else 0

private def fipsReadU32BE (bs : ByteArray) (off : Nat) : UInt32 :=
  ((fipsByteAt bs off).toUInt32 <<< 24) |||
  ((fipsByteAt bs (off + 1)).toUInt32 <<< 16) |||
  ((fipsByteAt bs (off + 2)).toUInt32 <<< 8) |||
  (fipsByteAt bs (off + 3)).toUInt32

private def fipsReadU64BE (bs : ByteArray) (off : Nat) : UInt64 :=
  ((fipsByteAt bs off).toUInt64 <<< 56) |||
  ((fipsByteAt bs (off + 1)).toUInt64 <<< 48) |||
  ((fipsByteAt bs (off + 2)).toUInt64 <<< 40) |||
  ((fipsByteAt bs (off + 3)).toUInt64 <<< 32) |||
  ((fipsByteAt bs (off + 4)).toUInt64 <<< 24) |||
  ((fipsByteAt bs (off + 5)).toUInt64 <<< 16) |||
  ((fipsByteAt bs (off + 6)).toUInt64 <<< 8) |||
  (fipsByteAt bs (off + 7)).toUInt64

def fipsSchedule256 (m : Nat → UInt32) : Nat → UInt32
  | t =>
    if _ : t < 16 then m t
    else
      fipsSmlS1_32 (fipsSchedule256 m (t - 2)) +
      fipsSchedule256 m (t - 7) +
      fipsSmlS0_32 (fipsSchedule256 m (t - 15)) +
      fipsSchedule256 m (t - 16)

def fipsRounds256 (m : Nat → UInt32) : Nat → Nat → FipsState UInt32 → FipsState UInt32
  | 0, _, s => s
  | rem + 1, idx, s =>
    let t1 := s.h7 + fipsBigS1_32 s.h4 + fipsCh32 s.h4 s.h5 s.h6 +
      fipsK256 idx + fipsSchedule256 m idx
    let t2 := fipsBigS0_32 s.h0 + fipsMaj32 s.h0 s.h1 s.h2
    fipsRounds256 m rem (idx + 1)
      { h0 := t1 + t2, h1 := s.h0, h2 := s.h1, h3 := s.h2
        h4 := s.h3 + t1, h5 := s.h4, h6 := s.h5, h7 := s.h6 }

def fipsCompress256 (s : FipsState UInt32) (bs : ByteArray) (off : Nat) : FipsState UInt32 :=
  let m := fun i => fipsReadU32BE bs (off + 4 * i)
  let r := fipsRounds256 m 64 0 s
  { h0 := s.h0 + r.h0, h1 := s.h1 + r.h1, h2 := s.h2 + r.h2, h3 := s.h3 + r.h3
    h4 := s.h4 + r.h4, h5 := s.h5 + r.h5, h6 := s.h6 + r.h6, h7 := s.h7 + r.h7 }

def fipsCompressBlocks256 (bs : ByteArray) : Nat → Nat → FipsState UInt32 → FipsState UInt32
  | 0, _, st => st
  | rem + 1, off, st =>
    fipsCompressBlocks256 bs rem (off + 64) (fipsCompress256 st bs off)

def textbookSha256 (msg : ByteArray) : Digest :=
  let pad := textbookPad256 0 msg
  let st := fipsCompressBlocks256 pad (pad.size / 64) 0 fipsInit256
  .sha256 st.h0 st.h1 st.h2 st.h3 st.h4 st.h5 st.h6 st.h7

def fipsSchedule512 (m : Nat → UInt64) : Nat → UInt64
  | t =>
    if _ : t < 16 then m t
    else
      fipsSmlS1_64 (fipsSchedule512 m (t - 2)) +
      fipsSchedule512 m (t - 7) +
      fipsSmlS0_64 (fipsSchedule512 m (t - 15)) +
      fipsSchedule512 m (t - 16)

def fipsRounds512 (m : Nat → UInt64) : Nat → Nat → FipsState UInt64 → FipsState UInt64
  | 0, _, s => s
  | rem + 1, idx, s =>
    let t1 := s.h7 + fipsBigS1_64 s.h4 + fipsCh64 s.h4 s.h5 s.h6 +
      fipsK512 idx + fipsSchedule512 m idx
    let t2 := fipsBigS0_64 s.h0 + fipsMaj64 s.h0 s.h1 s.h2
    fipsRounds512 m rem (idx + 1)
      { h0 := t1 + t2, h1 := s.h0, h2 := s.h1, h3 := s.h2
        h4 := s.h3 + t1, h5 := s.h4, h6 := s.h5, h7 := s.h6 }

def fipsCompress512 (s : FipsState UInt64) (bs : ByteArray) (off : Nat) : FipsState UInt64 :=
  let m := fun i => fipsReadU64BE bs (off + 8 * i)
  let r := fipsRounds512 m 80 0 s
  { h0 := s.h0 + r.h0, h1 := s.h1 + r.h1, h2 := s.h2 + r.h2, h3 := s.h3 + r.h3
    h4 := s.h4 + r.h4, h5 := s.h5 + r.h5, h6 := s.h6 + r.h6, h7 := s.h7 + r.h7 }

def fipsCompressBlocks512 (bs : ByteArray) : Nat → Nat → FipsState UInt64 → FipsState UInt64
  | 0, _, st => st
  | rem + 1, off, st =>
    fipsCompressBlocks512 bs rem (off + 128) (fipsCompress512 st bs off)

def textbookSha512 (msg : ByteArray) : Digest :=
  let pad := textbookPad512 msg
  let st := fipsCompressBlocks512 pad (pad.size / 128) 0 fipsInit512
  .sha512 st.h0 st.h1 st.h2 st.h3 st.h4 st.h5 st.h6 st.h7

private def toFipsState256 (s : Impl.State256) : FipsState UInt32 :=
  { h0 := s.h0, h1 := s.h1, h2 := s.h2, h3 := s.h3
    h4 := s.h4, h5 := s.h5, h6 := s.h6, h7 := s.h7 }

private def toFipsState512 (s : Impl.State512) : FipsState UInt64 :=
  { h0 := s.h0, h1 := s.h1, h2 := s.h2, h3 := s.h3
    h4 := s.h4, h5 := s.h5, h6 := s.h6, h7 := s.h7 }

private def checkListEq {α : Type} [BEq α] (f : Nat → α) : Nat → List α → Bool
  | _, [] => true
  | i, x :: xs => (f i == x) && checkListEq f (i + 1) xs

private theorem eq_of_checkListEq {α : Type} [BEq α] [LawfulBEq α] (f : Nat → α) (d : α)
    (base : Nat) (xs : List α) (h : checkListEq f base xs = true) :
    ∀ k, k < xs.length → f (base + k) = xs.getD k d := by
  induction xs generalizing base with
  | nil => intro k hk; cases hk
  | cons x rest ih =>
    unfold checkListEq at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have := ih (base + 1) h.2 k' hk'
      simpa [Nat.add_assoc, Nat.add_comm 1 k'] using this

private theorem init256_eq_fips : toFipsState256 Impl.init256 = fipsInit256 := by
  have h : (toFipsState256 Impl.init256).toList = fipsInit256.toList := by decide +kernel
  cases hf : fipsInit256
  rw [hf] at h
  simp only [toFipsState256, FipsState.toList, List.cons.injEq, and_true] at h ⊢
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem init512_eq_fips : toFipsState512 Impl.init512 = fipsInit512 := by
  have h : (toFipsState512 Impl.init512).toList = fipsInit512.toList := by decide +kernel
  cases hf : fipsInit512
  rw [hf] at h
  simp only [toFipsState512, FipsState.toList, List.cons.injEq, and_true] at h ⊢
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem k256_ge_64 (i : Nat) (hi : 64 ≤ i) : Impl.k256 i = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rfl

private theorem k512_ge_80 (i : Nat) (hi : 80 ≤ i) : Impl.k512 i = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rfl

private theorem k256_eq_fips (i : Nat) : Impl.k256 i = fipsK256 i := by
  by_cases hi : i < 64
  · have hchk : checkListEq Impl.k256 0 fipsK256List = true := by decide +kernel
    have hlen : fipsK256List.length = 64 := by simp [fipsK256List, fipsPrimes64_spec.1]
    simpa [fipsK256] using eq_of_checkListEq Impl.k256 0 0 fipsK256List hchk i (by omega)
  · rw [k256_ge_64 i (by omega), fipsK256_default i (by omega)]

private theorem k512_eq_fips (i : Nat) : Impl.k512 i = fipsK512 i := by
  by_cases hi : i < 80
  · have hchk : checkListEq Impl.k512 0 fipsK512List = true := by decide +kernel
    have hlen : fipsK512List.length = 80 := by simp [fipsK512List, fipsPrimes80_spec.1]
    simpa [fipsK512] using eq_of_checkListEq Impl.k512 0 0 fipsK512List hchk i (by omega)
  · rw [k512_ge_80 i (by omega), fipsK512_default i (by omega)]

private theorem bv_rotr_eq {w : Nat} (x : BitVec w) (n : Nat) (hlt : n < w) :
    (x >>> n) ||| (x <<< (w - n)) = x.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmod : n % w = n := Nat.mod_eq_of_lt hlt
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_rotateRight, hmod, hi, decide_true, Bool.true_and]
  by_cases h : i < w - n
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge x (n + i) (by omega)]

private theorem u32_rotr_eq (x n : UInt32) (hpos : 0 < n.toNat) (hlt : n.toNat < 32) :
    (x >>> n) ||| (x <<< (32 - n)) = fipsRotr32 x n.toNat := by
  apply UInt32.toBitVec_inj.mp
  unfold fipsRotr32
  have h1 : n.toNat % 32 = n.toNat := Nat.mod_eq_of_lt hlt
  have h2 : (4294967296 - n.toNat) % 32 = 32 - n.toNat := by omega
  simpa [BitVec.ushiftRight_eq, BitVec.shiftLeft_eq, h1, h2] using bv_rotr_eq x.toBitVec n.toNat hlt

private theorem u64_rotr_eq (x n : UInt64) (hpos : 0 < n.toNat) (hlt : n.toNat < 64) :
    (x >>> n) ||| (x <<< (64 - n)) = fipsRotr64 x n.toNat := by
  apply UInt64.toBitVec_inj.mp
  unfold fipsRotr64
  have h1 : n.toNat % 64 = n.toNat := Nat.mod_eq_of_lt hlt
  have h2 : (18446744073709551616 - n.toNat) % 64 = 64 - n.toNat := by omega
  simpa [BitVec.ushiftRight_eq, BitVec.shiftLeft_eq, h1, h2] using bv_rotr_eq x.toBitVec n.toNat hlt

private theorem bigS0_32_eq_fips (x : UInt32) : Impl.bigS0_32 x = fipsBigS0_32 x := by
  change ((x >>> 2) ||| (x <<< (32 - 2))) ^^^
         ((x >>> 13) ||| (x <<< (32 - 13))) ^^^
         ((x >>> 22) ||| (x <<< (32 - 22))) = fipsBigS0_32 x
  unfold fipsBigS0_32
  rw [u32_rotr_eq x 2 (by decide) (by decide), u32_rotr_eq x 13 (by decide) (by decide),
    u32_rotr_eq x 22 (by decide) (by decide)]
  rfl

private theorem bigS1_32_eq_fips (x : UInt32) : Impl.bigS1_32 x = fipsBigS1_32 x := by
  change ((x >>> 6) ||| (x <<< (32 - 6))) ^^^
         ((x >>> 11) ||| (x <<< (32 - 11))) ^^^
         ((x >>> 25) ||| (x <<< (32 - 25))) = fipsBigS1_32 x
  unfold fipsBigS1_32
  rw [u32_rotr_eq x 6 (by decide) (by decide), u32_rotr_eq x 11 (by decide) (by decide),
    u32_rotr_eq x 25 (by decide) (by decide)]
  rfl

private theorem smlS0_32_eq_fips (x : UInt32) : Impl.smlS0_32 x = fipsSmlS0_32 x := by
  change ((x >>> 7) ||| (x <<< (32 - 7))) ^^^
         ((x >>> 18) ||| (x <<< (32 - 18))) ^^^
         (x >>> 3) = fipsSmlS0_32 x
  unfold fipsSmlS0_32
  rw [u32_rotr_eq x 7 (by decide) (by decide), u32_rotr_eq x 18 (by decide) (by decide)]
  rfl

private theorem smlS1_32_eq_fips (x : UInt32) : Impl.smlS1_32 x = fipsSmlS1_32 x := by
  change ((x >>> 17) ||| (x <<< (32 - 17))) ^^^
         ((x >>> 19) ||| (x <<< (32 - 19))) ^^^
         (x >>> 10) = fipsSmlS1_32 x
  unfold fipsSmlS1_32
  rw [u32_rotr_eq x 17 (by decide) (by decide), u32_rotr_eq x 19 (by decide) (by decide)]
  rfl

private theorem bigS0_64_eq_fips (x : UInt64) : Impl.bigS0_64 x = fipsBigS0_64 x := by
  change ((x >>> 28) ||| (x <<< (64 - 28))) ^^^
         ((x >>> 34) ||| (x <<< (64 - 34))) ^^^
         ((x >>> 39) ||| (x <<< (64 - 39))) = fipsBigS0_64 x
  unfold fipsBigS0_64
  rw [u64_rotr_eq x 28 (by decide) (by decide), u64_rotr_eq x 34 (by decide) (by decide),
    u64_rotr_eq x 39 (by decide) (by decide)]
  rfl

private theorem bigS1_64_eq_fips (x : UInt64) : Impl.bigS1_64 x = fipsBigS1_64 x := by
  change ((x >>> 14) ||| (x <<< (64 - 14))) ^^^
         ((x >>> 18) ||| (x <<< (64 - 18))) ^^^
         ((x >>> 41) ||| (x <<< (64 - 41))) = fipsBigS1_64 x
  unfold fipsBigS1_64
  rw [u64_rotr_eq x 14 (by decide) (by decide), u64_rotr_eq x 18 (by decide) (by decide),
    u64_rotr_eq x 41 (by decide) (by decide)]
  rfl

private theorem smlS0_64_eq_fips (x : UInt64) : Impl.smlS0_64 x = fipsSmlS0_64 x := by
  change ((x >>> 1) ||| (x <<< (64 - 1))) ^^^
         ((x >>> 8) ||| (x <<< (64 - 8))) ^^^
         (x >>> 7) = fipsSmlS0_64 x
  unfold fipsSmlS0_64
  rw [u64_rotr_eq x 1 (by decide) (by decide), u64_rotr_eq x 8 (by decide) (by decide)]
  rfl

private theorem smlS1_64_eq_fips (x : UInt64) : Impl.smlS1_64 x = fipsSmlS1_64 x := by
  change ((x >>> 19) ||| (x <<< (64 - 19))) ^^^
         ((x >>> 61) ||| (x <<< (64 - 61))) ^^^
         (x >>> 6) = fipsSmlS1_64 x
  unfold fipsSmlS1_64
  rw [u64_rotr_eq x 19 (by decide) (by decide), u64_rotr_eq x 61 (by decide) (by decide)]
  rfl

private theorem schedule256_eq_fips (m : Nat → UInt32) (t : Nat) :
    schedule256 m t = fipsSchedule256 m t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rw [schedule256, fipsSchedule256]
    by_cases ht : t < 16
    · simp [ht]
    · simp only [ht, ↓reduceDIte]
      rw [smlS1_32_eq_fips, smlS0_32_eq_fips,
        ih (t - 2) (by omega), ih (t - 7) (by omega),
        ih (t - 15) (by omega), ih (t - 16) (by omega)]

private theorem textbookRounds256_eq_fips (m : Nat → UInt32) (rem idx : Nat) (s : Impl.State256) :
    toFipsState256 (textbookRounds256 m rem idx s) =
      fipsRounds256 m rem idx (toFipsState256 s) := by
  induction rem generalizing idx s with
  | zero => rfl
  | succ r ih =>
    unfold textbookRounds256 fipsRounds256
    dsimp only
    rw [ih]
    have hch : Impl.ch32 s.h4 s.h5 s.h6 = fipsCh32 s.h4 s.h5 s.h6 := rfl
    have hmaj : Impl.maj32 s.h0 s.h1 s.h2 = fipsMaj32 s.h0 s.h1 s.h2 := rfl
    simp only [toFipsState256, bigS0_32_eq_fips, bigS1_32_eq_fips, hch, hmaj,
      k256_eq_fips, schedule256_eq_fips]

private theorem compressBlockFn256_eq_fips (s : Impl.State256) (bs : ByteArray) (off : Nat) :
    toFipsState256 (Impl.compressBlockFn256 s (fun j => Impl.byteAt bs (off + j))) =
      fipsCompress256 (toFipsState256 s) bs off := by
  let m : Nat → UInt32 := fun i => fipsReadU32BE bs (off + 4 * i)
  have hm : ∀ i < 16,
      Impl.readU32BEFn (fun j => Impl.byteAt bs (off + j)) (4 * i) = schedule256 m i := by
    intro i hi
    rw [schedule256]
    simp only [hi, ↓reduceDIte]
    unfold Impl.readU32BEFn m fipsReadU32BE
    simp only [← Nat.add_assoc]
    rfl
  unfold Impl.compressBlockFn256 fipsCompress256
  dsimp only
  have hr : Impl.rounds256 64 0 s.h0 s.h1 s.h2 s.h3 s.h4 s.h5 s.h6 s.h7
      (Impl.readU32BEFn (fun j => Impl.byteAt bs (off + j)) 0)
      (Impl.readU32BEFn (fun j => Impl.byteAt bs (off + j)) 4)
      (Impl.readU32BEFn (fun j => Impl.byteAt bs (off + j)) 8)
      (Impl.readU32BEFn (fun j => Impl.byteAt bs (off + j)) 12)
      (Impl.readU32BEFn (fun j => Impl.byteAt bs (off + j)) 16)
      (Impl.readU32BEFn (fun j => Impl.byteAt bs (off + j)) 20)
      (Impl.readU32BEFn (fun j => Impl.byteAt bs (off + j)) 24)
      (Impl.readU32BEFn (fun j => Impl.byteAt bs (off + j)) 28)
      (Impl.readU32BEFn (fun j => Impl.byteAt bs (off + j)) 32)
      (Impl.readU32BEFn (fun j => Impl.byteAt bs (off + j)) 36)
      (Impl.readU32BEFn (fun j => Impl.byteAt bs (off + j)) 40)
      (Impl.readU32BEFn (fun j => Impl.byteAt bs (off + j)) 44)
      (Impl.readU32BEFn (fun j => Impl.byteAt bs (off + j)) 48)
      (Impl.readU32BEFn (fun j => Impl.byteAt bs (off + j)) 52)
      (Impl.readU32BEFn (fun j => Impl.byteAt bs (off + j)) 56)
      (Impl.readU32BEFn (fun j => Impl.byteAt bs (off + j)) 60) =
      textbookRounds256 m 64 0 s := by
    rw [hm 0 (by omega), hm 1 (by omega), hm 2 (by omega), hm 3 (by omega),
      hm 4 (by omega), hm 5 (by omega), hm 6 (by omega), hm 7 (by omega),
      hm 8 (by omega), hm 9 (by omega), hm 10 (by omega), hm 11 (by omega),
      hm 12 (by omega), hm 13 (by omega), hm 14 (by omega), hm 15 (by omega)]
    exact rounds256_schedule_eq m 64 0 s.h0 s.h1 s.h2 s.h3 s.h4 s.h5 s.h6 s.h7
  have hrf : toFipsState256 (textbookRounds256 m 64 0 s) =
      fipsRounds256 m 64 0 (toFipsState256 s) :=
    textbookRounds256_eq_fips m 64 0 s
  rw [hr]
  cases htr : textbookRounds256 m 64 0 s
  rw [htr] at hrf
  rw [← hrf]
  rfl

private theorem compressFull256_eq_fips (bs : ByteArray) (n off : Nat) (st : Impl.State256) :
    toFipsState256 (Impl.compressFull256 bs n off st) =
      fipsCompressBlocks256 bs n off (toFipsState256 st) := by
  induction n generalizing off st with
  | zero => rfl
  | succ k ih =>
    unfold Impl.compressFull256 fipsCompressBlocks256
    rw [ih, compressBlockFn256_eq_fips]

theorem sha256_eq_textbook (msg : ByteArray) :
    sha256 msg = textbookSha256 msg := by
  change Digest.sha256
    (Impl.sha256WithState Impl.init256 0 msg).h0
    (Impl.sha256WithState Impl.init256 0 msg).h1
    (Impl.sha256WithState Impl.init256 0 msg).h2
    (Impl.sha256WithState Impl.init256 0 msg).h3
    (Impl.sha256WithState Impl.init256 0 msg).h4
    (Impl.sha256WithState Impl.init256 0 msg).h5
    (Impl.sha256WithState Impl.init256 0 msg).h6
    (Impl.sha256WithState Impl.init256 0 msg).h7 = textbookSha256 msg
  have hst : toFipsState256 (Impl.sha256WithState Impl.init256 0 msg) =
      fipsCompressBlocks256 (textbookPad256 0 msg) ((textbookPad256 0 msg).size / 64) 0
        fipsInit256 := by
    rw [pad256_eq_textbook, compressFull256_eq_fips, init256_eq_fips]
  unfold textbookSha256
  dsimp only
  rw [← hst]
  rfl

private theorem schedule512_eq_fips (m : Nat → UInt64) (t : Nat) :
    schedule512 m t = fipsSchedule512 m t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rw [schedule512, fipsSchedule512]
    by_cases ht : t < 16
    · simp [ht]
    · simp only [ht, ↓reduceDIte]
      rw [smlS1_64_eq_fips, smlS0_64_eq_fips,
        ih (t - 2) (by omega), ih (t - 7) (by omega),
        ih (t - 15) (by omega), ih (t - 16) (by omega)]

private theorem textbookRounds512_eq_fips (m : Nat → UInt64) (rem idx : Nat) (s : Impl.State512) :
    toFipsState512 (textbookRounds512 m rem idx s) =
      fipsRounds512 m rem idx (toFipsState512 s) := by
  induction rem generalizing idx s with
  | zero => rfl
  | succ r ih =>
    unfold textbookRounds512 fipsRounds512
    dsimp only
    rw [ih]
    have hch : Impl.ch64 s.h4 s.h5 s.h6 = fipsCh64 s.h4 s.h5 s.h6 := rfl
    have hmaj : Impl.maj64 s.h0 s.h1 s.h2 = fipsMaj64 s.h0 s.h1 s.h2 := rfl
    simp only [toFipsState512, bigS0_64_eq_fips, bigS1_64_eq_fips, hch, hmaj,
      k512_eq_fips, schedule512_eq_fips]

private theorem compressBlockFn512_eq_fips (s : Impl.State512) (bs : ByteArray) (off : Nat) :
    toFipsState512 (Impl.compressBlockFn512 s (fun j => Impl.byteAt bs (off + j))) =
      fipsCompress512 (toFipsState512 s) bs off := by
  let m : Nat → UInt64 := fun i => fipsReadU64BE bs (off + 8 * i)
  have hm : ∀ i < 16,
      Impl.readU64BEFn (fun j => Impl.byteAt bs (off + j)) (8 * i) = schedule512 m i := by
    intro i hi
    rw [schedule512]
    simp only [hi, ↓reduceDIte]
    unfold Impl.readU64BEFn m fipsReadU64BE
    simp only [← Nat.add_assoc]
    rfl
  unfold Impl.compressBlockFn512 fipsCompress512
  dsimp only
  have hr : Impl.rounds512 80 0 s.h0 s.h1 s.h2 s.h3 s.h4 s.h5 s.h6 s.h7
      (Impl.readU64BEFn (fun j => Impl.byteAt bs (off + j)) 0)
      (Impl.readU64BEFn (fun j => Impl.byteAt bs (off + j)) 8)
      (Impl.readU64BEFn (fun j => Impl.byteAt bs (off + j)) 16)
      (Impl.readU64BEFn (fun j => Impl.byteAt bs (off + j)) 24)
      (Impl.readU64BEFn (fun j => Impl.byteAt bs (off + j)) 32)
      (Impl.readU64BEFn (fun j => Impl.byteAt bs (off + j)) 40)
      (Impl.readU64BEFn (fun j => Impl.byteAt bs (off + j)) 48)
      (Impl.readU64BEFn (fun j => Impl.byteAt bs (off + j)) 56)
      (Impl.readU64BEFn (fun j => Impl.byteAt bs (off + j)) 64)
      (Impl.readU64BEFn (fun j => Impl.byteAt bs (off + j)) 72)
      (Impl.readU64BEFn (fun j => Impl.byteAt bs (off + j)) 80)
      (Impl.readU64BEFn (fun j => Impl.byteAt bs (off + j)) 88)
      (Impl.readU64BEFn (fun j => Impl.byteAt bs (off + j)) 96)
      (Impl.readU64BEFn (fun j => Impl.byteAt bs (off + j)) 104)
      (Impl.readU64BEFn (fun j => Impl.byteAt bs (off + j)) 112)
      (Impl.readU64BEFn (fun j => Impl.byteAt bs (off + j)) 120) =
      textbookRounds512 m 80 0 s := by
    rw [hm 0 (by omega), hm 1 (by omega), hm 2 (by omega), hm 3 (by omega),
      hm 4 (by omega), hm 5 (by omega), hm 6 (by omega), hm 7 (by omega),
      hm 8 (by omega), hm 9 (by omega), hm 10 (by omega), hm 11 (by omega),
      hm 12 (by omega), hm 13 (by omega), hm 14 (by omega), hm 15 (by omega)]
    exact rounds512_schedule_eq m 80 0 s.h0 s.h1 s.h2 s.h3 s.h4 s.h5 s.h6 s.h7
  have hrf : toFipsState512 (textbookRounds512 m 80 0 s) =
      fipsRounds512 m 80 0 (toFipsState512 s) :=
    textbookRounds512_eq_fips m 80 0 s
  rw [hr]
  cases htr : textbookRounds512 m 80 0 s
  rw [htr] at hrf
  rw [← hrf]
  rfl

private theorem compressFull512_eq_fips (bs : ByteArray) (n off : Nat) (st : Impl.State512) :
    toFipsState512 (Impl.compressFull512 bs n off st) =
      fipsCompressBlocks512 bs n off (toFipsState512 st) := by
  induction n generalizing off st with
  | zero => rfl
  | succ k ih =>
    unfold Impl.compressFull512 fipsCompressBlocks512
    rw [ih, compressBlockFn512_eq_fips]

theorem sha512_eq_textbook (msg : ByteArray) :
    sha512 msg = textbookSha512 msg := by
  change Digest.sha512
    (Impl.sha512State msg).h0
    (Impl.sha512State msg).h1
    (Impl.sha512State msg).h2
    (Impl.sha512State msg).h3
    (Impl.sha512State msg).h4
    (Impl.sha512State msg).h5
    (Impl.sha512State msg).h6
    (Impl.sha512State msg).h7 = textbookSha512 msg
  have hst : toFipsState512 (Impl.sha512State msg) =
      fipsCompressBlocks512 (textbookPad512 msg) ((textbookPad512 msg).size / 128) 0
        fipsInit512 := by
    rw [pad512_eq_textbook, compressFull512_eq_fips, init512_eq_fips]
  unfold textbookSha512
  dsimp only
  rw [← hst]
  rfl

instance : LawfulBEq HashAlg where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

instance : Std.TransOrd HashAlg where
  eq_swap {a b} := by cases a <;> cases b <;> rfl
  isLE_trans {a b c} hab hbc := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact hab | exact hbc

instance : Std.LawfulEqOrd HashAlg where
  eq_of_compare {a b} h := by cases a <;> cases b <;> first | rfl | cases h

instance : LawfulBEq Digest where
  eq_of_beq {a b} h := by
    cases a <;> cases b
    · change instBEqDigest.beq _ _ = true at h
      simp only [instBEqDigest.beq, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl
    · cases h
    · cases h
    · change instBEqDigest.beq _ _ = true at h
      simp only [instBEqDigest.beq, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl
  rfl {a} := by
    cases a <;> (change instBEqDigest.beq _ _ = true; simp [instBEqDigest.beq])

private theorem nat_compare_div_mod (a b base : Nat) (hb : 0 < base) :
    compare a b = (compare (a / base) (b / base)).then (compare (a % base) (b % base)) := by
  have ha := Nat.div_add_mod a base
  have hbm := Nat.div_add_mod b base
  have hma := Nat.mod_lt a hb
  have hmb := Nat.mod_lt b hb
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : a / base < b / base
  · have hmul : base * (a / base + 1) ≤ base * (b / base) := Nat.mul_le_mul_left base h1
    rw [Nat.mul_add, Nat.mul_one] at hmul
    simp [h1, show a < b by omega]
  · by_cases h2 : a / base = b / base
    · rw [h2] at ha
      by_cases h3 : a % base < b % base
      · simp [h2, h3, show a < b by omega]
      · by_cases h4 : a % base = b % base
        · simp [show a = b by omega]
        · simp [h2, h3, h4, show ¬(a < b) by omega, show a ≠ b by omega]
    · have hmul : base * (b / base + 1) ≤ base * (a / base) := Nat.mul_le_mul_left base (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      simp [h1, h2, show ¬(a < b) by omega, show a ≠ b by omega]

private theorem u8_cmp_nat (a b : UInt8) : compare a b = compare a.toNat b.toNat := by
  simp [compare, compareOfLessAndEq, UInt8.lt_iff_toNat_lt, UInt8.toNat_inj]

private theorem u32_cmp_nat (a b : UInt32) : compare a b = compare a.toNat b.toNat := by
  simp [compare, compareOfLessAndEq, UInt32.lt_iff_toNat_lt, UInt32.toNat_inj]

private theorem u64_cmp_nat (a b : UInt64) : compare a b = compare a.toNat b.toNat := by
  simp [compare, compareOfLessAndEq, UInt64.lt_iff_toNat_lt, UInt64.toNat_inj]

private theorem u32Byte_toNat (w s : UInt32) (hs : s.toNat < 32) :
    (Impl.u32Byte w s).toNat = (w.toNat / 2 ^ s.toNat) % 256 := by
  simp [Impl.u32Byte, UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]

private theorem u32_cmp_bytes (a b : UInt32) :
    compare a b =
      (compare (Impl.u32Byte a 24) (Impl.u32Byte b 24)).then
        ((compare (Impl.u32Byte a 16) (Impl.u32Byte b 16)).then
          ((compare (Impl.u32Byte a 8) (Impl.u32Byte b 8)).then
            (compare (Impl.u32Byte a 0) (Impl.u32Byte b 0)))) := by
  rw [u32_cmp_nat, nat_compare_div_mod a.toNat b.toNat 256 (by decide),
    nat_compare_div_mod (a.toNat / 256) (b.toNat / 256) 256 (by decide),
    nat_compare_div_mod (a.toNat / 256 / 256) (b.toNat / 256 / 256) 256 (by decide)]
  simp only [Ordering.then_assoc, u8_cmp_nat,
    u32Byte_toNat _ 24 (by decide), u32Byte_toNat _ 16 (by decide),
    u32Byte_toNat _ 8 (by decide), u32Byte_toNat _ 0 (by decide)]
  have ha : a.toNat < 2 ^ 32 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 32 := b.toBitVec.isLt
  simp [Nat.div_div_eq_div_mul, Nat.mod_eq_of_lt (show a.toNat / 2 ^ 24 < 256 by omega),
    Nat.mod_eq_of_lt (show b.toNat / 2 ^ 24 < 256 by omega)]

private theorem u64_cmp_halves (a b : UInt64) :
    compare a b =
      (compare (a >>> 32).toUInt32 (b >>> 32).toUInt32).then (compare a.toUInt32 b.toUInt32) := by
  rw [u64_cmp_nat, nat_compare_div_mod a.toNat b.toNat (2 ^ 32) (by decide)]
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  simp [u32_cmp_nat, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show a.toNat / 2 ^ 32 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show b.toNat / 2 ^ 32 < 2 ^ 32 by omega)]

private def u32BytesCons (w : UInt32) (rest : List UInt8) : List UInt8 :=
  Impl.u32Byte w 24 :: Impl.u32Byte w 16 :: Impl.u32Byte w 8 :: Impl.u32Byte w 0 :: rest

private def u64BytesCons (w : UInt64) (rest : List UInt8) : List UInt8 :=
  u32BytesCons (w >>> 32).toUInt32 (u32BytesCons w.toUInt32 rest)

private def u64RawBytesCons (w : UInt64) (rest : List UInt8) : List UInt8 :=
  Impl.u64Byte w 56 :: Impl.u64Byte w 48 :: Impl.u64Byte w 40 :: Impl.u64Byte w 32 ::
  Impl.u64Byte w 24 :: Impl.u64Byte w 16 :: Impl.u64Byte w 8 :: Impl.u64Byte w 0 :: rest

private theorem u64Byte_hi (w : UInt64) (s : UInt32) (hs : s.toNat + 8 ≤ 32) :
    Impl.u64Byte w (32 + s.toUInt64) = Impl.u32Byte (w >>> 32).toUInt32 s := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Impl.u64Byte, Impl.u32Byte, hi, Nat.mod_eq_of_lt (show 32 + s.toNat < 64 by omega),
    Nat.mod_eq_of_lt (show s.toNat < 32 by omega), show s.toNat + i < 32 by omega, Nat.add_assoc]

private theorem u64Byte_lo (w : UInt64) (s : UInt32) (hs : s.toNat + 8 ≤ 32) :
    Impl.u64Byte w s.toUInt64 = Impl.u32Byte w.toUInt32 s := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Impl.u64Byte, Impl.u32Byte, hi, Nat.mod_eq_of_lt (show s.toNat < 64 by omega),
    Nat.mod_eq_of_lt (show s.toNat < 32 by omega), show s.toNat + i < 32 by omega]

private theorem u64RawBytesCons_eq (w : UInt64) (rest : List UInt8) :
    u64RawBytesCons w rest = u64BytesCons w rest := by
  simp only [u64RawBytesCons, u64BytesCons, u32BytesCons,
    show Impl.u64Byte w 56 = _ from u64Byte_hi w 24 (by decide),
    show Impl.u64Byte w 48 = _ from u64Byte_hi w 16 (by decide),
    show Impl.u64Byte w 40 = _ from u64Byte_hi w 8 (by decide),
    show Impl.u64Byte w 32 = _ from u64Byte_hi w 0 (by decide),
    show Impl.u64Byte w 24 = _ from u64Byte_lo w 24 (by decide),
    show Impl.u64Byte w 16 = _ from u64Byte_lo w 16 (by decide),
    show Impl.u64Byte w 8 = _ from u64Byte_lo w 8 (by decide),
    show Impl.u64Byte w 0 = _ from u64Byte_lo w 0 (by decide)]

private theorem toBytes_toList_sha512 (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64) :
    (Digest.sha512 h0 h1 h2 h3 h4 h5 h6 h7).toBytes.data.toList =
      u64BytesCons h0 (u64BytesCons h1 (u64BytesCons h2 (u64BytesCons h3
        (u64BytesCons h4 (u64BytesCons h5 (u64BytesCons h6 (u64BytesCons h7 []))))))) := by
  change u64RawBytesCons h0 (u64RawBytesCons h1 (u64RawBytesCons h2 (u64RawBytesCons h3
    (u64RawBytesCons h4 (u64RawBytesCons h5 (u64RawBytesCons h6 (u64RawBytesCons h7 []))))))) = _
  simp only [u64RawBytesCons_eq]

private theorem compareLex_cons {α : Type} [Ord α] (a b : α) (as bs : List α) :
    List.compareLex compare (a :: as) (b :: bs) =
      (compare a b).then (List.compareLex compare as bs) := by
  cases h : compare a b <;> simp [List.compareLex, h]

private theorem compareLex_u32BytesCons (a b : UInt32) (ra rb : List UInt8) :
    List.compareLex compare (u32BytesCons a ra) (u32BytesCons b rb) =
      (compare a b).then (List.compareLex compare ra rb) := by
  simp only [u32BytesCons, compareLex_cons, u32_cmp_bytes, Ordering.then_assoc]

private theorem compareLex_u64BytesCons (a b : UInt64) (ra rb : List UInt8) :
    List.compareLex compare (u64BytesCons a ra) (u64BytesCons b rb) =
      (compare a b).then (List.compareLex compare ra rb) := by
  unfold u64BytesCons
  rw [compareLex_u32BytesCons, compareLex_u32BytesCons, ← Ordering.then_assoc, ← u64_cmp_halves]

theorem compare_eq_toBytes (a b : Digest) :
    compare a b = (compare a.alg b.alg).then (compare a.toBytes b.toBytes) := by
  cases a with
  | sha256 a0 a1 a2 a3 a4 a5 a6 a7 =>
    cases b with
    | sha256 b0 b1 b2 b3 b4 b5 b6 b7 =>
      rw [← ByteArray.compare_data_data, Array.compare_eq_compareLex,
        Array.compareLex_eq_compareLex_toList]
      change _ = Ordering.eq.then (List.compareLex compare
        (u32BytesCons a0 (u32BytesCons a1 (u32BytesCons a2 (u32BytesCons a3
          (u32BytesCons a4 (u32BytesCons a5 (u32BytesCons a6 (u32BytesCons a7 []))))))))
        (u32BytesCons b0 (u32BytesCons b1 (u32BytesCons b2 (u32BytesCons b3
          (u32BytesCons b4 (u32BytesCons b5 (u32BytesCons b6 (u32BytesCons b7 [])))))))))
      simp only [compareLex_u32BytesCons, List.compareLex]
      rfl
    | sha512 => rfl
  | sha512 a0 a1 a2 a3 a4 a5 a6 a7 =>
    cases b with
    | sha256 => rfl
    | sha512 b0 b1 b2 b3 b4 b5 b6 b7 =>
      rw [← ByteArray.compare_data_data, Array.compare_eq_compareLex,
        Array.compareLex_eq_compareLex_toList, toBytes_toList_sha512, toBytes_toList_sha512]
      simp only [compareLex_u64BytesCons, List.compareLex]
      rfl

private def byteHex (b : UInt8) : List Char :=
  [Impl.hexDigit (b >>> 4), Impl.hexDigit b]

private theorem hexDigit_hi_nibble (w s : UInt32) (hs : s.toNat + 8 ≤ 32) :
    Impl.hexDigit (Impl.u32Byte w s >>> 4) = Impl.hexDigit (w >>> (s + 4)).toUInt8 := by
  rw [← hexDigit_mask (Impl.u32Byte w s >>> 4), ← hexDigit_mask (w >>> (s + 4)).toUInt8]
  congr 1
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hi4 : i < 4
  · simp [Impl.u32Byte, hi, Nat.mod_eq_of_lt (show s.toNat < 32 by omega),
      Nat.mod_eq_of_lt (show s.toNat + 4 < 32 by omega), show 4 + i < 8 by omega,
      show s.toNat + (4 + i) = s.toNat + 4 + i by omega]
  · have hbit : (15#8 : BitVec 8).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]
      have : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    have hbit' : (15#8 : BitVec 8)[i] = false := hbit
    simp [hi, hbit']

private theorem u32HexChars_eq_flatMap (w : UInt32) (r : List UInt8) :
    Impl.u32HexChars w (r.flatMap byteHex) = (u32BytesCons w r).flatMap byteHex := by
  simp only [Impl.u32HexChars, u32BytesCons, byteHex, List.flatMap_cons, List.cons_append,
    List.nil_append, hexDigit_hi_nibble w 24 (by decide), hexDigit_hi_nibble w 16 (by decide),
    hexDigit_hi_nibble w 8 (by decide), hexDigit_hi_nibble w 0 (by decide)]
  have h0 : Impl.u32Byte w 0 = w.toUInt8 := by simp [Impl.u32Byte]
  rw [h0]
  rfl

private theorem u64HexChars_eq_flatMap (w : UInt64) (r : List UInt8) :
    Impl.u64HexChars w (r.flatMap byteHex) = (u64BytesCons w r).flatMap byteHex := by
  unfold Impl.u64HexChars u64BytesCons
  rw [u32HexChars_eq_flatMap, u32HexChars_eq_flatMap]

private theorem toHex_toList (d : Digest) :
    d.toHex.toList = d.toBytes.data.toList.flatMap byteHex := by
  cases d with
  | sha256 h0 h1 h2 h3 h4 h5 h6 h7 =>
    simp only [Digest.toHex, Impl.toHex, String.toList_ofList]
    change Impl.u32HexChars h0 (Impl.u32HexChars h1 (Impl.u32HexChars h2 (Impl.u32HexChars h3
      (Impl.u32HexChars h4 (Impl.u32HexChars h5 (Impl.u32HexChars h6 (Impl.u32HexChars h7
        (([] : List UInt8).flatMap byteHex)))))))) =
      (u32BytesCons h0 (u32BytesCons h1 (u32BytesCons h2 (u32BytesCons h3
        (u32BytesCons h4 (u32BytesCons h5 (u32BytesCons h6 (u32BytesCons h7 [])))))))).flatMap
          byteHex
    simp only [u32HexChars_eq_flatMap]
  | sha512 h0 h1 h2 h3 h4 h5 h6 h7 =>
    rw [toBytes_toList_sha512]
    simp only [Digest.toHex, Impl.toHex, String.toList_ofList]
    change Impl.u64HexChars h0 (Impl.u64HexChars h1 (Impl.u64HexChars h2 (Impl.u64HexChars h3
      (Impl.u64HexChars h4 (Impl.u64HexChars h5 (Impl.u64HexChars h6 (Impl.u64HexChars h7
        (([] : List UInt8).flatMap byteHex)))))))) = _
    simp only [u64HexChars_eq_flatMap]

private theorem hexDigit_cmp (a b : UInt8) :
    compare (Impl.hexDigit a) (Impl.hexDigit b) = compare (a.toNat % 16) (b.toNat % 16) := by
  have hdec : ∀ x y : Fin 16,
      compare (Impl.hexDigit (UInt8.ofNat x.val)) (Impl.hexDigit (UInt8.ofNat y.val)) =
        compare x.val y.val := by
    decide
  rw [← hexDigit_mask a, ← hexDigit_mask b]
  have ha : (a &&& 0x0f).toNat = a.toNat % 16 := by
    rw [UInt8.toNat_and, show (0x0f : UInt8).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hb : (b &&& 0x0f).toNat = b.toNat % 16 := by
    rw [UInt8.toNat_and, show (0x0f : UInt8).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h := hdec ⟨(a &&& 0x0f).toNat, nibble_lt_16 a⟩ ⟨(b &&& 0x0f).toNat, nibble_lt_16 b⟩
  simp only [UInt8.ofNat_toNat] at h
  simpa [ha, hb] using h

private theorem u8_cmp_hex (a b : UInt8) :
    compare a b =
      (compare (Impl.hexDigit (a >>> 4)) (Impl.hexDigit (b >>> 4))).then
        (compare (Impl.hexDigit a) (Impl.hexDigit b)) := by
  rw [u8_cmp_nat, nat_compare_div_mod a.toNat b.toNat 16 (by decide), hexDigit_cmp, hexDigit_cmp]
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  simp [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show a.toNat / 16 < 16 by omega),
    Nat.mod_eq_of_lt (show b.toNat / 16 < 16 by omega)]

private theorem flatMap_compareLex_2 {α β : Type} [Ord α] [Ord β]
    (f g : α → β)
    (hfg : ∀ x y, compare x y = (compare (f x) (f y)).then (compare (g x) (g y)))
    (xs ys : List α) :
    List.compareLex compare (xs.flatMap fun x => [f x, g x]) (ys.flatMap fun y => [f y, g y]) =
      List.compareLex compare xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, compareLex_cons]
      rw [← Ordering.then_assoc, ← hfg x y, ih ys]

theorem compare_eq_toHex (a b : Digest) :
    compare a b = (compare a.alg b.alg).then (compare a.toHex b.toHex) := by
  rw [compare_eq_toBytes, ← String.compare_toList_toList, List.compare_eq_compareLex,
    toHex_toList, toHex_toList, ← ByteArray.compare_data_data,
    Array.compare_eq_compareLex, Array.compareLex_eq_compareLex_toList]
  exact congrArg (Ordering.then _)
    (flatMap_compareLex_2 (fun x : UInt8 => Impl.hexDigit (x >>> 4)) Impl.hexDigit u8_cmp_hex _ _).symm

instance : Std.TransOrd Digest where
  eq_swap {a b} := by
    rw [compare_eq_toBytes a b, compare_eq_toBytes b a, Ordering.swap_then,
      Std.OrientedOrd.eq_swap (a := a.alg) (b := b.alg),
      Std.OrientedOrd.eq_swap (a := a.toBytes) (b := b.toBytes)]
  isLE_trans {a b c} hab hbc := by
    rw [compare_eq_toBytes] at hab hbc ⊢
    cases ha : a.alg <;> cases hb : b.alg <;> cases hc : c.alg <;>
      simp only [ha, hb, hc] at hab hbc ⊢ <;>
      first
      | rfl
      | exact False.elim (Bool.false_ne_true hab)
      | exact False.elim (Bool.false_ne_true hbc)
      | exact Std.TransOrd.isLE_trans hab hbc

instance : Std.LawfulEqOrd Digest where
  eq_of_compare {a b} h := by
    rw [compare_eq_toBytes, Ordering.then_eq_eq] at h
    have halg : a.alg = b.alg := Std.LawfulEqOrd.eq_of_compare h.1
    have hbs : a.toBytes = b.toBytes := Std.LawfulEqOrd.eq_of_compare h.2
    have hf : Digest.fromBytes a.alg a.toBytes = Digest.fromBytes b.alg b.toBytes := by
      rw [halg, hbs]
    rw [fromBytes_toBytes, fromBytes_toBytes] at hf
    exact Option.some.inj hf

private def fipsDigest256Bytes : Digest → ByteArray
  | .sha256 h0 h1 h2 h3 h4 h5 h6 h7 =>
    ByteArray.mk #[
      (h0 >>> 24).toUInt8, (h0 >>> 16).toUInt8, (h0 >>> 8).toUInt8, (h0 >>> 0).toUInt8,
      (h1 >>> 24).toUInt8, (h1 >>> 16).toUInt8, (h1 >>> 8).toUInt8, (h1 >>> 0).toUInt8,
      (h2 >>> 24).toUInt8, (h2 >>> 16).toUInt8, (h2 >>> 8).toUInt8, (h2 >>> 0).toUInt8,
      (h3 >>> 24).toUInt8, (h3 >>> 16).toUInt8, (h3 >>> 8).toUInt8, (h3 >>> 0).toUInt8,
      (h4 >>> 24).toUInt8, (h4 >>> 16).toUInt8, (h4 >>> 8).toUInt8, (h4 >>> 0).toUInt8,
      (h5 >>> 24).toUInt8, (h5 >>> 16).toUInt8, (h5 >>> 8).toUInt8, (h5 >>> 0).toUInt8,
      (h6 >>> 24).toUInt8, (h6 >>> 16).toUInt8, (h6 >>> 8).toUInt8, (h6 >>> 0).toUInt8,
      (h7 >>> 24).toUInt8, (h7 >>> 16).toUInt8, (h7 >>> 8).toUInt8, (h7 >>> 0).toUInt8]
  | .sha512 .. => ByteArray.empty

private def fipsPadKey64 (key : ByteArray) : ByteArray :=
  let k0 := if key.size > 64 then fipsDigest256Bytes (textbookSha256 key) else key
  ByteArray.mk (Array.ofFn fun i : Fin 64 => fipsByteAt k0 i.val)

private def fipsXorBytes64 (bs : ByteArray) (pad : UInt8) : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin 64 => fipsByteAt bs i.val ^^^ pad)

def fipsHmacSha256 (key msg : ByteArray) : Digest :=
  let kp := fipsPadKey64 key
  let ipad := fipsXorBytes64 kp 0x36
  let opad := fipsXorBytes64 kp 0x5c
  textbookSha256 (opad ++ fipsDigest256Bytes (textbookSha256 (ipad ++ msg)))

private theorem fipsDigest256Bytes_eq_toBytes (d : Digest) (h : d.alg = .sha256) :
    fipsDigest256Bytes d = d.toBytes := by
  cases d with
  | sha256 => rfl
  | sha512 => cases h

theorem hmacSha256_eq_fips (key msg : ByteArray) :
    hmacSha256 key msg = fipsHmacSha256 key msg := by
  rw [hmacSha256_eq_textbook]
  unfold textbookHmacSha256 fipsHmacSha256 padKey64 fipsPadKey64 xorBytes64 fipsXorBytes64
  dsimp only
  rw [← fipsDigest256Bytes_eq_toBytes (sha256 key) (alg_sha256 key),
    ← fipsDigest256Bytes_eq_toBytes (sha256 _) (alg_sha256 _),
    sha256_eq_textbook, sha256_eq_textbook, sha256_eq_textbook]
  rfl

end LeanSweProofs.Pure.CryptoHash
