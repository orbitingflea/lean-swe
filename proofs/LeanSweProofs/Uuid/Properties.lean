import LeanSwe.Uuid.Types
import LeanSwe.Uuid.Interface
import LeanSweProofs.Uuid.Model

/-!
# Direct Pure Properties for `LeanSwe.Uuid`

Algebraic specifications proved directly against the seven pure public operations in
`LeanSwe.Uuid.Interface` (`fromRandomBytes`, `toString`, `toHex`, `parse`, `parseHex`,
`isValid`, `mapRawError`) without duplicating codec implementations or pinning literal
English error phrasing.
-/

namespace LeanSwe.Uuid.Properties

open LeanSwe.Uuid

private def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def isHexChar (c : Char) : Bool :=
  isLowerHexChar c || ('A' ≤ c && c ≤ 'F')

private theorem isValidV4Uuid_iff (u : Uuid) :
    Model.isValidV4Uuid u = true ↔
      u.bytes.size = 16 ∧
      (u.bytes[6]! &&& (0xF0 : UInt8)) = (0x40 : UInt8) ∧
      (u.bytes[8]! &&& (0xC0 : UInt8)) = (0x80 : UInt8) := by
  unfold Model.isValidV4Uuid
  simp [Bool.and_eq_true, beq_iff_eq, and_assoc]

private theorem append_ne_empty {a b : String} (hl : 0 < a.length) : a ++ b ≠ "" := by
  intro h
  have hs := congrArg String.length h
  rw [String.length_append] at hs
  have h0 : ("" : String).length = 0 := rfl
  omega

private theorem nonEmptyMsg_ne {fallback msg : String} (hf : fallback ≠ "") :
    Internal.nonEmptyMsg fallback msg ≠ "" := by
  unfold Internal.nonEmptyMsg
  by_cases h : msg.isEmpty
  · simp [h, hf]
  · simp [h]
    rintro rfl
    exact h rfl

private theorem uint8_bv8 {a b : UInt8}
    (h : a.toBitVec[0] = b.toBitVec[0] ∧ a.toBitVec[1] = b.toBitVec[1] ∧
         a.toBitVec[2] = b.toBitVec[2] ∧ a.toBitVec[3] = b.toBitVec[3] ∧
         a.toBitVec[4] = b.toBitVec[4] ∧ a.toBitVec[5] = b.toBitVec[5] ∧
         a.toBitVec[6] = b.toBitVec[6] ∧ a.toBitVec[7] = b.toBitVec[7]) : a = b := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getElem_eq
  intro i hi
  match i, hi with
  | 0, _ => exact h.1 | 1, _ => exact h.2.1 | 2, _ => exact h.2.2.1 | 3, _ => exact h.2.2.2.1
  | 4, _ => exact h.2.2.2.2.1 | 5, _ => exact h.2.2.2.2.2.1
  | 6, _ => exact h.2.2.2.2.2.2.1 | 7, _ => exact h.2.2.2.2.2.2.2

private theorem uint8_div16_of_ver {b : UInt8} (h : (b &&& 0xF0) = 0x40) : b.toNat / 16 = 4 := by
  have hv := congrArg (fun x : UInt8 => (x >>> 4).toNat) h
  rw [show (b &&& 0xF0) >>> 4 = b >>> 4 from uint8_bv8 (by simp)] at hv
  simpa [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow] using hv

private theorem uint8_div64_of_var {b : UInt8} (h : (b &&& 0xC0) = 0x80) : b.toNat / 64 = 2 := by
  have hv := congrArg (fun x : UInt8 => (x >>> 6).toNat) h
  rw [show (b &&& 0xC0) >>> 6 = b >>> 6 from uint8_bv8 (by simp)] at hv
  simpa [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow] using hv

private theorem stamp_ver_idemp {b : UInt8} (h : (b &&& 0xF0) = 0x40) :
    ((b &&& (0x0F : UInt8)) ||| (0x40 : UInt8)) = b := by
  have hbit : ∀ k (hk : k < 8), (b &&& (0xF0 : UInt8)).toBitVec[k] = (0x40 : UInt8).toBitVec[k] :=
    fun k hk => by rw [h]
  apply uint8_bv8
  refine ⟨by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · have := hbit 4 (by decide); simpa using this.symm
  · have := hbit 5 (by decide); simpa using this.symm
  · have := hbit 6 (by decide); simpa using this.symm
  · have := hbit 7 (by decide); simpa using this.symm

private theorem stamp_var_idemp {b : UInt8} (h : (b &&& 0xC0) = 0x80) :
    ((b &&& (0x3F : UInt8)) ||| (0x80 : UInt8)) = b := by
  have hbit : ∀ k (hk : k < 8), (b &&& (0xC0 : UInt8)).toBitVec[k] = (0x80 : UInt8).toBitVec[k] :=
    fun k hk => by rw [h]
  apply uint8_bv8
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, ?_, ?_⟩
  · have := hbit 6 (by decide); simpa using this.symm
  · have := hbit 7 (by decide); simpa using this.symm

private theorem ba_getElem!_set! {bs : ByteArray} {i j : Nat} {v : UInt8}
    (hi : i < bs.size) (hj : j < bs.size) :
    (bs.set! i v)[j]! = if i = j then v else bs[j]! := by
  rw [getElem!_pos _ j (by rw [ByteArray.size_set!]; exact hj), getElem!_pos _ j hj]
  exact ByteArray.getElem_set! bs i j v hi hj

private theorem byteArray_set!_self {bs : ByteArray} {i : Nat} (hi : i < bs.size) :
    bs.set! i bs[i]! = bs := by
  apply ByteArray.ext
  apply Array.ext
  · rw [ByteArray.size_data, ByteArray.size_set!, ByteArray.size_data]
  · intro j _ hj2
    have hjb : j < bs.size := by simpa [ByteArray.size_data] using hj2
    change (bs.set! i bs[i]!)[j]'(by rw [ByteArray.size_set!]; exact hjb) = bs[j]'hjb
    rw [ByteArray.getElem_set! bs i j bs[i]! hi hjb]
    split
    · rename_i hij; subst hij; rw [getElem!_pos bs i hi]
    · rfl

private theorem hex_lower_ok :
    ∀ i : Fin 16, Internal.hexCharToNibble (Internal.lowerHexDigit i.1) = some (UInt8.ofNat i.1) := by
  decide

private theorem hex_upper_ok :
    ∀ i : Fin 16, Internal.hexCharToNibble (Char.toUpper (Internal.lowerHexDigit i.1)) = some (UInt8.ofNat i.1) := by
  decide

private theorem lower_isLowerHex_ok :
    ∀ i : Fin 16, isLowerHexChar (Internal.lowerHexDigit i.1) = true := by
  decide

private theorem uint8_hex_roundtrip_with (f : Char → Char)
    (hf : ∀ i : Fin 16, Internal.hexCharToNibble (f (Internal.lowerHexDigit i.1)) = some (UInt8.ofNat i.1))
    (b : UInt8) :
    Internal.hexCharsToByte (f (Internal.lowerHexDigit (b.toNat / 16)))
      (f (Internal.lowerHexDigit (b.toNat % 16))) = some b := by
  have hb := b.toNat_lt
  unfold Internal.hexCharsToByte
  rw [hf ⟨b.toNat / 16, by omega⟩, hf ⟨b.toNat % 16, by omega⟩]
  simp only [Option.some.injEq, UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : b.toNat / 16 < 256),
    Nat.mod_eq_of_lt (by omega : b.toNat % 16 < 256)]
  rw [show b.toNat / 16 * 16 + b.toNat % 16 = b.toNat by omega, UInt8.ofNat_toNat]

private def nibbleCheck (c : Char) : Bool :=
  match Internal.hexCharToNibble c with
  | none => !isHexChar c
  | some n => (n.toNat < 16) && (Internal.lowerHexDigit n.toNat == Char.toLower c)

private theorem ascii_nibbleCheck :
    ∀ hi : Fin 8, ∀ lo : Fin 16, nibbleCheck (Char.ofNat (hi.1 * 16 + lo.1)) = true := by
  decide

private theorem nibbleCheck_all (c : Char) : nibbleCheck c = true := by
  rcases Nat.lt_or_ge c.toNat 128 with hc | hc
  · have h := ascii_nibbleCheck ⟨c.toNat / 16, by omega⟩ ⟨c.toNat % 16, Nat.mod_lt _ (by decide)⟩
    rw [show (c.toNat / 16) * 16 + c.toNat % 16 = c.toNat by omega, Char.ofNat_toNat] at h
    exact h
  · have hle : ∀ d : Char, d.toNat ≤ 102 → ¬(c ≤ d) := fun d hd h => by
      have := UInt32.le_iff_toNat_le.mp h
      change c.toNat ≤ d.toNat at this
      omega
    simp [nibbleCheck, Internal.hexCharToNibble, isHexChar, isLowerHexChar,
      hle '9' (by decide), hle 'f' (by decide), hle 'F' (by decide)]

private theorem hexCharToNibble_lower {c : Char} {n : UInt8}
    (h : Internal.hexCharToNibble c = some n) :
    n.toNat < 16 ∧ Internal.lowerHexDigit n.toNat = Char.toLower c := by
  have hp := nibbleCheck_all c
  simp only [nibbleCheck, h, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  exact hp

private theorem hexCharsToByte_byteToHexChars {hi lo : Char} {b : UInt8}
    (h : Internal.hexCharsToByte hi lo = some b) :
    Internal.byteToHexChars b = [Char.toLower hi, Char.toLower lo] := by
  unfold Internal.hexCharsToByte at h
  cases h1 : Internal.hexCharToNibble hi <;> cases h2 : Internal.hexCharToNibble lo <;> simp_all
  rename_i nh nl
  subst h
  obtain ⟨hh1, hh2⟩ := hexCharToNibble_lower h1
  obtain ⟨hl1, hl2⟩ := hexCharToNibble_lower h2
  have hnat : (nh * 16 + nl).toNat = nh.toNat * 16 + nl.toNat := by
    simp [UInt8.toNat_add, UInt8.toNat_mul,
      Nat.mod_eq_of_lt (by omega : nh.toNat * 16 < 256),
      Nat.mod_eq_of_lt (by omega : nh.toNat * 16 + nl.toNat < 256)]
  simp only [Internal.byteToHexChars, hnat]
  rw [show (nh.toNat * 16 + nl.toNat) / 16 = nh.toNat by omega,
      show (nh.toNat * 16 + nl.toNat) % 16 = nl.toNat by omega, hh2, hl2]

private theorem formatHexList_cons (b : UInt8) (rest : List UInt8) :
    Internal.formatHexList (b :: rest) =
      Internal.lowerHexDigit (b.toNat / 16) ::
      Internal.lowerHexDigit (b.toNat % 16) ::
      Internal.formatHexList rest := rfl

private theorem formatHexList_length : ∀ bs : List UInt8, (Internal.formatHexList bs).length = 2 * bs.length
  | [] => rfl
  | _ :: rest => by rw [formatHexList_cons]; simp [formatHexList_length rest]; omega

private theorem formatHexList_all_lowerHexChar (bs : List UInt8) :
    (Internal.formatHexList bs).all isLowerHexChar = true := by
  rw [List.all_eq_true]
  intro c hc
  simp only [Internal.formatHexList, List.mem_flatMap, Internal.byteToHexChars,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ⟨b, _, rfl | rfl⟩ <;> exact lower_isLowerHex_ok ⟨_, by have := b.toNat_lt; omega⟩

private theorem formatHexList_getElem? : ∀ (bs : List UInt8) (i : Nat) (hi : i < bs.length),
    (Internal.formatHexList bs)[2 * i]? = some (Internal.lowerHexDigit (bs[i].toNat / 16)) ∧
    (Internal.formatHexList bs)[2 * i + 1]? = some (Internal.lowerHexDigit (bs[i].toNat % 16))
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => ⟨rfl, rfl⟩
  | _ :: rest, k + 1, hi => by
    rw [formatHexList_cons, show 2 * (k + 1) = (2 * k) + 2 by omega]
    exact formatHexList_getElem? rest k (by simp at hi; omega)

private theorem decodeHexPairs_cons (hi lo : Char) (rest : List Char) {b : UInt8}
    (hb : Internal.hexCharsToByte hi lo = some b) :
    Internal.decodeHexPairs (hi :: lo :: rest) = (Internal.decodeHexPairs rest).map (b :: ·) := by
  cases hd : Internal.decodeHexPairs rest <;> (unfold Internal.decodeHexPairs; rw [hb, hd]; rfl)

private theorem decodeHexPairs_formatHexList_map (f : Char → Char)
    (hf : ∀ i : Fin 16, Internal.hexCharToNibble (f (Internal.lowerHexDigit i.1)) = some (UInt8.ofNat i.1)) :
    ∀ bs : List UInt8, Internal.decodeHexPairs ((Internal.formatHexList bs).map f) = some bs
  | [] => rfl
  | b :: rest => by
    rw [formatHexList_cons, List.map_cons, List.map_cons,
      decodeHexPairs_cons _ _ _ (uint8_hex_roundtrip_with f hf b),
      decodeHexPairs_formatHexList_map f hf rest]
    rfl

private theorem decodeHexPairs_formatHexList :
    ∀ (cs : List Char) (bs : List UInt8),
      Internal.decodeHexPairs cs = some bs → Internal.formatHexList bs = cs.map Char.toLower
  | [], _, h => by simp [Internal.decodeHexPairs] at h; subst h; rfl
  | [_], _, h => by simp [Internal.decodeHexPairs] at h
  | hi :: lo :: rest, _, h => by
    unfold Internal.decodeHexPairs at h
    cases hb : Internal.hexCharsToByte hi lo <;> cases hr : Internal.decodeHexPairs rest <;> simp_all
    rename_i b bs'
    subst h
    have hh := hexCharsToByte_byteToHexChars hb
    have ht := decodeHexPairs_formatHexList rest bs' hr
    unfold Internal.formatHexList at ht ⊢
    simp [List.flatMap_cons, hh, ht]

private def frame5 (a b c d e : List Char) : List Char :=
  a ++ ['-'] ++ b ++ ['-'] ++ c ++ ['-'] ++ d ++ ['-'] ++ e

private theorem split5_eq (l : List Char) :
    l.take 8 ++ (l.drop 8).take 4 ++ (l.drop 12).take 4 ++ (l.drop 16).take 4 ++ l.drop 20 = l := by
  simp only [List.append_assoc]
  rw [show l.drop 20 = (l.drop 16).drop 4 by simp [List.drop_drop], List.take_append_drop,
      show l.drop 16 = (l.drop 12).drop 4 by simp [List.drop_drop], List.take_append_drop,
      show l.drop 12 = (l.drop 8).drop 4 by simp [List.drop_drop], List.take_append_drop]
  exact List.take_append_drop 8 l

private theorem frame5_get {a b c d e : List Char}
    (ha : a.length = 8) (hb : b.length = 4) (hc : c.length = 4) (hd : d.length = 4) :
    (frame5 a b c d e)[8]? = some '-' ∧ (frame5 a b c d e)[13]? = some '-' ∧
    (frame5 a b c d e)[18]? = some '-' ∧ (frame5 a b c d e)[23]? = some '-' ∧
    (frame5 a b c d e)[14]? = c[0]? ∧ (frame5 a b c d e)[19]? = d[0]? := by
  simp [frame5, List.getElem?_append, ha, hb, hc, hd]

private theorem frame5_strip {a b c d e : List Char}
    (ha : a.length = 8) (hb : b.length = 4) (hc : c.length = 4) (hd : d.length = 4) (he : e.length = 12) :
    Internal.stripCanonicalHyphens (frame5 a b c d e) = some (a ++ b ++ c ++ d ++ e) := by
  unfold Internal.stripCanonicalHyphens
  simp [frame5, List.drop_append, List.drop_of_length_le, ha, hb, hc, hd, he]

private theorem frame5_insert {a b c d e : List Char}
    (ha : a.length = 8) (hb : b.length = 4) (hc : c.length = 4) (hd : d.length = 4) :
    Internal.insertHyphens (a ++ b ++ c ++ d ++ e) = frame5 a b c d e := by
  unfold Internal.insertHyphens frame5
  simp [List.drop_append, List.drop_of_length_le, ha, hb, hc, hd]

private theorem insertHyphens_get {l : List Char} (hl : l.length = 32) :
    (Internal.insertHyphens l)[8]? = some '-' ∧ (Internal.insertHyphens l)[13]? = some '-' ∧
    (Internal.insertHyphens l)[18]? = some '-' ∧ (Internal.insertHyphens l)[23]? = some '-' ∧
    (Internal.insertHyphens l)[14]? = l[12]? ∧ (Internal.insertHyphens l)[19]? = l[16]? := by
  have h := frame5_get (a := l.take 8) (b := (l.drop 8).take 4) (c := (l.drop 12).take 4)
    (d := (l.drop 16).take 4) (e := l.drop 20) (by simp [hl]) (by simp [hl]) (by simp [hl]) (by simp [hl])
  simp only [List.getElem?_take_of_lt (by decide : 0 < 4), List.getElem?_drop, Nat.add_zero] at h
  exact h

private theorem stripCanonicalHyphens_insertHyphens_len {l : List Char} (hl : l.length = 32) :
    Internal.stripCanonicalHyphens (Internal.insertHyphens l) = some l := by
  have h := frame5_strip (a := l.take 8) (b := (l.drop 8).take 4) (c := (l.drop 12).take 4)
    (d := (l.drop 16).take 4) (e := l.drop 20)
    (by simp [hl]) (by simp [hl]) (by simp [hl]) (by simp [hl]) (by simp [hl])
  rw [split5_eq] at h
  exact h

private theorem stripCanonicalHyphens_insertHyphens {cs hex : List Char}
    (h : Internal.stripCanonicalHyphens cs = some hex) :
    Internal.insertHyphens (hex.map Char.toLower) = cs.map Char.toLower := by
  unfold Internal.stripCanonicalHyphens at h
  split at h; · cases h
  split at h; · cases h
  rename_i hlen hhy
  simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, not_or, Decidable.not_not, Option.some.injEq] at hlen hhy h
  obtain ⟨⟨⟨h8, h13⟩, h18⟩, h23⟩ := hhy
  subst h
  have sp : ∀ (l : List Char) k (hk : k < l.length), l[k]? = some '-' →
      l = l.take k ++ ['-'] ++ l.drop (k + 1) := fun l k hk heq => by
    have hg : l[k] = '-' := Option.some.inj (by rw [← List.getElem?_eq_getElem hk, heq])
    have := List.take_append_drop k l
    rw [List.drop_eq_getElem_cons hk, hg] at this
    simpa [List.append_assoc] using this.symm
  have s8 := sp cs 8 (by omega) h8
  have s13 := sp (cs.drop 9) 4 (by simp [hlen]) (by simpa [List.getElem?_drop] using h13)
  have s18 := sp (cs.drop 14) 4 (by simp [hlen]) (by simpa [List.getElem?_drop] using h18)
  have s23 := sp (cs.drop 19) 4 (by simp [hlen]) (by simpa [List.getElem?_drop] using h23)
  simp only [List.drop_drop] at s13 s18 s23
  rw [s23] at s18; rw [s18] at s13; rw [s13] at s8
  simp only [List.map_append]
  rw [frame5_insert (by simp [hlen]) (by simp [hlen]) (by simp [hlen]) (by simp [hlen])]
  conv => rhs; rw [s8]
  simp [frame5, show ('-' : Char).toLower = '-' from rfl, List.append_assoc]

private theorem stripCanonicalHyphens_mem {cs hex : List Char}
    (hs : Internal.stripCanonicalHyphens cs = some hex)
    {idx : Nat} (hi : idx < cs.length) (h8 : idx ≠ 8) (h13 : idx ≠ 13) (h18 : idx ≠ 18) (h23 : idx ≠ 23) :
    cs[idx]'hi ∈ hex := by
  unfold Internal.stripCanonicalHyphens at hs
  split at hs; · cases hs
  split at hs; · cases hs
  rename_i hlen _
  simp only [bne_iff_ne, ne_eq, Decidable.not_not, Option.some.injEq] at hlen hs
  subst hs
  have hm : ∀ s k, s + k = idx → k < 4 → cs[idx]'hi ∈ (cs.drop s).take 4 := fun s k hsk hk =>
    List.mem_take_iff_getElem.mpr ⟨k, by simp [hlen]; omega, by simp [List.getElem_drop, hsk]⟩
  simp only [List.mem_append]
  rcases (by omega : idx < 8 ∨ (9 ≤ idx ∧ idx < 13) ∨ (14 ≤ idx ∧ idx < 18) ∨
      (19 ≤ idx ∧ idx < 23) ∨ (24 ≤ idx ∧ idx < 36))
    with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · exact Or.inl <| Or.inl <| Or.inl <| Or.inl (List.mem_take_iff_getElem.mpr ⟨idx, by simp [hlen]; omega, rfl⟩)
  · exact Or.inl <| Or.inl <| Or.inl <| Or.inr (hm 9 (idx - 9) (by omega) (by omega))
  · exact Or.inl <| Or.inl <| Or.inr (hm 14 (idx - 14) (by omega) (by omega))
  · exact Or.inl <| Or.inr (hm 19 (idx - 19) (by omega) (by omega))
  · exact Or.inr (List.mem_drop_iff_getElem.mpr ⟨idx - 24, by simp [hlen]; omega, by congr 1; omega⟩)

private def stampV4 (bs : ByteArray) : Uuid :=
  { bytes := (bs.set! 6 ((bs[6]! &&& 0x0F) ||| 0x40)).set! 8 ((bs[8]! &&& 0x3F) ||| 0x80) }

private theorem valid_data_len {u : Uuid} (hsz : u.bytes.size = 16) : u.bytes.data.toList.length = 16 := by
  rw [Array.length_toList, ByteArray.size_data, hsz]

private theorem valid_hex_len {u : Uuid} (hsz : u.bytes.size = 16) :
    (Internal.formatHexList u.bytes.data.toList).length = 32 := by
  rw [formatHexList_length, valid_data_len hsz]

private theorem valid_toString_toList {u : Uuid} (hsz : u.bytes.size = 16) :
    (LeanSwe.Uuid.toString u).toList = Internal.insertHyphens (Internal.formatHexList u.bytes.data.toList) := by
  change (Internal.toString u).toList = _
  unfold Internal.toString
  simp [hsz, String.toList_ofList]

private theorem valid_get_eq {u : Uuid} (hsz : u.bytes.size = 16) {i : Nat} (hi : i < 16) :
    u.bytes.data.toList[i]'(by rw [valid_data_len hsz]; exact hi) = u.bytes[i]! := by
  rw [getElem!_pos u.bytes i (by rw [hsz]; exact hi)]
  rfl

private theorem parseHexChars_of_valid_map {u : Uuid} (hv : Model.isValidV4Uuid u = true) (f : Char → Char)
    (hf : ∀ i : Fin 16, Internal.hexCharToNibble (f (Internal.lowerHexDigit i.1)) = some (UInt8.ofNat i.1)) :
    Internal.parseHexChars ((Internal.formatHexList u.bytes.data.toList).map f) = .ok u := by
  obtain ⟨hsz, h6, h8⟩ := (isValidV4Uuid_iff u).mp hv
  have hl : ((Internal.formatHexList u.bytes.data.toList).map f).length = 32 := by
    rw [List.length_map, valid_hex_len hsz]
  rw [Internal.parseHexChars]
  simp only [hl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decodeHexPairs_formatHexList_map f hf]
  unfold Internal.validateV4BytesList
  dsimp only
  have hmk : ByteArray.mk u.bytes.data.toList.toArray = u.bytes := by cases u.bytes; simp
  rw [hmk, show (u.bytes.size != 16) = false by simp [hsz],
      show ((u.bytes[6]! &&& 0xF0) != 0x40) = false by simp [h6],
      show ((u.bytes[8]! &&& 0xC0) != 0x80) = false by simp [h8]]
  rfl

private theorem parseCanonicalChars_of_valid_map {u : Uuid} (hv : Model.isValidV4Uuid u = true)
    (f : Char → Char) (hdash : f '-' = '-')
    (hf : ∀ i : Fin 16, Internal.hexCharToNibble (f (Internal.lowerHexDigit i.1)) = some (UInt8.ofNat i.1)) :
    Internal.parseCanonicalChars ((Internal.insertHyphens (Internal.formatHexList u.bytes.data.toList)).map f) = .ok u := by
  obtain ⟨hsz, _, _⟩ := (isValidV4Uuid_iff u).mp hv
  have hmap : (Internal.insertHyphens (Internal.formatHexList u.bytes.data.toList)).map f =
      Internal.insertHyphens ((Internal.formatHexList u.bytes.data.toList).map f) := by
    simp [Internal.insertHyphens, hdash, List.map_take, List.map_drop]
  have hlu : ((Internal.formatHexList u.bytes.data.toList).map f).length = 32 := by
    rw [List.length_map, valid_hex_len hsz]
  rw [hmap, Internal.parseCanonicalChars,
      show (Internal.insertHyphens ((Internal.formatHexList u.bytes.data.toList).map f)).length = 36 by
        simp [Internal.insertHyphens, hlu]]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, stripCanonicalHyphens_insertHyphens_len hlu]
  exact parseHexChars_of_valid_map hv f hf

private theorem parseHexChars_error_props {cs : List Char} {e : UuidError}
    (h : Internal.parseHexChars cs = .error e) :
    (e.kind = .invalidFormat ∨ e.kind = .invalidVersion) ∧ e.message ≠ "" := by
  unfold Internal.parseHexChars at h
  split at h
  · cases h; exact ⟨Or.inl rfl, append_ne_empty (by decide)⟩
  split at h
  · cases h; exact ⟨Or.inl rfl, by decide⟩
  unfold Internal.validateV4BytesList at h
  dsimp only at h
  split at h
  · cases h; exact ⟨Or.inl rfl, append_ne_empty (by decide)⟩
  split at h
  · cases h; exact ⟨Or.inr rfl, by decide⟩
  split at h
  · cases h; exact ⟨Or.inr rfl, by decide⟩
  cases h

private theorem parseHexChars_ok_valid {cs : List Char} {u : Uuid}
    (h : Internal.parseHexChars cs = .ok u) :
    Model.isValidV4Uuid u = true ∧ Internal.formatHexList u.bytes.data.toList = cs.map Char.toLower := by
  unfold Internal.parseHexChars at h
  split at h; · cases h
  cases hd : Internal.decodeHexPairs cs with
  | none => simp [hd] at h
  | some bs =>
    simp only [hd] at h
    unfold Internal.validateV4BytesList at h
    dsimp only at h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    simp only [Except.ok.injEq] at h
    subst h
    rename_i hsz hv6 hv8
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hsz hv6 hv8
    exact ⟨(isValidV4Uuid_iff _).mpr ⟨hsz, hv6, hv8⟩, decodeHexPairs_formatHexList cs bs hd⟩

private theorem toList_toUpper (s : String) : s.toUpper.toList = s.toList.map Char.toUpper := by
  simp [String.toUpper]

/-! ### `fromRandomBytes` -/

/-- Any 16-byte input succeeds with a valid RFC 4122 v4 UUID while preserving all non-version/variant bits. -/
theorem fromRandomBytes_size_16 {bs : ByteArray} (hlen : bs.size = 16) :
    ∃ u : Uuid,
      LeanSwe.Uuid.fromRandomBytes bs = .ok u ∧
      Model.isValidV4Uuid u = true ∧
      (u.bytes[6]! &&& (0x0F : UInt8)) = (bs[6]! &&& (0x0F : UInt8)) ∧
      (u.bytes[8]! &&& (0x3F : UInt8)) = (bs[8]! &&& (0x3F : UInt8)) ∧
      (∀ i, i < 16 → i ≠ 6 → i ≠ 8 → u.bytes[i]! = bs[i]!) := by
  have hsz6 : (bs.set! 6 ((bs[6]! &&& 0x0F) ||| 0x40)).size = 16 := by rw [ByteArray.size_set!, hlen]
  have hsz8 : (stampV4 bs).bytes.size = 16 := by unfold stampV4; rw [ByteArray.size_set!, hsz6]
  have h6 : (stampV4 bs).bytes[6]! = (bs[6]! &&& 0x0F) ||| 0x40 := by
    unfold stampV4
    rw [ba_getElem!_set! (by omega) (by omega)]
    simp only [show (8 : Nat) ≠ 6 by decide, ↓reduceIte]
    rw [ba_getElem!_set! (by omega) (by omega)]
    simp
  have h8 : (stampV4 bs).bytes[8]! = (bs[8]! &&& 0x3F) ||| 0x80 := by
    unfold stampV4
    rw [ba_getElem!_set! (by omega) (by omega)]
    simp
  refine ⟨stampV4 bs, by change Internal.fromRandomBytes bs = _; unfold Internal.fromRandomBytes stampV4; simp [hlen],
    (isValidV4Uuid_iff _).mpr ⟨hsz8, h6 ▸ uint8_bv8 (by simp), h8 ▸ uint8_bv8 (by simp)⟩,
    h6 ▸ uint8_bv8 (by simp), h8 ▸ uint8_bv8 (by simp), fun i hi hi6 hi8 => ?_⟩
  unfold stampV4
  rw [ba_getElem!_set! (by omega) (by omega)]
  simp only [hi8.symm, ↓reduceIte]
  rw [ba_getElem!_set! (by omega) (by omega)]
  simp [hi6.symm]

/-- `fromRandomBytes` is idempotent on any already-valid RFC 4122 v4 UUID's bytes. -/
theorem fromRandomBytes_idempotent_of_valid {u : Uuid} (hv : Model.isValidV4Uuid u = true) :
    LeanSwe.Uuid.fromRandomBytes u.bytes = .ok u := by
  obtain ⟨hsz, h6, h8⟩ := (isValidV4Uuid_iff u).mp hv
  change Internal.fromRandomBytes u.bytes = .ok u
  unfold Internal.fromRandomBytes
  simp only [hsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [stamp_ver_idemp h6, byteArray_set!_self (by omega),
      stamp_var_idemp h8, byteArray_set!_self (by omega)]

/-- Any non-16-byte input fails with `.invalidLength` and a non-empty message. -/
theorem fromRandomBytes_ne_16 {bs : ByteArray} (hne : bs.size ≠ 16) :
    ∃ e : UuidError,
      LeanSwe.Uuid.fromRandomBytes bs = .error e ∧
      e.kind = .invalidLength ∧
      e.message ≠ "" := by
  have hb : (bs.size != 16) = true := bne_iff_ne.mpr hne
  have hfn : LeanSwe.Uuid.fromRandomBytes bs = Internal.fromRandomBytes bs := rfl
  rw [hfn]
  unfold Internal.fromRandomBytes
  rw [hb]
  simp only [↓reduceIte]
  exact ⟨_, rfl, rfl, append_ne_empty (by decide)⟩

/-! ### `toString` and `parse` -/

/-- For any valid v4 UUID, `toString` has length 36, hyphens at 8/13/18/23, and lowercase hex elsewhere. -/
theorem toString_format_of_valid {u : Uuid} (hv : Model.isValidV4Uuid u = true) :
    (LeanSwe.Uuid.toString u).length = 36 ∧
    (LeanSwe.Uuid.toString u).toList[8]? = some '-' ∧
    (LeanSwe.Uuid.toString u).toList[13]? = some '-' ∧
    (LeanSwe.Uuid.toString u).toList[18]? = some '-' ∧
    (LeanSwe.Uuid.toString u).toList[23]? = some '-' ∧
    (∀ i (hi : i < (LeanSwe.Uuid.toString u).toList.length),
      i ≠ 8 → i ≠ 13 → i ≠ 18 → i ≠ 23 →
      let c := (LeanSwe.Uuid.toString u).toList[i]'hi
      (('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) = true) := by
  obtain ⟨hsz, _, _⟩ := (isValidV4Uuid_iff u).mp hv
  have hfl := valid_hex_len hsz
  have hto := valid_toString_toList hsz
  obtain ⟨d8, d13, d18, d23, _, _⟩ := insertHyphens_get hfl
  refine ⟨by rw [← String.length_toList, hto]; simp [Internal.insertHyphens, hfl],
    hto ▸ d8, hto ▸ d13, hto ▸ d18, hto ▸ d23, fun i hi h8 h13 h18 h23 => ?_⟩
  have hs : Internal.stripCanonicalHyphens (LeanSwe.Uuid.toString u).toList =
      some (Internal.formatHexList u.bytes.data.toList) := by
    rw [hto]
    exact stripCanonicalHyphens_insertHyphens_len hfl
  exact List.all_eq_true.mp (formatHexList_all_lowerHexChar u.bytes.data.toList) _
    (stripCanonicalHyphens_mem hs hi h8 h13 h18 h23)

/-- For any valid v4 UUID, `toString` places `'4'` at index 14 and `'8'|'9'|'a'|'b'` at index 19. -/
theorem toString_v4_nibbles_of_valid {u : Uuid} (hv : Model.isValidV4Uuid u = true) :
    (LeanSwe.Uuid.toString u).toList[14]? = some '4' ∧
    ((LeanSwe.Uuid.toString u).toList[19]? = some '8' ∨
     (LeanSwe.Uuid.toString u).toList[19]? = some '9' ∨
     (LeanSwe.Uuid.toString u).toList[19]? = some 'a' ∨
     (LeanSwe.Uuid.toString u).toList[19]? = some 'b') := by
  obtain ⟨hsz, h6, h8⟩ := (isValidV4Uuid_iff u).mp hv
  have hblen := valid_data_len hsz
  have hfl := valid_hex_len hsz
  have hto := valid_toString_toList hsz
  obtain ⟨_, _, _, _, p14, p19⟩ := insertHyphens_get hfl
  refine ⟨by rw [hto, p14, (formatHexList_getElem? u.bytes.data.toList 6 (by omega)).1,
      valid_get_eq hsz (by decide), uint8_div16_of_ver h6]; rfl, ?_⟩
  rw [hto, p19, (formatHexList_getElem? u.bytes.data.toList 8 (by omega)).1, valid_get_eq hsz (by decide)]
  have h64 := uint8_div64_of_var h8
  rcases (by omega : u.bytes[8]!.toNat / 16 = 8 ∨ u.bytes[8]!.toNat / 16 = 9 ∨
      u.bytes[8]!.toNat / 16 = 10 ∨ u.bytes[8]!.toNat / 16 = 11) with hq | hq | hq | hq <;>
    (rw [hq]; decide)

/-- Canonical `parse (toString u) = .ok u` round-trip for any valid v4 UUID. -/
theorem parse_toString_of_valid {u : Uuid} (hv : Model.isValidV4Uuid u = true) :
    LeanSwe.Uuid.parse (LeanSwe.Uuid.toString u) = .ok u := by
  obtain ⟨hsz, _, _⟩ := (isValidV4Uuid_iff u).mp hv
  change Internal.parseCanonicalChars (LeanSwe.Uuid.toString u).toList = .ok u
  rw [valid_toString_toList hsz]
  simpa using parseCanonicalChars_of_valid_map hv (fun c => c) rfl hex_lower_ok

/-- Uppercase canonical `parse (toString u).toUpper = .ok u` round-trip for any valid v4 UUID. -/
theorem parse_toString_toUpper_of_valid {u : Uuid} (hv : Model.isValidV4Uuid u = true) :
    LeanSwe.Uuid.parse (LeanSwe.Uuid.toString u).toUpper = .ok u := by
  obtain ⟨hsz, _, _⟩ := (isValidV4Uuid_iff u).mp hv
  change Internal.parseCanonicalChars (LeanSwe.Uuid.toString u).toUpper.toList = .ok u
  rw [toList_toUpper, valid_toString_toList hsz]
  exact parseCanonicalChars_of_valid_map hv Char.toUpper rfl hex_upper_ok

/-- Every `Uuid` accepted by `parse` satisfies `Model.isValidV4Uuid u = true`. -/
theorem parse_ok_valid {s : String} {u : Uuid} (h : LeanSwe.Uuid.parse s = .ok u) :
    Model.isValidV4Uuid u = true := by
  change Internal.parseCanonicalChars s.toList = .ok u at h
  unfold Internal.parseCanonicalChars at h
  split at h; · cases h
  split at h; · cases h
  exact (parseHexChars_ok_valid h).1

/-- Formatting any `Uuid` returned by `parse s` reproduces `s` in lowercase. -/
theorem parse_ok_toString {s : String} {u : Uuid} (h : LeanSwe.Uuid.parse s = .ok u) :
    (LeanSwe.Uuid.toString u).toList = s.toList.map Char.toLower := by
  change Internal.parseCanonicalChars s.toList = .ok u at h
  unfold Internal.parseCanonicalChars at h
  split at h; · cases h
  split at h; · cases h
  rename_i hex hs
  obtain ⟨hv, hfmt⟩ := parseHexChars_ok_valid h
  obtain ⟨hsz, _, _⟩ := (isValidV4Uuid_iff u).mp hv
  rw [valid_toString_toList hsz, hfmt, stripCanonicalHyphens_insertHyphens hs]

/-- Every error returned by `parse` has kind `.invalidFormat` or `.invalidVersion` and a non-empty message. -/
theorem parse_error_props {s : String} {e : UuidError} (h : LeanSwe.Uuid.parse s = .error e) :
    (e.kind = .invalidFormat ∨ e.kind = .invalidVersion) ∧ e.message ≠ "" := by
  change Internal.parseCanonicalChars s.toList = .error e at h
  unfold Internal.parseCanonicalChars at h
  split at h
  · cases h; exact ⟨Or.inl rfl, append_ne_empty (by decide)⟩
  split at h
  · cases h; exact ⟨Or.inl rfl, by decide⟩
  exact parseHexChars_error_props h

/-! ### `toHex` and `parseHex` -/

/-- For any valid v4 UUID, `toHex` has length 32 and consists solely of lowercase ASCII hex digits. -/
theorem toHex_format_of_valid {u : Uuid} (hv : Model.isValidV4Uuid u = true) :
    (LeanSwe.Uuid.toHex u).length = 32 ∧
    (LeanSwe.Uuid.toHex u).toList.all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) = true := by
  obtain ⟨hsz, _, _⟩ := (isValidV4Uuid_iff u).mp hv
  have hhex : (LeanSwe.Uuid.toHex u).toList = Internal.formatHexList u.bytes.data.toList := by
    change (Internal.toHex u).toList = _
    unfold Internal.toHex
    rw [String.toList_ofList]
  exact ⟨by rw [← String.length_toList, hhex, valid_hex_len hsz],
    hhex ▸ formatHexList_all_lowerHexChar _⟩

/-- Compact `parseHex (toHex u) = .ok u` round-trip for any valid v4 UUID. -/
theorem parseHex_toHex_of_valid {u : Uuid} (hv : Model.isValidV4Uuid u = true) :
    LeanSwe.Uuid.parseHex (LeanSwe.Uuid.toHex u) = .ok u := by
  change Internal.parseHexChars (Internal.toHex u).toList = .ok u
  unfold Internal.toHex
  rw [String.toList_ofList]
  simpa using parseHexChars_of_valid_map hv (fun c => c) hex_lower_ok

/-- Uppercase compact `parseHex (toHex u).toUpper = .ok u` round-trip for any valid v4 UUID. -/
theorem parseHex_toHex_toUpper_of_valid {u : Uuid} (hv : Model.isValidV4Uuid u = true) :
    LeanSwe.Uuid.parseHex (LeanSwe.Uuid.toHex u).toUpper = .ok u := by
  change Internal.parseHexChars (LeanSwe.Uuid.toHex u).toUpper.toList = .ok u
  rw [toList_toUpper]
  change Internal.parseHexChars ((Internal.toHex u).toList.map Char.toUpper) = .ok u
  unfold Internal.toHex
  rw [String.toList_ofList]
  exact parseHexChars_of_valid_map hv Char.toUpper hex_upper_ok

/-- Every `Uuid` accepted by `parseHex` satisfies `Model.isValidV4Uuid u = true`. -/
theorem parseHex_ok_valid {s : String} {u : Uuid} (h : LeanSwe.Uuid.parseHex s = .ok u) :
    Model.isValidV4Uuid u = true :=
  (parseHexChars_ok_valid h).1

/-- Formatting any `Uuid` returned by `parseHex s` reproduces `s` in lowercase. -/
theorem parseHex_ok_toHex {s : String} {u : Uuid} (h : LeanSwe.Uuid.parseHex s = .ok u) :
    (LeanSwe.Uuid.toHex u).toList = s.toList.map Char.toLower := by
  change (Internal.toHex u).toList = _
  unfold Internal.toHex
  rw [String.toList_ofList]
  exact (parseHexChars_ok_valid h).2

/-- Every error returned by `parseHex` has kind `.invalidFormat` or `.invalidVersion` and a non-empty message. -/
theorem parseHex_error_props {s : String} {e : UuidError} (h : LeanSwe.Uuid.parseHex s = .error e) :
    (e.kind = .invalidFormat ∨ e.kind = .invalidVersion) ∧ e.message ≠ "" :=
  parseHexChars_error_props h

/-! ### `isValid` -/

/-- `isValid s` agrees exactly with `(parse s).isOk`. -/
theorem isValid_eq_parse_isOk (s : String) :
    LeanSwe.Uuid.isValid s = (LeanSwe.Uuid.parse s).isOk := rfl

/-! ### `mapRawError` -/

/-- `mapRawError` always assigns error kind `.entropyFailed`. -/
theorem mapRawError_kind (r : UuidRawError) :
    (LeanSwe.Uuid.mapRawError r).kind = .entropyFailed := by
  cases r <;> rfl

/-- `mapRawError` always produces a non-empty diagnostic message. -/
theorem mapRawError_message_ne_empty (r : UuidRawError) :
    (LeanSwe.Uuid.mapRawError r).message ≠ "" := by
  cases r <;> apply nonEmptyMsg_ne <;> first | exact append_ne_empty (by decide) | decide

/-- `mapRawError` attaches `some code` for `.osError` and `none` for all other variants. -/
theorem mapRawError_errnoCode (r : UuidRawError) :
    (LeanSwe.Uuid.mapRawError r).errnoCode =
      match r with
      | .osError code _ => some code
      | .shortRead _ _ => none
      | .userError _ => none := by
  cases r <;> rfl

private theorem nonEmptyMsg_of_ne_empty {fallback detail : String} (h : detail ≠ "") :
    Internal.nonEmptyMsg fallback detail = detail := by
  unfold Internal.nonEmptyMsg
  have hf : detail.isEmpty = false := by
    cases hd : detail.isEmpty
    · rfl
    · exfalso; exact h (String.isEmpty_iff.mp hd)
  simp [hf]

/-- `mapRawError` preserves an explicit non-empty `detail` string verbatim. -/
theorem mapRawError_preserves_detail (r : UuidRawError) :
    match r with
    | .osError _ detail => detail ≠ "" → (LeanSwe.Uuid.mapRawError r).message = detail
    | .shortRead _ detail => detail ≠ "" → (LeanSwe.Uuid.mapRawError r).message = detail
    | .userError detail => detail ≠ "" → (LeanSwe.Uuid.mapRawError r).message = detail := by
  cases r <;> exact fun h => nonEmptyMsg_of_ne_empty h

end LeanSwe.Uuid.Properties
