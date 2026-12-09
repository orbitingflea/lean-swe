import LeanSwe.Pure.Tar.Interface

namespace LeanSweProofs.Pure.Tar

open LeanSwe.Pure.Tar

def entryPayloadSize : EntryPayload → Nat
  | .regular data => data.size
  | .directory => 0
  | .symlink _ => 0

def totalPayloadBytes (entries : Array TarEntry) : Nat :=
  entries.foldl (fun acc e => acc + entryPayloadSize e.payload) 0

private theorem revZeros_eq (n : Nat) (acc : List UInt8) :
    Impl.revZeros n acc = List.replicate n 0x00 ++ acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    unfold Impl.revZeros
    rw [ih, List.replicate_succ', List.append_assoc]
    rfl

private theorem revConcatGo_eq (xss : List (List UInt8)) (acc : List UInt8) :
    Impl.revConcatGo xss acc = xss.flatten.reverse ++ acc := by
  induction xss generalizing acc with
  | nil => rfl
  | cons xs rest ih =>
    unfold Impl.revConcatGo
    rw [ih, List.reverseAux_eq, List.flatten_cons, List.reverse_append, List.append_assoc]

private theorem concatLists_eq (xss : List (List UInt8)) :
    Impl.concatLists xss = xss.flatten := by
  simp [Impl.concatLists, revConcatGo_eq]

private theorem padRight_eq (width : Nat) (xs : List UInt8) :
    Impl.padRight width xs = xs ++ List.replicate (width - xs.length) 0x00 := by
  simp [Impl.padRight, revZeros_eq, List.reverseAux_eq]

private theorem padRight_length {width : Nat} {xs : List UInt8} (h : xs.length ≤ width) :
    (Impl.padRight width xs).length = width := by
  rw [padRight_eq, List.length_append, List.length_replicate]
  omega

private theorem octalDigitsGo_length (n k : Nat) (acc : List UInt8) :
    (Impl.octalDigitsGo n k acc).length = k + acc.length := by
  induction k generalizing n acc with
  | zero => simp [Impl.octalDigitsGo]
  | succ k ih =>
    unfold Impl.octalDigitsGo
    rw [ih, List.length_cons]
    omega

private theorem sumList_le (xs : List UInt8) (acc : Nat) :
    Impl.sumList xs acc ≤ acc + 255 * xs.length := by
  induction xs generalizing acc with
  | nil => simp [Impl.sumList]
  | cons b rest ih =>
    unfold Impl.sumList
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have hrec := ih (acc + b.toNat)
    simp only [List.length_cons]
    omega

private theorem isAllZero_replicate (n : Nat) : Impl.isAllZero (List.replicate n 0x00) = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem isAllZero_false_of_mem {xs : List UInt8} {b : UInt8} (hm : b ∈ xs) (hne : b ≠ 0x00) :
    Impl.isAllZero xs = false := by
  induction xs with
  | nil => cases hm
  | cons x rest ih =>
    unfold Impl.isAllZero
    cases hm with
    | head => simp [beq_eq_false_iff_ne.mpr hne]
    | tail _ hrest =>
      by_cases hx : x = 0x00
      · simp [hx, ih hrest]
      · simp [beq_eq_false_iff_ne.mpr hx]

private theorem hasNoNul_mem {xs : List UInt8} (h : Impl.hasNoNul xs = true) : 0x00 ∉ xs := by
  induction xs with
  | nil => intro hm; cases hm
  | cons x rest ih =>
    unfold Impl.hasNoNul at h
    by_cases hx : x = 0x00
    · simp [hx] at h
    · simp only [beq_eq_false_iff_ne.mpr hx, Bool.false_eq_true, ↓reduceIte] at h
      intro hm
      cases hm with
      | head => exact hx rfl
      | tail _ hr => exact ih h hr

private theorem splitExactGo_append (n : Nat) (xs ys revAcc : List UInt8) (hlen : xs.length = n) :
    Impl.splitExactGo n (xs ++ ys) revAcc = some (revAcc.reverse ++ xs, ys) := by
  induction n generalizing xs revAcc with
  | zero =>
    cases xs with
    | nil => simp [Impl.splitExactGo]
    | cons => simp at hlen
  | succ n ih =>
    cases xs with
    | nil => simp at hlen
    | cons x rest =>
      simp only [List.cons_append]
      unfold Impl.splitExactGo
      rw [ih rest (x :: revAcc) (by simpa using hlen)]
      simp

private theorem splitExact_append {n : Nat} {xs : List UInt8} (ys : List UInt8) (hlen : xs.length = n) :
    Impl.splitExact n (xs ++ ys) = some (xs, ys) := by
  simpa [Impl.splitExact] using splitExactGo_append n xs ys [] hlen

private theorem splitExactGo_some (n : Nat) (xs revAcc pfx rest : List UInt8)
    (h : Impl.splitExactGo n xs revAcc = some (pfx, rest)) :
    pfx.length = revAcc.length + n ∧ pfx ++ rest = revAcc.reverse ++ xs := by
  induction n generalizing xs revAcc with
  | zero =>
    simp only [Impl.splitExactGo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    cases xs with
    | nil => simp [Impl.splitExactGo] at h
    | cons x tail =>
      unfold Impl.splitExactGo at h
      obtain ⟨h1, h2⟩ := ih tail (x :: revAcc) h
      simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at h1 h2
      exact ⟨by omega, h2⟩

private theorem splitExact_some {n : Nat} {xs pfx rest : List UInt8}
    (h : Impl.splitExact n xs = some (pfx, rest)) :
    pfx.length = n ∧ pfx ++ rest = xs := by
  simpa [Impl.splitExact] using splitExactGo_some n xs [] pfx rest h

private theorem scanSeg_no_nul (strict allowParent : Bool) (seg : Impl.SegKind) (bs : List UInt8)
    (h : Impl.scanSeg strict allowParent seg bs = true) : 0x00 ∉ bs := by
  induction bs generalizing seg with
  | nil => intro hm; cases hm
  | cons b rest ih =>
    unfold Impl.scanSeg at h
    by_cases h0 : b = 0x00
    · simp [h0] at h
    · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte] at h
      intro hm
      cases hm with
      | head => exact h0 rfl
      | tail _ hrest =>
        split at h
        · split at h
          · exact ih .empty h hrest
          · cases h
        · split at h
          · exact ih _ h hrest
          · exact ih .other h hrest

private theorem scanSeg_strict_not_ends_slash (allowParent : Bool) (seg : Impl.SegKind)
    (bs : List UInt8) (h : Impl.scanSeg true allowParent seg bs = true) :
    bs.getLast? ≠ some 0x2F := by
  induction bs generalizing seg with
  | nil => simp
  | cons b rest ih =>
    unfold Impl.scanSeg at h
    by_cases h0 : b = 0x00
    · simp [h0] at h
    · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte] at h
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, ne_eq, Option.some.injEq]
        intro hsl
        subst hsl
        simp only [beq_self_eq_true, ↓reduceIte] at h
        split at h
        · simp [Impl.scanSeg, Impl.segValid] at h
        · cases h
      | cons b2 rest2 =>
        rw [List.getLast?_cons_cons]
        split at h
        · split at h
          · exact ih .empty h
          · cases h
        · split at h
          · exact ih _ h
          · exact ih .other h

private theorem validatePathList_props {a p : Bool} {bs : List UInt8}
    (h : Impl.validatePathList a p bs = true) :
    bs ≠ [] ∧ 0x00 ∉ bs ∧ Impl.stripDirTrailingSlash bs = bs := by
  have hstrip (hlast : bs.getLast? ≠ some 0x2F) : Impl.stripDirTrailingSlash bs = bs := by
    unfold Impl.stripDirTrailingSlash
    cases hrev : bs.reverse with
    | nil => rfl
    | cons x xr =>
      by_cases hx : x = 0x2F
      · subst hx
        have : bs.getLast? = some 0x2F := by rw [← List.head?_reverse, hrev]; rfl
        exact absurd this hlast
      · cases xr with
        | nil => simp
        | cons a rest => simp [hx]
  cases bs with
  | nil => simp [Impl.validatePathList] at h
  | cons b rest =>
    by_cases hb : b = 0x2F
    · subst hb
      cases rest with
      | nil => simp [Impl.validatePathList] at h
      | cons b2 rest2 =>
        unfold Impl.validatePathList at h
        simp only [Bool.and_eq_true] at h
        refine ⟨by simp, ?_, hstrip ?_⟩
        · intro hm
          cases hm with
          | tail _ hr => exact scanSeg_no_nul true p .empty (b2 :: rest2) h.2 hr
        · rw [List.getLast?_cons_cons]
          exact scanSeg_strict_not_ends_slash p .empty (b2 :: rest2) h.2
    · have hscan : Impl.scanSeg true p .empty (b :: rest) = true := by
        unfold Impl.validatePathList at h
        split at h <;> simp_all
      exact ⟨by simp, scanSeg_no_nul true p .empty (b :: rest) hscan,
        hstrip (scanSeg_strict_not_ends_slash p .empty (b :: rest) hscan)⟩

private theorem validateLinkTargetList_no_nul {a p : Bool} {bs : List UInt8}
    (h : Impl.validateLinkTargetList a p bs = true) : 0x00 ∉ bs := by
  cases bs with
  | nil => simp [Impl.validateLinkTargetList] at h
  | cons b rest =>
    by_cases hb : b = 0x2F
    · subst hb
      unfold Impl.validateLinkTargetList at h
      simp only [Bool.and_eq_true] at h
      exact scanSeg_no_nul false p .empty (0x2F :: rest) h.2
    · have hscan : Impl.scanSeg false p .empty (b :: rest) = true := by
        unfold Impl.validateLinkTargetList at h
        split at h <;> simp_all
      exact scanSeg_no_nul false p .empty (b :: rest) hscan

private theorem findRightSlash_some (full suf : List UInt8) (idx : Nat) (best : Option Nat) (out : Nat)
    (hdrop : full.drop idx = suf)
    (hbest : ∀ k, best = some k →
      1 ≤ k ∧ k ≤ 155 ∧ 1 ≤ full.length - k - 1 ∧ full.length - k - 1 ≤ 100 ∧ full[k]? = some 0x2F)
    (hres : Impl.findRightSlash full.length idx best suf = some out) :
    1 ≤ out ∧ out ≤ 155 ∧ 1 ≤ full.length - out - 1 ∧ full.length - out - 1 ≤ 100 ∧
      full[out]? = some 0x2F := by
  induction suf generalizing idx best with
  | nil =>
    exact hbest out hres
  | cons b rest ih =>
    unfold Impl.findRightSlash at hres
    have hidxLt : idx < full.length := by
      have := congrArg List.length hdrop
      simp only [List.length_drop, List.length_cons] at this
      omega
    have h1 := List.drop_eq_getElem_cons hidxLt
    rw [hdrop] at h1
    have hget : full[idx]? = some b := by
      rw [List.getElem?_eq_getElem hidxLt, (List.cons.inj h1).1]
    have hdrop' : full.drop (idx + 1) = rest := (List.cons.inj h1).2.symm
    apply ih (idx + 1) _ hdrop' _ hres
    intro k hk
    split at hk
    · rename_i hc
      simp only [Option.some.injEq] at hk
      subst hk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      exact ⟨h1, h2, h4, h5, by rwa [h3] at hget⟩
    · exact hbest k hk

private theorem splitPathList_ok {bs pfx name : List UInt8}
    (hsplit : Impl.splitPathList bs = .ok (pfx, name))
    (hne : bs ≠ []) (hnul : 0x00 ∉ bs) :
    pfx.length ≤ 155 ∧ name ≠ [] ∧ name.length ≤ 100 ∧ 0x00 ∉ pfx ∧ 0x00 ∉ name ∧
      (if pfx.isEmpty then name else Impl.concatLists [pfx, [0x2F], name]) = bs := by
  unfold Impl.splitPathList at hsplit
  dsimp only at hsplit
  by_cases h100 : bs.length ≤ 100
  · simp only [h100, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hsplit
    obtain ⟨rfl, rfl⟩ := hsplit
    exact ⟨by decide, hne, h100, by simp, hnul, by simp⟩
  · simp only [h100, ↓reduceIte] at hsplit
    by_cases h256 : bs.length > 256
    · simp [h256] at hsplit
    · simp only [h256, ↓reduceIte] at hsplit
      cases hf : Impl.findRightSlash bs.length 0 none bs with
      | none => simp [hf] at hsplit
      | some idx =>
        simp only [hf] at hsplit
        obtain ⟨h1, h2, h3, h4, hget⟩ :=
          findRightSlash_some bs bs 0 none idx (by simp) (fun _ h => by cases h) hf
        cases hs : Impl.splitExact idx bs with
        | none => simp [hs] at hsplit
        | some pair =>
          rcases pair with ⟨p, tail⟩
          cases tail with
          | nil => simp [hs] at hsplit
          | cons sl nm =>
            simp only [hs, Except.ok.injEq, Prod.mk.injEq] at hsplit
            obtain ⟨rfl, rfl⟩ := hsplit
            obtain ⟨hplen, hcat⟩ := splitExact_some hs
            have hsl : sl = 0x2F := by
              rw [← hcat, List.getElem?_append_right (by omega), show idx - p.length = 0 by omega] at hget
              exact Option.some.inj hget
            subst hsl
            have hnlen : nm.length = bs.length - idx - 1 := by
              have := congrArg List.length hcat
              simp only [List.length_append, List.length_cons] at this
              omega
            refine ⟨by omega, by intro he; subst he; simp at hnlen; omega, by omega, ?_, ?_, ?_⟩
            · intro hm; exact hnul (hcat ▸ List.mem_append_left _ hm)
            · intro hm; exact hnul (hcat ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hm))
            · have hpne : p.isEmpty = false := by cases p with | nil => simp at hplen; omega | cons => rfl
              simp [hpne, concatLists_eq, hcat]

private theorem parseOctalGo_digits (n k acc : Nat) (tail : List UInt8) :
    Impl.parseOctalGo (.digits acc) (Impl.octalDigitsGo n k tail) =
      Impl.parseOctalGo (.digits (acc * 8 ^ k + n % 8 ^ k)) tail := by
  induction k generalizing n tail with
  | zero => simp [Impl.octalDigitsGo, Nat.mod_one]
  | succ k ih =>
    unfold Impl.octalDigitsGo
    rw [ih (n / 8)]
    unfold Impl.parseOctalGo
    have hd : n % 8 < 8 := Nat.mod_lt _ (by decide)
    have hval : (UInt8.ofNat (0x30 + n % 8)).toNat = 0x30 + n % 8 := Nat.mod_eq_of_lt (by omega)
    have hlo : 0x30 ≤ UInt8.ofNat (0x30 + n % 8) := by change 0x30 ≤ (UInt8.ofNat _).toNat; omega
    have hhi : UInt8.ofNat (0x30 + n % 8) ≤ 0x37 := by change (UInt8.ofNat _).toNat ≤ 0x37; omega
    simp only [hlo, hhi, decide_true, Bool.and_self, ↓reduceIte, show (UInt8.ofNat (0x30 + n % 8)).toNat - 0x30 = n % 8 by omega]
    congr 2
    have hdiv : n % (8 * 8 ^ k) / 8 = n / 8 % 8 ^ k := Nat.mod_mul_right_div_self n 8 (8 ^ k)
    have hmod8 : n % (8 * 8 ^ k) % 8 = n % 8 := Nat.mod_mul_left_mod n (8 ^ k) 8 |> fun h => by rwa [Nat.mul_comm] at h
    have hdm : 8 * (n % (8 * 8 ^ k) / 8) + n % (8 * 8 ^ k) % 8 = n % (8 * 8 ^ k) := Nat.div_add_mod _ 8
    rw [Nat.pow_succ', ← hdm, hdiv, hmod8, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (8 ^ k) 8,
      Nat.mul_comm (n / 8 % 8 ^ k) 8, Nat.add_assoc]
    cases tail <;> rfl

private theorem parseOctalGo_lead_digits (n k : Nat) (tail : List UInt8) (hn : n < 8 ^ (k + 1)) :
    Impl.parseOctalGo .lead (Impl.octalDigitsGo n (k + 1) tail) =
      Impl.parseOctalGo (.digits n) tail := by
  have hcons : ∃ b rest, Impl.octalDigitsGo n (k + 1) tail = b :: rest ∧
      0x30 ≤ b ∧ b ≤ 0x37 := by
    induction k generalizing n tail with
    | zero =>
      refine ⟨UInt8.ofNat (0x30 + n % 8), tail, rfl, ?_, ?_⟩
      · have : n % 8 < 8 := Nat.mod_lt _ (by decide)
        change 0x30 ≤ (0x30 + n % 8) % 256; omega
      · have : n % 8 < 8 := Nat.mod_lt _ (by decide)
        change (0x30 + n % 8) % 256 ≤ 0x37; omega
    | succ k ih =>
      unfold Impl.octalDigitsGo
      exact ih (n / 8) _ (Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_succ']))
  obtain ⟨b, rest, heq, hlo, hhi⟩ := hcons
  have hne20 : (b == 0x20) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h; subst h; exact absurd hlo (by decide)
  have hlead : Impl.parseOctalGo .lead (b :: rest) = Impl.parseOctalGo (.digits 0) (b :: rest) := by
    simp [Impl.parseOctalGo, hne20, hlo, hhi]
  rw [heq, hlead, ← heq, parseOctalGo_digits]
  simp [Nat.mod_eq_of_lt hn]

private theorem parseOctal_nul (n k : Nat) (hn : n < 8 ^ (k + 1)) :
    Impl.parseOctal (Impl.octalDigitsGo n (k + 1) [0x00]) = some n := by
  unfold Impl.parseOctal
  rw [parseOctalGo_lead_digits n k [0x00] hn]
  rfl

private theorem parseOctal_chksum (n : Nat) (hn : n < 8 ^ 6) :
    Impl.parseOctal (Impl.octalDigitsGo n 6 [0x00, 0x20]) = some n := by
  unfold Impl.parseOctal
  rw [parseOctalGo_lead_digits n 5 [0x00, 0x20] hn]
  rfl

private theorem readCStringGo_pad (xs revAcc : List UInt8) (m : Nat) (hnul : 0x00 ∉ xs) :
    Impl.readCStringGo (xs ++ List.replicate m 0x00) revAcc = revAcc.reverse ++ xs := by
  induction xs generalizing revAcc with
  | nil =>
    cases m with
    | zero => simp [Impl.readCStringGo]
    | succ m' => simp [List.replicate_succ, Impl.readCStringGo]
  | cons x rest ih =>
    have hx : x ≠ 0x00 := fun h => hnul (h ▸ List.mem_cons_self)
    simp only [List.cons_append]
    unfold Impl.readCStringGo
    simp only [beq_eq_false_iff_ne.mpr hx, Bool.false_eq_true, ↓reduceIte]
    rw [ih (x :: revAcc) (fun hm => hnul (List.mem_cons_of_mem _ hm))]
    simp

private theorem readCString_padRight {width : Nat} {xs : List UInt8} (hnul : 0x00 ∉ xs) :
    Impl.readCString (Impl.padRight width xs) = xs := by
  rw [padRight_eq]
  simpa [Impl.readCString] using readCStringGo_pad xs [] (width - xs.length) hnul

private theorem fromUTF8_roundtrip (s : String) :
    String.fromUTF8? (ByteArray.mk (Array.mk s.toByteArray.data.toList)) = some s := by
  simp [String.fromUTF8?, s.isValidUTF8]

private def mkHdrPre (nameBytes : List UInt8) (mode uid gid size mtime : Nat) : List UInt8 :=
  Impl.concatLists [
    Impl.padRight 100 nameBytes, Impl.octalDigitsGo mode 7 [0x00],
    Impl.octalDigitsGo uid 7 [0x00], Impl.octalDigitsGo gid 7 [0x00],
    Impl.octalDigitsGo size 11 [0x00], Impl.octalDigitsGo mtime 11 [0x00]
  ]

private def mkHdrPost (linkBytes unameBytes gnameBytes prefixBytes : List UInt8)
    (typeflag : UInt8) : List UInt8 :=
  Impl.concatLists [
    [typeflag], Impl.padRight 100 linkBytes, Impl.ustarMagic, Impl.ustarVersion,
    Impl.padRight 32 unameBytes, Impl.padRight 32 gnameBytes, Impl.revZeros 16 [],
    Impl.padRight 155 prefixBytes, Impl.revZeros 12 []
  ]

private theorem revAppendHeader_decode (uOpts : UnpackOptions) (revAcc : List UInt8)
    (name pfx link : List UInt8) (path uname gname : String) (payload : EntryPayload)
    (mode : UInt16) (uid gid size mtime : Nat) (typeflag : UInt8)
    (hnameNe : name ≠ []) (hnameSz : name.length ≤ 100) (hnameNul : 0x00 ∉ name)
    (hpfxSz : pfx.length ≤ 155) (hpfxNul : 0x00 ∉ pfx)
    (hlinkSz : link.length ≤ 100)
    (hunameSz : uname.toByteArray.data.toList.length ≤ 32)
    (hunameNul : 0x00 ∉ uname.toByteArray.data.toList)
    (hgnameSz : gname.toByteArray.data.toList.length ≤ 32)
    (hgnameNul : 0x00 ∉ gname.toByteArray.data.toList)
    (hjoin : (if pfx.isEmpty then name else Impl.concatLists [pfx, [0x2F], name]) =
      path.toByteArray.data.toList)
    (hpath : Impl.validatePathList uOpts.allowAbsolute uOpts.allowParentTraversal
      path.toByteArray.data.toList = true)
    (hstrip : Impl.stripDirTrailingSlash path.toByteArray.data.toList =
      path.toByteArray.data.toList)
    (hmode : ¬(mode.toNat ≥ Impl.maxMode)) (huid : uid < 8 ^ 7) (hgid : gid < 8 ^ 7)
    (hsize : size < 8 ^ 11) (hmtime : mtime < 8 ^ 11) :
    ∃ hdr : List UInt8,
      Impl.revAppendHeader revAcc name pfx link uname.toByteArray.data.toList
        gname.toByteArray.data.toList mode.toNat uid gid size mtime typeflag =
        hdr.reverse ++ revAcc ∧
      hdr.length = 512 ∧
      Impl.isAllZero hdr = false ∧
      ∀ (afterHdr nextRest : List UInt8) (totalBytes nextTotal entryCount : Nat) (isDir : Bool),
        entryCount < uOpts.maxEntries →
        Impl.decodePayload uOpts afterHdr (Impl.padRight 100 link) totalBytes size typeflag =
          .ok (payload, nextRest, nextTotal, isDir) →
        Impl.decodeEntry uOpts hdr afterHdr totalBytes entryCount =
          .ok ({ path, payload, mode, uid, gid, mtime, uname, gname }, nextRest, nextTotal) := by
  let hdrPre := mkHdrPre name mode.toNat uid gid size mtime
  let hdrPost := mkHdrPost link uname.toByteArray.data.toList gname.toByteArray.data.toList pfx typeflag
  let chksum := Impl.sumList hdrPost (Impl.sumList hdrPre 256)
  let chkField := Impl.octalDigitsGo chksum 6 [0x00, 0x20]
  let hdr := hdrPre ++ chkField ++ hdrPost
  have hpreLen : hdrPre.length = 148 := by
    simp [hdrPre, mkHdrPre, concatLists_eq, padRight_length hnameSz, octalDigitsGo_length]
  have hpostLen : hdrPost.length = 356 := by
    simp [hdrPost, mkHdrPost, concatLists_eq, padRight_length hlinkSz, padRight_length hunameSz,
      padRight_length hgnameSz, padRight_length hpfxSz, Impl.ustarMagic, Impl.ustarVersion, revZeros_eq]
  have hchkLen : chkField.length = 8 := by simp [chkField, octalDigitsGo_length]
  have hchkLt : chksum < 8 ^ 6 := by
    have h1 := sumList_le hdrPre 256
    have h2 := sumList_le hdrPost (Impl.sumList hdrPre 256)
    omega
  have hmodeLt : mode.toNat < 8 ^ 7 := by unfold Impl.maxMode at hmode; omega
  have hnameEmpty : name.isEmpty = false := by cases name with | nil => exact absurd rfl hnameNe | cons => rfl
  have hnz : Impl.isAllZero hdr = false := by
    apply isAllZero_false_of_mem (b := 0x75) _ (by decide)
    apply List.mem_append_right
    simp [hdrPost, mkHdrPost, concatLists_eq, Impl.ustarMagic]
  refine ⟨hdr, ?_, ?_, hnz, ?_⟩
  · simp [Impl.revAppendHeader, revConcatGo_eq, hdr, hdrPre, hdrPost, mkHdrPre, mkHdrPost,
      chksum, chkField, List.append_assoc]
  · rw [List.length_append, List.length_append, hpreLen, hchkLen, hpostLen]
  · intro afterHdr nextRest totalBytes nextTotal entryCount isDir hEnt hPay
    have htfLen : ([typeflag] : List UInt8).length = 1 := rfl
    have hmagLen : Impl.ustarMagic.length = 6 := rfl
    have hverLen : Impl.ustarVersion.length = 2 := rfl
    have hz16Len : (Impl.revZeros 16 []).length = 16 := rfl
    have hpre8m : (Impl.octalDigitsGo mode.toNat 7 [0x00]).length = 8 := by simp [octalDigitsGo_length]
    have hpre8u : (Impl.octalDigitsGo uid 7 [0x00]).length = 8 := by simp [octalDigitsGo_length]
    have hpre8g : (Impl.octalDigitsGo gid 7 [0x00]).length = 8 := by simp [octalDigitsGo_length]
    have hpre12s : (Impl.octalDigitsGo size 11 [0x00]).length = 12 := by simp [octalDigitsGo_length]
    unfold Impl.decodeEntry
    rw [show hdr = hdrPre ++ (chkField ++ hdrPost) by simp [hdr, List.append_assoc],
      splitExact_append _ hpreLen]
    dsimp only
    rw [splitExact_append _ hchkLen]
    dsimp only
    rw [show hdrPost = [typeflag] ++ (Impl.padRight 100 link ++ (Impl.ustarMagic ++ (Impl.ustarVersion ++
        (Impl.padRight 32 uname.toByteArray.data.toList ++
          (Impl.padRight 32 gname.toByteArray.data.toList ++
            (Impl.revZeros 16 [] ++ (Impl.padRight 155 pfx ++ Impl.revZeros 12 []))))))) by
      simp [hdrPost, mkHdrPost, concatLists_eq]]
    rw [splitExact_append _ htfLen]; dsimp only
    rw [splitExact_append _ (padRight_length hlinkSz)]; dsimp only
    rw [splitExact_append _ hmagLen]; dsimp only
    rw [splitExact_append _ hverLen]; dsimp only
    simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [parseOctal_chksum chksum hchkLt]; dsimp only
    have hsumEq : Impl.sumList ([typeflag] ++ (Impl.padRight 100 link ++ (Impl.ustarMagic ++ (Impl.ustarVersion ++
        (Impl.padRight 32 uname.toByteArray.data.toList ++
          (Impl.padRight 32 gname.toByteArray.data.toList ++
            (Impl.revZeros 16 [] ++ (Impl.padRight 155 pfx ++ Impl.revZeros 12 []))))))))
        (Impl.sumList hdrPre 256) = chksum := by
      simp [chksum, hdrPost, mkHdrPost, concatLists_eq]
    rw [hsumEq]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, show ¬(entryCount ≥ uOpts.maxEntries) by omega]
    rw [show hdrPre = Impl.padRight 100 name ++ (Impl.octalDigitsGo mode.toNat 7 [0x00] ++
        (Impl.octalDigitsGo uid 7 [0x00] ++ (Impl.octalDigitsGo gid 7 [0x00] ++
          (Impl.octalDigitsGo size 11 [0x00] ++ Impl.octalDigitsGo mtime 11 [0x00])))) by
      simp [hdrPre, mkHdrPre, concatLists_eq]]
    rw [splitExact_append _ (padRight_length hnameSz)]; dsimp only
    rw [splitExact_append _ hpre8m]; dsimp only
    rw [splitExact_append _ hpre8u]; dsimp only
    rw [splitExact_append _ hpre8g]; dsimp only
    rw [splitExact_append _ hpre12s]; dsimp only
    rw [parseOctal_nul mode.toNat 6 hmodeLt, parseOctal_nul uid 6 huid, parseOctal_nul gid 6 hgid,
      parseOctal_nul size 10 hsize, parseOctal_nul mtime 10 hmtime]
    dsimp only
    simp only [hmode, ↓reduceIte]
    rw [hPay]; dsimp only
    rw [splitExact_append _ (padRight_length hunameSz)]; dsimp only
    rw [splitExact_append _ (padRight_length hgnameSz)]; dsimp only
    rw [splitExact_append _ hz16Len]; dsimp only
    rw [splitExact_append _ (padRight_length hpfxSz)]; dsimp only
    simp only [readCString_padRight hnameNul, hnameEmpty, Bool.false_eq_true, ↓reduceIte]
    rw [readCString_padRight hpfxNul, hjoin]
    have hdirEq : (if isDir = true then Impl.stripDirTrailingSlash path.toByteArray.data.toList
        else path.toByteArray.data.toList) = path.toByteArray.data.toList := by
      cases isDir <;> simp [hstrip]
    simp only [hdirEq, hpath, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [readCString_padRight hunameNul, readCString_padRight hgnameNul,
      fromUTF8_roundtrip path, fromUTF8_roundtrip uname, fromUTF8_roundtrip gname, UInt16.ofNat_toNat]

private theorem packEntry_decode (pOpts : PackOptions) (entry : TarEntry) (revAcc revAcc' : List UInt8)
    (hpack : Impl.packEntry pOpts entry revAcc = .ok revAcc') :
    ∃ chunk : List UInt8,
      revAcc' = chunk.reverse ++ revAcc ∧
      chunk.length = 512 + entryPayloadSize entry.payload + Impl.padLen (entryPayloadSize entry.payload) ∧
      chunk.length % 512 = 0 ∧
      ∀ (uOpts : UnpackOptions) (more : List UInt8) (totalBytes entryCount : Nat),
        uOpts.allowAbsolute = pOpts.allowAbsolute →
        uOpts.allowParentTraversal = pOpts.allowParentTraversal →
        entryCount < uOpts.maxEntries →
        totalBytes + entryPayloadSize entry.payload ≤ uOpts.maxTotalBytes →
        ∃ hdr afterHdr,
          Impl.splitExact 512 (chunk ++ more) = some (hdr, afterHdr) ∧
          Impl.isAllZero hdr = false ∧
          Impl.decodeEntry uOpts hdr afterHdr totalBytes entryCount =
            .ok (entry, more, totalBytes + entryPayloadSize entry.payload) := by
  unfold Impl.packEntry at hpack
  by_cases hpath : Impl.validatePathList pOpts.allowAbsolute pOpts.allowParentTraversal entry.path.toByteArray.data.toList = true
  · simp only [hpath, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpack
    obtain ⟨hpathNe, hpathNul, hpathStrip⟩ := validatePathList_props hpath
    cases hsp : Impl.splitPathList entry.path.toByteArray.data.toList with
    | error e => simp [hsp] at hpack
    | ok pair =>
      rcases pair with ⟨pfx, name⟩
      simp only [hsp] at hpack
      obtain ⟨hpfxSz, hnameNe, hnameSz, hpfxNul, hnameNul, hjoin⟩ := splitPathList_ok hsp hpathNe hpathNul
      by_cases hmode : entry.mode.toNat ≥ Impl.maxMode
      · simp only [hmode, ↓reduceIte] at hpack; cases hpack
      · simp only [hmode, ↓reduceIte] at hpack
        by_cases hnum : (entry.uid ≥ Impl.maxOctal7 || entry.gid ≥ Impl.maxOctal7 || entry.mtime ≥ Impl.maxOctal11) = true
        · simp only [hnum, ↓reduceIte] at hpack; cases hpack
        · simp only [hnum, Bool.false_eq_true, ↓reduceIte] at hpack
          have huid : entry.uid < 8 ^ 7 := by simp [Impl.maxOctal7] at hnum; omega
          have hgid : entry.gid < 8 ^ 7 := by simp [Impl.maxOctal7] at hnum; omega
          have hmtime : entry.mtime < 8 ^ 11 := by simp [Impl.maxOctal11] at hnum; omega
          by_cases hstrNul : (!Impl.hasNoNul entry.uname.toByteArray.data.toList || !Impl.hasNoNul entry.gname.toByteArray.data.toList) = true
          · simp only [hstrNul, ↓reduceIte] at hpack; cases hpack
          · simp only [hstrNul, Bool.false_eq_true, ↓reduceIte] at hpack
            have hunameNul : 0x00 ∉ entry.uname.toByteArray.data.toList :=
              hasNoNul_mem (by simp at hstrNul; exact hstrNul.1)
            have hgnameNul : 0x00 ∉ entry.gname.toByteArray.data.toList :=
              hasNoNul_mem (by simp at hstrNul; exact hstrNul.2)
            by_cases hstrSz : (entry.uname.toByteArray.data.toList.length > 32 || entry.gname.toByteArray.data.toList.length > 32) = true
            · simp only [hstrSz, ↓reduceIte] at hpack; cases hpack
            · simp only [hstrSz, Bool.false_eq_true, ↓reduceIte] at hpack
              have hstrSz' : ¬(entry.uname.toByteArray.data.toList.length > 32) ∧
                  ¬(entry.gname.toByteArray.data.toList.length > 32) := by
                simpa [Bool.or_eq_true, decide_eq_true_eq, not_or] using hstrSz
              have hunameSz : entry.uname.toByteArray.data.toList.length ≤ 32 := by omega
              have hgnameSz : entry.gname.toByteArray.data.toList.length ≤ 32 := by omega
              let baseOpts : UnpackOptions := {
                allowAbsolute := pOpts.allowAbsolute
                allowParentTraversal := pOpts.allowParentTraversal
              }
              cases entry with
              | mk path payload mode uid gid mtime uname gname =>
                dsimp only at hpath hpathStrip hmode huid hgid hmtime hunameNul hgnameNul hunameSz hgnameSz hjoin hpack
                cases payload with
                | regular data =>
                  by_cases hdataSz : data.data.toList.length ≥ Impl.maxOctal11
                  · simp only [hdataSz, ↓reduceIte] at hpack; cases hpack
                  · simp only [hdataSz, ↓reduceIte, Except.ok.injEq] at hpack
                    subst hpack
                    have hdataLt : data.data.toList.length < 8 ^ 11 := by unfold Impl.maxOctal11 at hdataSz; omega
                    obtain ⟨hdr, hrev, hhdrLen, hnz, _⟩ :=
                      revAppendHeader_decode baseOpts revAcc name pfx [] path uname gname (.regular data)
                        mode uid gid data.data.toList.length mtime 0x30
                        hnameNe hnameSz hnameNul hpfxSz hpfxNul (by decide) hunameSz hunameNul
                        hgnameSz hgnameNul hjoin hpath hpathStrip hmode huid hgid hdataLt hmtime
                    let pad : List UInt8 := List.replicate (Impl.padLen data.data.toList.length) 0x00
                    refine ⟨hdr ++ data.data.toList ++ pad, ?_, ?_, ?_, ?_⟩
                    · rw [revZeros_eq, List.reverseAux_eq, hrev]
                      simp [pad, List.append_assoc]
                    · rw [List.length_append, List.length_append, hhdrLen, List.length_replicate]
                      rfl
                    · rw [List.length_append, List.length_append, hhdrLen, List.length_replicate]
                      unfold Impl.padLen; omega
                    · intro uOpts more totalBytes entryCount hAbs hPar hEnt hTot
                      obtain ⟨hdr', hrev', _, _, hdec⟩ :=
                        revAppendHeader_decode uOpts revAcc name pfx [] path uname gname (.regular data)
                          mode uid gid data.data.toList.length mtime 0x30
                          hnameNe hnameSz hnameNul hpfxSz hpfxNul (by decide) hunameSz hunameNul
                          hgnameSz hgnameNul hjoin (by rw [hAbs, hPar]; exact hpath) hpathStrip
                          hmode huid hgid hdataLt hmtime
                      have heq : hdr' = hdr := List.reverse_inj.mp (List.append_cancel_right (hrev'.symm.trans hrev))
                      subst heq
                      refine ⟨hdr', data.data.toList ++ pad ++ more, ?_, hnz, hdec _ _ _ _ _ false hEnt ?_⟩
                      · rw [show hdr' ++ data.data.toList ++ pad ++ more = hdr' ++ (data.data.toList ++ pad ++ more) by
                          simp [List.append_assoc]]
                        exact splitExact_append _ hhdrLen
                      · unfold Impl.decodePayload
                        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte,
                          show ¬(totalBytes + data.data.toList.length > uOpts.maxTotalBytes) from
                            Nat.not_lt.mpr hTot]
                        rw [show data.data.toList ++ pad ++ more = data.data.toList ++ (pad ++ more) by
                          simp [List.append_assoc], splitExact_append _ rfl]
                        dsimp only
                        rw [splitExact_append _ List.length_replicate]
                        dsimp only
                        rw [isAllZero_replicate]
                        rfl
                | directory =>
                  simp only [Except.ok.injEq] at hpack
                  subst hpack
                  obtain ⟨hdr, hrev, hhdrLen, hnz, _⟩ :=
                    revAppendHeader_decode baseOpts revAcc name pfx [] path uname gname .directory
                      mode uid gid 0 mtime 0x35
                      hnameNe hnameSz hnameNul hpfxSz hpfxNul (by decide) hunameSz hunameNul
                      hgnameSz hgnameNul hjoin hpath hpathStrip hmode huid hgid (by decide) hmtime
                  refine ⟨hdr, hrev, by rw [hhdrLen]; dsimp only [entryPayloadSize, Impl.padLen], by rw [hhdrLen], ?_⟩
                  intro uOpts more totalBytes entryCount hAbs hPar hEnt _
                  obtain ⟨hdr', hrev', _, _, hdec⟩ :=
                    revAppendHeader_decode uOpts revAcc name pfx [] path uname gname .directory
                      mode uid gid 0 mtime 0x35
                      hnameNe hnameSz hnameNul hpfxSz hpfxNul (by decide) hunameSz hunameNul
                      hgnameSz hgnameNul hjoin (by rw [hAbs, hPar]; exact hpath) hpathStrip
                      hmode huid hgid (by decide) hmtime
                  have heq : hdr' = hdr := List.reverse_inj.mp (List.append_cancel_right (hrev'.symm.trans hrev))
                  subst heq
                  exact ⟨hdr', more, splitExact_append _ hhdrLen, hnz, hdec _ _ _ _ _ true hEnt rfl⟩
                | symlink target =>
                  by_cases hlink : Impl.validateLinkTargetList pOpts.allowAbsolute pOpts.allowParentTraversal target.toByteArray.data.toList = true
                  · simp only [hlink, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpack
                    have hlinkNul := validateLinkTargetList_no_nul hlink
                    by_cases hlinkSz : target.toByteArray.data.toList.length > 100
                    · simp only [hlinkSz, ↓reduceIte] at hpack; cases hpack
                    · simp only [hlinkSz, ↓reduceIte, Except.ok.injEq] at hpack
                      subst hpack
                      have hlinkLe : target.toByteArray.data.toList.length ≤ 100 := by omega
                      obtain ⟨hdr, hrev, hhdrLen, hnz, _⟩ :=
                        revAppendHeader_decode baseOpts revAcc name pfx target.toByteArray.data.toList
                          path uname gname (.symlink target) mode uid gid 0 mtime 0x32
                          hnameNe hnameSz hnameNul hpfxSz hpfxNul hlinkLe hunameSz hunameNul
                          hgnameSz hgnameNul hjoin hpath hpathStrip hmode huid hgid (by decide) hmtime
                      refine ⟨hdr, hrev, by rw [hhdrLen]; dsimp only [entryPayloadSize, Impl.padLen], by rw [hhdrLen], ?_⟩
                      intro uOpts more totalBytes entryCount hAbs hPar hEnt _
                      obtain ⟨hdr', hrev', _, _, hdec⟩ :=
                        revAppendHeader_decode uOpts revAcc name pfx target.toByteArray.data.toList
                          path uname gname (.symlink target) mode uid gid 0 mtime 0x32
                          hnameNe hnameSz hnameNul hpfxSz hpfxNul hlinkLe hunameSz hunameNul
                          hgnameSz hgnameNul hjoin (by rw [hAbs, hPar]; exact hpath) hpathStrip
                          hmode huid hgid (by decide) hmtime
                      have heq : hdr' = hdr := List.reverse_inj.mp (List.append_cancel_right (hrev'.symm.trans hrev))
                      subst heq
                      refine ⟨hdr', more, splitExact_append _ hhdrLen, hnz, hdec _ _ _ _ _ false hEnt ?_⟩
                      unfold Impl.decodePayload
                      simp only [show ((0x32 : UInt8) == 0x30) = false by decide,
                        show ((0x32 : UInt8) == 0x00) = false by decide,
                        show ((0x32 : UInt8) == 0x35) = false by decide,
                        show ((0x32 : UInt8) == 0x32) = true by decide,
                        show ((0 : Nat) != 0) = false by decide,
                        Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                        readCString_padRight hlinkNul, hAbs, hPar, hlink, Bool.not_true,
                        fromUTF8_roundtrip target]
                      rfl
                  · simp only [hlink, Bool.not_false, ↓reduceIte] at hpack; cases hpack
  · simp only [hpath, Bool.not_false, ↓reduceIte] at hpack; cases hpack

private def rangePayloadBytes (entries : Array TarEntry) (i : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 =>
    if h : i < entries.size then
      entryPayloadSize entries[i].payload + rangePayloadBytes entries (i + 1) r
    else
      0

private theorem rangePayloadBytes_eq_foldl (entries : Array TarEntry) :
    rangePayloadBytes entries 0 entries.size = totalPayloadBytes entries := by
  have go (i r acc : Nat) (hir : i + r = entries.size) :
      acc + rangePayloadBytes entries i r =
        (entries.toList.drop i).foldl (fun s e => s + entryPayloadSize e.payload) acc := by
    induction r generalizing i acc with
    | zero =>
      have : i = entries.size := by omega
      subst this
      rw [List.drop_of_length_le (by simp)]
      simp [rangePayloadBytes]
    | succ r ih =>
      have hilt : i < entries.size := by omega
      unfold rangePayloadBytes
      simp only [hilt, ↓reduceDIte]
      rw [show entries.toList.drop i = entries[i] :: entries.toList.drop (i + 1) from
        List.drop_eq_getElem_cons hilt, List.foldl_cons, ← Nat.add_assoc]
      exact ih (i + 1) _ (by omega)
  simpa [totalPayloadBytes, ← Array.foldl_toList] using go 0 entries.size 0 (by omega)

private def pushEntries (decoded entries : Array TarEntry) (i : Nat) : Nat → Array TarEntry
  | 0 => decoded
  | r + 1 =>
    if h : i < entries.size then
      pushEntries (decoded.push entries[i]) entries (i + 1) r
    else
      decoded

private theorem pushEntries_eq (decoded entries : Array TarEntry) (i r : Nat)
    (hir : i + r = entries.size) (hsz : decoded.size = i)
    (hget : ∀ k (hk : k < i), decoded[k]'(by omega) = entries[k]'(by omega)) :
    pushEntries decoded entries i r = entries := by
  induction r generalizing decoded i with
  | zero =>
    unfold pushEntries
    exact Array.ext (by omega) fun k hk _ => hget k (by omega)
  | succ r ih =>
    have hilt : i < entries.size := by omega
    unfold pushEntries
    simp only [hilt, ↓reduceDIte]
    refine ih (decoded.push entries[i]) (i + 1) (by omega) (by rw [Array.size_push, hsz]) ?_
    intro k hk
    rw [Array.getElem_push]
    by_cases hki : k < decoded.size
    · simp only [hki, ↓reduceDIte]
      exact hget k (by omega)
    · simp only [hki, ↓reduceDIte]
      congr 1
      omega

private theorem replicate_add_eq {α : Type} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

private theorem packEntriesGo_decode (pOpts : PackOptions) (uOpts : UnpackOptions)
    (entries : Array TarEntry) (i r : Nat) (revAcc revBody : List UInt8)
    (hAbs : uOpts.allowAbsolute = pOpts.allowAbsolute)
    (hPar : uOpts.allowParentTraversal = pOpts.allowParentTraversal)
    (hir : i + r = entries.size)
    (hpack : Impl.packEntriesGo pOpts entries i r revAcc = .ok revBody) :
    ∃ body : List UInt8,
      revBody = body.reverse ++ revAcc ∧
      512 * r ≤ body.length ∧
      body.length % 512 = 0 ∧
      ∀ (fuel total : Nat) (decoded : Array TarEntry),
        r + 1 ≤ fuel →
        decoded.size + r ≤ uOpts.maxEntries →
        total + rangePayloadBytes entries i r ≤ uOpts.maxTotalBytes →
        Impl.unpackLoop uOpts fuel total (body ++ List.replicate 1024 0x00) decoded =
          .ok (pushEntries decoded entries i r) := by
  induction r generalizing i revAcc with
  | zero =>
    simp only [Impl.packEntriesGo, Except.ok.injEq] at hpack
    subst hpack
    refine ⟨[], by simp, by simp, by simp, ?_⟩
    intro fuel total decoded hFuel _ _
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hrep : List.replicate 1024 (0x00 : UInt8) =
          List.replicate 512 0x00 ++ List.replicate 512 0x00 :=
        replicate_add_eq 512 512 0x00
      unfold Impl.unpackLoop pushEntries
      rw [List.nil_append, hrep, splitExact_append _ (List.length_replicate)]
      dsimp only
      rw [isAllZero_replicate]
      simp only [↓reduceIte]
      rw [show List.replicate 512 (0x00 : UInt8) = List.replicate 512 0x00 ++ [] from (List.append_nil _).symm,
        splitExact_append _ (List.length_replicate)]
      dsimp only
      rw [isAllZero_replicate]
      rfl
  | succ r ih =>
    have hilt : i < entries.size := by omega
    unfold Impl.packEntriesGo at hpack
    simp only [hilt, ↓reduceDIte] at hpack
    cases he : Impl.packEntry pOpts entries[i] revAcc with
    | error e => simp [he] at hpack
    | ok revAcc' =>
      simp only [he] at hpack
      obtain ⟨chunk, hcrev, hclen, hcmod, hcdec⟩ := packEntry_decode pOpts entries[i] revAcc revAcc' he
      obtain ⟨restBody, hrrev, hrmin, hrmod, hrdec⟩ := ih (i + 1) revAcc' (by omega) hpack
      refine ⟨chunk ++ restBody, ?_, ?_, ?_, ?_⟩
      · rw [hrrev, hcrev, List.reverse_append, List.append_assoc]
      · rw [List.length_append]; omega
      · rw [List.length_append]; omega
      · intro fuel total decoded hFuel hEnt hTot
        cases fuel with
        | zero => omega
        | succ fuel' =>
          unfold rangePayloadBytes at hTot
          simp only [hilt, ↓reduceDIte] at hTot
          obtain ⟨hdr, afterHdr, hsp, hnz, hdec⟩ :=
            hcdec uOpts (restBody ++ List.replicate 1024 0x00) total decoded.size hAbs hPar
              (by omega) (by omega)
          unfold Impl.unpackLoop pushEntries
          simp only [hilt, ↓reduceDIte]
          rw [List.append_assoc, hsp]
          dsimp only
          rw [hnz]
          simp only [Bool.false_eq_true, ↓reduceIte, hdec]
          exact hrdec fuel' (total + entryPayloadSize entries[i].payload) (decoded.push entries[i])
            (by omega) (by rw [Array.size_push]; omega) (by omega)

theorem unpackWith_packWith (pOpts : PackOptions) (uOpts : UnpackOptions)
    (entries : Array TarEntry) (archive : ByteArray)
    (hPack : packWith pOpts entries = .ok archive)
    (hAbs : uOpts.allowAbsolute = pOpts.allowAbsolute)
    (hParent : uOpts.allowParentTraversal = pOpts.allowParentTraversal)
    (hEntries : entries.size ≤ uOpts.maxEntries)
    (hBytes : totalPayloadBytes entries ≤ uOpts.maxTotalBytes) :
    unpackWith uOpts archive = .ok entries := by
  change Impl.packWith pOpts entries = .ok archive at hPack
  change Impl.unpackWith uOpts archive = .ok entries
  unfold Impl.packWith at hPack
  cases hb : Impl.packEntriesGo pOpts entries 0 entries.size [] with
  | error e => simp [hb] at hPack
  | ok revBody =>
    simp only [hb, Except.ok.injEq] at hPack
    subst hPack
    obtain ⟨body, hrev, hmin, hmod, hdec⟩ :=
      packEntriesGo_decode pOpts uOpts entries 0 entries.size [] revBody hAbs hParent (by omega) hb
    have hbytes : (Impl.revZeros 1024 revBody).reverse = body ++ List.replicate 1024 0x00 := by
      rw [revZeros_eq, hrev, List.append_nil, List.reverse_append, List.reverse_reverse, List.reverse_replicate]
    have hsz : (body ++ List.replicate 1024 0x00).length = body.length + 1024 := by
      rw [List.length_append, List.length_replicate]
    have hcond : (body.length + 1024 < 1024 || (body.length + 1024) % 512 != 0) = false := by
      have h1 : ¬(body.length + 1024 < 1024) := by omega
      have h2 : (body.length + 1024) % 512 = 0 := by omega
      simp [h1, h2]
    unfold Impl.unpackWith
    simp only [ByteArray.size, Array.size, hbytes, hsz, hcond, Bool.false_eq_true, ↓reduceIte]
    have hloop := hdec ((body.length + 1024) / 512) 0 #[] (by omega)
      (by simpa using hEntries) (by rw [Nat.zero_add, rangePayloadBytes_eq_foldl]; exact hBytes)
    rwa [pushEntries_eq #[] entries 0 entries.size (by omega) rfl (fun _ hk => by omega)] at hloop

theorem packWith_injective (opts : PackOptions) (a b : Array TarEntry) (bs : ByteArray)
    (ha : packWith opts a = .ok bs) (hb : packWith opts b = .ok bs) :
    a = b := by
  let uOpts : UnpackOptions := {
    allowAbsolute := opts.allowAbsolute
    allowParentTraversal := opts.allowParentTraversal
    maxEntries := max a.size b.size
    maxTotalBytes := max (totalPayloadBytes a) (totalPayloadBytes b)
  }
  have hua := unpackWith_packWith opts uOpts a bs ha rfl rfl (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hub := unpackWith_packWith opts uOpts b bs hb rfl rfl (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  rw [hua] at hub
  exact Except.ok.inj hub

theorem packWith_size_mod_512 (opts : PackOptions) (entries : Array TarEntry)
    (archive : ByteArray) (hPack : packWith opts entries = .ok archive) :
    archive.size % 512 = 0 := by
  change Impl.packWith opts entries = .ok archive at hPack
  unfold Impl.packWith at hPack
  cases hb : Impl.packEntriesGo opts entries 0 entries.size [] with
  | error e => simp [hb] at hPack
  | ok revBody =>
    simp only [hb, Except.ok.injEq] at hPack
    subst hPack
    obtain ⟨body, hrev, _, hmod, _⟩ :=
      packEntriesGo_decode opts { allowAbsolute := opts.allowAbsolute, allowParentTraversal := opts.allowParentTraversal }
        entries 0 entries.size [] revBody rfl rfl (by omega) hb
    have hbytes : (Impl.revZeros 1024 revBody).reverse = body ++ List.replicate 1024 0x00 := by
      rw [revZeros_eq, hrev, List.append_nil, List.reverse_append, List.reverse_reverse, List.reverse_replicate]
    simp only [ByteArray.size, Array.size, hbytes, List.length_append, List.length_replicate]
    omega

theorem pack_empty_unpack :
    (pack #[]).bind unpack = .ok #[] := by
  have hex : ∃ a, packWith {} #[] = .ok a :=
    ⟨ByteArray.mk (Array.mk (Impl.revZeros 1024 []).reverse), by
      simp only [packWith, Impl.packWith, Impl.packEntriesGo, List.size_toArray, List.length_nil]⟩
  obtain ⟨a, ha⟩ := hex
  change (packWith {} #[]).bind (unpackWith {}) = .ok #[]
  rw [ha]
  exact unpackWith_packWith {} {} #[] a ha rfl rfl (by simp) (by simp [totalPayloadBytes])

private def lookupEdit (edits : List (Nat × UInt8)) (k : Nat) (orig : UInt8) : UInt8 :=
  match edits with
  | [] => orig
  | (idx, val) :: rest => if k == idx then val else lookupEdit rest k orig

private def applyEditsGo (edits : List (Nat × UInt8)) (k : Nat) :
    List UInt8 → List UInt8 → List UInt8
  | [], revAcc => revAcc.reverse
  | b :: rest, revAcc => applyEditsGo edits (k + 1) rest (lookupEdit edits k b :: revAcc)

private def headerSumGo (k rem acc : Nat) : List UInt8 → Nat
  | [] => acc
  | b :: rest =>
    match rem with
    | 0 => acc
    | r + 1 =>
      let v := if 148 ≤ k && k < 156 then 0x20 else b.toNat
      headerSumGo (k + 1) r (acc + v) rest

private def patchArchive (bs : ByteArray) (edits : List (Nat × UInt8)) (fixSum : Bool) : ByteArray :=
  let raw := applyEditsGo edits 0 bs.data.toList []
  if !fixSum then
    ByteArray.mk (Array.mk raw)
  else
    let sum := headerSumGo 0 512 0 raw
    let sumEdits : List (Nat × UInt8) := [
      (148, UInt8.ofNat (0x30 + (sum / 32768) % 8)),
      (149, UInt8.ofNat (0x30 + (sum / 4096) % 8)),
      (150, UInt8.ofNat (0x30 + (sum / 512) % 8)),
      (151, UInt8.ofNat (0x30 + (sum / 64) % 8)),
      (152, UInt8.ofNat (0x30 + (sum / 8) % 8)),
      (153, UInt8.ofNat (0x30 + sum % 8)),
      (154, 0x00),
      (155, 0x20)
    ]
    ByteArray.mk (Array.mk (applyEditsGo sumEdits 0 raw []))

private def repeatChar (c : Char) (n : Nat) : String :=
  String.ofList (List.replicate n c)

private def roundTripOk (entries : Array TarEntry) : Bool :=
  match pack entries with
  | .ok bs =>
    match unpack bs with
    | .ok out => out == entries
    | .error _ => false
  | .error _ => false

private def unpackPatched (entries : Array TarEntry) (edits : List (Nat × UInt8))
    (fixSum : Bool) : Except TarError (Array TarEntry) :=
  match pack entries with
  | .ok bs => unpack (patchArchive bs edits fixSum)
  | .error e => .error e

private def isErr {α : Type} (expected : TarError) : Except TarError α → Bool
  | .error e => e == expected
  | .ok _ => false

private def longSplitPath : String :=
  repeatChar 'a' 60 ++ "/" ++ repeatChar 'b' 50 ++ "/" ++ repeatChar 'c' 20

private def sampleReg : TarEntry := {
  path := "dir/hello.txt"
  payload := .regular (ByteArray.mk #[0x68, 0x69, 0x0a])
  mode := 0o755
  uid := 1000
  gid := 1000
  mtime := 1700000000
  uname := "alice"
  gname := "staff"
}

private def sampleDir : TarEntry := {
  path := "dir/sub"
  payload := .directory
  mode := 0o750
}

private def sampleLink : TarEntry := {
  path := "dir/link"
  payload := .symlink "hello.txt"
  mode := 0o777
}

private theorem check_valid_regular : roundTripOk #[sampleReg] = true := by decide +kernel

private theorem check_valid_directory : roundTripOk #[sampleDir] = true := by decide +kernel

private theorem check_valid_directory_trailing_slash :
    (match unpackPatched #[sampleDir] [(7, 0x2F)] true with
      | .ok out => out == #[sampleDir]
      | .error _ => false) = true := by decide +kernel

private theorem check_valid_symlink : roundTripOk #[sampleLink] = true := by decide +kernel

private theorem check_valid_prefix_name_split :
    (let e : TarEntry := { path := longSplitPath, payload := .regular (ByteArray.mk #[1, 2]) }
    match pack #[e] with
    | .ok bs =>
      let l := bs.data.toList
      let hasPrefix := l.length == 2048 && l[345]? == some 0x61 &&
        l[455]? == some 0x62 && l[456]? == some 0x00 &&
        l[0]? == some 0x63 && l[20]? == some 0x00
      match unpack bs with
      | .ok out => hasPrefix && out == #[e]
      | .error _ => false
    | .error _ => false) = true := by decide +kernel

private theorem check_valid_utf8_path :
    roundTripOk #[{ path := "café/日本語.txt", payload := .regular (ByteArray.mk #[42]) }] = true := by
  decide +kernel

private theorem check_valid_extra_zero_blocks :
    (match pack #[sampleDir] with
    | .ok bs =>
      let extended := ByteArray.mk (Array.mk (bs.data.toList ++ List.replicate 1024 0))
      match unpack extended with
      | .ok out => out == #[sampleDir]
      | .error _ => false
    | .error _ => false) = true := by decide +kernel

private theorem check_valid_legacy_regular_typeflag :
    (match unpackPatched #[sampleReg] [(156, 0x00)] true with
      | .ok out => out == #[sampleReg]
      | .error _ => false) = true := by decide +kernel

private theorem check_reject_bad_size :
    (isErr .invalidArchiveSize (unpack (ByteArray.mk (Array.mk (List.replicate 512 0)))) &&
     isErr .invalidArchiveSize (unpack (ByteArray.mk (Array.mk (List.replicate 1025 0))))) = true := by
  decide +kernel

private theorem check_reject_missing_trailer :
    (match pack #[sampleDir] with
    | .ok bs => isErr .missingTrailer (unpack (ByteArray.mk (Array.mk (bs.data.toList.take 1024))))
    | .error _ => false) = true := by decide +kernel

private theorem check_reject_trailing_nonzero_block :
    (match pack #[sampleDir] with
    | .ok bs =>
      let tail := applyEditsGo [(10, 1)] 0 (List.replicate 512 0) []
      isErr .invalidHeader (unpack (ByteArray.mk (Array.mk (bs.data.toList ++ tail))))
    | .error _ => false) = true := by decide +kernel

private theorem check_reject_bad_magic :
    isErr .invalidHeader (unpackPatched #[sampleDir] [(257, 0x58)] true) = true := by
  decide +kernel

private theorem check_reject_bad_version :
    isErr .invalidHeader (unpackPatched #[sampleDir] [(263, 0x31)] true) = true := by
  decide +kernel

private theorem check_reject_bad_checksum :
    (match pack #[sampleDir] with
    | .ok bs =>
      let flipped : UInt8 := if bs.data.toList[153]? == some 0x30 then 0x31 else 0x30
      isErr .checksumMismatch (unpack (patchArchive bs [(153, flipped)] false))
    | .error _ => false) = true := by decide +kernel

private theorem check_reject_bad_octal :
    isErr .invalidField (unpackPatched #[sampleDir] [(106, 0x38)] true) = true := by
  decide +kernel

private theorem check_reject_embedded_space :
    (isErr .invalidField (unpackPatched #[sampleDir] [(104, 0x20)] true) &&
     isErr .invalidField (unpackPatched #[sampleDir] [(104, 0x00)] true) &&
     isErr .invalidField (unpackPatched #[sampleDir] [(100, 0x00)] true)) = true := by
  decide +kernel

private theorem check_reject_unsupported_typeflag :
    isErr .unsupportedTypeFlag (unpackPatched #[sampleDir] [(156, 0x31)] true) = true := by
  decide +kernel

private theorem check_reject_single_zero_then_nonzero :
    (match pack #[sampleDir] with
    | .ok bs =>
      let head := bs.data.toList.take 1024
      let nz := applyEditsGo [(0, 1)] 0 (List.replicate 512 0) []
      isErr .invalidHeader (unpack (ByteArray.mk (Array.mk (head ++ nz))))
    | .error _ => false) = true := by decide +kernel

private theorem check_reject_nul_in_strings :
    (isErr .invalidField (pack #[{ path := "a", payload := .directory, uname := "a\x00b" }]) &&
     isErr .invalidField (pack #[{ path := "a", payload := .directory, gname := "a\x00b" }]) &&
     isErr .invalidPath (pack #[{ path := "a\x00b", payload := .directory }]) &&
     isErr .invalidLinkTarget (pack #[{ path := "l", payload := .symlink "a\x00b" }])) = true := by
  decide +kernel

private theorem check_reject_mode_overflow :
    (isErr .invalidField (pack #[{ path := "a", payload := .directory, mode := 0o10000 }]) &&
     isErr .invalidField (unpackPatched #[sampleDir] [(102, 0x31)] true)) = true := by
  decide +kernel

private theorem check_reject_field_overflows :
    (isErr .fieldTooLong (pack #[{ path := "a", payload := .directory, uid := 0o10000000 }]) &&
     isErr .fieldTooLong (pack #[{ path := "a", payload := .directory, gid := 0o10000000 }]) &&
     isErr .fieldTooLong (pack #[{ path := "a", payload := .directory, mtime := 0o100000000000 }]) &&
     isErr .fieldTooLong (pack #[{ path := "a", payload := .directory, uname := repeatChar 'u' 33 }]) &&
     isErr .fieldTooLong (pack #[{ path := "a", payload := .directory, gname := repeatChar 'g' 33 }]) &&
     isErr .fieldTooLong (pack #[{ path := "a", payload := .symlink (repeatChar 't' 101) }]) &&
     isErr .fieldTooLong (pack #[{ path := repeatChar 'p' 101, payload := .directory }])) = true := by
  decide +kernel

private theorem check_reject_absolute_path :
    (isErr .invalidPath (pack #[{ path := "/etc/passwd", payload := .directory }]) &&
     (match packWith { allowAbsolute := true } #[{ path := "/etc/passwd", payload := .directory }] with
       | .ok bs => isErr .invalidPath (unpack bs)
       | .error _ => false) &&
     isErr .invalidPath (packWith { allowAbsolute := true } #[{ path := "/", payload := .directory }])) = true := by
  decide +kernel

private theorem check_reject_parent_traversal :
    (isErr .invalidPath (pack #[{ path := "a/../b", payload := .directory }]) &&
     (match packWith { allowParentTraversal := true } #[{ path := "a/../b", payload := .directory }] with
       | .ok bs => isErr .invalidPath (unpack bs)
       | .error _ => false)) = true := by decide +kernel

private theorem check_reject_escaping_symlink :
    (isErr .invalidLinkTarget (pack #[{ path := "l", payload := .symlink "/etc/passwd" }]) &&
     isErr .invalidLinkTarget (pack #[{ path := "l", payload := .symlink "../secret" }]) &&
     (match packWith { allowParentTraversal := true } #[{ path := "l", payload := .symlink "../secret" }] with
       | .ok bs => isErr .invalidLinkTarget (unpack bs)
       | .error _ => false)) = true := by decide +kernel

private theorem check_reject_nonzero_size_dir_and_symlink :
    (isErr .nonZeroSize (unpackPatched #[sampleDir] [(134, 0x31)] true) &&
     isErr .nonZeroSize (unpackPatched #[sampleLink] [(134, 0x31)] true)) = true := by
  decide +kernel

private theorem check_reject_nonzero_padding :
    isErr .nonZeroPadding (unpackPatched #[sampleReg] [(520, 0x01)] false) = true := by
  decide +kernel

private theorem check_reject_invalid_utf8 :
    isErr .invalidUtf8 (unpackPatched #[sampleDir] [(0, 0xFF)] true) = true := by
  decide +kernel

private theorem check_reject_max_entries :
    (match pack #[sampleDir, sampleLink] with
    | .ok bs => isErr .tooManyEntries (unpackWith { maxEntries := 1 } bs)
    | .error _ => false) = true := by decide +kernel

private theorem check_reject_max_total_bytes :
    (match pack #[sampleReg] with
    | .ok bs => isErr .tooManyBytes (unpackWith { maxTotalBytes := 2 } bs)
    | .error _ => false) = true := by decide +kernel

end LeanSweProofs.Pure.Tar
