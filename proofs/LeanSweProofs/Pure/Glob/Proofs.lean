import LeanSwe.Pure.Glob.Interface

namespace LeanSweProofs.Pure.Glob

open LeanSwe.Pure.Glob

/-- Declarative wildcard sequence relation matching `pat[px:]` against `input[nx:]`. -/
private inductive SeqMatches {α β : Type} (isStar : α → Bool) (matchOne : α → β → Bool)
    (pat : Array α) (input : Array β) : Nat → Nat → Prop where
  | done : SeqMatches isStar matchOne pat input pat.size input.size
  | starZero {px nx : Nat} (hpx : px < pat.size) (hs : isStar pat[px] = true)
      (hrest : SeqMatches isStar matchOne pat input (px + 1) nx) :
      SeqMatches isStar matchOne pat input px nx
  | starStep {px nx : Nat} (hpx : px < pat.size) (hs : isStar pat[px] = true)
      (hnx : nx < input.size)
      (hrest : SeqMatches isStar matchOne pat input px (nx + 1)) :
      SeqMatches isStar matchOne pat input px nx
  | step {px nx : Nat} (hpx : px < pat.size) (hnx : nx < input.size)
      (hs : isStar pat[px] = false) (hm : matchOne pat[px] input[nx] = true)
      (hrest : SeqMatches isStar matchOne pat input (px + 1) (nx + 1)) :
      SeqMatches isStar matchOne pat input px nx

private theorem blt_false_of_not_lt {a b : Nat} (h : ¬a < b) : Nat.blt a b = false := by
  cases hblt : Nat.blt a b with
  | false => rfl
  | true => exact absurd (Nat.blt_eq.mp hblt) h

private theorem ble_false_of_not_le {a b : Nat} (h : ¬a ≤ b) : Nat.ble a b = false := by
  cases hble : Nat.ble a b with
  | false => rfl
  | true => exact absurd (Nat.ble_eq.mp hble) h

private theorem seqMatches_bounds {α β : Type} {isStar : α → Bool} {matchOne : α → β → Bool}
    {pat : Array α} {input : Array β} {px nx : Nat}
    (hm : SeqMatches isStar matchOne pat input px nx) :
    px ≤ pat.size ∧ nx ≤ input.size := by
  induction hm with
  | done => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | starZero hpx _ _ ih => exact ⟨Nat.le_of_lt hpx, ih.2⟩
  | starStep hpx _ hnx _ => exact ⟨Nat.le_of_lt hpx, Nat.le_of_lt hnx⟩
  | step hpx hnx _ _ _ => exact ⟨Nat.le_of_lt hpx, Nat.le_of_lt hnx⟩

private theorem seqMatches_star_mono {α β : Type} {isStar : α → Bool} {matchOne : α → β → Bool}
    {pat : Array α} {input : Array β} {px n1 n2 : Nat}
    (hpx : px < pat.size) (hs : isStar pat[px] = true)
    (hle : n1 ≤ n2) (hn2 : n2 ≤ input.size)
    (hm : SeqMatches isStar matchOne pat input px n2) :
    SeqMatches isStar matchOne pat input px n1 := by
  induction h : n2 - n1 generalizing n1 with
  | zero =>
    have heq : n1 = n2 := by omega
    rwa [heq]
  | succ d ih =>
    exact .starStep hpx hs (by omega) (ih (by omega) (by omega))

private theorem seqMatches_star_iff {α β : Type} {isStar : α → Bool} {matchOne : α → β → Bool}
    {pat : Array α} {input : Array β} {px nx : Nat}
    (hpx : px < pat.size) (hs : isStar pat[px] = true) :
    SeqMatches isStar matchOne pat input px nx ↔
      ∃ k, nx ≤ k ∧ k ≤ input.size ∧ SeqMatches isStar matchOne pat input (px + 1) k := by
  constructor
  · intro hm
    induction hm with
    | done => omega
    | starZero _ _ hrest => exact ⟨_, Nat.le_refl _, (seqMatches_bounds hrest).2, hrest⟩
    | starStep _ _ _ _ ih =>
      obtain ⟨k, hle, hbound, hrest⟩ := ih hpx hs
      exact ⟨k, by omega, hbound, hrest⟩
    | step _ _ hs' _ _ => simp [hs] at hs'
  · rintro ⟨k, hle, hbound, hrest⟩
    exact seqMatches_star_mono hpx hs hle hbound (.starZero hpx hs hrest)

private theorem seqMatches_nonStar_inv {α β : Type} {isStar : α → Bool} {matchOne : α → β → Bool}
    {pat : Array α} {input : Array β} {px nx : Nat}
    (hpx : px < pat.size) (hs : isStar pat[px] = false)
    (hm : SeqMatches isStar matchOne pat input px nx) :
    ∃ hnx : nx < input.size,
      matchOne pat[px] input[nx] = true ∧ SeqMatches isStar matchOne pat input (px + 1) (nx + 1) := by
  cases hm with
  | done => omega
  | starZero _ hs' _ => simp [hs] at hs'
  | starStep _ hs' _ _ => simp [hs] at hs'
  | step _ hnx _ hm1 hrest => exact ⟨hnx, hm1, hrest⟩

private theorem seqMatches_end_inv {α β : Type} {isStar : α → Bool} {matchOne : α → β → Bool}
    {pat : Array α} {input : Array β} {px nx : Nat} (hpx : px = pat.size)
    (hm : SeqMatches isStar matchOne pat input px nx) : nx = input.size := by
  cases hm with
  | done => rfl
  | starZero hlt _ _ => omega
  | starStep hlt _ _ _ => omega
  | step hlt _ _ _ _ => omega

private theorem seqMatches_noStar_advance {α β : Type} {isStar : α → Bool}
    {matchOne : α → β → Bool} {pat : Array α} {input : Array β} {base off k : Nat}
    (hpx : base + off ≤ pat.size)
    (hnoStar : ∀ j, (hj : j < off) → isStar (pat[base + j]'(by omega)) = false)
    (hm : SeqMatches isStar matchOne pat input base k) :
    k + off ≤ input.size ∧ SeqMatches isStar matchOne pat input (base + off) (k + off) := by
  induction off generalizing base k with
  | zero => exact ⟨(seqMatches_bounds hm).2, hm⟩
  | succ d ih =>
    have h0 : isStar (pat[base]'(by omega)) = false := hnoStar 0 (Nat.zero_lt_succ d)
    obtain ⟨_, _, hrest⟩ := seqMatches_nonStar_inv (by omega) h0 hm
    have hnoNext : ∀ j, (hj : j < d) → isStar (pat[(base + 1) + j]'(by omega)) = false := by
      intro j hj
      have := hnoStar (j + 1) (Nat.succ_lt_succ hj)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
    obtain ⟨hb, hr⟩ := ih (base := base + 1) (k := k + 1) (by omega) hnoNext hrest
    exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr⟩

private theorem retry_branch_iff {α β : Type} {isStar : α → Bool} {matchOne : α → β → Bool}
    {pat : Array α} {input : Array β} {px base nx nextNx : Nat} {recRes : Bool}
    (hnoMatch : ¬SeqMatches isStar matchOne pat input px nx)
    (hrec : 0 < nextNx → nextNx ≤ input.size →
      (recRes = true ↔
        SeqMatches isStar matchOne pat input base nextNx ∨
          (0 < nextNx + 1 ∧ ∃ k, nextNx + 1 ≤ k ∧ k ≤ input.size ∧
            SeqMatches isStar matchOne pat input base k))) :
    (match Nat.blt 0 nextNx && Nat.ble nextNx input.size with
      | true => recRes
      | false => false) = true ↔
      SeqMatches isStar matchOne pat input px nx ∨
        (0 < nextNx ∧ ∃ k, nextNx ≤ k ∧ k ≤ input.size ∧
          SeqMatches isStar matchOne pat input base k) := by
  by_cases hbt : 0 < nextNx ∧ nextNx ≤ input.size
  · have hcond : (Nat.blt 0 nextNx && Nat.ble nextNx input.size) = true := by
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
      exact hbt
    simp only [hcond, hrec hbt.1 hbt.2]
    constructor
    · rintro (h0 | ⟨_, k, hk1, hk2, hmk⟩)
      · exact Or.inr ⟨hbt.1, nextNx, Nat.le_refl _, hbt.2, h0⟩
      · exact Or.inr ⟨hbt.1, k, by omega, hk2, hmk⟩
    · rintro (h0 | ⟨_, k, hk1, hk2, hmk⟩)
      · exact absurd h0 hnoMatch
      · by_cases heq : k = nextNx
        · exact Or.inl (heq ▸ hmk)
        · exact Or.inr ⟨Nat.zero_lt_succ _, k, by omega, hk2, hmk⟩
  · have hcond : (Nat.blt 0 nextNx && Nat.ble nextNx input.size) = false := by
      by_cases h1 : 0 < nextNx
      · simp [ble_false_of_not_le (show ¬nextNx ≤ input.size by omega)]
      · simp [blt_false_of_not_lt h1]
    simp only [hcond, Bool.false_eq_true, false_iff, not_or]
    exact ⟨hnoMatch, fun ⟨hpos, k, hk1, hk2, _⟩ => by omega⟩

private theorem matchSeqGo_iff {α β : Type} [Inhabited α] [Inhabited β]
    (isStar : α → Bool) (matchOne : α → β → Bool) (pat : Array α) (input : Array β)
    (fuel base off nx nextNx : Nat)
    (hpx : base + off ≤ pat.size) (hnx : nx ≤ input.size) (hnext : nextNx ≤ nx + 1)
    (hfuel : (pat.size + 1) * (input.size + 1 - nextNx) + (pat.size - (base + off)) < fuel)
    (hreach : 0 < nextNx →
      nx ≤ nextNx + off ∧ ∀ j, (hj : j < off) → isStar (pat[base + j]'(by omega)) = false) :
    Impl.matchSeqGo isStar matchOne pat input base off nx nextNx fuel = true ↔
      SeqMatches isStar matchOne pat input (base + off) nx ∨
        (0 < nextNx ∧ ∃ k, nextNx ≤ k ∧ k ≤ input.size ∧
          SeqMatches isStar matchOne pat input base k) := by
  induction fuel generalizing base off nx nextNx with
  | zero => omega
  | succ f ih =>
    unfold Impl.matchSeqGo
    have hretry : 0 < nextNx → nextNx ≤ input.size →
        (Impl.matchSeqGo isStar matchOne pat input base 0 nextNx (nextNx + 1) f = true ↔
          SeqMatches isStar matchOne pat input base nextNx ∨
            (0 < nextNx + 1 ∧ ∃ k, nextNx + 1 ≤ k ∧ k ≤ input.size ∧
              SeqMatches isStar matchOne pat input base k)) := by
      intro _ hle
      have hmul : (pat.size + 1) * (input.size + 1 - nextNx) =
          (pat.size + 1) * (input.size + 1 - (nextNx + 1)) + (pat.size + 1) := by
        rw [show input.size + 1 - nextNx = (input.size + 1 - (nextNx + 1)) + 1 by omega,
          Nat.mul_succ]
      simpa only [Nat.add_zero] using
        ih base 0 nextNx (nextNx + 1) (by omega) hle (Nat.le_refl _) (by omega)
          (fun _ => ⟨by omega, fun _ hj => by omega⟩)
    by_cases hlt : base + off < pat.size
    · have hgetP : pat.getD (base + off) default = pat[base + off] := by
        simp [Array.getD, hlt]
      simp only [Nat.blt_eq.mpr hlt, hgetP]
      cases hstar : isStar pat[base + off] with
      | true =>
        simp only []
        have hmul : (pat.size + 1) * (input.size + 1 - (nx + 1)) ≤
            (pat.size + 1) * (input.size + 1 - nextNx) :=
          Nat.mul_le_mul_left _ (by omega)
        rw [ih (base + off + 1) 0 nx (nx + 1) (by omega) hnx (Nat.le_refl _) (by omega)
          (fun _ => ⟨by omega, fun _ hj => by omega⟩), Nat.add_zero]
        constructor
        · intro h
          left
          rw [seqMatches_star_iff hlt hstar]
          rcases h with h0 | ⟨_, k, hk1, hk2, hmk⟩
          · exact ⟨nx, Nat.le_refl _, hnx, h0⟩
          · exact ⟨k, by omega, hk2, hmk⟩
        · intro h
          have hsm : SeqMatches isStar matchOne pat input (base + off) nx := by
            rcases h with h0 | ⟨hpos, k, hk1, _, hmk⟩
            · exact h0
            · obtain ⟨hnxLe, hnoStar⟩ := hreach hpos
              obtain ⟨hkb, hma⟩ := seqMatches_noStar_advance hpx hnoStar hmk
              exact seqMatches_star_mono hlt hstar (by omega) hkb hma
          rw [seqMatches_star_iff hlt hstar] at hsm
          obtain ⟨k, hk1, hk2, hmk⟩ := hsm
          by_cases heq : k = nx
          · exact Or.inl (heq ▸ hmk)
          · exact Or.inr ⟨Nat.zero_lt_succ _, k, by omega, hk2, hmk⟩
      | false =>
        by_cases hnl : nx < input.size
        · have hgetN : input.getD nx default = input[nx] := by simp [Array.getD, hnl]
          simp only [Nat.blt_eq.mpr hnl, hgetN]
          cases hm1 : matchOne pat[base + off] input[nx] with
          | true =>
            simp only []
            rw [ih base (off + 1) (nx + 1) nextNx (by omega) (by omega) (by omega) (by omega)
              (fun hpos => by
                obtain ⟨hnxLe, hnoStar⟩ := hreach hpos
                refine ⟨by omega, fun j hj => ?_⟩
                by_cases hj' : j < off
                · exact hnoStar j hj'
                · have : j = off := by omega
                  subst this
                  exact hstar)]
            constructor <;> rintro (h0 | h1)
            · exact Or.inl (.step hlt hnl hstar hm1 (by simpa [Nat.add_assoc] using h0))
            · exact Or.inr h1
            · obtain ⟨_, _, hrest⟩ := seqMatches_nonStar_inv hlt hstar h0
              exact Or.inl (by simpa [Nat.add_assoc] using hrest)
            · exact Or.inr h1
          | false =>
            exact retry_branch_iff (fun hm => by
              obtain ⟨_, hm', _⟩ := seqMatches_nonStar_inv hlt hstar hm
              simp [hm1] at hm') hretry
        · simp only [blt_false_of_not_lt hnl]
          exact retry_branch_iff (fun hm => hnl (seqMatches_nonStar_inv hlt hstar hm).1) hretry
    · simp only [blt_false_of_not_lt hlt]
      by_cases hnl : nx < input.size
      · simp only [Nat.blt_eq.mpr hnl]
        exact retry_branch_iff (fun hm => by
          have := seqMatches_end_inv (by omega) hm
          omega) hretry
      · simp only [blt_false_of_not_lt hnl, true_iff]
        left
        rw [show base + off = pat.size by omega, show nx = input.size by omega]
        exact .done

/-- Soundness and completeness of `Impl.matchSeq` against `SeqMatches`. -/
private theorem matchSeq_iff_seqMatches {α β : Type} [Inhabited α] [Inhabited β]
    (isStar : α → Bool) (matchOne : α → β → Bool) (pat : Array α) (input : Array β) :
    Impl.matchSeq isStar matchOne pat input = true ↔
      SeqMatches isStar matchOne pat input 0 0 := by
  have hfuel : (pat.size + 1) * (input.size + 1 - 0) + (pat.size - (0 + 0)) <
      (pat.size + 1) * (input.size + 2) := by
    simp only [Nat.sub_zero, Nat.add_zero]
    have hmul : (pat.size + 1) * (input.size + 2) =
        (pat.size + 1) * (input.size + 1) + (pat.size + 1) := Nat.mul_succ _ _
    omega
  simpa only [Impl.matchSeq, Nat.add_zero, Nat.lt_irrefl, false_and, or_false] using
    matchSeqGo_iff isStar matchOne pat input
      ((pat.size + 1) * (input.size + 2)) 0 0 0 0
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hfuel (fun h => by omega)

/-- `validate` succeeds iff `isMatch` returns `.ok` for some boolean result. -/
theorem validate_iff_isMatch_ok (pattern path : String) :
    validate pattern = .ok () ↔ ∃ b, isMatch pattern path = .ok b := by
  unfold validate isMatch Impl.validate Impl.isMatch
  cases Impl.compilePattern pattern <;> simp [bind, Except.bind, pure, Except.pure]

/-- `filter` propagates compilation errors and otherwise retains matching paths in order. -/
theorem filter_eq (pattern : String) (paths : Array String) :
    filter pattern paths =
      (validate pattern).map fun () =>
        paths.filter fun p => match isMatch pattern p with | .ok true => true | _ => false := by
  unfold filter validate isMatch Impl.filter Impl.validate Impl.isMatch
  cases Impl.compilePattern pattern with
  | error e => rfl
  | ok pats =>
    simp only [bind, Except.bind, pure, Except.pure, Except.map, Except.ok.injEq]
    congr 1
    funext p
    cases Impl.matchSegPats pats (Impl.splitPath p) <;> rfl

/-- The bare `**` pattern matches every path. -/
theorem isMatch_globStar (p : String) : isMatch "**" p = .ok true := by
  have hc : Impl.compilePattern "**" = .ok #[.globStar] := rfl
  unfold isMatch Impl.isMatch
  rw [hc]
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Impl.matchSegPats,
    matchSeq_iff_seqMatches]
  exact (seqMatches_star_iff (by simp) rfl).mpr
    ⟨(Impl.splitPath p).size, Nat.zero_le _, Nat.le_refl _, .done⟩

private theorem escapeChars_append (a b : List Char) :
    Impl.escapeChars (a ++ b) = Impl.escapeChars a ++ Impl.escapeChars b := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append, Impl.escapeChars, Impl.escapeChars]
    split <;> simp [ih]

private theorem splitOnCharGo_escapeChars (rest cur : List Char) (acc : List (List Char)) :
    Impl.splitOnCharGo '/' (Impl.escapeChars rest) (Impl.escapeChars cur.reverse).reverse
      (acc.map Impl.escapeChars) = (Impl.splitOnCharGo '/' rest cur acc).map Impl.escapeChars := by
  induction rest generalizing cur acc with
  | nil => simp [Impl.escapeChars, Impl.splitOnCharGo, List.map_reverse]
  | cons c cs ih =>
    simp only [Impl.escapeChars, Impl.splitOnCharGo]
    by_cases hslash : c = '/'
    · subst hslash
      simpa [Impl.splitOnCharGo, Impl.escapeChars] using ih [] (cur.reverse :: acc)
    · have hne : (c == '/') = false := beq_false_of_ne hslash
      split
      · next h =>
        simp only [Impl.splitOnCharGo, hne]
        simpa [escapeChars_append, Impl.escapeChars, h, List.reverse_append] using ih (c :: cur) acc
      · next h =>
        simp only [Impl.splitOnCharGo, hne]
        simpa [escapeChars_append, Impl.escapeChars, h, List.reverse_append] using ih (c :: cur) acc

private theorem intercalate_append_singleton (sep x : List Char) (xs : List (List Char)) :
    sep.intercalate (xs ++ [x]) =
      match xs with
      | [] => x
      | _ :: _ => sep.intercalate xs ++ sep ++ x := by
  induction xs with
  | nil => simp [List.intercalate]
  | cons y ys ih =>
    cases ys with
    | nil => simp [List.intercalate]
    | cons z zs =>
      simp only [List.cons_append, List.intercalate, List.intersperse, List.flatten_cons,
        List.append_assoc] at ih ⊢
      rw [ih]

private theorem splitOnCharGo_intercalate (sep : Char) (rest cur : List Char)
    (acc : List (List Char)) :
    [sep].intercalate (Impl.splitOnCharGo sep rest cur acc) =
      [sep].intercalate (cur.reverse :: acc).reverse ++ rest := by
  induction rest generalizing cur acc with
  | nil => simp [Impl.splitOnCharGo]
  | cons c cs ih =>
    simp only [Impl.splitOnCharGo]
    by_cases hsep : c = sep
    · subst hsep
      rw [show (c == c) = true from beq_self_eq_true c]
      simp only [ite_true]
      rw [ih, List.reverse_cons, List.reverse_cons, List.reverse_nil,
        intercalate_append_singleton, intercalate_append_singleton]
      cases acc.reverse <;> simp [List.intercalate, List.append_assoc]
    · rw [beq_false_of_ne hsep]
      simp only [Bool.false_eq_true, ite_false]
      rw [ih, List.reverse_cons, List.reverse_cons, List.reverse_cons,
        intercalate_append_singleton, intercalate_append_singleton]
      cases acc.reverse <;> simp [List.intercalate, List.append_assoc]

private theorem parseAtoms_escapeChars (seg : List Char) :
    Impl.parseAtoms (Impl.escapeChars seg) = .ok (seg.map .lit) := by
  induction seg with
  | nil => simp [Impl.escapeChars, Impl.parseAtoms]
  | cons c cs ih =>
    simp only [Impl.escapeChars]
    split
    · simp [Impl.parseAtoms, ih, bind, Except.bind, pure, Except.pure]
    · next h =>
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
      rw [Impl.parseAtoms.eq_def]
      split <;> simp_all
      rfl

private theorem parseSegList_escapeChars (segs : List (List Char)) :
    Impl.parseSegList (segs.map Impl.escapeChars) =
      .ok (segs.map fun seg => .atoms (seg.map .lit).toArray) := by
  induction segs with
  | nil => rfl
  | cons seg rest ih =>
    have hnotGS : (Impl.escapeChars seg == ['*', '*']) = false := by
      cases seg with
      | nil => rfl
      | cons c cs =>
        simp only [Impl.escapeChars]
        split
        · rfl
        · next h =>
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
          exact beq_false_of_ne (by intro heq; exact h.1.1.1.1 (List.cons.inj heq).1)
    simp [Impl.parseSegList, Impl.parseSegment, hnotGS, parseAtoms_escapeChars, ih,
      bind, Except.bind, pure, Except.pure, Except.map]

private theorem seqMatches_map_aux {α β : Type} {isStar : α → Bool} {matchOne : α → β → Bool}
    (f : β → α) (hno : ∀ x, isStar (f x) = false)
    (heq : ∀ x y, matchOne (f x) y = true ↔ x = y) (xs ys : Array β) :
    ∀ px nx, px ≤ xs.size → nx ≤ ys.size →
      (SeqMatches isStar matchOne (xs.map f) ys px nx ↔
        xs.size - px = ys.size - nx ∧
          ∀ k, (h1 : px + k < xs.size) → (h2 : nx + k < ys.size) → xs[px + k] = ys[nx + k]) := by
  intro px nx hpx hnx
  induction h : xs.size - px generalizing px nx with
  | zero =>
    constructor
    · intro hm
      have hn := seqMatches_end_inv (by simp; omega) hm
      exact ⟨by omega, fun k h1 _ => by omega⟩
    · rintro ⟨hsz, _⟩
      rw [show px = (xs.map f).size by simp; omega, show nx = ys.size by omega]
      exact .done
  | succ d ih =>
    have hpxLt : px < xs.size := by omega
    have hnoP : isStar ((xs.map f)[px]'(by simp; omega)) = false := by simpa using hno xs[px]
    constructor
    · intro hm
      obtain ⟨hnxLt, hm1, hrest⟩ := seqMatches_nonStar_inv (by simp; omega) hnoP hm
      have hhead : xs[px] = ys[nx] := (heq _ _).mp (by simpa using hm1)
      obtain ⟨hsz, htail⟩ := (ih (px + 1) (nx + 1) (by omega) (by omega) (by omega)).mp hrest
      refine ⟨by omega, fun k h1 h2 => ?_⟩
      cases k with
      | zero => simpa using hhead
      | succ j =>
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          htail j (by omega) (by omega)
    · rintro ⟨hsz, hall⟩
      have hnxLt : nx < ys.size := by omega
      have hhead : matchOne ((xs.map f)[px]'(by simp; omega)) ys[nx] = true := by
        simpa using (heq _ _).mpr (hall 0 (by omega) (by omega))
      refine .step (by simp; omega) hnxLt hnoP hhead ?_
      refine (ih (px + 1) (nx + 1) (by omega) (by omega) (by omega)).mpr ⟨by omega, fun j h1 h2 => ?_⟩
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        hall (j + 1) (by omega) (by omega)

private theorem seqMatches_map_iff {α β : Type} {isStar : α → Bool} {matchOne : α → β → Bool}
    (f : β → α) (hno : ∀ x, isStar (f x) = false)
    (heq : ∀ x y, matchOne (f x) y = true ↔ x = y) (xs ys : Array β) :
    SeqMatches isStar matchOne (xs.map f) ys 0 0 ↔ xs = ys := by
  rw [seqMatches_map_aux f hno heq xs ys 0 0 (Nat.zero_le _) (Nat.zero_le _)]
  exact ⟨fun ⟨hsz, hall⟩ => Array.ext (by omega) (fun i h1 h2 => by simpa using hall i (by omega) (by omega)),
    fun h => by subst h; exact ⟨rfl, fun _ _ _ => rfl⟩⟩

private theorem anchorGlobStars_of_noGlobStar (multiSeg : Bool) (ps : List Impl.SegmentPat)
    (h : ∀ p ∈ ps, p ≠ .globStar) : Impl.anchorGlobStars multiSeg ps = ps := by
  unfold Impl.anchorGlobStars
  cases ps with
  | nil => cases multiSeg <;> rfl
  | cons p rest =>
    cases p with
    | globStar => exact absurd rfl (h _ List.mem_cons_self)
    | atoms xs =>
      have hne : (multiSeg && (Impl.SegmentPat.atoms xs :: rest == [.globStar])) = false := by
        cases multiSeg <;> rfl
      rw [hne]
      dsimp only
      cases hrev : (Impl.SegmentPat.atoms xs :: rest).reverse with
      | nil => rfl
      | cons q _ =>
        cases q with
        | globStar =>
          exact absurd rfl (h _ (List.mem_reverse.mp (by rw [hrev]; exact List.mem_cons_self)))
        | atoms _ => rfl

/-- Escaping `s` yields a valid pattern that matches `t` iff `s == t`. -/
theorem isMatch_escape (s t : String) : isMatch (escape s) t = .ok (s == t) := by
  unfold isMatch escape Impl.isMatch Impl.escape Impl.compilePattern Impl.splitPath Impl.splitOnChar
  rw [String.toList_ofList]
  have hsplit := splitOnCharGo_escapeChars s.toList [] []
  simp only [List.reverse_nil, Impl.escapeChars, List.map_nil] at hsplit
  rw [hsplit]
  have hnoGS : ∀ p ∈ (Impl.splitOnCharGo '/' s.toList [] []).map
      (fun seg => Impl.SegmentPat.atoms (seg.map .lit).toArray), p ≠ .globStar := by simp
  simp only [parseSegList_escapeChars, Except.map, Function.comp_apply,
    anchorGlobStars_of_noGlobStar _ _ hnoGS,
    bind, Except.bind, pure, Except.pure, Except.ok.injEq, Impl.matchSegPats]
  apply Bool.eq_iff_iff.mpr
  have hseg : ∀ (a b : Array Char),
      Impl.matchSegPat (.atoms (a.map .lit)) b = true ↔ a = b := by
    intro a b
    simp only [Impl.matchSegPat, Impl.matchSegAtoms, matchSeq_iff_seqMatches]
    exact seqMatches_map_iff Impl.SegAtom.lit (fun _ => rfl) (fun _ _ => beq_iff_eq) a b
  have hpat : ((Impl.splitOnCharGo '/' s.toList [] []).map
        fun seg => Impl.SegmentPat.atoms (seg.map .lit).toArray).toArray =
      ((Impl.splitOnCharGo '/' s.toList [] []).toArray.map List.toArray).map
        fun a => Impl.SegmentPat.atoms (a.map .lit) := by
    simp [List.map_map, Function.comp]
  rw [hpat, matchSeq_iff_seqMatches,
    seqMatches_map_iff (fun a : Array Char => Impl.SegmentPat.atoms (a.map .lit))
      (fun _ => rfl) hseg]
  constructor
  · intro h
    have hl : Impl.splitOnCharGo '/' s.toList [] [] = Impl.splitOnCharGo '/' t.toList [] [] := by
      have := congrArg (fun arr => (arr.map Array.toList).toList) h
      simpa [List.map_map, Function.comp_def] using this
    have hs := splitOnCharGo_intercalate '/' s.toList [] []
    have ht := splitOnCharGo_intercalate '/' t.toList [] []
    rw [hl] at hs
    exact beq_iff_eq.mpr (String.toList_inj.mp (by simpa [List.intercalate] using hs.symm.trans ht))
  · intro h
    rw [beq_iff_eq.mp h]

instance : LawfulBEq GlobError where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | contradiction
  rfl {a} := by cases a <;> rfl

instance : Std.LawfulEqOrd GlobError where
  eq_of_compare {a b} h := by cases a <;> cases b <;> first | rfl | contradiction
  compare_self {a} := by cases a <;> rfl

instance : Std.OrientedOrd GlobError where
  eq_swap {a b} := by cases a <;> cases b <;> rfl

instance : Std.TransOrd GlobError where
  isLE_trans {a b c} h1 h2 := by
    cases a <;> cases b <;> cases c <;> first | exact h1 | exact h2 | rfl | contradiction

private instance {α : Type} [DecidableEq α] : DecidableEq (Except GlobError α)
  | .error e1, .error e2 => if h : e1 = e2 then isTrue (h ▸ rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .ok a1, .ok a2 => if h : a1 = a2 then isTrue (h ▸ rfl) else isFalse (by intro he; cases he; exact h rfl)
  | .error _, .ok _ => isFalse (by intro he; cases he)
  | .ok _, .error _ => isFalse (by intro he; cases he)

theorem edge_cases_match :
    isMatch "a\\*b\\?c\\[d\\]e\\\\f" "a*b?c[d]e\\f" = .ok true ∧
    isMatch "a\\*b" "axb" = .ok false ∧
    isMatch "[a-z][0-9]" "m7" = .ok true ∧
    isMatch "[a-z][0-9]" "M7" = .ok false ∧
    isMatch "[-]" "-" = .ok true ∧
    isMatch "[a-]" "-" = .ok true ∧
    isMatch "[a-]" "a" = .ok true ∧
    isMatch "[!a-z]" "9" = .ok true ∧
    isMatch "[!a-z]" "k" = .ok false ∧
    isMatch "a***b" "axxxb" = .ok true ∧
    isMatch "a/**/**/b" "a/b" = .ok true ∧
    isMatch "a/**/**/b" "a/x/y/b" = .ok true ∧
    isMatch "**/*.lean" "Main.lean" = .ok true ∧
    isMatch "**/*.lean" "src/Main.lean" = .ok true ∧
    isMatch "a*b" "a/b" = .ok false ∧
    isMatch "a?b" "a/b" = .ok false ∧
    isMatch "/**" "" = .ok false ∧
    isMatch "/**/**" "" = .ok false ∧
    isMatch "**/" "" = .ok false ∧
    isMatch "**/**/" "" = .ok false ∧
    isMatch "//**" "/" = .ok false ∧
    isMatch "**//" "/" = .ok false ∧
    isMatch "a//**" "a/" = .ok false ∧
    isMatch "**//a" "/a" = .ok false ∧
    isMatch "a/**" "a" = .ok false ∧
    isMatch "/**" "/" = .ok true ∧
    isMatch "/**" "/a" = .ok true ∧
    isMatch "**/" "/" = .ok true ∧
    isMatch "**/" "a/" = .ok true ∧
    isMatch "/**/" "/" = .ok true ∧
    isMatch "/**/" "/a/" = .ok true ∧
    isMatch "//**" "//" = .ok true ∧
    isMatch "**//" "//" = .ok true ∧
    isMatch "a//**" "a//" = .ok true ∧
    isMatch "**//a" "//a" = .ok true ∧
    isMatch "a/**" "a/" = .ok true ∧
    isMatch "a/**" "a/b" = .ok true ∧
    isMatch "a\\\\/b" "a\\/b" = .ok true := by decide +kernel

theorem edge_cases_multi_globStar :
    isMatch "**" "" = .ok true ∧
    isMatch "**" "a" = .ok true ∧
    isMatch "**/**" "" = .ok false ∧
    isMatch "**/**" "a" = .ok false ∧
    isMatch "**/**" "/" = .ok true ∧
    isMatch "**/**" "/a" = .ok true ∧
    isMatch "**/**" "a/" = .ok true ∧
    isMatch "**/**" "a/b" = .ok true ∧
    isMatch "**/**/**" "" = .ok false ∧
    isMatch "**/**/**" "a" = .ok false ∧
    isMatch "**/**/**" "/" = .ok true ∧
    isMatch "**/**/**" "/a" = .ok true ∧
    isMatch "**/**/**" "a/" = .ok true ∧
    isMatch "**/**/**" "a/b" = .ok true := by decide +kernel

theorem edge_cases_errors_and_filter :
    isMatch "[abc" "a" = .error .unclosedClass ∧
    isMatch "a[/-0]b" "a/b" = .error .unclosedClass ∧
    isMatch "a[\\\\/b]" "a/b" = .error .unclosedClass ∧
    isMatch "[]" "a" = .error .emptyClass ∧
    isMatch "[!]" "a" = .error .emptyClass ∧
    isMatch "[z-a]" "m" = .error .invalidRange ∧
    isMatch "a\\" "a" = .error .trailingEscape ∧
    isMatch "a\\/b" "a/b" = .error .trailingEscape ∧
    filter "*.lean" #["b.lean", "c.txt", "a.lean", "d/e.lean"] = .ok #["b.lean", "a.lean"] ∧
    filter "[z-a]" #["a"] = .error .invalidRange := by decide +kernel

end LeanSweProofs.Pure.Glob
