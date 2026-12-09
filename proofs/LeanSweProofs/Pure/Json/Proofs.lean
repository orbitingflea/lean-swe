import LeanSwe.Pure.Json.Interface

namespace LeanSweProofs.Pure.Json

open LeanSwe.Pure.Json

abbrev IsWs (c : Char) : Prop :=
  c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r'

def AllWs (cs : List Char) : Prop :=
  ∀ c ∈ cs, IsWs c

abbrev IsDigit (c : Char) : Prop :=
  '0' ≤ c ∧ c ≤ '9'

abbrev IsDigit19 (c : Char) : Prop :=
  '1' ≤ c ∧ c ≤ '9'

def HexVal (c : Char) (v : Nat) : Prop :=
  ('0' ≤ c ∧ c ≤ '9' ∧ v = c.toNat - 0x30) ∨
  ('a' ≤ c ∧ c ≤ 'f' ∧ v = c.toNat - 0x61 + 10) ∨
  ('A' ≤ c ∧ c ≤ 'F' ∧ v = c.toNat - 0x41 + 10)

def Hex4 (cs : List Char) (u : Nat) : Prop :=
  ∃ c0 c1 c2 c3 d0 d1 d2 d3,
    cs = [c0, c1, c2, c3] ∧
    HexVal c0 d0 ∧ HexVal c1 d1 ∧ HexVal c2 d2 ∧ HexVal c3 d3 ∧
    u = d0 * 4096 + d1 * 256 + d2 * 16 + d3

def digitsVal (init : Nat) (ds : List Char) : Nat :=
  ds.foldl (fun a c => a * 10 + (c.toNat - 0x30)) init

inductive JsonChar : List Char → Char → Prop where
  | unescaped (c : Char) (hlo : 0x20 ≤ c.toNat) (hq : c ≠ '"') (hb : c ≠ '\\') :
      JsonChar [c] c
  | quote : JsonChar ['\\', '"'] '"'
  | backslash : JsonChar ['\\', '\\'] '\\'
  | slash : JsonChar ['\\', '/'] '/'
  | backspace : JsonChar ['\\', 'b'] (Char.ofNat 0x08)
  | formfeed : JsonChar ['\\', 'f'] (Char.ofNat 0x0C)
  | linefeed : JsonChar ['\\', 'n'] (Char.ofNat 0x0A)
  | carriage : JsonChar ['\\', 'r'] (Char.ofNat 0x0D)
  | tab : JsonChar ['\\', 't'] (Char.ofNat 0x09)
  | bmp (hs : List Char) (u : Nat) (h : Nat.isValidChar u) (hh : Hex4 hs u) :
      JsonChar ('\\' :: 'u' :: hs) (Char.ofNatAux u h)
  | surrogate (hs1 hs2 : List Char) (u1 u2 : Nat)
      (h : Nat.isValidChar (0x10000 + (u1 - 0xD800) * 0x400 + (u2 - 0xDC00)))
      (h1 : Hex4 hs1 u1) (h2 : Hex4 hs2 u2)
      (hhi1 : 0xD800 ≤ u1) (hhi2 : u1 ≤ 0xDBFF)
      (hlo1 : 0xDC00 ≤ u2) (hlo2 : u2 ≤ 0xDFFF) :
      JsonChar ('\\' :: 'u' :: hs1 ++ '\\' :: 'u' :: hs2) (Char.ofNatAux _ h)

inductive JsonChars : List Char → List Char → Prop where
  | nil : JsonChars [] []
  | cons {tok rest : List Char} {c : Char} {cs : List Char} :
      JsonChar tok c → JsonChars rest cs → JsonChars (tok ++ rest) (c :: cs)

def JsonStr (cs : List Char) (s : String) : Prop :=
  ∃ body, cs = '"' :: body ++ ['"'] ∧ JsonChars body s.toList

def JsonInt (cs ds : List Char) : Prop :=
  (cs = ['0'] ∧ ds = ['0']) ∨
  (∃ d rest, cs = d :: rest ∧ IsDigit19 d ∧ (∀ c ∈ rest, IsDigit c) ∧ ds = d :: rest)

def JsonFrac (cs ds : List Char) : Prop :=
  (cs = [] ∧ ds = []) ∨
  (∃ d rest, cs = '.' :: d :: rest ∧ IsDigit d ∧ (∀ c ∈ rest, IsDigit c) ∧ ds = d :: rest)

def JsonExp (cs : List Char) (e : Int) : Prop :=
  (cs = [] ∧ e = 0) ∨
  (∃ ec sign neg d rest,
    (ec = 'e' ∨ ec = 'E') ∧
    ((sign = [] ∧ neg = false) ∨ (sign = ['+'] ∧ neg = false) ∨ (sign = ['-'] ∧ neg = true)) ∧
    cs = ec :: sign ++ d :: rest ∧
    IsDigit d ∧ (∀ c ∈ rest, IsDigit c) ∧
    e = if neg then -(Int.ofNat (digitsVal 0 (d :: rest))) else Int.ofNat (digitsVal 0 (d :: rest)))

def JsonNum (cs : List Char) (num : JsonNumber) : Prop :=
  ∃ sign neg ic id fc fd ec e,
    ((sign = [] ∧ neg = false) ∨ (sign = ['-'] ∧ neg = true)) ∧
    JsonInt ic id ∧ JsonFrac fc fd ∧ JsonExp ec e ∧
    cs = sign ++ ic ++ fc ++ ec ∧
    num = {
      mantissa := if neg then -(Int.ofNat (digitsVal 0 (id ++ fd))) else Int.ofNat (digitsVal 0 (id ++ fd))
      exponent := e - Int.ofNat fd.length
    }

inductive SyntaxKind where
  | val
  | arrElems
  | objFields

def SyntaxOut : SyntaxKind → Type
  | .val => Json
  | .arrElems => List Json
  | .objFields => List (String × Json)

inductive JsonSyntax : (k : SyntaxKind) → List Char → SyntaxOut k → Prop where
  | null : JsonSyntax .val ['n', 'u', 'l', 'l'] .null
  | trueLit : JsonSyntax .val ['t', 'r', 'u', 'e'] (.bool true)
  | falseLit : JsonSyntax .val ['f', 'a', 'l', 's', 'e'] (.bool false)
  | str {cs : List Char} {s : String} : JsonStr cs s → JsonSyntax .val cs (.str s)
  | num {cs : List Char} {n : JsonNumber} : JsonNum cs n → JsonSyntax .val cs (.num n)
  | arrEmpty {ws : List Char} : AllWs ws → JsonSyntax .val ('[' :: ws ++ [']']) (.arr #[])
  | arrNonEmpty {ws1 elems ws2 : List Char} {items : List Json} :
      AllWs ws1 → JsonSyntax .arrElems elems items → AllWs ws2 →
      JsonSyntax .val ('[' :: ws1 ++ elems ++ ws2 ++ [']']) (.arr items.toArray)
  | arrOne {cs : List Char} {v : Json} :
      JsonSyntax .val cs v → JsonSyntax .arrElems cs [v]
  | arrCons {c1 ws1 ws2 rest : List Char} {v : Json} {vs : List Json} :
      JsonSyntax .val c1 v → AllWs ws1 → AllWs ws2 → JsonSyntax .arrElems rest vs →
      JsonSyntax .arrElems (c1 ++ ws1 ++ ',' :: ws2 ++ rest) (v :: vs)
  | objEmpty {ws : List Char} : AllWs ws → JsonSyntax .val ('{' :: ws ++ ['}']) (.obj #[])
  | objNonEmpty {ws1 fields ws2 : List Char} {kvs : List (String × Json)} :
      AllWs ws1 → JsonSyntax .objFields fields kvs → AllWs ws2 →
      JsonSyntax .val ('{' :: ws1 ++ fields ++ ws2 ++ ['}']) (.obj kvs.toArray)
  | objOne {ks ws1 ws2 vs : List Char} {k : String} {v : Json} :
      JsonStr ks k → AllWs ws1 → AllWs ws2 → JsonSyntax .val vs v →
      JsonSyntax .objFields (ks ++ ws1 ++ ':' :: ws2 ++ vs) [(k, v)]
  | objCons {ks ws1 ws2 vs ws3 ws4 rest : List Char} {k : String} {v : Json}
      {kvs : List (String × Json)} :
      JsonStr ks k → AllWs ws1 → AllWs ws2 → JsonSyntax .val vs v →
      AllWs ws3 → AllWs ws4 → JsonSyntax .objFields rest kvs →
      JsonSyntax .objFields (ks ++ ws1 ++ ':' :: ws2 ++ vs ++ ws3 ++ ',' :: ws4 ++ rest)
        ((k, v) :: kvs)

/--
Declarative RFC 8259 JSON document relation pairing serialized text with its parsed value.
String escapes follow the Unicode scalar-value restriction (rejecting unpaired and reversed UTF-16 surrogates).
-/
def JsonDoc (input : String) (value : Json) : Prop :=
  ∃ ws1 body ws2, AllWs ws1 ∧ JsonSyntax .val body value ∧ AllWs ws2 ∧
    input.toList = ws1 ++ body ++ ws2

private theorem allWs_nil : AllWs [] := fun _ h => nomatch h

private theorem allWs_append {a b : List Char} (ha : AllWs a) (hb : AllWs b) : AllWs (a ++ b) :=
  fun c hc => (List.mem_append.mp hc).elim (ha c) (hb c)

private theorem char_le_toNat {a b : Char} (h : a ≤ b) : a.toNat ≤ b.toNat :=
  UInt32.le_iff_toNat_le.mp h

private theorem char_of_toNat {a b : Char} (h : a.toNat = b.toNat) : a = b :=
  Char.ext (UInt32.toNat_inj.mp h)

private theorem toNat_ofNat_valid {n : Nat} (hv : Nat.isValidChar n) :
    (Char.ofNat n).toNat = n := by
  simp only [Char.ofNat, hv, dite_true, Char.toNat, Char.ofNatAux, UInt32.toNat_ofBitVec]
  rfl

private theorem isWs_iff (c : Char) : Impl.isWs c = true ↔ IsWs c := by
  simp [Impl.isWs, or_assoc]

private theorem isDigit_iff (c : Char) : Impl.isDigit c = true ↔ IsDigit c := by
  simp [Impl.isDigit]

private theorem isDigit19_iff (c : Char) : Impl.isDigit19 c = true ↔ IsDigit19 c := by
  simp [Impl.isDigit19]

private theorem isDigit_of_19 {c : Char} (h : IsDigit19 c) : IsDigit c := by
  have h1 : 0x31 ≤ c.toNat := char_le_toNat h.1
  have h2 : c.toNat ≤ 0x39 := char_le_toNat h.2
  exact ⟨UInt32.le_iff_toNat_le.mpr (Nat.le_trans (by decide : 0x30 ≤ 0x31) h1),
    UInt32.le_iff_toNat_le.mpr h2⟩

private theorem hexDigitVal_iff (c : Char) (v : Nat) :
    Impl.hexDigitVal c = some v ↔ HexVal c v := by
  unfold Impl.hexDigitVal HexVal
  by_cases h1 : '0' ≤ c ∧ c ≤ '9'
  · have hb : ('0' ≤ c && c ≤ '9') = true := by simp [h1]
    have h1r : c.toNat ≤ 0x39 := char_le_toNat h1.2
    simp only [hb, ite_true]
    constructor
    · intro h; exact Or.inl ⟨h1.1, h1.2, (Option.some.inj h).symm⟩
    · rintro (⟨_, _, rfl⟩ | ⟨ha, _, _⟩ | ⟨hA, _, _⟩)
      · rfl
      · have : 0x61 ≤ c.toNat := char_le_toNat ha; omega
      · have : 0x41 ≤ c.toNat := char_le_toNat hA; omega
  · have hb : ('0' ≤ c && c ≤ '9') = false := Bool.eq_false_iff.mpr (by simpa using h1)
    simp only [hb, Bool.false_eq_true, ite_false]
    by_cases h2 : 'a' ≤ c ∧ c ≤ 'f'
    · have hb2 : ('a' ≤ c && c ≤ 'f') = true := by simp [h2]
      have h2l : 0x61 ≤ c.toNat := char_le_toNat h2.1
      simp only [hb2, ite_true]
      constructor
      · intro h; exact Or.inr (Or.inl ⟨h2.1, h2.2, (Option.some.inj h).symm⟩)
      · rintro (⟨c1, c2, _⟩ | ⟨_, _, rfl⟩ | ⟨_, hF, _⟩)
        · exact absurd ⟨c1, c2⟩ h1
        · rfl
        · have : c.toNat ≤ 0x46 := char_le_toNat hF; omega
    · have hb2 : ('a' ≤ c && c ≤ 'f') = false := Bool.eq_false_iff.mpr (by simpa using h2)
      simp only [hb2, Bool.false_eq_true, ite_false]
      by_cases h3 : 'A' ≤ c ∧ c ≤ 'F'
      · have hb3 : ('A' ≤ c && c ≤ 'F') = true := by simp [h3]
        simp only [hb3, ite_true]
        constructor
        · intro h; exact Or.inr (Or.inr ⟨h3.1, h3.2, (Option.some.inj h).symm⟩)
        · rintro (⟨c1, c2, _⟩ | ⟨c1, c2, _⟩ | ⟨_, _, rfl⟩)
          · exact absurd ⟨c1, c2⟩ h1
          · exact absurd ⟨c1, c2⟩ h2
          · rfl
      · have hb3 : ('A' ≤ c && c ≤ 'F') = false := Bool.eq_false_iff.mpr (by simpa using h3)
        simp only [hb3, Bool.false_eq_true, ite_false]
        constructor
        · intro h; cases h
        · rintro (⟨c1, c2, _⟩ | ⟨c1, c2, _⟩ | ⟨c1, c2, _⟩)
          · exact absurd ⟨c1, c2⟩ h1
          · exact absurd ⟨c1, c2⟩ h2
          · exact absurd ⟨c1, c2⟩ h3

private theorem drop_of_getElem?_some {cs : Array Char} {i : Nat} {c : Char}
    (h : cs[i]? = some c) :
    i < cs.size ∧ cs.toList.drop i = c :: cs.toList.drop (i + 1) := by
  have hi : i < cs.size := by
    by_cases hlt : i < cs.size
    · exact hlt
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h; cases h
  rw [Array.getElem?_eq_getElem hi] at h
  have hci : cs.toList[i]'(by simpa using hi) = c := Option.some.inj h
  exact ⟨hi, hci ▸ List.drop_eq_getElem_cons (by simpa using hi)⟩

private theorem getElem?_of_drop_cons {cs : Array Char} {i : Nat} {c : Char} {rest : List Char}
    (h : cs.toList.drop i = c :: rest) :
    i < cs.size ∧ cs[i]? = some c ∧ cs.toList.drop (i + 1) = rest := by
  have hlen := congrArg List.length h
  simp only [List.length_drop, Array.length_toList, List.length_cons] at hlen
  have hg : cs[i]? = some c := by
    have hh := congrArg List.head? h
    simpa [List.head?_drop] using hh
  have hd := (drop_of_getElem?_some hg).2
  rw [h] at hd
  exact ⟨by omega, hg, (List.cons.inj hd).2.symm⟩

private theorem drop_add_of_drop_append {cs : Array Char} {i : Nat} {a b : List Char}
    (hi : i ≤ cs.size) (h : cs.toList.drop i = a ++ b) :
    i + a.length ≤ cs.size ∧ cs.toList.drop (i + a.length) = b := by
  have hlen := congrArg List.length h
  simp only [List.length_drop, Array.length_toList, List.length_append] at hlen
  refine ⟨by omega, ?_⟩
  rw [← List.drop_drop, h, List.drop_left]

private theorem digitsVal_append (init : Nat) (a b : List Char) :
    digitsVal init (a ++ b) = digitsVal (digitsVal init a) b := by
  simp only [digitsVal, List.foldl_append]

private theorem prefix_unique_by_pred {P : Char → Prop} {a b r1 r2 : List Char}
    (heq : a ++ r1 = b ++ r2)
    (ha : ∀ c ∈ a, P c) (hb : ∀ c ∈ b, P c)
    (hr1 : ∀ c t, r1 = c :: t → ¬P c) (hr2 : ∀ c t, r2 = c :: t → ¬P c) :
    a = b ∧ r1 = r2 := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, heq⟩
    | cons c bs => exact absurd (hb c List.mem_cons_self) (hr1 c (bs ++ r2) heq)
  | cons c as ih =>
    cases b with
    | nil => exact absurd (ha c List.mem_cons_self) (hr2 c (as ++ r1) heq.symm)
    | cons d bs =>
      have ⟨hcd, htail⟩ := List.cons.inj heq
      subst hcd
      have ⟨hab, hr⟩ := ih htail (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      exact ⟨congrArg (c :: ·) hab, hr⟩

private theorem skipWsGo_spec (cs : Array Char) (i fuel : Nat)
    (hi : i ≤ cs.size) (hf : cs.size - i ≤ fuel) :
    let j := Impl.skipWsGo cs i fuel
    i ≤ j ∧ j ≤ cs.size ∧
      (∃ ws, ws.length = j - i ∧ AllWs ws ∧ cs.toList.drop i = ws ++ cs.toList.drop j) ∧
      (∀ c, cs[j]? = some c → ¬IsWs c) := by
  induction fuel generalizing i with
  | zero =>
    have heq : i = cs.size := by omega
    subst heq
    dsimp only [Impl.skipWsGo]
    exact ⟨Nat.le_refl _, Nat.le_refl _, ⟨[], by simp, allWs_nil, by simp⟩,
      fun c hc => by rw [Array.getElem?_eq_none (Nat.le_refl _)] at hc; cases hc⟩
  | succ f ih =>
    dsimp only [Impl.skipWsGo]
    cases hc : cs[i]? with
    | none =>
      exact ⟨Nat.le_refl _, hi, ⟨[], by simp, allWs_nil, by simp⟩,
        fun c h => by rw [hc] at h; cases h⟩
    | some c =>
      have ⟨hlt, hdrop⟩ := drop_of_getElem?_some hc
      cases hw : Impl.isWs c with
      | false =>
        simp only [hw, Bool.false_eq_true, ite_false]
        exact ⟨Nat.le_refl _, hi, ⟨[], by simp, allWs_nil, by simp⟩,
          fun c' h hws => by
            rw [hc] at h
            cases Option.some.inj h
            rw [(isWs_iff c).mpr hws] at hw
            cases hw⟩
      | true =>
        simp only [hw, ite_true]
        have ⟨h1, h2, ⟨ws, hlen, hall, hd⟩, hstop⟩ := ih (i + 1) (by omega) (by omega)
        refine ⟨by omega, h2, ⟨c :: ws, by simp only [List.length_cons]; omega, ?_, ?_⟩, hstop⟩
        · intro x hx
          cases hx with
          | head => exact (isWs_iff c).mp hw
          | tail _ hmem => exact hall x hmem
        · rw [hdrop, hd]; rfl

private theorem skipWs_spec (cs : Array Char) (i : Nat) (hi : i ≤ cs.size) :
    let j := Impl.skipWs cs i
    i ≤ j ∧ j ≤ cs.size ∧
      (∃ ws, ws.length = j - i ∧ AllWs ws ∧ cs.toList.drop i = ws ++ cs.toList.drop j) ∧
      (∀ c, cs[j]? = some c → ¬IsWs c) :=
  skipWsGo_spec cs i (cs.size - i) hi (Nat.le_refl _)

private theorem skipWs_eq_add {cs : Array Char} {i : Nat} {ws rest : List Char}
    (hi : i ≤ cs.size) (hdrop : cs.toList.drop i = ws ++ rest)
    (hws : AllWs ws) (hrest : ∀ c r, rest = c :: r → ¬IsWs c) :
    Impl.skipWs cs i = i + ws.length := by
  have ⟨h1, _, ⟨ws', hlen, hws', hd'⟩, hstop⟩ := skipWs_spec cs i hi
  rw [hdrop] at hd'
  have ⟨heq, _⟩ := prefix_unique_by_pred hd' hws hws' hrest (fun c r hr =>
    hstop c (getElem?_of_drop_cons hr).2.1)
  subst heq
  omega

private theorem scanDigitsGo_spec (cs : Array Char) (i acc count fuel : Nat)
    (hi : i ≤ cs.size) (hf : cs.size - i ≤ fuel) :
    let r := Impl.scanDigitsGo cs i acc count fuel
    i ≤ r.1 ∧ r.1 ≤ cs.size ∧ r.2.2 = count + (r.1 - i) ∧
      (∃ ds, ds.length = r.1 - i ∧ (∀ c ∈ ds, IsDigit c) ∧
        cs.toList.drop i = ds ++ cs.toList.drop r.1 ∧ r.2.1 = digitsVal acc ds) ∧
      (∀ c, cs[r.1]? = some c → ¬IsDigit c) := by
  induction fuel generalizing i acc count with
  | zero =>
    have heq : i = cs.size := by omega
    subst heq
    dsimp only [Impl.scanDigitsGo]
    exact ⟨Nat.le_refl _, Nat.le_refl _, by omega,
      ⟨[], by simp, (fun _ h => nomatch h), by simp, rfl⟩,
      fun c hc => by rw [Array.getElem?_eq_none (Nat.le_refl _)] at hc; cases hc⟩
  | succ f ih =>
    dsimp only [Impl.scanDigitsGo]
    cases hc : cs[i]? with
    | none =>
      dsimp only
      exact ⟨Nat.le_refl _, hi, by omega,
        ⟨[], by simp, (fun _ h => nomatch h), by simp, rfl⟩,
        fun c h => by rw [hc] at h; cases h⟩
    | some c =>
      have ⟨hlt, hdrop⟩ := drop_of_getElem?_some hc
      cases hd : Impl.isDigit c with
      | false =>
        simp only [hd, Bool.false_eq_true, ite_false]
        exact ⟨Nat.le_refl _, hi, by omega,
          ⟨[], by simp, (fun _ h => nomatch h), by simp, rfl⟩,
          fun c' h hdig => by
            rw [hc] at h
            cases Option.some.inj h
            rw [(isDigit_iff c).mpr hdig] at hd
            cases hd⟩
      | true =>
        simp only [hd, ite_true]
        have ⟨h1, h2, hcnt, ⟨ds, hlen, hall, hdr, hval⟩, hstop⟩ :=
          ih (i + 1) (acc * 10 + (c.toNat - 0x30)) (count + 1) (by omega) (by omega)
        refine ⟨by omega, h2, by omega,
          ⟨c :: ds, by simp only [List.length_cons]; omega, ?_, ?_, hval⟩, hstop⟩
        · intro x hx
          cases hx with
          | head => exact (isDigit_iff c).mp hd
          | tail _ hmem => exact hall x hmem
        · rw [hdrop, hdr]; rfl

private theorem scanDigits_spec (cs : Array Char) (i acc : Nat) (hi : i ≤ cs.size) :
    let r := Impl.scanDigits cs i acc
    i ≤ r.1 ∧ r.1 ≤ cs.size ∧ r.2.2 = r.1 - i ∧
      (∃ ds, ds.length = r.1 - i ∧ (∀ c ∈ ds, IsDigit c) ∧
        cs.toList.drop i = ds ++ cs.toList.drop r.1 ∧ r.2.1 = digitsVal acc ds) ∧
      (∀ c, cs[r.1]? = some c → ¬IsDigit c) := by
  have h := scanDigitsGo_spec cs i acc 0 (cs.size - i) hi (Nat.le_refl _)
  simpa only [Impl.scanDigits, Nat.zero_add] using h

private theorem scanDigits_eq {cs : Array Char} {i acc : Nat} {ds rest : List Char}
    (hi : i ≤ cs.size) (hdrop : cs.toList.drop i = ds ++ rest)
    (hds : ∀ c ∈ ds, IsDigit c) (hrest : ∀ c r, rest = c :: r → ¬IsDigit c) :
    Impl.scanDigits cs i acc = (i + ds.length, digitsVal acc ds, ds.length) := by
  have hsp := scanDigits_spec cs i acc hi
  rcases hr : Impl.scanDigits cs i acc with ⟨j, mag, cnt⟩
  rw [hr] at hsp
  obtain ⟨h1, _, hcnt, ⟨ds', hlen, hds', hd', hval⟩, hstop⟩ := hsp
  rw [hdrop] at hd'
  have ⟨heq, _⟩ := prefix_unique_by_pred hd' hds hds' hrest (fun c r h =>
    hstop c (getElem?_of_drop_cons h).2.1)
  subst heq
  have hcnt' : cnt = j - i := hcnt
  exact Prod.ext (by omega) (Prod.ext hval (by dsimp only; omega))

private theorem scanHex4_iff {cs : Array Char} {i u : Nat} :
    Impl.scanHex4 cs i = some u ↔ ∃ hs tail, cs.toList.drop i = hs ++ tail ∧ Hex4 hs u := by
  unfold Impl.scanHex4
  constructor
  · intro h
    cases hc0 : cs[i]? <;> simp [hc0] at h
    cases hc1 : cs[i + 1]? <;> simp [hc1] at h
    cases hc2 : cs[i + 2]? <;> simp [hc2] at h
    cases hc3 : cs[i + 3]? <;> simp [hc3] at h
    rename_i c0 c1 c2 c3
    cases hd0 : Impl.hexDigitVal c0 <;> simp [hd0] at h
    cases hd1 : Impl.hexDigitVal c1 <;> simp [hd1] at h
    cases hd2 : Impl.hexDigitVal c2 <;> simp [hd2] at h
    cases hd3 : Impl.hexDigitVal c3 <;> simp [hd3] at h
    rename_i d0 d1 d2 d3
    have h0 := (drop_of_getElem?_some hc0).2
    have h1 := (drop_of_getElem?_some hc1).2
    have h2 := (drop_of_getElem?_some hc2).2
    have h3 := (drop_of_getElem?_some hc3).2
    refine ⟨[c0, c1, c2, c3], cs.toList.drop (i + 4), ?_,
      c0, c1, c2, c3, d0, d1, d2, d3, rfl,
      (hexDigitVal_iff c0 d0).mp hd0, (hexDigitVal_iff c1 d1).mp hd1,
      (hexDigitVal_iff c2 d2).mp hd2, (hexDigitVal_iff c3 d3).mp hd3, h.symm⟩
    rw [h0, h1, h2, h3]; rfl
  · rintro ⟨hs, tail, hdrop, c0, c1, c2, c3, d0, d1, d2, d3, rfl, h0, h1, h2, h3, hu⟩
    have ⟨_, gc0, dr1⟩ := getElem?_of_drop_cons hdrop
    have ⟨_, gc1, dr2⟩ := getElem?_of_drop_cons dr1
    have ⟨_, gc2, dr3⟩ := getElem?_of_drop_cons dr2
    have ⟨_, gc3, _⟩ := getElem?_of_drop_cons dr3
    simp [gc0, gc1, gc2, gc3, (hexDigitVal_iff c0 d0).mpr h0, (hexDigitVal_iff c1 d1).mpr h1,
      (hexDigitVal_iff c2 d2).mpr h2, (hexDigitVal_iff c3 d3).mpr h3, hu]

private theorem hex4_length {hs : List Char} {u : Nat} (h : Hex4 hs u) : hs.length = 4 := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := h
  rfl

private theorem scanUnicode_sound {cs : Array Char} {i j : Nat} {c : Char}
    (h0 : cs[i]? = some '\\') (h1 : cs[i + 1]? = some 'u')
    (h : Impl.scanUnicode cs i = .ok (c, j)) :
    ∃ tok tail, cs.toList.drop i = tok ++ tail ∧ j = i + tok.length ∧ JsonChar tok c := by
  have ⟨_, dr0⟩ := drop_of_getElem?_some h0
  have ⟨hlt1, dr1⟩ := drop_of_getElem?_some h1
  unfold Impl.scanUnicode at h
  cases hu1 : Impl.scanHex4 cs (i + 2) with
  | none => simp [hu1] at h
  | some u1 =>
    simp only [hu1] at h
    obtain ⟨hs1, t1, hdt1, hh1⟩ := scanHex4_iff.mp hu1
    have hl1 := hex4_length hh1
    have ⟨_, hdt6⟩ := drop_add_of_drop_append (by omega) hdt1
    rw [hl1] at hdt6
    split at h
    · next hhi =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhi
      split at h
      · next hpair =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hpair
        have ⟨_, dr6⟩ := drop_of_getElem?_some hpair.1
        have ⟨_, dr7⟩ := drop_of_getElem?_some hpair.2
        cases hu2 : Impl.scanHex4 cs (i + 8) with
        | none => simp [hu2] at h
        | some u2 =>
          simp only [hu2] at h
          obtain ⟨hs2, t2, hdt2, hh2⟩ := scanHex4_iff.mp hu2
          have hl2 := hex4_length hh2
          split at h
          · next hlo =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hlo
            split at h
            · next hval =>
              injection h with hp; injection hp with hc hj; subst hc hj
              refine ⟨'\\' :: 'u' :: hs1 ++ '\\' :: 'u' :: hs2, t2, ?_, by simp [hl1, hl2],
                .surrogate hs1 hs2 u1 u2 hval hh1 hh2 hhi.1 hhi.2 hlo.1 hlo.2⟩
              rw [dr0, dr1, hdt1, ← hdt6, dr6, dr7, hdt2]
              simp [List.append_assoc]
            · cases h
          · cases h
      · cases h
    · split at h
      · cases h
      · split at h
        · next hval =>
          injection h with hp; injection hp with hc hj; subst hc hj
          exact ⟨'\\' :: 'u' :: hs1, t1, by rw [dr0, dr1, hdt1]; rfl, by simp [hl1],
            .bmp hs1 u1 hval hh1⟩
        · cases h

private theorem scanEscape_sound {cs : Array Char} {i j : Nat} {c : Char}
    (h0 : cs[i]? = some '\\') (h : Impl.scanEscape cs i = .ok (c, j)) :
    ∃ tok tail, cs.toList.drop i = tok ++ tail ∧ j = i + tok.length ∧ JsonChar tok c := by
  have ⟨_, dr0⟩ := drop_of_getElem?_some h0
  unfold Impl.scanEscape at h
  split at h
  · cases h
  · next h1 => cases h; exact ⟨['\\', '"'], _, by rw [dr0, (drop_of_getElem?_some h1).2]; rfl, rfl, .quote⟩
  · next h1 => cases h; exact ⟨['\\', '\\'], _, by rw [dr0, (drop_of_getElem?_some h1).2]; rfl, rfl, .backslash⟩
  · next h1 => cases h; exact ⟨['\\', '/'], _, by rw [dr0, (drop_of_getElem?_some h1).2]; rfl, rfl, .slash⟩
  · next h1 => cases h; exact ⟨['\\', 'b'], _, by rw [dr0, (drop_of_getElem?_some h1).2]; rfl, rfl, .backspace⟩
  · next h1 => cases h; exact ⟨['\\', 'f'], _, by rw [dr0, (drop_of_getElem?_some h1).2]; rfl, rfl, .formfeed⟩
  · next h1 => cases h; exact ⟨['\\', 'n'], _, by rw [dr0, (drop_of_getElem?_some h1).2]; rfl, rfl, .linefeed⟩
  · next h1 => cases h; exact ⟨['\\', 'r'], _, by rw [dr0, (drop_of_getElem?_some h1).2]; rfl, rfl, .carriage⟩
  · next h1 => cases h; exact ⟨['\\', 't'], _, by rw [dr0, (drop_of_getElem?_some h1).2]; rfl, rfl, .tab⟩
  · next h1 => exact scanUnicode_sound h0 h1 h
  · cases h

private theorem push_step_string {acc s : String} {ch : Char}
    (htake : s.toList.take (acc.push ch).toList.length = (acc.push ch).toList) :
    s.toList.drop acc.toList.length = ch :: s.toList.drop (acc.toList.length + 1) ∧
    s.toList.take acc.toList.length = acc.toList := by
  have hsplit := List.take_append_drop (acc.push ch).toList.length s.toList
  rw [htake, String.toList_push, List.length_append, List.length_singleton] at hsplit
  constructor
  · have := congrArg (List.drop acc.toList.length) hsplit.symm
    simpa [List.append_assoc] using this
  · have := congrArg (List.take acc.toList.length) hsplit.symm
    simpa [List.append_assoc] using this

private theorem push_ofList_cons (acc : String) (c : Char) (cs : List Char) :
    acc.push c ++ String.ofList cs = acc ++ String.ofList (c :: cs) := by
  apply String.toList_inj.mp
  simp [String.toList_append, String.toList_push, List.append_assoc]

private theorem scanStringGo_sound (cs : Array Char) (i fuel : Nat) (acc : String)
    (s : String) (j : Nat) (hi : i ≤ cs.size)
    (h : Impl.scanStringGo cs i acc fuel = .ok (s, j)) :
    ∃ body tail, cs.toList.drop i = body ++ '"' :: tail ∧
      j = i + body.length + 1 ∧ JsonChars body (s.toList.drop acc.toList.length) ∧
      s.toList.take acc.toList.length = acc.toList := by
  induction fuel generalizing i acc with
  | zero => cases h
  | succ f ih =>
    unfold Impl.scanStringGo at h
    split at h
    · cases h
    · next hq =>
      injection h with hp; injection hp with hs hj; subst hs hj
      exact ⟨[], cs.toList.drop (i + 1), (drop_of_getElem?_some hq).2, by simp,
        by rw [List.drop_eq_nil_of_le (Nat.le_refl _)]; exact .nil, List.take_length⟩
    · next hb =>
      cases he : Impl.scanEscape cs i with
      | error e => rw [he] at h; cases h
      | ok res =>
        rcases res with ⟨ch, next⟩
        rw [he] at h
        obtain ⟨tok, t1, hdt, hnext, hjc⟩ := scanEscape_sound hb he
        have ⟨hnle, hdn⟩ := drop_add_of_drop_append hi hdt
        rw [← hnext] at hnle hdn
        obtain ⟨body, tail, hdb, hj, hjcs, htake⟩ := ih next (acc.push ch) hnle h
        have ⟨hdp, htk⟩ := push_step_string htake
        rw [String.toList_push, List.length_append, List.length_singleton] at hjcs
        rw [hdb] at hdn; rw [← hdn] at hdt
        exact ⟨tok ++ body, tail, by simpa [List.append_assoc] using hdt,
          by rw [List.length_append]; omega, by rw [hdp]; exact .cons hjc hjcs, htk⟩
    · next c hnq' hnb' hc =>
      have ⟨hlt, dr⟩ := drop_of_getElem?_some hc
      split at h
      · cases h
      · next hge =>
        obtain ⟨body, tail, hdb, hj, hjcs, htake⟩ := ih (i + 1) (acc.push c) (by omega) h
        have ⟨hdp, htk⟩ := push_step_string htake
        rw [String.toList_push, List.length_append, List.length_singleton] at hjcs
        exact ⟨c :: body, tail, by rw [dr, hdb]; rfl, by simp only [List.length_cons]; omega,
          by rw [hdp]; exact .cons (.unescaped c (Nat.le_of_not_lt hge) hnq' hnb') hjcs, htk⟩

private theorem scanString_sound {cs : Array Char} {i j : Nat} {s : String}
    (h0 : cs[i]? = some '"') (h : Impl.scanString cs i = .ok (s, j)) :
    ∃ tok tail, cs.toList.drop i = tok ++ tail ∧ j = i + tok.length ∧ JsonStr tok s := by
  have ⟨hlt, dr⟩ := drop_of_getElem?_some h0
  obtain ⟨body, tail, hdb, hj, hjcs, _⟩ :=
    scanStringGo_sound cs (i + 1) (cs.size - i) "" s j (by omega) h
  refine ⟨'"' :: body ++ ['"'], tail, by rw [dr, hdb]; simp [List.append_assoc],
    by simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil]; omega,
    body, rfl, by simpa using hjcs⟩

private theorem scanStringGo_complete {cs : Array Char} {body tail chars : List Char}
    {i fuel : Nat} {acc : String}
    (hi : i ≤ cs.size) (hf : body.length < fuel)
    (hdrop : cs.toList.drop i = body ++ '"' :: tail)
    (hjcs : JsonChars body chars) :
    Impl.scanStringGo cs i acc fuel = .ok (acc ++ String.ofList chars, i + body.length + 1) := by
  induction hjcs generalizing i fuel acc with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f =>
      have ⟨_, gc, _⟩ := getElem?_of_drop_cons hdrop
      simp [Impl.scanStringGo, gc]
  | @cons tok rest c chars hjc hrest ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      cases hjc with
      | unescaped c hlo hq hb =>
        have ⟨hlt, gc, dr⟩ := getElem?_of_drop_cons hdrop
        have hstep : Impl.scanStringGo cs i acc (f + 1) =
            Impl.scanStringGo cs (i + 1) (acc.push c) f := by
          dsimp only [Impl.scanStringGo]
          rw [gc]
          split
          · contradiction
          · next h => cases Option.some.inj h; exact absurd rfl hq
          · next h => cases Option.some.inj h; exact absurd rfl hb
          · next c' _ _ heq =>
            cases Option.some.inj heq
            simp only [Nat.not_lt.mpr hlo, ite_false]
        rw [hstep, ih (by omega) (by simp only [List.singleton_append, List.length_cons] at hf; omega) dr,
          push_ofList_cons]
        simp only [List.singleton_append, List.length_cons]
        congr 2; omega
      | quote | backslash | slash | backspace | formfeed | linefeed | carriage | tab =>
        have ⟨_, g0, d1⟩ := getElem?_of_drop_cons hdrop
        have ⟨hlt1, g1, d2⟩ := getElem?_of_drop_cons d1
        simp only [Impl.scanStringGo, g0, Impl.scanEscape, g1]
        rw [ih (by omega) (by simp only [List.cons_append, List.nil_append, List.length_cons] at hf; omega) d2,
          push_ofList_cons]
        congr 2; simp only [List.cons_append, List.nil_append, List.length_cons]; omega
      | bmp hs u hv hh =>
        have ⟨_, g0, d1⟩ := getElem?_of_drop_cons hdrop
        have ⟨hlt1, g1, d2⟩ := getElem?_of_drop_cons d1
        have hl := hex4_length hh
        have d2' : cs.toList.drop (i + 2) = hs ++ (rest ++ '"' :: tail) := by
          simpa [List.append_assoc] using d2
        have hhex : Impl.scanHex4 cs (i + 2) = some u := scanHex4_iff.mpr ⟨hs, _, d2', hh⟩
        have ⟨hle6, d6⟩ := drop_add_of_drop_append (by omega) d2'
        rw [hl] at hle6 d6
        have hnotHi : (0xD800 ≤ u && u ≤ 0xDBFF) = false := by
          simp only [Nat.isValidChar] at hv
          exact Bool.eq_false_iff.mpr (fun h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega)
        have hnotLo : (0xDC00 ≤ u && u ≤ 0xDFFF) = false := by
          simp only [Nat.isValidChar] at hv
          exact Bool.eq_false_iff.mpr (fun h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega)
        simp only [Impl.scanStringGo, g0, Impl.scanEscape, g1, Impl.scanUnicode, hhex,
          hnotHi, hnotLo, hv, Bool.false_eq_true, ite_false, dite_true]
        rw [ih hle6 (by simp only [List.cons_append, List.length_cons, List.length_append, hl] at hf; omega) d6,
          push_ofList_cons]
        congr 2; simp only [List.cons_append, List.length_cons, List.length_append, hl]; omega
      | surrogate hs1 hs2 u1 u2 hv h1 h2 hhi1 hhi2 hlo1 hlo2 =>
        have ⟨_, g0, d1⟩ := getElem?_of_drop_cons hdrop
        have ⟨hlt1, g1, d2⟩ := getElem?_of_drop_cons d1
        have hl1 := hex4_length h1
        have hl2 := hex4_length h2
        have d2' : cs.toList.drop (i + 2) = hs1 ++ ('\\' :: 'u' :: hs2 ++ rest ++ '"' :: tail) := by
          simpa [List.append_assoc] using d2
        have hhex1 : Impl.scanHex4 cs (i + 2) = some u1 := scanHex4_iff.mpr ⟨hs1, _, d2', h1⟩
        have ⟨hle6, d6⟩ := drop_add_of_drop_append (by omega) d2'
        rw [hl1] at hle6 d6
        have ⟨_, g6, d7⟩ := getElem?_of_drop_cons d6
        have ⟨hlt7, g7, d8⟩ := getElem?_of_drop_cons d7
        have d8' : cs.toList.drop (i + 8) = hs2 ++ (rest ++ '"' :: tail) := by
          simpa [List.append_assoc] using d8
        have hhex2 : Impl.scanHex4 cs (i + 8) = some u2 := scanHex4_iff.mpr ⟨hs2, _, d8', h2⟩
        have ⟨hle12, d12⟩ := drop_add_of_drop_append (by omega) d8'
        rw [hl2] at hle12 d12
        have hhi : (0xD800 ≤ u1 && u1 ≤ 0xDBFF) = true := by simp [hhi1, hhi2]
        have hlo : (0xDC00 ≤ u2 && u2 ≤ 0xDFFF) = true := by simp [hlo1, hlo2]
        simp only [Impl.scanStringGo, g0, Impl.scanEscape, g1, Impl.scanUnicode, hhex1, hhi,
          g6, g7, beq_self_eq_true, Bool.and_self, ite_true, hhex2, hlo, hv, dite_true]
        have hfl : rest.length < f := by
          simp only [List.append_assoc, List.cons_append, List.length_cons, List.length_append, hl1, hl2] at hf
          omega
        rw [show i + 12 = i + 8 + 4 from by omega, ih hle12 hfl d12, push_ofList_cons]
        congr 2
        simp only [List.append_assoc, List.cons_append, List.length_cons, List.length_append, hl1, hl2]
        omega

private theorem scanString_complete {cs : Array Char} {tok tail : List Char} {i : Nat} {s : String}
    (hdrop : cs.toList.drop i = tok ++ tail) (hstr : JsonStr tok s) :
    i < cs.size ∧ cs[i]? = some '"' ∧ Impl.scanString cs i = .ok (s, i + tok.length) := by
  obtain ⟨body, rfl, hjcs⟩ := hstr
  have hdrop' : cs.toList.drop i = '"' :: (body ++ '"' :: tail) := by
    simpa [List.append_assoc] using hdrop
  have ⟨hlt, g0, d1⟩ := getElem?_of_drop_cons hdrop'
  have hlen := congrArg List.length d1
  simp only [List.length_drop, Array.length_toList, List.length_append, List.length_cons] at hlen
  refine ⟨hlt, g0, ?_⟩
  unfold Impl.scanString
  rw [scanStringGo_complete (by omega) (by omega) d1 hjcs]
  simp only [String.empty_append, String.ofList_toList, List.cons_append, List.length_cons,
    List.length_append, List.length_nil]
  congr 2; omega

private theorem scanNumber_sound {cs : Array Char} {start j : Nat} {num : JsonNumber}
    (hstart : start ≤ cs.size) (h : Impl.scanNumber cs start = .ok (num, j)) :
    ∃ tok tail, cs.toList.drop start = tok ++ tail ∧ j = start + tok.length ∧ JsonNum tok num := by
  unfold Impl.scanNumber at h
  dsimp only at h
  have hsign : ∃ sign neg i0,
      (if cs[start]? == some '-' then (true, start + 1) else (false, start)) = (neg, i0) ∧
      ((sign = [] ∧ neg = false) ∨ (sign = ['-'] ∧ neg = true)) ∧
      i0 ≤ cs.size ∧ i0 = start + sign.length ∧
      cs.toList.drop start = sign ++ cs.toList.drop i0 := by
    cases hs : cs[start]? with
    | none => exact ⟨[], false, start, rfl, Or.inl ⟨rfl, rfl⟩, hstart, rfl, rfl⟩
    | some c =>
      by_cases hm : c = '-'
      · subst hm
        have ⟨hlt, dr⟩ := drop_of_getElem?_some hs
        exact ⟨['-'], true, start + 1, rfl, Or.inr ⟨rfl, rfl⟩, by omega, rfl, dr⟩
      · exact ⟨[], false, start, by simp [beq_false_of_ne hm], Or.inl ⟨rfl, rfl⟩, hstart, rfl, rfl⟩
  obtain ⟨sign, neg, i0, hseq, hsignOk, hi0, hi0eq, hdsign⟩ := hsign
  rw [hseq] at h
  dsimp only at h
  split at h
  · cases h
  · next i1 mag1 hintDef =>
    have hintOk : ∃ ic id, JsonInt ic id ∧ i1 ≤ cs.size ∧ i1 = i0 + ic.length ∧
        cs.toList.drop i0 = ic ++ cs.toList.drop i1 ∧ mag1 = digitsVal 0 id := by
      split at hintDef
      · next hz =>
        have ⟨hlt0, dr0⟩ := drop_of_getElem?_some hz
        split at hintDef
        · split at hintDef
          · cases hintDef
          · cases hintDef; exact ⟨['0'], ['0'], Or.inl ⟨rfl, rfl⟩, by omega, rfl, dr0, rfl⟩
        · cases hintDef; exact ⟨['0'], ['0'], Or.inl ⟨rfl, rfl⟩, by omega, rfl, dr0, rfl⟩
      · next c0 _ hc0 =>
        have ⟨hlt0, dr0⟩ := drop_of_getElem?_some hc0
        split at hintDef
        · next h19 =>
          have hsp := scanDigits_spec cs (i0 + 1) (c0.toNat - 0x30) (by omega)
          rcases hd : Impl.scanDigits cs (i0 + 1) (c0.toNat - 0x30) with ⟨r1, rmag, rcnt⟩
          rw [hd] at hsp hintDef
          cases hintDef
          obtain ⟨hr1, hr2, _, ⟨ds, hlen, hall, hdr, hval⟩, _⟩ := hsp
          dsimp only at hr1 hr2 hlen hval
          exact ⟨c0 :: ds, c0 :: ds, Or.inr ⟨c0, ds, rfl, (isDigit19_iff c0).mp h19, hall, rfl⟩,
            hr2, by simp only [List.length_cons]; omega, by rw [dr0, hdr]; rfl,
            by simpa only [digitsVal, List.foldl_cons, Nat.zero_mul, Nat.zero_add] using hval⟩
        · cases hintDef
      · cases hintDef
    obtain ⟨ic, id, hicOk, hi1, hi1eq, hdic, hmag1⟩ := hintOk
    split at h
    · cases h
    · next i2 mag2 fracLen hfracDef =>
      have hfracOk : ∃ fc fd, JsonFrac fc fd ∧ i2 ≤ cs.size ∧ i2 = i1 + fc.length ∧
          cs.toList.drop i1 = fc ++ cs.toList.drop i2 ∧
          mag2 = digitsVal 0 (id ++ fd) ∧ fracLen = fd.length := by
        by_cases hdot : cs[i1]? = some '.'
        · simp only [hdot, beq_self_eq_true, ite_true] at hfracDef
          have ⟨hlt1, dr1⟩ := drop_of_getElem?_some hdot
          have hsp := scanDigits_spec cs (i1 + 1) mag1 (by omega)
          rcases hd : Impl.scanDigits cs (i1 + 1) mag1 with ⟨r2, rmag, rcnt⟩
          rw [hd] at hsp hfracDef
          obtain ⟨hr1, hr2, hcnt, ⟨ds, hlen, hall, hdr, hval⟩, _⟩ := hsp
          dsimp only at hr1 hr2 hcnt hlen hval
          by_cases hcnt0 : rcnt = 0
          · simp [hcnt0] at hfracDef
          · simp only [beq_iff_eq, hcnt0, ite_false] at hfracDef
            cases hfracDef
            cases ds with
            | nil => simp at hlen; omega
            | cons d rest =>
              exact ⟨'.' :: d :: rest, d :: rest,
                Or.inr ⟨d, rest, rfl, hall d List.mem_cons_self,
                  fun x hx => hall x (List.mem_cons_of_mem _ hx), rfl⟩,
                hr2, by simp only [List.length_cons] at hlen ⊢; omega, by rw [dr1, hdr]; rfl,
                by rw [hval, hmag1, digitsVal_append], by simp only [List.length_cons] at hlen ⊢; omega⟩
        · simp only [beq_false_of_ne hdot, Bool.false_eq_true, ite_false] at hfracDef
          cases hfracDef
          exact ⟨[], [], Or.inl ⟨rfl, rfl⟩, hi1, rfl, rfl, by simp [hmag1], rfl⟩
      obtain ⟨fc, fd, hfcOk, hi2, hi2eq, hdf, hmag2, hflen⟩ := hfracOk
      split at h
      · cases h
      · next i4 rawExp hexpDef =>
        have hexpOk : ∃ ec, JsonExp ec rawExp ∧ i4 ≤ cs.size ∧ i4 = i2 + ec.length ∧
            cs.toList.drop i2 = ec ++ cs.toList.drop i4 := by
          by_cases he : cs[i2]? = some 'e' ∨ cs[i2]? = some 'E'
          · have heb : (cs[i2]? == some 'e' || cs[i2]? == some 'E') = true := by
              rcases he with h1 | h1 <;> simp [h1]
            simp only [heb, ite_true] at hexpDef
            obtain ⟨ec, hecEq, hecOk⟩ : ∃ ec, cs[i2]? = some ec ∧ (ec = 'e' ∨ ec = 'E') := by
              rcases he with h1 | h1
              · exact ⟨'e', h1, Or.inl rfl⟩
              · exact ⟨'E', h1, Or.inr rfl⟩
            have ⟨hlt2, dr2⟩ := drop_of_getElem?_some hecEq
            have hes : ∃ esign eneg i3,
                ((esign = [] ∧ eneg = false) ∨ (esign = ['+'] ∧ eneg = false) ∨ (esign = ['-'] ∧ eneg = true)) ∧
                i3 ≤ cs.size ∧ i3 = i2 + 1 + esign.length ∧
                cs.toList.drop (i2 + 1) = esign ++ cs.toList.drop i3 ∧
                (if (Impl.scanDigits cs i3 0).2.2 == 0 then Except.error (JsonError.invalidNumber start)
                 else Except.ok ((Impl.scanDigits cs i3 0).1, if eneg then -(Int.ofNat (Impl.scanDigits cs i3 0).2.1) else Int.ofNat (Impl.scanDigits cs i3 0).2.1)) =
                Except.ok (i4, rawExp) := by
              split at hexpDef
              · next hs => exact ⟨['+'], false, i2 + 2, Or.inr (Or.inl ⟨rfl, rfl⟩),
                  by have := (drop_of_getElem?_some hs).1; omega, rfl, (drop_of_getElem?_some hs).2, hexpDef⟩
              · next hs => exact ⟨['-'], true, i2 + 2, Or.inr (Or.inr ⟨rfl, rfl⟩),
                  by have := (drop_of_getElem?_some hs).1; omega, rfl, (drop_of_getElem?_some hs).2, hexpDef⟩
              · exact ⟨[], false, i2 + 1, Or.inl ⟨rfl, rfl⟩, by omega, rfl, rfl, hexpDef⟩
            obtain ⟨esign, eneg, i3, hesOk, hi3, hi3eq, hdes, hexpDef'⟩ := hes
            have hsp := scanDigits_spec cs i3 0 hi3
            rcases hd : Impl.scanDigits cs i3 0 with ⟨r4, emag, rcnt⟩
            rw [hd] at hsp hexpDef'
            obtain ⟨hr1, hr2, hcnt, ⟨ds, hlen, hall, hdr, hval⟩, _⟩ := hsp
            dsimp only at hr1 hr2 hcnt hlen hval hexpDef'
            by_cases hcnt0 : rcnt = 0
            · simp [hcnt0] at hexpDef'
            · simp only [beq_iff_eq, hcnt0, ite_false] at hexpDef'
              cases hexpDef'
              cases ds with
              | nil => simp at hlen; omega
              | cons d rest =>
                exact ⟨ec :: esign ++ d :: rest,
                  Or.inr ⟨ec, esign, eneg, d, rest, hecOk, hesOk, rfl,
                    hall d List.mem_cons_self,
                    fun x hx => hall x (List.mem_cons_of_mem _ hx), by rw [hval]⟩,
                  hr2, by simp only [List.cons_append, List.length_cons, List.length_append] at hlen ⊢; omega,
                  by rw [dr2, hdes, hdr]; simp [List.append_assoc]⟩
          · have heb : (cs[i2]? == some 'e' || cs[i2]? == some 'E') = false := by
              simp only [not_or] at he
              simp [beq_false_of_ne he.1, beq_false_of_ne he.2]
            simp only [heb, Bool.false_eq_true, ite_false] at hexpDef
            cases hexpDef
            exact ⟨[], Or.inl ⟨rfl, rfl⟩, hi2, rfl, rfl⟩
        obtain ⟨ec, hecOk, hi4, hi4eq, hde⟩ := hexpOk
        cases h
        refine ⟨sign ++ ic ++ fc ++ ec, cs.toList.drop j, ?_,
          by simp only [List.length_append]; omega,
          sign, neg, ic, id, fc, fd, ec, rawExp, hsignOk, hicOk, hfcOk, hecOk, rfl,
          by simp [hmag2, hflen]⟩
        rw [hdsign, hdic, hdf, hde]
        simp [List.append_assoc]

private theorem scanNumber_complete {cs : Array Char} {tok tail : List Char} {start : Nat}
    {num : JsonNumber}
    (hstart : start ≤ cs.size) (hdrop : cs.toList.drop start = tok ++ tail)
    (hnum : JsonNum tok num)
    (hstop : ∀ c r, tail = c :: r → ¬IsDigit c ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E') :
    Impl.scanNumber cs start = .ok (num, start + tok.length) := by
  obtain ⟨sign, neg, ic, id, fc, fd, ec, e, hsign, hic, hfc, hec, rfl, rfl⟩ := hnum
  have hfcStop : ∀ c r, (fc ++ ec ++ tail) = c :: r → ¬IsDigit c := by
    intro c r h
    rcases hfc with ⟨rfl, rfl⟩ | ⟨d, rest, rfl, _⟩
    · rcases hec with ⟨rfl, rfl⟩ | ⟨echar, esign, eneg, d, rest, hecCh, _, rfl, _⟩
      · exact (hstop c r h).1
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        rw [← h.1]
        rcases hecCh with rfl | rfl <;> decide
    · simp only [List.cons_append, List.cons.injEq] at h; rw [← h.1]; decide
  have hecStop : ∀ c r, (ec ++ tail) = c :: r → ¬IsDigit c ∧ c ≠ '.' := by
    intro c r h
    rcases hec with ⟨rfl, rfl⟩ | ⟨echar, esign, eneg, d, rest, hecCh, _, rfl, _⟩
    · exact ⟨(hstop c r h).1, (hstop c r h).2.1⟩
    · simp only [List.cons_append, List.cons.injEq] at h
      rw [← h.1]
      rcases hecCh with rfl | rfl <;> decide
  have hsignStep :
      (if cs[start]? == some '-' then (true, start + 1) else (false, start)) = (neg, start + sign.length) ∧
      start + sign.length ≤ cs.size ∧
      cs.toList.drop (start + sign.length) = ic ++ (fc ++ ec ++ tail) := by
    rcases hsign with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hne : cs[start]? ≠ some '-' := by
        rcases hic with ⟨rfl, rfl⟩ | ⟨d, rest, rfl, h19, _⟩
        · have hd' : cs.toList.drop start = '0' :: (fc ++ ec ++ tail) := by simpa [List.append_assoc] using hdrop
          have ⟨_, g0, _⟩ := getElem?_of_drop_cons hd'
          rw [g0]; decide
        · have hd' : cs.toList.drop start = d :: (rest ++ fc ++ ec ++ tail) := by simpa [List.append_assoc] using hdrop
          have ⟨_, g0, _⟩ := getElem?_of_drop_cons hd'
          rw [g0]; intro h; cases Option.some.inj h; exact absurd h19 (by decide)
      exact ⟨by simp [beq_false_of_ne hne], hstart, by simpa [List.append_assoc] using hdrop⟩
    · have hd' : cs.toList.drop start = '-' :: (ic ++ fc ++ ec ++ tail) := by simpa [List.append_assoc] using hdrop
      have ⟨hlt, g0, d1⟩ := getElem?_of_drop_cons hd'
      exact ⟨by simp [g0], by simp only [List.length_singleton]; omega, by simpa [List.append_assoc] using d1⟩
  obtain ⟨hsIf, hi0, hd0⟩ := hsignStep
  let i0 := start + sign.length
  have hintStep :
      (match cs[i0]? with
        | some '0' =>
          match cs[i0 + 1]? with
          | some c => if Impl.isDigit c then Except.error (JsonError.invalidNumber start) else Except.ok (i0 + 1, 0)
          | none => Except.ok (i0 + 1, 0)
        | some c =>
          if Impl.isDigit19 c then
            Except.ok ((Impl.scanDigits cs (i0 + 1) (c.toNat - 0x30)).1, (Impl.scanDigits cs (i0 + 1) (c.toNat - 0x30)).2.1)
          else Except.error (JsonError.invalidNumber start)
        | none => Except.error (JsonError.invalidNumber start)) = Except.ok (i0 + ic.length, digitsVal 0 id) ∧
      i0 + ic.length ≤ cs.size ∧
      cs.toList.drop (i0 + ic.length) = fc ++ (ec ++ tail) := by
    rcases hic with ⟨rfl, rfl⟩ | ⟨d, rest, rfl, h19, hall, rfl⟩
    · have hd0' : cs.toList.drop i0 = '0' :: (fc ++ ec ++ tail) := by simpa [List.append_assoc] using hd0
      have ⟨hlt, g0, d1⟩ := getElem?_of_drop_cons hd0'
      have hnext : (match cs[i0 + 1]? with
          | some c => if Impl.isDigit c then Except.error (JsonError.invalidNumber start) else Except.ok (i0 + 1, 0)
          | none => Except.ok (i0 + 1, 0)) = Except.ok (i0 + 1, 0) := by
        cases hc1 : cs[i0 + 1]? with
        | none => rfl
        | some c1 =>
          have hnd := hfcStop c1 _ (by rw [← d1]; exact (drop_of_getElem?_some hc1).2)
          simp only [Bool.eq_false_iff.mpr (fun hb => hnd ((isDigit_iff c1).mp hb)), Bool.false_eq_true, ite_false]
      rw [g0]
      exact ⟨hnext, by simp only [List.length_singleton]; omega, by simpa [List.append_assoc] using d1⟩
    · have hd0' : cs.toList.drop i0 = d :: (rest ++ (fc ++ ec ++ tail)) := by simpa [List.append_assoc] using hd0
      have ⟨hlt, g0, d1⟩ := getElem?_of_drop_cons hd0'
      have hne0 : d ≠ '0' := fun h => absurd (h ▸ h19) (by decide)
      have hsd := scanDigits_eq (acc := d.toNat - 0x30) (by omega) d1 hall hfcStop
      have ⟨hle, d2⟩ := drop_add_of_drop_append (by omega) d1
      refine ⟨?_, by simp only [List.length_cons] at hle ⊢; omega,
        by rw [show i0 + (d :: rest).length = i0 + 1 + rest.length by simp only [List.length_cons]; omega]; simpa [List.append_assoc] using d2⟩
      rw [g0]
      split
      · next h => cases Option.some.inj h; exact absurd rfl hne0
      · next c' _ heq =>
        cases Option.some.inj heq
        simp only [(isDigit19_iff d).mpr h19, ite_true, hsd, digitsVal, List.foldl_cons,
          Nat.zero_mul, Nat.zero_add, List.length_cons]
        exact congrArg Except.ok (Prod.ext (by omega) rfl)
      · contradiction
  obtain ⟨hiM, hi1, hd1⟩ := hintStep
  let i1 := i0 + ic.length
  have hfracStep :
      (if cs[i1]? == some '.' then
        if (Impl.scanDigits cs (i1 + 1) (digitsVal 0 id)).2.2 == 0 then Except.error (JsonError.invalidNumber start)
        else Except.ok ((Impl.scanDigits cs (i1 + 1) (digitsVal 0 id)).1, (Impl.scanDigits cs (i1 + 1) (digitsVal 0 id)).2.1, (Impl.scanDigits cs (i1 + 1) (digitsVal 0 id)).2.2)
      else Except.ok (i1, digitsVal 0 id, 0)) = Except.ok (i1 + fc.length, digitsVal 0 (id ++ fd), fd.length) ∧
      i1 + fc.length ≤ cs.size ∧
      cs.toList.drop (i1 + fc.length) = ec ++ tail := by
    rcases hfc with ⟨rfl, rfl⟩ | ⟨d, rest, rfl, hdDig, hall, rfl⟩
    · simp only [List.nil_append] at hd1
      have hndot : cs[i1]? ≠ some '.' := fun h =>
        (hecStop '.' _ (by rw [← hd1]; exact (drop_of_getElem?_some h).2)).2 rfl
      exact ⟨by simp [beq_false_of_ne hndot], hi1, hd1⟩
    · have hd1' : cs.toList.drop i1 = '.' :: ((d :: rest) ++ (ec ++ tail)) := by simpa [List.append_assoc] using hd1
      have ⟨hlt, g0, d1⟩ := getElem?_of_drop_cons hd1'
      have hall' : ∀ c ∈ d :: rest, IsDigit c := fun c hc => by
        cases hc with
        | head => exact hdDig
        | tail _ hm => exact hall c hm
      have hsd := scanDigits_eq (acc := digitsVal 0 id) (by omega) d1 hall'
        (fun c r h => (hecStop c r h).1)
      have ⟨hle, d2⟩ := drop_add_of_drop_append (by omega) d1
      refine ⟨?_, by simp only [List.length_cons] at hle ⊢; omega,
        by rw [show i1 + ('.' :: d :: rest).length = i1 + 1 + (d :: rest).length by simp only [List.length_cons]; omega]; exact d2⟩
      simp only [g0, beq_self_eq_true, ite_true, hsd, digitsVal_append, List.length_cons]
      exact congrArg Except.ok (Prod.ext (by omega) rfl)
  obtain ⟨hfM, hi2, hd2⟩ := hfracStep
  let i2 := i1 + fc.length
  have hexpStep :
      (if cs[i2]? == some 'e' || cs[i2]? == some 'E' then
        let (expNeg, i3) :=
          match cs[i2 + 1]? with
          | some '+' => (false, i2 + 2)
          | some '-' => (true, i2 + 2)
          | _ => (false, i2 + 1)
        let (i4, expMag, cnt) := Impl.scanDigits cs i3 0
        if cnt == 0 then Except.error (JsonError.invalidNumber start)
        else Except.ok (i4, if expNeg then -(Int.ofNat expMag) else Int.ofNat expMag)
      else Except.ok (i2, 0)) = Except.ok (i2 + ec.length, e) := by
    rcases hec with ⟨rfl, rfl⟩ | ⟨echar, esign, eneg, d, rest, hecCh, hes, rfl, hdDig, hall, rfl⟩
    · simp only [List.nil_append] at hd2
      have hneE : cs[i2]? ≠ some 'e' ∧ cs[i2]? ≠ some 'E' :=
        ⟨fun h => (hstop 'e' _ (by rw [← hd2]; exact (drop_of_getElem?_some h).2)).2.2.1 rfl,
         fun h => (hstop 'E' _ (by rw [← hd2]; exact (drop_of_getElem?_some h).2)).2.2.2 rfl⟩
      simp [beq_false_of_ne hneE.1, beq_false_of_ne hneE.2]
    · have hd2' : cs.toList.drop i2 = echar :: (esign ++ (d :: rest) ++ tail) := by
        simpa [List.append_assoc] using hd2
      have ⟨hlt, g0, d1⟩ := getElem?_of_drop_cons hd2'
      have heb : (cs[i2]? == some 'e' || cs[i2]? == some 'E') = true := by
        rw [g0]; rcases hecCh with rfl | rfl <;> rfl
      have hall' : ∀ c ∈ d :: rest, IsDigit c := fun c hc => by
        cases hc with
        | head => exact hdDig
        | tail _ hm => exact hall c hm
      have hesM :
          (match cs[i2 + 1]? with
            | some '+' => (false, i2 + 2)
            | some '-' => (true, i2 + 2)
            | _ => (false, i2 + 1)) = (eneg, i2 + 1 + esign.length) ∧
          i2 + 1 + esign.length ≤ cs.size ∧
          cs.toList.drop (i2 + 1 + esign.length) = (d :: rest) ++ tail := by
        rcases hes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have ⟨_, gs, _⟩ := getElem?_of_drop_cons d1
          have hnp : d ≠ '+' := fun h => absurd (h ▸ hdDig) (by decide)
          have hnm : d ≠ '-' := fun h => absurd (h ▸ hdDig) (by decide)
          refine ⟨?_, by simp only [List.length_nil]; omega, d1⟩
          rw [gs]
          split
          · next h => exact absurd (Option.some.inj h) hnp
          · next h => exact absurd (Option.some.inj h) hnm
          · rfl
        · have d1' : cs.toList.drop (i2 + 1) = '+' :: ((d :: rest) ++ tail) := by simpa using d1
          have ⟨hlts, gs, ds⟩ := getElem?_of_drop_cons d1'
          exact ⟨by rw [gs]; rfl, by simp only [List.length_singleton]; omega, ds⟩
        · have d1' : cs.toList.drop (i2 + 1) = '-' :: ((d :: rest) ++ tail) := by simpa using d1
          have ⟨hlts, gs, ds⟩ := getElem?_of_drop_cons d1'
          exact ⟨by rw [gs]; rfl, by simp only [List.length_singleton]; omega, ds⟩
      obtain ⟨hsm, hi3, hd3⟩ := hesM
      have hsd := scanDigits_eq (acc := 0) hi3 hd3 hall' (fun c r h => (hstop c r h).1)
      simp only [heb, ite_true, hsm, hsd, List.cons_append, List.length_cons, List.length_append]
      exact congrArg Except.ok (Prod.ext (by omega) rfl)
  unfold Impl.scanNumber
  dsimp only
  rw [hsIf]
  dsimp only [i0, i1, i2] at hiM hfM hexpStep ⊢
  have hiEq : ∀ r, (match cs[start + sign.length]? with
      | some '0' =>
        match cs[start + sign.length + 1]? with
        | some c => if Impl.isDigit c then Except.error (JsonError.invalidNumber start) else Except.ok (start + sign.length + 1, 0)
        | none => Except.ok (start + sign.length + 1, 0)
      | some c =>
        if Impl.isDigit19 c then
          Except.ok ((Impl.scanDigits cs (start + sign.length + 1) (c.toNat - 0x30)).1, (Impl.scanDigits cs (start + sign.length + 1) (c.toNat - 0x30)).2.1)
        else Except.error (JsonError.invalidNumber start)
      | none => Except.error (JsonError.invalidNumber start)) = r →
      r = Except.ok (start + sign.length + ic.length, digitsVal 0 id) := fun _ hr => hr.symm.trans hiM
  have heEq : ∀ r, (if cs[start + sign.length + ic.length + fc.length]? == some 'e' ||
        cs[start + sign.length + ic.length + fc.length]? == some 'E' then
      let es := match cs[start + sign.length + ic.length + fc.length + 1]? with
        | some '+' => (false, start + sign.length + ic.length + fc.length + 2)
        | some '-' => (true, start + sign.length + ic.length + fc.length + 2)
        | _ => (false, start + sign.length + ic.length + fc.length + 1)
      let d := Impl.scanDigits cs es.2 0
      if d.2.2 == 0 then Except.error (JsonError.invalidNumber start)
      else Except.ok (d.1, if es.1 then -(Int.ofNat d.2.1) else Int.ofNat d.2.1)
    else Except.ok (start + sign.length + ic.length + fc.length, 0)) = r →
      r = Except.ok (start + sign.length + ic.length + fc.length + ec.length, e) := fun _ hr => hr.symm.trans hexpStep
  split
  · next heq => cases hiEq _ (by
      cases h0 : cs[start + sign.length]? with
      | none => simp only [h0] at heq ⊢; exact heq
      | some c =>
        by_cases h0c : c = '0'
        · subst h0c; simp only [h0] at heq ⊢
          cases h1 : cs[start + sign.length + 1]? <;> simp only [h1] at heq ⊢ <;> exact heq
        · simp only [h0] at heq ⊢
          exact heq)
  · next i1' mag1' heq =>
    have h1eq := hiEq _ (by
      cases h0 : cs[start + sign.length]? with
      | none => simp only [h0] at heq ⊢; exact heq
      | some c =>
        by_cases h0c : c = '0'
        · subst h0c; simp only [h0] at heq ⊢
          cases h1 : cs[start + sign.length + 1]? <;> simp only [h1] at heq ⊢ <;> exact heq
        · simp only [h0] at heq ⊢
          exact heq)
    cases h1eq
    rw [hfM]
    dsimp only
    split
    · next heqe => cases heEq _ (by
        by_cases he : (cs[start + sign.length + ic.length + fc.length]? == some 'e' ||
            cs[start + sign.length + ic.length + fc.length]? == some 'E') = true
        · simp only [he, ite_true] at heqe ⊢
          cases hs2 : cs[start + sign.length + ic.length + fc.length + 1]? with
          | none => simp only [hs2] at heqe ⊢; exact heqe
          | some sc =>
            by_cases hp : sc = '+'
            · subst hp; simp only [hs2] at heqe ⊢; exact heqe
            · by_cases hm : sc = '-'
              · subst hm; simp only [hs2] at heqe ⊢; exact heqe
              · simp only [hs2] at heqe ⊢
                split at heqe
                · next h => exact absurd (Option.some.inj h) hp
                · next h => exact absurd (Option.some.inj h) hm
                · split
                  · next h => exact absurd (Option.some.inj h) hp
                  · next h => exact absurd (Option.some.inj h) hm
                  · exact heqe
        · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ite_false] at heqe ⊢; exact heqe)
    · next i4' rawExp' heqe =>
      have h4eq := heEq _ (by
        by_cases he : (cs[start + sign.length + ic.length + fc.length]? == some 'e' ||
            cs[start + sign.length + ic.length + fc.length]? == some 'E') = true
        · simp only [he, ite_true] at heqe ⊢
          cases hs2 : cs[start + sign.length + ic.length + fc.length + 1]? with
          | none => simp only [hs2] at heqe ⊢; exact heqe
          | some sc =>
            by_cases hp : sc = '+'
            · subst hp; simp only [hs2] at heqe ⊢; exact heqe
            · by_cases hm : sc = '-'
              · subst hm; simp only [hs2] at heqe ⊢; exact heqe
              · simp only [hs2] at heqe ⊢
                split at heqe
                · next h => exact absurd (Option.some.inj h) hp
                · next h => exact absurd (Option.some.inj h) hm
                · split
                  · next h => exact absurd (Option.some.inj h) hp
                  · next h => exact absurd (Option.some.inj h) hm
                  · exact heqe
        · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ite_false] at heqe ⊢; exact heqe)
      cases h4eq
      exact congrArg Except.ok (Prod.ext rfl (by simp [List.length_append, Nat.add_assoc]))

private theorem scanLiteral_iff {cs : Array Char} {i j : Nat} {lit : List Char} :
    Impl.scanLiteral cs i lit = .ok j ↔ j = i + lit.length ∧ ∃ tail, cs.toList.drop i = lit ++ tail := by
  induction lit generalizing i with
  | nil => simp [Impl.scanLiteral, eq_comm]
  | cons e rest ih =>
    unfold Impl.scanLiteral
    constructor
    · intro h
      cases hc : cs[i]? with
      | none => rw [hc] at h; cases h
      | some c =>
        rw [hc] at h
        dsimp only at h
        have ⟨_, dr⟩ := drop_of_getElem?_some hc
        by_cases heq : c = e
        · subst heq
          simp only [beq_self_eq_true, ite_true] at h
          obtain ⟨hj, tail, hdt⟩ := ih.mp h
          exact ⟨by simp only [List.length_cons]; omega, tail, by rw [dr, hdt]; rfl⟩
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ite_false] at h; cases h
    · rintro ⟨hj, tail, hdrop⟩
      have ⟨_, gc, dr⟩ := getElem?_of_drop_cons hdrop
      simp only [gc, beq_self_eq_true, ite_true]
      exact ih.mpr ⟨by simp only [List.length_cons] at hj; omega, tail, dr⟩

private theorem scanObjectKey_sound {cs : Array Char} {i next : Nat} {key : String}
    (hi : i ≤ cs.size) (h : Impl.scanObjectKey cs i = .ok (key, next)) :
    i < next ∧ next ≤ cs.size ∧ (∀ c, cs[next]? = some c → ¬IsWs c) ∧
      ∃ ks ws1 ws2, JsonStr ks key ∧ AllWs ws1 ∧ AllWs ws2 ∧
        cs.toList.drop i = ks ++ ws1 ++ ':' :: ws2 ++ cs.toList.drop next := by
  unfold Impl.scanObjectKey at h
  split at h
  · cases h
  · next hc =>
    cases hs : Impl.scanString cs i with
    | error e => rw [hs] at h; cases h
    | ok res =>
      rcases res with ⟨k, k1⟩
      rw [hs] at h
      dsimp only at h
      obtain ⟨ks, t1, hdks, hk1eq, hstr⟩ := scanString_sound hc hs
      have ⟨hk1le, hdt1⟩ := drop_add_of_drop_append hi hdks
      rw [← hk1eq] at hk1le hdt1
      have ⟨hk12, hk2le, ⟨ws1, _, hws1, hd1⟩, _⟩ := skipWs_spec cs k1 hk1le
      let k2 := Impl.skipWs cs k1
      split at h
      · cases h
      · next hcol =>
        cases h
        have ⟨hlt2, dr2⟩ := drop_of_getElem?_some hcol
        have ⟨hk23, hnle, ⟨ws2, _, hws2, hd2⟩, hstop⟩ := skipWs_spec cs (k2 + 1) (by omega)
        have hksPos : 0 < ks.length := by obtain ⟨b, rfl, _⟩ := hstr; simp
        have hltNext : i < Impl.skipWs cs (k2 + 1) := by dsimp only [k2] at hk23 ⊢; omega
        refine ⟨hltNext, hnle, hstop, ks, ws1, ws2, hstr, hws1, hws2, ?_⟩
        rw [hdks, ← hdt1, hd1, dr2, hd2]
        simp [k2, List.append_assoc]
      · cases h
  · cases h

private theorem scanObjectKey_complete {cs : Array Char} {ks ws1 ws2 rest : List Char}
    {i : Nat} {key : String}
    (hdrop : cs.toList.drop i = ks ++ ws1 ++ ':' :: ws2 ++ rest)
    (hstr : JsonStr ks key) (hws1 : AllWs ws1) (hws2 : AllWs ws2)
    (hrest : ∀ c r, rest = c :: r → ¬IsWs c) :
    let next := i + ks.length + ws1.length + 1 + ws2.length
    i < next ∧ next ≤ cs.size ∧ Impl.scanObjectKey cs i = .ok (key, next) ∧
      cs.toList.drop next = rest := by
  have hdrop' : cs.toList.drop i = ks ++ (ws1 ++ ':' :: ws2 ++ rest) := by
    simpa [List.append_assoc] using hdrop
  have ⟨hlt, g0, hss⟩ := scanString_complete hdrop' hstr
  have ⟨hk1le, hd1⟩ := drop_add_of_drop_append (Nat.le_of_lt hlt) hdrop'
  have hd1' : cs.toList.drop (i + ks.length) = ws1 ++ (':' :: ws2 ++ rest) := by
    simpa [List.append_assoc] using hd1
  have hsk1 := skipWs_eq_add hk1le hd1' hws1
    (fun c r h => by cases (List.cons.inj h).1; decide)
  have ⟨hk2le, hd2⟩ := drop_add_of_drop_append hk1le hd1'
  have ⟨hlt2, gcol, dr2⟩ := getElem?_of_drop_cons hd2
  have hsk2 := skipWs_eq_add (by omega) dr2 hws2 hrest
  have ⟨hnle, hdn⟩ := drop_add_of_drop_append (by omega) dr2
  exact ⟨by omega, hnle, by simp [Impl.scanObjectKey, g0, hss, hsk1, gcol, hsk2], hdn⟩

private theorem val_head_nonWs_ne_rbracket {cs : List Char} {v : Json} (h : JsonSyntax .val cs v) :
    ∀ c r, cs = c :: r → ¬IsWs c ∧ c ≠ ']' := by
  intro c r heq
  cases h with
  | null | trueLit | falseLit | arrEmpty _ | arrNonEmpty _ _ _ | objEmpty _ | objNonEmpty _ _ _ =>
    cases (List.cons.inj heq).1; decide
  | str hs =>
    obtain ⟨_, rfl, _⟩ := hs
    cases (List.cons.inj heq).1; decide
  | num hn =>
    obtain ⟨sign, _, ic, _, _, _, _, _, hsign, hic, _, _, rfl, _⟩ := hn
    rcases hsign with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hic with ⟨rfl, rfl⟩ | ⟨d, _, rfl, h19, _⟩
      · cases (List.cons.inj heq).1; decide
      · cases (List.cons.inj heq).1
        exact ⟨(fun hw => by rcases hw with rfl | rfl | rfl | rfl <;> exact absurd h19 (by decide)),
          (fun hr => by subst hr; exact absurd h19 (by decide))⟩
    · cases (List.cons.inj heq).1; decide

private theorem val_append_head_nonWs_ne_rbracket {cs rest : List Char} {v : Json}
    (h : JsonSyntax .val cs v) {c : Char} {r : List Char} (heq : cs ++ rest = c :: r) :
    ¬IsWs c ∧ c ≠ ']' := by
  cases hc : cs with
  | nil =>
    subst hc
    cases h with
    | str hs => obtain ⟨_, he, _⟩ := hs; simp at he
    | num hn =>
      obtain ⟨sign, _, ic, _, _, _, _, _, hs, hi, _, _, he, _⟩ := hn
      rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rcases hi with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> simp at he
      · simp at he
  | cons ch chs =>
    rw [hc] at heq
    exact val_head_nonWs_ne_rbracket h c chs ((List.cons.inj heq).1 ▸ hc)

private inductive FrameCont : List Impl.Frame → Json → List Char → Json → Prop where
  | done {v : Json} {ws : List Char} : AllWs ws → FrameCont [] v ws v
  | arrClose {items : Array Json} {rest : List Impl.Frame} {v root : Json} {ws tail : List Char} :
      AllWs ws → FrameCont rest (.arr (items.push v)) tail root →
      FrameCont (.arr items :: rest) v (ws ++ ']' :: tail) root
  | arrMore {items : Array Json} {rest : List Impl.Frame} {v root : Json}
      {ws1 ws2 elems ws3 tail : List Char} {vs : List Json} :
      AllWs ws1 → AllWs ws2 → JsonSyntax .arrElems elems vs → AllWs ws3 →
      FrameCont rest (.arr (items.push v ++ vs.toArray)) tail root →
      FrameCont (.arr items :: rest) v (ws1 ++ ',' :: ws2 ++ elems ++ ws3 ++ ']' :: tail) root
  | objClose {fields : Array (String × Json)} {key : String} {rest : List Impl.Frame}
      {v root : Json} {ws tail : List Char} :
      AllWs ws → FrameCont rest (.obj (fields.push (key, v))) tail root →
      FrameCont (.obj fields key :: rest) v (ws ++ '}' :: tail) root
  | objMore {fields : Array (String × Json)} {key : String} {rest : List Impl.Frame}
      {v root : Json} {ws1 ws2 fs ws3 tail : List Char} {kvs : List (String × Json)} :
      AllWs ws1 → AllWs ws2 → JsonSyntax .objFields fs kvs → AllWs ws3 →
      FrameCont rest (.obj (fields.push (key, v) ++ kvs.toArray)) tail root →
      FrameCont (.obj fields key :: rest) v (ws1 ++ ',' :: ws2 ++ fs ++ ws3 ++ '}' :: tail) root

private theorem frameCont_prepend_ws {frames : List Impl.Frame} {v root : Json} {ws tail : List Char}
    (hws : AllWs ws) (hc : FrameCont frames v tail root) : FrameCont frames v (ws ++ tail) root := by
  cases hc with
  | done h1 => exact .done (allWs_append hws h1)
  | arrClose h1 hr => simpa [List.append_assoc] using FrameCont.arrClose (allWs_append hws h1) hr
  | arrMore h1 h2 he h3 hr => simpa [List.append_assoc] using FrameCont.arrMore (allWs_append hws h1) h2 he h3 hr
  | objClose h1 hr => simpa [List.append_assoc] using FrameCont.objClose (allWs_append hws h1) hr
  | objMore h1 h2 hf h3 hr => simpa [List.append_assoc] using FrameCont.objMore (allWs_append hws h1) h2 hf h3 hr

private theorem frameCont_head_not_numCont {frames : List Impl.Frame} {v root : Json}
    {tail : List Char} (hc : FrameCont frames v tail root) :
    ∀ c r, tail = c :: r → ¬IsDigit c ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E' := by
  have notNumWs : ∀ c, IsWs c → ¬IsDigit c ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E' := by
    intro c hw; rcases hw with rfl | rfl | rfl | rfl <;> decide
  intro c r h
  cases hc with
  | done hw => exact notNumWs c (hw c (h ▸ List.mem_cons_self))
  | @arrClose _ _ _ _ ws _ hw _ | @arrMore _ _ _ _ ws _ _ _ _ _ hw _ _ _ _
  | @objClose _ _ _ _ _ ws _ hw _ | @objMore _ _ _ _ _ ws _ _ _ _ _ hw _ _ _ _ =>
    cases ws with
    | nil => cases (List.cons.inj h).1; decide
    | cons _ _ => exact notNumWs c (hw c (by rw [← (List.cons.inj h).1]; exact List.mem_cons_self))

private theorem array_push_append_cons {α : Type} (xs : Array α) (x : α) (ys : List α) :
    xs.push x ++ ys.toArray = xs ++ (x :: ys).toArray :=
  Array.toList_inj.mp (by simp)

private theorem parseLoop_sound (cs : Array Char) (fuel : Nat) (root : Json) :
    (∀ i frames, i ≤ cs.size → Impl.parseLoop cs i frames .value fuel = .ok root →
      ∃ pre tail v, cs.toList.drop i = pre ++ tail ∧
        JsonSyntax .val pre v ∧ FrameCont frames v tail root) ∧
    (∀ i frames v, i ≤ cs.size → Impl.parseLoop cs i frames (.afterValue v) fuel = .ok root →
      FrameCont frames v (cs.toList.drop i) root) := by
  induction fuel with
  | zero => exact ⟨(fun _ _ _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
  | succ f ih =>
    constructor
    · intro i frames hi h
      dsimp only [Impl.parseLoop] at h
      split at h
      · cases h
      · next hc =>
        have ⟨hlt, dr⟩ := drop_of_getElem?_some hc
        cases hl : Impl.scanLiteral cs (i + 1) ['u', 'l', 'l'] with
        | error e => rw [hl] at h; cases h
        | ok next =>
          rw [hl] at h
          obtain ⟨rfl, t1, hdt1⟩ := scanLiteral_iff.mp hl
          have ⟨hle, hd4⟩ := drop_add_of_drop_append (by omega) hdt1
          have ⟨_, hsn, ⟨ws, _, hws, hdws⟩, _⟩ := skipWs_spec cs (i + 1 + 3) hle
          exact ⟨['n', 'u', 'l', 'l'], ws ++ cs.toList.drop (Impl.skipWs cs (i + 1 + 3)), .null,
            by simp only [List.length_cons, List.length_nil] at hd4; rw [dr, hdt1, ← hd4, hdws]; rfl,
            .null, frameCont_prepend_ws hws (ih.2 _ frames .null hsn h)⟩
      · next hc =>
        have ⟨hlt, dr⟩ := drop_of_getElem?_some hc
        cases hl : Impl.scanLiteral cs (i + 1) ['r', 'u', 'e'] with
        | error e => rw [hl] at h; cases h
        | ok next =>
          rw [hl] at h
          obtain ⟨rfl, t1, hdt1⟩ := scanLiteral_iff.mp hl
          have ⟨hle, hd4⟩ := drop_add_of_drop_append (by omega) hdt1
          have ⟨_, hsn, ⟨ws, _, hws, hdws⟩, _⟩ := skipWs_spec cs (i + 1 + 3) hle
          exact ⟨['t', 'r', 'u', 'e'], ws ++ cs.toList.drop (Impl.skipWs cs (i + 1 + 3)), .bool true,
            by simp only [List.length_cons, List.length_nil] at hd4; rw [dr, hdt1, ← hd4, hdws]; rfl,
            .trueLit, frameCont_prepend_ws hws (ih.2 _ frames (.bool true) hsn h)⟩
      · next hc =>
        have ⟨hlt, dr⟩ := drop_of_getElem?_some hc
        cases hl : Impl.scanLiteral cs (i + 1) ['a', 'l', 's', 'e'] with
        | error e => rw [hl] at h; cases h
        | ok next =>
          rw [hl] at h
          obtain ⟨rfl, t1, hdt1⟩ := scanLiteral_iff.mp hl
          have ⟨hle, hd5⟩ := drop_add_of_drop_append (by omega) hdt1
          have ⟨_, hsn, ⟨ws, _, hws, hdws⟩, _⟩ := skipWs_spec cs (i + 1 + 4) hle
          exact ⟨['f', 'a', 'l', 's', 'e'], ws ++ cs.toList.drop (Impl.skipWs cs (i + 1 + 4)), .bool false,
            by simp only [List.length_cons, List.length_nil] at hd5; rw [dr, hdt1, ← hd5, hdws]; rfl,
            .falseLit, frameCont_prepend_ws hws (ih.2 _ frames (.bool false) hsn h)⟩
      · next hc =>
        cases hs : Impl.scanString cs i with
        | error e => rw [hs] at h; cases h
        | ok res =>
          rcases res with ⟨s, next⟩
          rw [hs] at h
          obtain ⟨tok, t1, hdt, rfl, hstr⟩ := scanString_sound hc hs
          have ⟨hle, hdn⟩ := drop_add_of_drop_append hi hdt
          have ⟨_, hsn, ⟨ws, _, hws, hdws⟩, _⟩ := skipWs_spec cs (i + tok.length) hle
          exact ⟨tok, ws ++ cs.toList.drop (Impl.skipWs cs (i + tok.length)), .str s,
            by rw [hdt, ← hdn, hdws], .str hstr, frameCont_prepend_ws hws (ih.2 _ frames (.str s) hsn h)⟩
      · next hc =>
        have ⟨hlt, dr⟩ := drop_of_getElem?_some hc
        have ⟨_, hjle, ⟨ws1, _, hws1, hd1⟩, _⟩ := skipWs_spec cs (i + 1) (by omega)
        let j := Impl.skipWs cs (i + 1)
        by_cases hclose : cs[Impl.skipWs cs (i + 1)]? = some ']'
        · simp only [hclose, beq_self_eq_true, ite_true] at h
          have ⟨hltj, drj⟩ := drop_of_getElem?_some hclose
          have ⟨_, hsn, ⟨ws2, _, hws2, hd2⟩, _⟩ := skipWs_spec cs (j + 1) (by omega)
          exact ⟨'[' :: ws1 ++ [']'], ws2 ++ cs.toList.drop (Impl.skipWs cs (j + 1)), .arr #[],
            by rw [dr, hd1, drj, hd2]; simp [List.append_assoc], .arrEmpty hws1,
            frameCont_prepend_ws hws2 (ih.2 _ frames (.arr #[]) hsn h)⟩
        · simp only [beq_false_of_ne hclose, Bool.false_eq_true, ite_false] at h
          obtain ⟨pre, tail, v, hdj, hval, hfc⟩ := ih.1 j (.arr #[] :: frames) hjle h
          cases hfc with
          | @arrClose _ _ _ _ ws2 tail2 hws2 hrest =>
            exact ⟨'[' :: ws1 ++ pre ++ ws2 ++ [']'], tail2, .arr #[v],
              by rw [dr, hd1, hdj]; simp [List.append_assoc],
              .arrNonEmpty hws1 (.arrOne hval) hws2, hrest⟩
          | @arrMore _ _ _ _ ws2 ws3 elems ws4 tail2 vs2 hws2 hws3 helems hws4 hrest =>
            refine ⟨'[' :: ws1 ++ (pre ++ ws2 ++ ',' :: ws3 ++ elems) ++ ws4 ++ [']'], tail2,
              .arr (v :: vs2).toArray, by rw [dr, hd1, hdj]; simp [List.append_assoc],
              .arrNonEmpty hws1 (.arrCons hval hws2 hws3 helems) hws4, ?_⟩
            have heqArr : (#[] : Array Json).push v ++ vs2.toArray = (v :: vs2).toArray :=
              Array.toList_inj.mp (by simp; rfl)
            exact heqArr ▸ hrest
      · next hc =>
        have ⟨hlt, dr⟩ := drop_of_getElem?_some hc
        have ⟨_, hjle, ⟨ws1, _, hws1, hd1⟩, _⟩ := skipWs_spec cs (i + 1) (by omega)
        let j := Impl.skipWs cs (i + 1)
        by_cases hclose : cs[Impl.skipWs cs (i + 1)]? = some '}'
        · simp only [hclose, beq_self_eq_true, ite_true] at h
          have ⟨hltj, drj⟩ := drop_of_getElem?_some hclose
          have ⟨_, hsn, ⟨ws2, _, hws2, hd2⟩, _⟩ := skipWs_spec cs (j + 1) (by omega)
          exact ⟨'{' :: ws1 ++ ['}'], ws2 ++ cs.toList.drop (Impl.skipWs cs (j + 1)), .obj #[],
            by rw [dr, hd1, drj, hd2]; simp [List.append_assoc], .objEmpty hws1,
            frameCont_prepend_ws hws2 (ih.2 _ frames (.obj #[]) hsn h)⟩
        · simp only [beq_false_of_ne hclose, Bool.false_eq_true, ite_false] at h
          cases hk : Impl.scanObjectKey cs j with
          | error e => rw [hk] at h; cases h
          | ok res =>
            rcases res with ⟨key, next⟩
            rw [hk] at h
            obtain ⟨_, hnle, _, ks, wsa, wsb, hstr, hwsa, hwsb, hdk⟩ := scanObjectKey_sound hjle hk
            obtain ⟨pre, tail, v, hdn, hval, hfc⟩ := ih.1 next (.obj #[] key :: frames) hnle h
            cases hfc with
            | @objClose _ _ _ _ _ ws2 tail2 hws2 hrest =>
              exact ⟨'{' :: ws1 ++ (ks ++ wsa ++ ':' :: wsb ++ pre) ++ ws2 ++ ['}'], tail2,
                .obj #[(key, v)], by rw [dr, hd1, hdk, hdn]; simp [List.append_assoc],
                .objNonEmpty hws1 (.objOne hstr hwsa hwsb hval) hws2, hrest⟩
            | @objMore _ _ _ _ _ ws2 ws3 fs ws4 tail2 kvs2 hws2 hws3 hfs hws4 hrest =>
              refine ⟨'{' :: ws1 ++ (ks ++ wsa ++ ':' :: wsb ++ pre ++ ws2 ++ ',' :: ws3 ++ fs) ++ ws4 ++ ['}'],
                tail2, .obj ((key, v) :: kvs2).toArray, by rw [dr, hd1, hdk, hdn]; simp [List.append_assoc],
                .objNonEmpty hws1 (.objCons hstr hwsa hwsb hval hws2 hws3 hfs) hws4, ?_⟩
              have heqArr : (#[] : Array (String × Json)).push (key, v) ++ kvs2.toArray = ((key, v) :: kvs2).toArray :=
                Array.toList_inj.mp (by simp; rfl)
              exact heqArr ▸ hrest
      · split at h
        · cases hn : Impl.scanNumber cs i with
          | error e => rw [hn] at h; cases h
          | ok res =>
            rcases res with ⟨num, next⟩
            rw [hn] at h
            obtain ⟨tok, t1, hdt, rfl, hnum⟩ := scanNumber_sound hi hn
            have ⟨hle, hdn⟩ := drop_add_of_drop_append hi hdt
            have ⟨_, hsn, ⟨ws, _, hws, hdws⟩, _⟩ := skipWs_spec cs (i + tok.length) hle
            exact ⟨tok, ws ++ cs.toList.drop (Impl.skipWs cs (i + tok.length)), .num num,
              by rw [hdt, ← hdn, hdws], .num hnum, frameCont_prepend_ws hws (ih.2 _ frames (.num num) hsn h)⟩
        · cases h
    · intro i frames v hi h
      dsimp only [Impl.parseLoop] at h
      cases frames with
      | nil =>
        dsimp only at h
        by_cases hlt : i < cs.size
        · simp only [hlt, ite_true] at h; cases h
        · simp only [hlt, ite_false] at h
          cases h
          rw [show i = cs.size by omega, List.drop_eq_nil_of_le (by simp)]
          exact .done allWs_nil
      | cons fr rest =>
        cases fr with
        | arr items =>
          dsimp only at h
          split at h
          · cases h
          · next hc =>
            have ⟨hlt, dr⟩ := drop_of_getElem?_some hc
            have ⟨_, hsn, ⟨ws, _, hws, hdws⟩, _⟩ := skipWs_spec cs (i + 1) (by omega)
            rw [dr, hdws]
            exact .arrClose allWs_nil (frameCont_prepend_ws hws (ih.2 _ rest (.arr (items.push v)) hsn h))
          · next hc =>
            have ⟨hlt, dr⟩ := drop_of_getElem?_some hc
            have ⟨_, hjle, ⟨ws2, _, hws2, hd2⟩, _⟩ := skipWs_spec cs (i + 1) (by omega)
            obtain ⟨pre, tail, v2, hdj, hval, hfc⟩ := ih.1 _ (.arr (items.push v) :: rest) hjle h
            rw [dr, hd2, hdj]
            cases hfc with
            | arrClose ws3 hrest =>
              simpa [List.append_assoc] using FrameCont.arrMore allWs_nil hws2 (.arrOne hval) ws3 hrest
            | @arrMore _ _ _ _ ws3 ws4 elems ws5 tail' vs' hws3 hws4 helems hws5 hrest =>
              have hrest' := hrest
              rw [array_push_append_cons (xs := items.push v) (x := v2) (ys := vs')] at hrest'
              simpa [List.append_assoc] using
                FrameCont.arrMore allWs_nil hws2 (.arrCons hval hws3 hws4 helems) hws5 hrest'
          · cases h
        | obj fields key =>
          dsimp only at h
          split at h
          · cases h
          · next hc =>
            have ⟨hlt, dr⟩ := drop_of_getElem?_some hc
            have ⟨_, hsn, ⟨ws, _, hws, hdws⟩, _⟩ := skipWs_spec cs (i + 1) (by omega)
            rw [dr, hdws]
            exact .objClose allWs_nil (frameCont_prepend_ws hws (ih.2 _ rest (.obj (fields.push (key, v))) hsn h))
          · next hc =>
            have ⟨hlt, dr⟩ := drop_of_getElem?_some hc
            have ⟨_, hjle, ⟨ws2, _, hws2, hd2⟩, _⟩ := skipWs_spec cs (i + 1) (by omega)
            cases hk : Impl.scanObjectKey cs (Impl.skipWs cs (i + 1)) with
            | error e => rw [hk] at h; cases h
            | ok res =>
              rcases res with ⟨nextKey, next⟩
              rw [hk] at h
              obtain ⟨_, hnle, _, ks, wsa, wsb, hstr, hwsa, hwsb, hdk⟩ := scanObjectKey_sound hjle hk
              obtain ⟨pre, tail, v2, hdn, hval, hfc⟩ :=
                ih.1 next (.obj (fields.push (key, v)) nextKey :: rest) hnle h
              rw [dr, hd2, hdk, hdn]
              cases hfc with
              | objClose ws3 hrest =>
                simpa [List.append_assoc] using
                  FrameCont.objMore allWs_nil hws2 (.objOne hstr hwsa hwsb hval) ws3 hrest
              | @objMore _ _ _ _ _ ws3 ws4 fs ws5 tail' kvs' hws3 hws4 hfs hws5 hrest =>
                have hrest' := hrest
                rw [array_push_append_cons (xs := fields.push (key, v)) (x := (nextKey, v2)) (ys := kvs')] at hrest'
                simpa [List.append_assoc] using
                  FrameCont.objMore allWs_nil hws2 (.objCons hstr hwsa hwsb hval hws3 hws4 hfs) hws5 hrest'
          · cases h

private theorem frameCont_strip_ws {cs : Array Char} {i : Nat} {frames : List Impl.Frame}
    {v root : Json} {tail : List Char}
    (hi : i ≤ cs.size) (hdrop : cs.toList.drop i = tail)
    (hfc : FrameCont frames v tail root) :
    let j := Impl.skipWs cs i
    i ≤ j ∧ j ≤ cs.size ∧ (∀ c, cs[j]? = some c → ¬IsWs c) ∧
      FrameCont frames v (cs.toList.drop j) root := by
  have ⟨h1, h2, _, hstop⟩ := skipWs_spec cs i hi
  refine ⟨h1, h2, hstop, ?_⟩
  cases hfc with
  | done hws =>
    have hd0 : cs.toList.drop i = tail ++ [] := by simpa using hdrop
    have hj := skipWs_eq_add hi hd0 hws (fun _ _ h => nomatch h)
    have ⟨_, hd⟩ := drop_add_of_drop_append hi hd0
    rw [hj, hd]
    exact .done allWs_nil
  | arrClose hws hrest =>
    have hj := skipWs_eq_add hi hdrop hws (fun c r h => by cases (List.cons.inj h).1; decide)
    have ⟨_, hd⟩ := drop_add_of_drop_append hi hdrop
    rw [hj, hd]
    exact .arrClose allWs_nil hrest
  | @arrMore _ _ _ _ ws1 ws2 elems ws3 tail' _ hws1 hws2 he hws3 hrest =>
    have hd' : cs.toList.drop i = ws1 ++ (',' :: ws2 ++ elems ++ ws3 ++ ']' :: tail') := by
      simpa [List.append_assoc] using hdrop
    have hj := skipWs_eq_add hi hd' hws1 (fun c r h => by cases (List.cons.inj h).1; decide)
    have ⟨_, hd⟩ := drop_add_of_drop_append hi hd'
    rw [hj, hd]
    simpa [List.append_assoc] using FrameCont.arrMore allWs_nil hws2 he hws3 hrest
  | objClose hws hrest =>
    have hj := skipWs_eq_add hi hdrop hws (fun c r h => by cases (List.cons.inj h).1; decide)
    have ⟨_, hd⟩ := drop_add_of_drop_append hi hdrop
    rw [hj, hd]
    exact .objClose allWs_nil hrest
  | @objMore _ _ _ _ _ ws1 ws2 fs ws3 tail' _ hws1 hws2 hf hws3 hrest =>
    have hd' : cs.toList.drop i = ws1 ++ (',' :: ws2 ++ fs ++ ws3 ++ '}' :: tail') := by
      simpa [List.append_assoc] using hdrop
    have hj := skipWs_eq_add hi hd' hws1 (fun c r h => by cases (List.cons.inj h).1; decide)
    have ⟨_, hd⟩ := drop_add_of_drop_append hi hd'
    rw [hj, hd]
    simpa [List.append_assoc] using FrameCont.objMore allWs_nil hws2 hf hws3 hrest

private theorem parseLoop_complete (cs : Array Char) (fuel : Nat) (root : Json) :
    (∀ i frames pre tail v,
      i ≤ cs.size → cs.size - i < fuel →
      cs.toList.drop i = pre ++ tail →
      JsonSyntax .val pre v →
      FrameCont frames v tail root →
      Impl.parseLoop cs i frames .value fuel = .ok root) ∧
    (∀ i frames v tail,
      i ≤ cs.size → cs.size - i < fuel →
      cs.toList.drop i = tail →
      FrameCont frames v tail root →
      (∀ c, cs[i]? = some c → ¬IsWs c) →
      Impl.parseLoop cs i frames (.afterValue v) fuel = .ok root) := by
  induction fuel with
  | zero => exact ⟨(fun _ _ _ _ _ _ hf => by omega), (fun _ _ _ _ _ hf => by omega)⟩
  | succ f ih =>
    constructor
    · intro i frames pre tail v hi hf hdrop hval hfc
      dsimp only [Impl.parseLoop]
      cases hval with
      | null =>
        have ⟨hlt, g0, d1⟩ := getElem?_of_drop_cons hdrop
        have hl : Impl.scanLiteral cs (i + 1) ['u', 'l', 'l'] = .ok (i + 4) :=
          scanLiteral_iff.mpr ⟨rfl, tail, d1⟩
        have ⟨hle4, d4⟩ := drop_add_of_drop_append hi hdrop
        simp only [List.length_cons, List.length_nil] at hle4 d4
        have ⟨h1, h2, hstop, hfc'⟩ := frameCont_strip_ws hle4 d4 hfc
        simpa [g0, hl] using ih.2 _ frames .null _ h2 (by omega) rfl hfc' hstop
      | trueLit =>
        have ⟨hlt, g0, d1⟩ := getElem?_of_drop_cons hdrop
        have hl : Impl.scanLiteral cs (i + 1) ['r', 'u', 'e'] = .ok (i + 4) :=
          scanLiteral_iff.mpr ⟨rfl, tail, d1⟩
        have ⟨hle4, d4⟩ := drop_add_of_drop_append hi hdrop
        simp only [List.length_cons, List.length_nil] at hle4 d4
        have ⟨h1, h2, hstop, hfc'⟩ := frameCont_strip_ws hle4 d4 hfc
        simpa [g0, hl] using ih.2 _ frames (.bool true) _ h2 (by omega) rfl hfc' hstop
      | falseLit =>
        have ⟨hlt, g0, d1⟩ := getElem?_of_drop_cons hdrop
        have hl : Impl.scanLiteral cs (i + 1) ['a', 'l', 's', 'e'] = .ok (i + 5) :=
          scanLiteral_iff.mpr ⟨rfl, tail, d1⟩
        have ⟨hle5, d5⟩ := drop_add_of_drop_append hi hdrop
        simp only [List.length_cons, List.length_nil] at hle5 d5
        have ⟨h1, h2, hstop, hfc'⟩ := frameCont_strip_ws hle5 d5 hfc
        simpa [g0, hl] using ih.2 _ frames (.bool false) _ h2 (by omega) rfl hfc' hstop
      | str hstr =>
        have ⟨hlt, g0, hss⟩ := scanString_complete hdrop hstr
        obtain ⟨body, rfl, _⟩ := hstr
        have ⟨hlen, dn⟩ := drop_add_of_drop_append hi hdrop
        have ⟨h1, h2, hstop, hfc'⟩ := frameCont_strip_ws hlen dn hfc
        simpa [g0, hss] using ih.2 _ frames _ _ h2 (by simp at h1 ⊢; omega) rfl hfc' hstop
      | num hnum =>
        have hsn := scanNumber_complete hi hdrop hnum (frameCont_head_not_numCont hfc)
        obtain ⟨sign, neg, ic, id, fc, fd, ec, e, hsign, hic, hfc', hec, rfl, rfl⟩ := hnum
        have ⟨c0, rest0, heq0, hst0⟩ : ∃ c0 rest0,
            (sign ++ ic ++ fc ++ ec) = c0 :: rest0 ∧ (c0 == '-' || Impl.isDigit c0) = true := by
          rcases hsign with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hic with ⟨rfl, rfl⟩ | ⟨d, rs, rfl, h19, _⟩
            · exact ⟨'0', _, rfl, rfl⟩
            · exact ⟨d, _, rfl, by simp [(isDigit_iff d).mpr (isDigit_of_19 h19)]⟩
          · exact ⟨'-', _, rfl, rfl⟩
        have hdrop0 : cs.toList.drop i = c0 :: (rest0 ++ tail) := by
          rw [heq0] at hdrop; exact hdrop
        have ⟨hlt, g0, _⟩ := getElem?_of_drop_cons hdrop0
        have hne : c0 ≠ 'n' ∧ c0 ≠ 't' ∧ c0 ≠ 'f' ∧ c0 ≠ '"' ∧ c0 ≠ '[' ∧ c0 ≠ '{' := by
          simp only [Bool.or_eq_true, beq_iff_eq, isDigit_iff] at hst0
          rcases hst0 with rfl | hd
          · decide
          · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; exact absurd hd (by decide))
        have ⟨hlen, dn⟩ := drop_add_of_drop_append hi hdrop
        have ⟨h1, h2, hstop, hfc2⟩ := frameCont_strip_ws hlen dn hfc
        rw [g0]
        split
        · contradiction
        · next h => exact absurd (Option.some.inj h) hne.1
        · next h => exact absurd (Option.some.inj h) hne.2.1
        · next h => exact absurd (Option.some.inj h) hne.2.2.1
        · next h => exact absurd (Option.some.inj h) hne.2.2.2.1
        · next h => exact absurd (Option.some.inj h) hne.2.2.2.2.1
        · next h => exact absurd (Option.some.inj h) hne.2.2.2.2.2
        · next c' _ _ _ _ _ _ heq =>
          cases Option.some.inj heq
          simp only [hst0, ite_true, hsn]
          have hpos : 0 < (sign ++ ic ++ fc ++ ec).length := by rw [heq0]; simp
          exact ih.2 _ frames _ _ h2 (by omega) rfl hfc2 hstop
      | @arrEmpty ws hws =>
        have hd0' : cs.toList.drop i = '[' :: (ws ++ ']' :: tail) := by simpa [List.append_assoc] using hdrop
        have ⟨hlt, g0, d1⟩ := getElem?_of_drop_cons hd0'
        have hsk := skipWs_eq_add (by omega) d1 hws (fun c r h => by cases (List.cons.inj h).1; decide)
        have ⟨hjle, dj⟩ := drop_add_of_drop_append (by omega) d1
        have ⟨hltj, gc, dj1⟩ := getElem?_of_drop_cons dj
        have ⟨h1, h2, hstop, hfc'⟩ := frameCont_strip_ws (by omega) dj1 hfc
        simpa [g0, hsk, gc] using ih.2 _ frames (.arr #[]) _ h2 (by omega) rfl hfc' hstop
      | @arrNonEmpty ws1 elems ws2 _ hws1 helems hws2 =>
        have hd0' : cs.toList.drop i = '[' :: (ws1 ++ (elems ++ ws2 ++ ']' :: tail)) := by
          simpa [List.append_assoc] using hdrop
        have ⟨hlt, g0, d1⟩ := getElem?_of_drop_cons hd0'
        have hhead : ∀ c r, (elems ++ ws2 ++ ']' :: tail) = c :: r → ¬IsWs c ∧ c ≠ ']' := by
          intro c r h
          cases helems with
          | arrOne hv => exact val_append_head_nonWs_ne_rbracket hv (by simpa [List.append_assoc] using h)
          | arrCons hv _ _ _ => exact val_append_head_nonWs_ne_rbracket hv (by simpa [List.append_assoc] using h)
        have hsk := skipWs_eq_add (by omega) d1 hws1 (fun c r h => (hhead c r h).1)
        have ⟨hjle, dj⟩ := drop_add_of_drop_append (by omega) d1
        have hnotClose : cs[i + 1 + ws1.length]? ≠ some ']' := fun h =>
          (hhead ']' _ (by rw [← dj]; exact (drop_of_getElem?_some h).2)).2 rfl
        simp only [g0, hsk, beq_false_of_ne hnotClose, Bool.false_eq_true, ite_false]
        cases helems with
        | arrOne hv =>
          exact ih.1 _ (.arr #[] :: frames) _ _ _ hjle (by omega)
            (by simpa [List.append_assoc] using dj) hv (.arrClose hws2 hfc)
        | @arrCons _ wsa wsb hrest_l v0 vs0 hv hwsa hwsb hrest =>
          have hfc' : FrameCont frames (.arr ((#[] : Array Json).push v0 ++ vs0.toArray)) tail root := by
            have heqArr : (#[] : Array Json).push v0 ++ vs0.toArray = (v0 :: vs0).toArray :=
              Array.toList_inj.mp (by simp)
            exact heqArr.symm ▸ hfc
          exact ih.1 _ (.arr #[] :: frames) _ _ _ hjle (by omega)
            (by simpa [List.append_assoc] using dj) hv (.arrMore hwsa hwsb hrest hws2 hfc')
      | @objEmpty ws hws =>
        have hd0' : cs.toList.drop i = '{' :: (ws ++ '}' :: tail) := by simpa [List.append_assoc] using hdrop
        have ⟨hlt, g0, d1⟩ := getElem?_of_drop_cons hd0'
        have hsk := skipWs_eq_add (by omega) d1 hws (fun c r h => by cases (List.cons.inj h).1; decide)
        have ⟨hjle, dj⟩ := drop_add_of_drop_append (by omega) d1
        have ⟨hltj, gc, dj1⟩ := getElem?_of_drop_cons dj
        have ⟨h1, h2, hstop, hfc'⟩ := frameCont_strip_ws (by omega) dj1 hfc
        simpa [g0, hsk, gc] using ih.2 _ frames (.obj #[]) _ h2 (by omega) rfl hfc' hstop
      | @objNonEmpty ws1 fields ws2 _ hws1 hfields hws2 =>
        have hd0' : cs.toList.drop i = '{' :: (ws1 ++ (fields ++ ws2 ++ '}' :: tail)) := by
          simpa [List.append_assoc] using hdrop
        have ⟨hlt, g0, d1⟩ := getElem?_of_drop_cons hd0'
        cases hfields with
        | @objOne ks wsa wsb vs key0 val0 hstr hwsa hwsb hv =>
          have hsk := skipWs_eq_add (by omega) d1 hws1 (fun c r h => by
            obtain ⟨b, rfl, _⟩ := hstr; cases (List.cons.inj h).1; decide)
          have ⟨hjle, dj⟩ := drop_add_of_drop_append (by omega) d1
          have dj1 : cs.toList.drop (i + 1 + ws1.length) = ks ++ (wsa ++ ':' :: wsb ++ vs ++ ws2 ++ '}' :: tail) := by
            simpa [List.append_assoc] using dj
          have ⟨_, gq, _⟩ := scanString_complete dj1 hstr
          have dj2 : cs.toList.drop (i + 1 + ws1.length) = ks ++ wsa ++ ':' :: wsb ++ (vs ++ ws2 ++ '}' :: tail) := by
            simpa [List.append_assoc] using dj
          have ⟨hstep, hnle, hsok, hdn⟩ := scanObjectKey_complete dj2 hstr hwsa hwsb
            (fun c r h => (val_append_head_nonWs_ne_rbracket hv (by simpa [List.append_assoc] using h)).1)
          simp [g0, hsk, gq, hsok]
          exact ih.1 _ (.obj #[] key0 :: frames) _ _ _ hnle (by omega)
            (by simpa [List.append_assoc] using hdn) hv (.objClose hws2 hfc)
        | @objCons ks wsa wsb vs wsc wsd rest_l key0 val0 kvs0 hstr hwsa hwsb hv hwsc hwsd hrest =>
          have hsk := skipWs_eq_add (by omega) d1 hws1 (fun c r h => by
            obtain ⟨b, rfl, _⟩ := hstr; cases (List.cons.inj h).1; decide)
          have ⟨hjle, dj⟩ := drop_add_of_drop_append (by omega) d1
          have dj1 : cs.toList.drop (i + 1 + ws1.length) = ks ++ (wsa ++ ':' :: wsb ++ vs ++ wsc ++ ',' :: wsd ++ rest_l ++ ws2 ++ '}' :: tail) := by
            simpa [List.append_assoc] using dj
          have ⟨_, gq, _⟩ := scanString_complete dj1 hstr
          have dj2 : cs.toList.drop (i + 1 + ws1.length) = ks ++ wsa ++ ':' :: wsb ++ (vs ++ wsc ++ ',' :: wsd ++ rest_l ++ ws2 ++ '}' :: tail) := by
            simpa [List.append_assoc] using dj
          have ⟨hstep, hnle, hsok, hdn⟩ := scanObjectKey_complete dj2 hstr hwsa hwsb
            (fun c r h => (val_append_head_nonWs_ne_rbracket hv (by simpa [List.append_assoc] using h)).1)
          simp [g0, hsk, gq, hsok]
          have hfc' : FrameCont frames (.obj ((#[] : Array (String × Json)).push (key0, val0) ++ kvs0.toArray)) tail root := by
            have heqArr : (#[] : Array (String × Json)).push (key0, val0) ++ kvs0.toArray = ((key0, val0) :: kvs0).toArray :=
              Array.toList_inj.mp (by simp)
            exact heqArr.symm ▸ hfc
          exact ih.1 _ (.obj #[] key0 :: frames) _ _ _ hnle (by omega)
            (by simpa [List.append_assoc] using hdn) hv (.objMore hwsc hwsd hrest hws2 hfc')
    · intro i frames v tail hi hf hdrop hfc hnonWs
      dsimp only [Impl.parseLoop]
      cases hfc with
      | done hws =>
        cases tail with
        | nil =>
          have hlen := congrArg List.length hdrop
          simp only [List.length_drop, Array.length_toList, List.length_nil] at hlen
          simp only [show ¬i < cs.size by omega, ite_false]
        | cons w _ => exact absurd (hws w List.mem_cons_self) (hnonWs w (getElem?_of_drop_cons hdrop).2.1)
      | @arrClose items rest' _ _ ws tail' hws hrest =>
        cases ws with
        | nil =>
          have ⟨hlt, g0, d1⟩ := getElem?_of_drop_cons hdrop
          have ⟨h1, h2, hstop, hfc'⟩ := frameCont_strip_ws (by omega) d1 hrest
          simpa [g0] using ih.2 _ rest' (.arr (items.push v)) _ h2 (by omega) rfl hfc' hstop
        | cons w _ => exact absurd (hws w List.mem_cons_self) (hnonWs w (getElem?_of_drop_cons hdrop).2.1)
      | @arrMore items rest' _ _ ws1 ws2 elems ws3 tail' vs' hws1 hws2 helems hws3 hrest =>
        cases ws1 with
        | nil =>
          have hd0' : cs.toList.drop i = ',' :: (ws2 ++ (elems ++ ws3 ++ ']' :: tail')) := by
            simpa [List.append_assoc] using hdrop
          have ⟨hlt, g0, d1⟩ := getElem?_of_drop_cons hd0'
          have hneHead : ∀ c r, (elems ++ ws3 ++ ']' :: tail') = c :: r → ¬IsWs c := by
            intro c r h
            cases helems with
            | arrOne hv => exact (val_append_head_nonWs_ne_rbracket hv (by simpa [List.append_assoc] using h)).1
            | arrCons hv _ _ _ => exact (val_append_head_nonWs_ne_rbracket hv (by simpa [List.append_assoc] using h)).1
          have hsk := skipWs_eq_add (by omega) d1 hws2 hneHead
          have ⟨hjle, dj⟩ := drop_add_of_drop_append (by omega) d1
          simp only [g0, hsk]
          cases helems with
          | arrOne hv =>
            exact ih.1 _ (.arr (items.push v) :: rest') _ _ _ hjle (by omega)
              (by simpa [List.append_assoc] using dj) hv (.arrClose hws3 hrest)
          | @arrCons _ wsa wsb _ v0 vs0 hv hwsa hwsb hr =>
            have hrest' := hrest
            rw [← array_push_append_cons (xs := items.push v) (x := v0) (ys := vs0)] at hrest'
            exact ih.1 _ (.arr (items.push v) :: rest') _ _ _ hjle (by omega)
              (by simpa [List.append_assoc] using dj) hv (.arrMore hwsa hwsb hr hws3 hrest')
        | cons w _ => exact absurd (hws1 w List.mem_cons_self) (hnonWs w (getElem?_of_drop_cons hdrop).2.1)
      | @objClose fields key rest' _ _ ws tail' hws hrest =>
        cases ws with
        | nil =>
          have ⟨hlt, g0, d1⟩ := getElem?_of_drop_cons hdrop
          have ⟨h1, h2, hstop, hfc'⟩ := frameCont_strip_ws (by omega) d1 hrest
          simpa [g0] using ih.2 _ rest' (.obj (fields.push (key, v))) _ h2 (by omega) rfl hfc' hstop
        | cons w _ => exact absurd (hws w List.mem_cons_self) (hnonWs w (getElem?_of_drop_cons hdrop).2.1)
      | @objMore fields key rest' _ _ ws1 ws2 fs ws3 tail' kvs' hws1 hws2 hfields hws3 hrest =>
        cases ws1 with
        | nil =>
          have hd0' : cs.toList.drop i = ',' :: (ws2 ++ (fs ++ ws3 ++ '}' :: tail')) := by
            simpa [List.append_assoc] using hdrop
          have ⟨hlt, g0, d1⟩ := getElem?_of_drop_cons hd0'
          cases hfields with
          | @objOne ks wsa wsb vs key0 val0 hstr hwsa hwsb hv =>
            have hsk := skipWs_eq_add (by omega) d1 hws2 (fun c r h => by
              obtain ⟨b, rfl, _⟩ := hstr; cases (List.cons.inj h).1; decide)
            have ⟨_, dj⟩ := drop_add_of_drop_append (by omega) d1
            have dj2 : cs.toList.drop (i + 1 + ws2.length) = ks ++ wsa ++ ':' :: wsb ++ (vs ++ ws3 ++ '}' :: tail') := by
              simpa [List.append_assoc] using dj
            have ⟨hstep, hnle, hsok, hdn⟩ := scanObjectKey_complete dj2 hstr hwsa hwsb
              (fun c r h => (val_append_head_nonWs_ne_rbracket hv (by simpa [List.append_assoc] using h)).1)
            simp only [g0, hsk, hsok]
            exact ih.1 _ (.obj (fields.push (key, v)) key0 :: rest') _ _ _ hnle (by omega)
              (by simpa [List.append_assoc] using hdn) hv (.objClose hws3 hrest)
          | @objCons ks wsa wsb vs wsc wsd rest_l key0 val0 kvs0 hstr hwsa hwsb hv hwsc hwsd hr =>
            have hsk := skipWs_eq_add (by omega) d1 hws2 (fun c r h => by
              obtain ⟨b, rfl, _⟩ := hstr; cases (List.cons.inj h).1; decide)
            have ⟨_, dj⟩ := drop_add_of_drop_append (by omega) d1
            have dj2 : cs.toList.drop (i + 1 + ws2.length) = ks ++ wsa ++ ':' :: wsb ++ (vs ++ wsc ++ ',' :: wsd ++ rest_l ++ ws3 ++ '}' :: tail') := by
              simpa [List.append_assoc] using dj
            have ⟨hstep, hnle, hsok, hdn⟩ := scanObjectKey_complete dj2 hstr hwsa hwsb
              (fun c r h => (val_append_head_nonWs_ne_rbracket hv (by simpa [List.append_assoc] using h)).1)
            simp only [g0, hsk, hsok]
            have hrest' := hrest
            rw [← array_push_append_cons (xs := fields.push (key, v)) (x := (key0, val0)) (ys := kvs0)] at hrest'
            exact ih.1 _ (.obj (fields.push (key, v)) key0 :: rest') _ _ _ hnle (by omega)
              (by simpa [List.append_assoc] using hdn) hv (.objMore hwsc hwsd hr hws3 hrest')
        | cons w _ => exact absurd (hws1 w List.mem_cons_self) (hnonWs w (getElem?_of_drop_cons hdrop).2.1)

theorem parse_iff_jsonDoc (input : String) (value : Json) :
    parse input = .ok value ↔ JsonDoc input value := by
  unfold parse Impl.parse JsonDoc
  dsimp only
  let cs := input.toList.toArray
  constructor
  · intro h
    have ⟨_, h0le, ⟨ws1, _, hws1, hd0⟩, _⟩ := skipWs_spec cs 0 (Nat.zero_le _)
    obtain ⟨pre, tail, v, hdj, hval, hfc⟩ := (parseLoop_sound cs (cs.size + 1) value).1 _ [] h0le h
    cases hfc with
    | done hws2 =>
      refine ⟨ws1, pre, tail, hws1, hval, hws2, ?_⟩
      have hcs : input.toList = cs.toList.drop 0 := by simp [cs]
      rw [hcs, hd0, hdj, List.append_assoc]
  · rintro ⟨ws1, body, ws2, hws1, hval, hws2, heq⟩
    have hdrop0 : cs.toList.drop 0 = ws1 ++ (body ++ ws2) := by simp [cs, heq, List.append_assoc]
    have hne : body ≠ [] := by
      cases hval with
      | null | trueLit | falseLit | arrEmpty _ | arrNonEmpty _ _ _ | objEmpty _ | objNonEmpty _ _ _ => simp
      | str hs => obtain ⟨_, rfl, _⟩ := hs; simp
      | num hn =>
        obtain ⟨sign, _, ic, _, _, _, _, _, hs, hi, _, _, rfl, _⟩ := hn
        rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rcases hi with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> simp
        · simp
    have hsk := skipWs_eq_add (Nat.zero_le _) hdrop0 hws1 (fun c r h => by
      cases hb : body with
      | nil => exact absurd hb hne
      | cons ch chs =>
        rw [hb] at h
        have hch := (List.cons.inj h).1
        exact (val_head_nonWs_ne_rbracket hval c chs (hch ▸ hb)).1)
    have ⟨hjle, hdj⟩ := drop_add_of_drop_append (Nat.zero_le _) hdrop0
    rw [hsk]
    exact (parseLoop_complete cs (cs.size + 1) value).1 _ [] body ws2 value hjle (by omega)
      hdj hval (.done hws2)

private theorem digitChar_spec {d : Nat} (hd : d < 10) :
    IsDigit (Impl.digitChar d) ∧ (Impl.digitChar d).toNat - 0x30 = d := by
  have htn := toNat_ofNat_valid (n := 0x30 + d) (by simp only [Nat.isValidChar]; omega)
  exact ⟨⟨UInt32.le_iff_toNat_le.mpr (by change 0x30 ≤ (Impl.digitChar d).toNat; rw [Impl.digitChar, htn]; omega),
          UInt32.le_iff_toNat_le.mpr (by change (Impl.digitChar d).toNat ≤ 0x39; rw [Impl.digitChar, htn]; omega)⟩,
         by rw [Impl.digitChar, htn]; omega⟩

private theorem digitChar_19 {d : Nat} (h1 : 1 ≤ d) (h2 : d < 10) :
    IsDigit19 (Impl.digitChar d) := by
  have htn := toNat_ofNat_valid (n := 0x30 + d) (by simp only [Nat.isValidChar]; omega)
  exact ⟨UInt32.le_iff_toNat_le.mpr (by change 0x31 ≤ (Impl.digitChar d).toNat; rw [Impl.digitChar, htn]; omega),
         UInt32.le_iff_toNat_le.mpr (by change (Impl.digitChar d).toNat ≤ 0x39; rw [Impl.digitChar, htn]; omega)⟩

private theorem hexLowerChar_spec {d : Nat} (hd : d < 16) :
    HexVal (Impl.hexLowerChar d) d := by
  unfold Impl.hexLowerChar HexVal
  by_cases h10 : d < 10
  · simp only [h10, ite_true]
    have htn : (Char.ofNat (0x30 + d)).val.toNat = 0x30 + d :=
      toNat_ofNat_valid (n := 0x30 + d) (by simp only [Nat.isValidChar]; omega)
    exact Or.inl ⟨UInt32.le_iff_toNat_le.mpr (by rw [htn]; exact Nat.le_add_right 0x30 d),
                  UInt32.le_iff_toNat_le.mpr (by rw [htn]; exact Nat.le_of_lt_succ (by omega : 0x30 + d < 0x39 + 1)),
                  by change d = (Char.ofNat (0x30 + d)).val.toNat - 0x30; omega⟩
  · simp only [h10, ite_false]
    have htn : (Char.ofNat (0x61 + (d - 10))).val.toNat = 0x61 + (d - 10) :=
      toNat_ofNat_valid (n := 0x61 + (d - 10)) (by simp only [Nat.isValidChar]; omega)
    exact Or.inr (Or.inl ⟨UInt32.le_iff_toNat_le.mpr (by rw [htn]; exact Nat.le_add_right 0x61 (d - 10)),
                          UInt32.le_iff_toNat_le.mpr (by rw [htn]; exact Nat.le_trans (Nat.add_le_add_left (by omega : d - 10 ≤ 5) 0x61) (by decide)),
                          by change d = (Char.ofNat (0x61 + (d - 10))).val.toNat - 0x61 + 10; omega⟩)

private theorem natDigitsGo_append (n : Nat) :
    ∀ acc, Impl.natDigitsGo n acc = Impl.natDigitsGo n [] ++ acc := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc
    cases n with
    | zero => simp [Impl.natDigitsGo]
    | succ k =>
      rw [Impl.natDigitsGo.eq_def (k + 1) acc, Impl.natDigitsGo.eq_def (k + 1) []]
      simp only [Nat.succ_ne_zero, dite_false]
      rw [ih ((k + 1) / 10) (by omega) [Impl.digitChar ((k + 1) % 10)],
        ih ((k + 1) / 10) (by omega) (Impl.digitChar ((k + 1) % 10) :: acc)]
      simp

private theorem natDigitsGo_spec (n : Nat) :
    0 < n → ∃ d rest, Impl.natDigitsGo n [] = d :: rest ∧
      IsDigit19 d ∧ (∀ c ∈ rest, IsDigit c) ∧ digitsVal 0 (d :: rest) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos
    rw [Impl.natDigitsGo.eq_def]
    simp only [show n ≠ 0 by omega, dite_false]
    have ⟨hdig, hval⟩ := digitChar_spec (Nat.mod_lt n (by omega))
    by_cases hq : n / 10 = 0
    · rw [hq, Impl.natDigitsGo.eq_def]
      exact ⟨Impl.digitChar (n % 10), [], rfl, digitChar_19 (by omega) (by omega),
        (fun _ h => nomatch h), by simp only [digitsVal, List.foldl_cons, List.foldl_nil, hval]; omega⟩
    · rw [natDigitsGo_append]
      obtain ⟨d, rest, heq, h19, hall, hdv⟩ := ih (n / 10) (by omega) (by omega)
      rw [heq]
      refine ⟨d, rest ++ [Impl.digitChar (n % 10)], rfl, h19, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with hm | hm
        · exact hall c hm
        · cases List.mem_singleton.mp hm; exact hdig
      · rw [show d :: (rest ++ [Impl.digitChar (n % 10)]) = (d :: rest) ++ [Impl.digitChar (n % 10)] from rfl,
          digitsVal_append, hdv]
        simp only [digitsVal, List.foldl_cons, List.foldl_nil, hval]
        omega

private theorem appendInt_spec (acc : String) (x : Int) :
    ∃ sign neg ic,
      (Impl.appendInt acc x).toList = acc.toList ++ sign ++ ic ∧
      ((sign = [] ∧ neg = false) ∨ (sign = ['-'] ∧ neg = true)) ∧
      JsonInt ic ic ∧
      x = if neg then -(Int.ofNat (digitsVal 0 ic)) else Int.ofNat (digitsVal 0 ic) := by
  cases x with
  | ofNat n =>
    cases n with
    | zero =>
      exact ⟨[], false, ['0'], by simp [Impl.appendInt, Impl.appendNat],
        Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, rfl⟩
    | succ k =>
      obtain ⟨d, rest, heq, h19, hall, hdv⟩ := natDigitsGo_spec (k + 1) (Nat.succ_pos k)
      exact ⟨[], false, d :: rest, by simp [Impl.appendInt, Impl.appendNat, heq],
        Or.inl ⟨rfl, rfl⟩, Or.inr ⟨d, rest, rfl, h19, hall, rfl⟩, by simp [hdv]⟩
  | negSucc k =>
    obtain ⟨d, rest, heq, h19, hall, hdv⟩ := natDigitsGo_spec (k + 1) (Nat.succ_pos k)
    exact ⟨['-'], true, d :: rest, by simp [Impl.appendInt, Impl.appendNat, heq],
      Or.inr ⟨rfl, rfl⟩, Or.inr ⟨d, rest, rfl, h19, hall, rfl⟩, by simp [hdv]; omega⟩

private theorem appendNumber_spec (acc : String) (num : JsonNumber) :
    ∃ tok, (Impl.appendNumber acc num).toList = acc.toList ++ tok ∧ JsonNum tok num := by
  unfold Impl.appendNumber
  obtain ⟨sign, neg, ic, hmi, hsign, hic, hm⟩ := appendInt_spec acc num.mantissa
  by_cases he : num.exponent = 0
  · refine ⟨sign ++ ic, by simpa [he, List.append_assoc] using hmi,
      sign, neg, ic, ic, [], [], [], 0, hsign, hic, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩,
      by simp, ?_⟩
    cases num; simp only at hm he; simp [hm, he]
  · obtain ⟨esign, eneg, eic, hei, hesign, heic, hev⟩ :=
      appendInt_spec ((Impl.appendInt acc num.mantissa).push 'e') num.exponent
    obtain ⟨d, rest, rfl, hdDig, hall⟩ : ∃ d rest, eic = d :: rest ∧ IsDigit d ∧ ∀ c ∈ rest, IsDigit c := by
      rcases heic with ⟨rfl, _⟩ | ⟨d, rest, rfl, h19, hall, _⟩
      · exact ⟨'0', [], rfl, by decide, fun _ h => nomatch h⟩
      · exact ⟨d, rest, rfl, isDigit_of_19 h19, hall⟩
    have hesign' : (esign = [] ∧ eneg = false) ∨ (esign = ['+'] ∧ eneg = false) ∨ (esign = ['-'] ∧ eneg = true) :=
      hesign.elim Or.inl (Or.inr ∘ Or.inr)
    refine ⟨sign ++ ic ++ ('e' :: esign ++ d :: rest), ?_,
      sign, neg, ic, ic, [], [], 'e' :: esign ++ d :: rest, num.exponent,
      hsign, hic, Or.inl ⟨rfl, rfl⟩,
      Or.inr ⟨'e', esign, eneg, d, rest, Or.inl rfl, hesign', rfl, hdDig, hall, hev⟩,
      by simp [List.append_assoc], ?_⟩
    · simp only [beq_false_of_ne he, Bool.false_eq_true, ite_false, hei, String.toList_push, hmi]
      simp [List.append_assoc]
    · cases num; simp only at hm; simp [hm]

private theorem appendEscapedChar_spec (acc : String) (c : Char) :
    ∃ tok, (Impl.appendEscapedChar acc c).toList = acc.toList ++ tok ∧ JsonChar tok c := by
  unfold Impl.appendEscapedChar
  dsimp only
  by_cases hq : c = '"'
  · subst hq; exact ⟨['\\', '"'], by simp, .quote⟩
  by_cases hb : c = '\\'
  · subst hb; exact ⟨['\\', '\\'], by simp, .backslash⟩
  by_cases h08 : c.toNat = 0x08
  · have hc : c = Char.ofNat 0x08 := char_of_toNat h08
    subst hc; exact ⟨['\\', 'b'], by simp, .backspace⟩
  by_cases h0c : c.toNat = 0x0C
  · have hc : c = Char.ofNat 0x0C := char_of_toNat h0c
    subst hc; exact ⟨['\\', 'f'], by simp, .formfeed⟩
  by_cases h0a : c.toNat = 0x0A
  · have hc : c = Char.ofNat 0x0A := char_of_toNat h0a
    subst hc; exact ⟨['\\', 'n'], by simp, .linefeed⟩
  by_cases h0d : c.toNat = 0x0D
  · have hc : c = Char.ofNat 0x0D := char_of_toNat h0d
    subst hc; exact ⟨['\\', 'r'], by simp, .carriage⟩
  by_cases h09 : c.toNat = 0x09
  · have hc : c = Char.ofNat 0x09 := char_of_toNat h09
    subst hc; exact ⟨['\\', 't'], by simp, .tab⟩
  simp only [beq_false_of_ne hq, beq_false_of_ne hb, beq_false_of_ne h08, beq_false_of_ne h0c,
    beq_false_of_ne h0a, beq_false_of_ne h0d, beq_false_of_ne h09, Bool.false_eq_true, ite_false]
  by_cases hlt : c.toNat < 0x20
  · simp only [hlt, ite_true]
    have hv : Nat.isValidChar c.toNat := c.valid
    have hh : Hex4 ['0', '0', Impl.hexLowerChar (c.toNat / 16), Impl.hexLowerChar (c.toNat % 16)] c.toNat :=
      ⟨'0', '0', Impl.hexLowerChar (c.toNat / 16), Impl.hexLowerChar (c.toNat % 16),
        0, 0, c.toNat / 16, c.toNat % 16, rfl,
        Or.inl (by decide), Or.inl (by decide),
        hexLowerChar_spec (by omega), hexLowerChar_spec (by omega), by omega⟩
    have hc : Char.ofNatAux c.toNat hv = c := by cases c; rfl
    exact ⟨['\\', 'u', '0', '0', Impl.hexLowerChar (c.toNat / 16), Impl.hexLowerChar (c.toNat % 16)],
      by simp [List.append_assoc], hc ▸ .bmp _ _ hv hh⟩
  · simp only [hlt, ite_false]
    exact ⟨[c], by simp, .unescaped c (Nat.le_of_not_lt hlt) hq hb⟩

private theorem appendEscapedGo_spec (cs : Array Char) (i fuel : Nat) (acc : String)
    (hi : i ≤ cs.size) (hf : cs.size - i = fuel) :
    ∃ body, (Impl.appendEscapedGo cs i acc fuel).toList = acc.toList ++ body ∧
      JsonChars body (cs.toList.drop i) := by
  induction fuel generalizing i acc with
  | zero =>
    have heq : i = cs.size := by omega
    subst heq
    exact ⟨[], by simp [Impl.appendEscapedGo], by rw [List.drop_eq_nil_of_le (by simp)]; exact .nil⟩
  | succ f ih =>
    have hlt : i < cs.size := by omega
    have hg : cs[i]? = some cs[i] := Array.getElem?_eq_getElem hlt
    have ⟨tok, htok, hjc⟩ := appendEscapedChar_spec acc cs[i]
    have ⟨body, hbody, hjcs⟩ := ih (i + 1) (Impl.appendEscapedChar acc cs[i]) (by omega) (by omega)
    exact ⟨tok ++ body, by simp only [Impl.appendEscapedGo, hg, hbody, htok, List.append_assoc],
      by rw [List.drop_eq_getElem_cons (by simpa using hlt)]; exact .cons hjc hjcs⟩

private theorem appendString_spec (acc : String) (s : String) :
    ∃ tok, (Impl.appendString acc s).toList = acc.toList ++ tok ∧ JsonStr tok s := by
  unfold Impl.appendString
  dsimp only
  let cs := s.toList.toArray
  have ⟨body, hbody, hjcs⟩ := appendEscapedGo_spec cs 0 cs.size (acc.push '"') (Nat.zero_le _) (by simp)
  exact ⟨'"' :: body ++ ['"'], by rw [String.toList_push, hbody, String.toList_push]; simp [List.append_assoc],
    body, rfl, by simpa [cs] using hjcs⟩

private theorem push_as_append (a : String) (c : Char) : a.push c = a ++ "".push c :=
  String.toList_inj.mp (by simp)

private theorem appendInt_append (acc : String) (x : Int) :
    Impl.appendInt acc x = acc ++ Impl.appendInt "" x := by
  apply String.toList_inj.mp
  cases x with
  | ofNat n => cases n <;> simp [Impl.appendInt, Impl.appendNat]
  | negSucc n => simp [Impl.appendInt, Impl.appendNat]

private theorem appendNumber_append (acc : String) (num : JsonNumber) :
    Impl.appendNumber acc num = acc ++ Impl.appendNumber "" num := by
  apply String.toList_inj.mp
  unfold Impl.appendNumber
  by_cases h : num.exponent = 0
  · simp [h, appendInt_append acc num.mantissa]
  · simp only [beq_false_of_ne h, Bool.false_eq_true, ite_false]
    rw [appendInt_append ((Impl.appendInt acc num.mantissa).push 'e') num.exponent,
      appendInt_append ((Impl.appendInt "" num.mantissa).push 'e') num.exponent,
      appendInt_append acc num.mantissa]
    simp [List.append_assoc]

private theorem appendEscapedChar_append (acc : String) (c : Char) :
    Impl.appendEscapedChar acc c = acc ++ Impl.appendEscapedChar "" c := by
  apply String.toList_inj.mp
  unfold Impl.appendEscapedChar
  dsimp only
  repeat (first | split | simp [List.append_assoc])

private theorem appendString_append (acc s : String) :
    Impl.appendString acc s = acc ++ Impl.appendString "" s := by
  have hesc : ∀ (cs : Array Char) i fuel a,
      Impl.appendEscapedGo cs i a fuel = a ++ Impl.appendEscapedGo cs i "" fuel := by
    intro cs i fuel
    induction fuel generalizing i with
    | zero => intro a; simp [Impl.appendEscapedGo]
    | succ f ihe =>
      intro a
      simp only [Impl.appendEscapedGo]
      cases cs[i]? with
      | none => simp
      | some c =>
        dsimp only
        rw [appendEscapedChar_append a c, ihe (i + 1),
          ihe (i + 1) (Impl.appendEscapedChar "" c), String.append_assoc]
  unfold Impl.appendString
  dsimp only
  rw [hesc, hesc _ 0 _ ("".push '"')]
  apply String.toList_inj.mp
  simp [List.append_assoc]

private def jsonWeight : Json → Nat
  | .arr items => 1 + goArr items.toList
  | .obj fields => 1 + goObj fields.toList
  | _ => 1
where
  goArr : List Json → Nat
    | [] => 1
    | x :: xs => jsonWeight x + 1 + goArr xs
  goObj : List (String × Json) → Nat
    | [] => 1
    | kv :: xs => jsonWeight kv.2 + 1 + goObj xs

private def taskWeight : Impl.RenderTask → Nat
  | .val v => jsonWeight v
  | .arrRest items idx => jsonWeight.goArr (items.toList.drop idx)
  | .objRest fields idx => jsonWeight.goObj (fields.toList.drop idx)

private def tasksWeight : List Impl.RenderTask → Nat
  | [] => 0
  | t :: ts => taskWeight t + tasksWeight ts

private theorem taskWeight_pos (t : Impl.RenderTask) : 0 < taskWeight t := by
  cases t with
  | val v => cases v <;> simp only [taskWeight, jsonWeight] <;> omega
  | arrRest items idx =>
    dsimp only [taskWeight]
    cases items.toList.drop idx <;> simp only [jsonWeight.goArr] <;> omega
  | objRest fields idx =>
    dsimp only [taskWeight]
    cases fields.toList.drop idx <;> simp only [jsonWeight.goObj] <;> omega

private theorem renderGo_append (n : Nat) :
    ∀ tasks acc, tasksWeight tasks ≤ n →
      Impl.renderGo tasks acc = acc ++ Impl.renderGo tasks "" := by
  induction n with
  | zero =>
    intro tasks acc hw
    cases tasks with
    | nil => simp [Impl.renderGo]
    | cons t _ => have := taskWeight_pos t; simp [tasksWeight] at hw; omega
  | succ k ih =>
    intro tasks acc hw
    rw [Impl.renderGo.eq_def tasks acc, Impl.renderGo.eq_def tasks ""]
    cases tasks with
    | nil => simp
    | cons t ts =>
      dsimp only
      cases t with
      | val v =>
        cases v with
        | null =>
          dsimp only
          have hlt : tasksWeight ts ≤ k := by simp [tasksWeight, taskWeight, jsonWeight] at hw; omega
          rw [ih ts (acc ++ "null") hlt, ih ts ("" ++ "null") hlt, String.append_assoc]
          simp
        | bool b =>
          cases b <;> {
            dsimp only
            have hlt : tasksWeight ts ≤ k := by simp [tasksWeight, taskWeight, jsonWeight] at hw; omega
            rw [ih ts _ hlt, ih ts ("" ++ _) hlt, String.append_assoc]
            simp
          }
        | num num =>
          dsimp only
          have hlt : tasksWeight ts ≤ k := by simp [tasksWeight, taskWeight, jsonWeight] at hw; omega
          rw [appendNumber_append acc num, ih ts _ hlt, ih ts (Impl.appendNumber "" num) hlt, String.append_assoc]
        | str s =>
          dsimp only
          have hlt : tasksWeight ts ≤ k := by simp [tasksWeight, taskWeight, jsonWeight] at hw; omega
          rw [appendString_append acc s, ih ts _ hlt, ih ts (Impl.appendString "" s) hlt, String.append_assoc]
        | arr items =>
          dsimp only
          have hlt : tasksWeight (.arrRest items 0 :: ts) ≤ k := by
            simp only [tasksWeight, taskWeight, jsonWeight, List.drop_zero] at hw ⊢; omega
          rw [ih _ (acc.push '[') hlt, ih _ ("".push '[') hlt, push_as_append acc '[', String.append_assoc]
        | obj fields =>
          dsimp only
          have hlt : tasksWeight (.objRest fields 0 :: ts) ≤ k := by
            simp only [tasksWeight, taskWeight, jsonWeight, List.drop_zero] at hw ⊢; omega
          rw [ih _ (acc.push '{') hlt, ih _ ("".push '{') hlt, push_as_append acc '{', String.append_assoc]
      | arrRest items idx =>
        by_cases hi : idx < items.size
        · have hdrop : jsonWeight.goArr (items.toList.drop idx) =
              jsonWeight items[idx] + 1 + jsonWeight.goArr (items.toList.drop (idx + 1)) := by
            rw [List.drop_eq_getElem_cons (by simpa using hi), jsonWeight.goArr]; rfl
          have hlt : tasksWeight (.val items[idx] :: .arrRest items (idx + 1) :: ts) ≤ k := by
            simp only [tasksWeight, taskWeight, hdrop] at hw ⊢; omega
          simp only [hi, dite_true]
          rw [ih _ _ hlt, ih _ (if (idx == 0) = true then "" else "".push ',') hlt]
          by_cases hz : idx = 0
          · simp [hz]
          · simp only [beq_false_of_ne hz, Bool.false_eq_true, ite_false]
            rw [push_as_append acc ',', String.append_assoc]
        · have hpos := taskWeight_pos (.arrRest items idx)
          have hlt : tasksWeight ts ≤ k := by simp only [tasksWeight] at hw; omega
          simp only [hi, dite_false]
          rw [ih _ (acc.push ']') hlt, ih _ ("".push ']') hlt, push_as_append acc ']', String.append_assoc]
      | objRest fields idx =>
        by_cases hi : idx < fields.size
        · have hdrop : jsonWeight.goObj (fields.toList.drop idx) =
              jsonWeight fields[idx].2 + 1 + jsonWeight.goObj (fields.toList.drop (idx + 1)) := by
            rw [List.drop_eq_getElem_cons (by simpa using hi), jsonWeight.goObj]; rfl
          have hlt : tasksWeight (.val fields[idx].2 :: .objRest fields (idx + 1) :: ts) ≤ k := by
            simp only [tasksWeight, taskWeight, hdrop] at hw ⊢; omega
          simp only [hi, dite_true]
          rw [ih _ _ hlt, ih _ ((Impl.appendString (if (idx == 0) = true then "" else "".push ',') fields[idx].1).push ':') hlt]
          apply String.toList_inj.mp
          by_cases hz : idx = 0
          · subst hz
            simp only [beq_self_eq_true, ite_true]
            rw [appendString_append acc fields[0].1]
            simp [List.append_assoc]
          · simp only [beq_false_of_ne hz, Bool.false_eq_true, ite_false]
            rw [appendString_append (acc.push ','), appendString_append ("".push ',')]
            simp [List.append_assoc]
        · have hpos := taskWeight_pos (.objRest fields idx)
          have hlt : tasksWeight ts ≤ k := by simp only [tasksWeight] at hw; omega
          simp only [hi, dite_false]
          rw [ih _ (acc.push '}') hlt, ih _ ("".push '}') hlt, push_as_append acc '}', String.append_assoc]

private theorem renderGo_cons_aux (n : Nat) :
    ∀ t ts, taskWeight t ≤ n →
      Impl.renderGo (t :: ts) "" = Impl.renderGo [t] "" ++ Impl.renderGo ts "" := by
  induction n with
  | zero => intro t _ hw; have := taskWeight_pos t; omega
  | succ k ih =>
    intro t ts hw
    rw [Impl.renderGo.eq_def (t :: ts) "", Impl.renderGo.eq_def [t] ""]
    cases t with
    | val v =>
      cases v with
      | bool b =>
        cases b <;> {
          dsimp only
          rw [renderGo_append _ ts _ (Nat.le_refl _), renderGo_append _ [] _ (Nat.le_refl _)]
          simp [Impl.renderGo]
        }
      | null | num _ | str _ =>
        dsimp only
        rw [renderGo_append _ ts _ (Nat.le_refl _), renderGo_append _ [] _ (Nat.le_refl _)]
        simp [Impl.renderGo]
      | arr items =>
        dsimp only
        have hlt : taskWeight (.arrRest items 0) ≤ k := by
          simp only [taskWeight, jsonWeight, List.drop_zero] at hw ⊢; omega
        rw [renderGo_append _ (_ :: ts) _ (Nat.le_refl _), renderGo_append _ [_] _ (Nat.le_refl _),
          ih _ ts hlt, String.append_assoc]
      | obj fields =>
        dsimp only
        have hlt : taskWeight (.objRest fields 0) ≤ k := by
          simp only [taskWeight, jsonWeight, List.drop_zero] at hw ⊢; omega
        rw [renderGo_append _ (_ :: ts) _ (Nat.le_refl _), renderGo_append _ [_] _ (Nat.le_refl _),
          ih _ ts hlt, String.append_assoc]
    | arrRest items idx =>
      by_cases hi : idx < items.size
      · have hdrop : jsonWeight.goArr (items.toList.drop idx) =
            jsonWeight items[idx] + 1 + jsonWeight.goArr (items.toList.drop (idx + 1)) := by
          rw [List.drop_eq_getElem_cons (by simpa using hi), jsonWeight.goArr]; rfl
        have hlt1 : taskWeight (.val items[idx]) ≤ k := by
          simp only [taskWeight, hdrop] at hw ⊢; omega
        have hlt2 : taskWeight (.arrRest items (idx + 1)) ≤ k := by
          simp only [taskWeight, hdrop] at hw ⊢; omega
        simp only [hi, dite_true]
        rw [renderGo_append _ (_ :: _ :: ts) _ (Nat.le_refl _),
          renderGo_append _ [_, _] _ (Nat.le_refl _),
          ih _ (_ :: ts) hlt1, ih _ [_] hlt1, ih _ ts hlt2, String.append_assoc, String.append_assoc]
      · simp only [hi, dite_false]
        rw [renderGo_append _ ts _ (Nat.le_refl _), renderGo_append _ [] _ (Nat.le_refl _)]
        simp [Impl.renderGo]
    | objRest fields idx =>
      by_cases hi : idx < fields.size
      · have hdrop : jsonWeight.goObj (fields.toList.drop idx) =
            jsonWeight fields[idx].2 + 1 + jsonWeight.goObj (fields.toList.drop (idx + 1)) := by
          rw [List.drop_eq_getElem_cons (by simpa using hi), jsonWeight.goObj]; rfl
        have hlt1 : taskWeight (.val fields[idx].2) ≤ k := by
          simp only [taskWeight, hdrop] at hw ⊢; omega
        have hlt2 : taskWeight (.objRest fields (idx + 1)) ≤ k := by
          simp only [taskWeight, hdrop] at hw ⊢; omega
        simp only [hi, dite_true]
        rw [renderGo_append _ (_ :: _ :: ts) _ (Nat.le_refl _),
          renderGo_append _ [_, _] _ (Nat.le_refl _),
          ih _ (_ :: ts) hlt1, ih _ [_] hlt1, ih _ ts hlt2, String.append_assoc, String.append_assoc]
      · simp only [hi, dite_false]
        rw [renderGo_append _ ts _ (Nat.le_refl _), renderGo_append _ [] _ (Nat.le_refl _)]
        simp [Impl.renderGo]

private theorem renderTask_valid (n : Nat) :
    ∀ t, taskWeight t ≤ n →
      match t with
      | .val v => JsonSyntax .val (Impl.renderGo [.val v] "").toList v
      | .arrRest items idx =>
        match items.toList.drop idx with
        | [] => (Impl.renderGo [.arrRest items idx] "").toList = [']']
        | vs => ∃ elems, JsonSyntax .arrElems elems vs ∧
            (Impl.renderGo [.arrRest items idx] "").toList =
              (if idx = 0 then elems else ',' :: elems) ++ [']']
      | .objRest fields idx =>
        match fields.toList.drop idx with
        | [] => (Impl.renderGo [.objRest fields idx] "").toList = ['}']
        | kvs => ∃ fs, JsonSyntax .objFields fs kvs ∧
            (Impl.renderGo [.objRest fields idx] "").toList =
              (if idx = 0 then fs else ',' :: fs) ++ ['}'] := by
  induction n with
  | zero => intro t hw; have := taskWeight_pos t; omega
  | succ k ih =>
    intro t hw
    cases t with
    | val v =>
      dsimp only
      rw [Impl.renderGo.eq_def]
      dsimp only
      cases v with
      | null => simpa [Impl.renderGo] using JsonSyntax.null
      | bool b =>
        cases b
        · simpa [Impl.renderGo] using JsonSyntax.falseLit
        · simpa [Impl.renderGo] using JsonSyntax.trueLit
      | num num =>
        obtain ⟨tok, htok, hnum⟩ := appendNumber_spec "" num
        simpa [Impl.renderGo, htok] using JsonSyntax.num hnum
      | str s =>
        obtain ⟨tok, htok, hstr⟩ := appendString_spec "" s
        simpa [Impl.renderGo, htok] using JsonSyntax.str hstr
      | arr items =>
        dsimp only
        have hlt : taskWeight (.arrRest items 0) ≤ k := by
          simp only [taskWeight, jsonWeight, List.drop_zero] at hw ⊢; omega
        have hsub := ih (.arrRest items 0) hlt
        dsimp only at hsub
        rw [renderGo_append _ _ _ (Nat.le_refl _)]
        simp only [List.drop_zero] at hsub
        cases hli : items.toList with
        | nil =>
          rw [hli] at hsub
          have he : items = #[] := Array.toList_inj.mp hli
          subst he
          simpa [hsub] using JsonSyntax.arrEmpty allWs_nil
        | cons x xs =>
          rw [hli] at hsub
          obtain ⟨elems, helems, hstr⟩ := hsub
          have he : items = (x :: xs).toArray := Array.toList_inj.mp hli
          simp only [ite_true] at hstr
          rw [String.toList_append, String.toList_push, hstr, he]
          simpa [List.append_assoc] using JsonSyntax.arrNonEmpty allWs_nil helems allWs_nil
      | obj fields =>
        dsimp only
        have hlt : taskWeight (.objRest fields 0) ≤ k := by
          simp only [taskWeight, jsonWeight, List.drop_zero] at hw ⊢; omega
        have hsub := ih (.objRest fields 0) hlt
        dsimp only at hsub
        rw [renderGo_append _ _ _ (Nat.le_refl _)]
        simp only [List.drop_zero] at hsub
        cases hli : fields.toList with
        | nil =>
          rw [hli] at hsub
          have he : fields = #[] := Array.toList_inj.mp hli
          subst he
          simpa [hsub] using JsonSyntax.objEmpty allWs_nil
        | cons x xs =>
          rw [hli] at hsub
          obtain ⟨fs, hfs, hstr⟩ := hsub
          have he : fields = (x :: xs).toArray := Array.toList_inj.mp hli
          simp only [ite_true] at hstr
          rw [String.toList_append, String.toList_push, hstr, he]
          simpa [List.append_assoc] using JsonSyntax.objNonEmpty allWs_nil hfs allWs_nil
    | arrRest items idx =>
      by_cases hi : idx < items.size
      · have hdCons : items.toList.drop idx = items[idx] :: items.toList.drop (idx + 1) :=
          List.drop_eq_getElem_cons (by simpa using hi)
        have hdrop : jsonWeight.goArr (items.toList.drop idx) =
            jsonWeight items[idx] + 1 + jsonWeight.goArr (items.toList.drop (idx + 1)) := by
          rw [hdCons, jsonWeight.goArr]
        have hv := ih (.val items[idx]) (by simp only [taskWeight, hdrop] at hw ⊢; omega)
        have hr := ih (.arrRest items (idx + 1)) (by simp only [taskWeight, hdrop] at hw ⊢; omega)
        dsimp only at hv hr
        have hstep : (Impl.renderGo [.arrRest items idx] "").toList =
            (if idx = 0 then [] else [',']) ++
              (Impl.renderGo [.val items[idx]] "").toList ++
              (Impl.renderGo [.arrRest items (idx + 1)] "").toList := by
          rw [Impl.renderGo.eq_def]
          dsimp only
          simp only [hi, dite_true]
          rw [renderGo_append _ _ _ (Nat.le_refl _), renderGo_cons_aux _ _ _ (Nat.le_refl _)]
          by_cases hz : idx = 0 <;> simp [hz]
        dsimp only
        rw [hdCons]
        cases hrest : items.toList.drop (idx + 1) with
        | nil =>
          rw [hrest] at hr
          refine ⟨(Impl.renderGo [.val items[idx]] "").toList, .arrOne hv, ?_⟩
          rw [hstep, hr]
          by_cases hz : idx = 0 <;> simp [hz]
        | cons y ys =>
          rw [hrest] at hr
          obtain ⟨elems, helems, hstr⟩ := hr
          simp only [Nat.succ_ne_zero, ite_false] at hstr
          refine ⟨(Impl.renderGo [.val items[idx]] "").toList ++ ',' :: elems,
            by simpa using JsonSyntax.arrCons hv allWs_nil allWs_nil helems, ?_⟩
          rw [hstep, hstr]
          by_cases hz : idx = 0 <;> simp [hz, List.append_assoc]
      · have hnil : items.toList.drop idx = [] := List.drop_eq_nil_of_le (by simp; omega)
        dsimp only
        rw [hnil, Impl.renderGo.eq_def]
        dsimp only
        simp [hi, Impl.renderGo]
    | objRest fields idx =>
      by_cases hi : idx < fields.size
      · have hdCons : fields.toList.drop idx = fields[idx] :: fields.toList.drop (idx + 1) :=
          List.drop_eq_getElem_cons (by simpa using hi)
        have hdrop : jsonWeight.goObj (fields.toList.drop idx) =
            jsonWeight fields[idx].2 + 1 + jsonWeight.goObj (fields.toList.drop (idx + 1)) := by
          rw [hdCons, jsonWeight.goObj]
        have hv := ih (.val fields[idx].2) (by simp only [taskWeight, hdrop] at hw ⊢; omega)
        have hr := ih (.objRest fields (idx + 1)) (by simp only [taskWeight, hdrop] at hw ⊢; omega)
        dsimp only at hv hr
        obtain ⟨ks, hks, hstrK⟩ := appendString_spec (if (idx == 0) = true then "" else "".push ',') fields[idx].1
        have hstep : (Impl.renderGo [.objRest fields idx] "").toList =
            (if idx = 0 then [] else [',']) ++ ks ++ [':'] ++
              (Impl.renderGo [.val fields[idx].2] "").toList ++
              (Impl.renderGo [.objRest fields (idx + 1)] "").toList := by
          rw [Impl.renderGo.eq_def]
          dsimp only
          simp only [hi, dite_true]
          rw [renderGo_append _ _ _ (Nat.le_refl _), renderGo_cons_aux _ _ _ (Nat.le_refl _)]
          simp only [String.toList_append, String.toList_push, hks]
          by_cases hz : idx = 0 <;> simp [hz, List.append_assoc]
        dsimp only
        rw [hdCons]
        cases hrest : fields.toList.drop (idx + 1) with
        | nil =>
          rw [hrest] at hr
          refine ⟨ks ++ ':' :: (Impl.renderGo [.val fields[idx].2] "").toList,
            by simpa using JsonSyntax.objOne hstrK allWs_nil allWs_nil hv, ?_⟩
          rw [hstep, hr]
          by_cases hz : idx = 0 <;> simp [hz, List.append_assoc]
        | cons y ys =>
          rw [hrest] at hr
          obtain ⟨fs, hfs, hstr⟩ := hr
          simp only [Nat.succ_ne_zero, ite_false] at hstr
          refine ⟨ks ++ ':' :: (Impl.renderGo [.val fields[idx].2] "").toList ++ ',' :: fs,
            by simpa [List.append_assoc] using JsonSyntax.objCons hstrK allWs_nil allWs_nil hv allWs_nil allWs_nil hfs, ?_⟩
          rw [hstep, hstr]
          by_cases hz : idx = 0 <;> simp [hz, List.append_assoc]
      · have hnil : fields.toList.drop idx = [] := List.drop_eq_nil_of_le (by simp; omega)
        dsimp only
        rw [hnil, Impl.renderGo.eq_def]
        dsimp only
        simp [hi, Impl.renderGo]

theorem parse_render_ws (ws1 ws2 : String) (v : Json)
    (h1 : ∀ c ∈ ws1.toList, c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r')
    (h2 : ∀ c ∈ ws2.toList, c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r') :
    parse (ws1 ++ render v ++ ws2) = .ok v :=
  (parse_iff_jsonDoc _ _).mpr
    ⟨ws1.toList, (render v).toList, ws2.toList, h1, renderTask_valid _ (.val v) (Nat.le_refl _), h2,
      by simp [String.toList_append, List.append_assoc]⟩

theorem parse_render (v : Json) : parse (render v) = .ok v := by
  simpa using parse_render_ws "" "" v allWs_nil allWs_nil

theorem render_injective {v1 v2 : Json} (h : render v1 = render v2) : v1 = v2 := by
  have hp := parse_render v1
  rw [h, parse_render] at hp
  exact (Except.ok.inj hp).symm

private theorem findFieldRev_eq_some (fields : Array (String × Json)) (key : String) (v : Json) :
    ∀ n, (hle : n ≤ fields.size) →
      (Impl.findFieldRev fields key n = some v ↔
        ∃ i, ∃ hi : i < n, fields[i]'(Nat.lt_of_lt_of_le hi hle) = (key, v) ∧
          ∀ j, i < j → (hj : j < n) → (fields[j]'(Nat.lt_of_lt_of_le hj hle)).1 ≠ key) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨(fun h => nomatch h), (fun ⟨_, hi, _⟩ => by omega)⟩
  | succ k ih =>
    intro hle
    have hlt : k < fields.size := by omega
    have hg : fields[k]? = some fields[k] := Array.getElem?_eq_getElem hlt
    unfold Impl.findFieldRev
    rw [hg]
    by_cases heq : fields[k].1 = key
    · simp only [heq, beq_self_eq_true, ite_true]
      constructor
      · intro hv
        refine ⟨k, Nat.lt_succ_self k, ?_, fun j hj1 hj2 => by omega⟩
        cases hf : fields[k]
        simp only [hf] at heq hv
        rw [heq, Option.some.inj hv]
      · rintro ⟨i, hi, hfi, hlast⟩
        by_cases hik : i = k
        · subst hik; exact congrArg (some ∘ Prod.snd) hfi
        · exact absurd heq (hlast k (by omega) (Nat.lt_succ_self k))
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ite_false, ih (by omega)]
      constructor
      · rintro ⟨i, hi, hfi, hlast⟩
        refine ⟨i, Nat.lt_succ_of_lt hi, hfi, fun j hj1 hj2 => ?_⟩
        by_cases hjk : j = k
        · subst hjk; exact heq
        · exact hlast j hj1 (by omega)
      · rintro ⟨i, hi, hfi, hlast⟩
        have hik : i ≠ k := fun h => heq (h ▸ congrArg Prod.fst hfi)
        exact ⟨i, by omega, hfi, fun j hj1 hj2 => hlast j hj1 (Nat.lt_succ_of_lt hj2)⟩

theorem getField_obj_eq_some (fields : Array (String × Json)) (key : String) (v : Json) :
    getField (.obj fields) key = some v ↔
      ∃ i, ∃ hi : i < fields.size, fields[i] = (key, v) ∧
        ∀ j, i < j → (hj : j < fields.size) → fields[j].1 ≠ key :=
  findFieldRev_eq_some fields key v fields.size (Nat.le_refl _)

theorem getField_obj_eq_none (fields : Array (String × Json)) (key : String) :
    getField (.obj fields) key = none ↔
      ∀ i, (hi : i < fields.size) → fields[i].1 ≠ key := by
  have hmax : ∀ n, (hle : n ≤ fields.size) →
      (∃ i, ∃ hi : i < n, (fields[i]'(Nat.lt_of_lt_of_le hi hle)).1 = key) →
      ∃ v, Impl.findFieldRev fields key n = some v := by
    intro n
    induction n with
    | zero => rintro _ ⟨_, hi, _⟩; omega
    | succ k ih =>
      rintro hle ⟨i, hi, hfi⟩
      unfold Impl.findFieldRev
      rw [Array.getElem?_eq_getElem (by omega)]
      by_cases hk : (fields[k]'(by omega)).1 = key
      · exact ⟨(fields[k]'(by omega)).2, by simp [hk]⟩
      · simp only [beq_false_of_ne hk, Bool.false_eq_true, ite_false]
        have hik : i ≠ k := fun h => hk (h ▸ hfi)
        exact ih (by omega) ⟨i, by omega, hfi⟩
  constructor
  · intro h i hi heq
    obtain ⟨v, hv⟩ := hmax fields.size (Nat.le_refl _) ⟨i, hi, heq⟩
    have : getField (.obj fields) key = some v := hv
    rw [h] at this
    cases this
  · intro hall
    cases hr : getField (.obj fields) key with
    | none => rfl
    | some v =>
      obtain ⟨i, hi, hfi, _⟩ := (getField_obj_eq_some fields key v).mp hr
      exact absurd (congrArg Prod.fst hfi) (hall i hi)

theorem getField_non_obj (value : Json) (key : String) (h : ∀ fields, value ≠ .obj fields) :
    getField value key = none := by
  cases value with
  | obj fields => exact absurd rfl (h fields)
  | _ => rfl

theorem getIndex_arr (items : Array Json) (index : Nat) :
    getIndex (.arr items) index = items[index]? := rfl

theorem getIndex_non_arr (value : Json) (index : Nat) (h : ∀ items, value ≠ .arr items) :
    getIndex value index = none := by
  cases value with
  | arr items => exact absurd rfl (h items)
  | _ => rfl

theorem getPath_nil (value : Json) : getPath value [] = some value := rfl

theorem getPath_cons (value : Json) (key : String) (rest : List String) :
    getPath value (key :: rest) = (getField value key).bind (getPath · rest) := by
  simp only [getPath, getField]
  rw [Impl.getPath.eq_def]
  cases hf : Impl.getField value key <;> simp [hf, Option.bind]

theorem getPath_append (value : Json) (ks1 ks2 : List String) :
    getPath value (ks1 ++ ks2) = (getPath value ks1).bind (getPath · ks2) := by
  induction ks1 generalizing value with
  | nil => rfl
  | cons k ks ih =>
    rw [List.cons_append, getPath_cons, getPath_cons]
    cases getField value k with
    | none => rfl
    | some next => exact ih next

private instance : DecidableEq Json := fun a b =>
  if h : render a = render b then isTrue (render_injective h)
  else isFalse (fun he => h (congrArg render he))

private instance {α : Type} [DecidableEq α] : DecidableEq (Except JsonError α)
  | .error e1, .error e2 =>
    if h : e1 = e2 then isTrue (h ▸ rfl) else isFalse (fun he => by cases he; exact h rfl)
  | .ok a1, .ok a2 =>
    if h : a1 = a2 then isTrue (h ▸ rfl) else isFalse (fun he => by cases he; exact h rfl)
  | .error _, .ok _ => isFalse (fun he => by cases he)
  | .ok _, .error _ => isFalse (fun he => by cases he)

theorem edge_cases_valid :
    parse "null" = .ok .null ∧
    parse "true" = .ok (.bool true) ∧
    parse "false" = .ok (.bool false) ∧
    parse " \t\n\r42\r\n\t " = .ok (.num ⟨42, 0⟩) ∧
    parse "0" = .ok (.num ⟨0, 0⟩) ∧
    parse "-0" = .ok (.num ⟨0, 0⟩) ∧
    parse "-0.00" = .ok (.num ⟨0, -2⟩) ∧
    parse "0.5" = .ok (.num ⟨5, -1⟩) ∧
    parse "1.20e3" = .ok (.num ⟨120, 1⟩) ∧
    parse "1e+05" = .ok (.num ⟨1, 5⟩) ∧
    parse "2E-03" = .ok (.num ⟨2, -3⟩) ∧
    parse "1e999999999999999999" = .ok (.num ⟨1, 999999999999999999⟩) ∧
    parse "\"\"" = .ok (.str "") ∧
    parse "\"\\\"\\\\\\/\\b\\f\\n\\r\\t\"" =
      .ok (.str (String.ofList ['"', '\\', '/', Char.ofNat 0x08, Char.ofNat 0x0C, '\n', '\r', '\t'])) ∧
    parse "\"\\u0041\\u00e9\\u00E9\"" = .ok (.str "Aéé") ∧
    parse "\"\\uD83D\\uDE00\"" = .ok (.str (String.ofList [Char.ofNat 0x1F600])) ∧
    parse "[]" = .ok (.arr #[]) ∧
    parse "[ \n ]" = .ok (.arr #[]) ∧
    parse "[1,[true,null],\"a\"]" = .ok (.arr #[.num ⟨1, 0⟩, .arr #[.bool true, .null], .str "a"]) ∧
    parse "{}" = .ok (.obj #[]) ∧
    parse "{ \t }" = .ok (.obj #[]) ∧
    parse "{\"a\":1,\"b\":2,\"a\":3}" =
      .ok (.obj #[("a", .num ⟨1, 0⟩), ("b", .num ⟨2, 0⟩), ("a", .num ⟨3, 0⟩)]) ∧
    render (.num ⟨0, 0⟩) = "0" ∧
    render (.num ⟨0, -2⟩) = "0e-2" ∧
    render (.num ⟨-12, 3⟩) = "-12e3" ∧
    render (.str (String.ofList ['"', '\\', Char.ofNat 0x08, Char.ofNat 0x0C, '\n', '\r', '\t',
      Char.ofNat 0x00, Char.ofNat 0x1F, '/'])) =
      "\"\\\"\\\\\\b\\f\\n\\r\\t\\u0000\\u001f/\"" ∧
    getField (.obj #[("a", .num ⟨1, 0⟩), ("b", .num ⟨2, 0⟩), ("a", .num ⟨3, 0⟩)]) "a" =
      some (.num ⟨3, 0⟩) ∧
    getField (.obj #[("a", .num ⟨1, 0⟩)]) "z" = none ∧
    getField .null "a" = none ∧
    getIndex (.arr #[.null, .bool true]) 1 = some (.bool true) ∧
    getIndex (.arr #[.null]) 1 = none ∧
    getIndex (.obj #[]) 0 = none ∧
    getPath (.obj #[("a", .obj #[("b", .num ⟨7, 0⟩)])]) ["a", "b"] = some (.num ⟨7, 0⟩) ∧
    getPath (.obj #[("a", .obj #[])]) ["a", "b"] = none ∧
    getPath .null [] = some .null := by decide +kernel

theorem edge_cases_invalid :
    parse "" = .error .unexpectedEof ∧
    parse "   \t\r\n" = .error .unexpectedEof ∧
    parse (String.ofList [Char.ofNat 0x0C, '1']) = .error (.unexpectedChar 0) ∧
    parse (String.ofList [Char.ofNat 0x0B, '1']) = .error (.unexpectedChar 0) ∧
    parse (String.ofList [Char.ofNat 0xA0, '1']) = .error (.unexpectedChar 0) ∧
    parse (String.ofList [Char.ofNat 0xFEFF, '1']) = .error (.unexpectedChar 0) ∧
    parse (String.ofList ['"', Char.ofNat 0x00, '"']) = .error (.unexpectedChar 1) ∧
    parse (String.ofList ['"', '\n', '"']) = .error (.unexpectedChar 1) ∧
    parse (String.ofList ['"', Char.ofNat 0x1F, '"']) = .error (.unexpectedChar 1) ∧
    parse "00" = .error (.invalidNumber 0) ∧
    parse "01" = .error (.invalidNumber 0) ∧
    parse "-00" = .error (.invalidNumber 0) ∧
    parse "-01" = .error (.invalidNumber 0) ∧
    parse "+1" = .error (.unexpectedChar 0) ∧
    parse ".5" = .error (.unexpectedChar 0) ∧
    parse "-.5" = .error (.invalidNumber 0) ∧
    parse "1." = .error (.invalidNumber 0) ∧
    parse "-0." = .error (.invalidNumber 0) ∧
    parse "1e" = .error (.invalidNumber 0) ∧
    parse "1E" = .error (.invalidNumber 0) ∧
    parse "1e+" = .error (.invalidNumber 0) ∧
    parse "1e-" = .error (.invalidNumber 0) ∧
    parse "-" = .error (.invalidNumber 0) ∧
    parse "[1,]" = .error (.unexpectedChar 3) ∧
    parse "{\"a\":1,}" = .error (.unexpectedChar 7) ∧
    parse "[,]" = .error (.unexpectedChar 1) ∧
    parse "[1,,2]" = .error (.unexpectedChar 3) ∧
    parse "'a'" = .error (.unexpectedChar 0) ∧
    parse "{a:1}" = .error (.unexpectedChar 1) ∧
    parse "{\"a\"}" = .error (.unexpectedChar 4) ∧
    parse "{\"a\":}" = .error (.unexpectedChar 5) ∧
    parse "\"abc" = .error .unexpectedEof ∧
    parse "[1" = .error .unexpectedEof ∧
    parse "{\"a\":1" = .error .unexpectedEof ∧
    parse "\"\\" = .error .unexpectedEof ∧
    parse "\"\\x\"" = .error (.invalidEscape 1) ∧
    parse "\"\\'\"" = .error (.invalidEscape 1) ∧
    parse "\"\\u\"" = .error (.invalidUnicode 1) ∧
    parse "\"\\u123\"" = .error (.invalidUnicode 1) ∧
    parse "\"\\u123g\"" = .error (.invalidUnicode 1) ∧
    parse "\"\\uD800\"" = .error (.invalidUnicode 1) ∧
    parse "\"\\uD800x\"" = .error (.invalidUnicode 1) ∧
    parse "\"\\uD800\\u0041\"" = .error (.invalidUnicode 1) ∧
    parse "\"\\uD800\\uD800\"" = .error (.invalidUnicode 1) ∧
    parse "\"\\uDC00\"" = .error (.invalidUnicode 1) ∧
    parse "\"\\uDC00\\uD800\"" = .error (.invalidUnicode 1) ∧
    parse "true false" = .error (.trailingInput 5) ∧
    parse "123abc" = .error (.trailingInput 3) ∧
    parse "{}[]" = .error (.trailingInput 2) ∧
    parse "\"é\" x" = .error (.trailingInput 4) ∧
    parse "tru" = .error .unexpectedEof ∧
    parse "trux" = .error (.unexpectedChar 3) ∧
    parse "nul" = .error .unexpectedEof ∧
    parse "fals" = .error .unexpectedEof ∧
    parse "NaN" = .error (.unexpectedChar 0) ∧
    parse "Infinity" = .error (.unexpectedChar 0) := by
  repeat' (first | (apply And.intro; decide +kernel) | decide +kernel)

end LeanSweProofs.Pure.Json
