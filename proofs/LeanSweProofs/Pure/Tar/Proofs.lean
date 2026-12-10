import LeanSwe.Pure.Tar.Interface

namespace LeanSweProofs.Pure.Tar

open LeanSwe.Pure.Tar

def entryPayloadSize : EntryPayload → Nat
  | .regular data => data.size
  | .directory => 0
  | .symlink _ => 0

def totalPayloadBytes (entries : Array TarEntry) : Nat :=
  entries.foldl (fun acc e => acc + entryPayloadSize e.payload) 0

def byteSlice (bs : List UInt8) (start len : Nat) : List UInt8 :=
  (bs.drop start).take len

def ustarPadLen (n : Nat) : Nat :=
  (512 - n % 512) % 512

def AllZeroBytes (bs : List UInt8) : Prop :=
  ∀ b ∈ bs, b = 0x00

abbrev IsOctalDigit (b : UInt8) : Prop :=
  0x30 ≤ b ∧ b ≤ 0x37

abbrev IsOctalTrailer (b : UInt8) : Prop :=
  b = 0x20 ∨ b = 0x00

def octalValue (ds : List UInt8) : Nat :=
  ds.foldl (fun acc b => acc * 8 + (b.toNat - 0x30)) 0

def UstarOctalField (field : List UInt8) (val : Nat) : Prop :=
  ∃ lead digits trail,
    field = lead ++ digits ++ trail ∧
    (∀ b ∈ lead, b = 0x20) ∧
    digits ≠ [] ∧
    (∀ b ∈ digits, IsOctalDigit b) ∧
    (∀ b ∈ trail, IsOctalTrailer b) ∧
    val = octalValue digits

def UstarPackedOctalField (digitWidth : Nat) (trailer field : List UInt8) (val : Nat) : Prop :=
  ∃ digits,
    field = digits ++ trailer ∧
    digits.length = digitWidth ∧
    (∀ b ∈ digits, IsOctalDigit b) ∧
    val = octalValue digits

def UstarPackedStringField (width maxLen : Nat) (field content : List UInt8) : Prop :=
  content.length ≤ maxLen ∧
  maxLen ≤ width ∧
  0x00 ∉ content ∧
  field = content ++ List.replicate (width - content.length) 0x00

def UstarCanonicalPathSplit (pathBytes prefixBytes nameBytes : List UInt8) : Prop :=
  if pathBytes.length ≤ 100 then
    prefixBytes = [] ∧ nameBytes = pathBytes ∧ 1 ≤ nameBytes.length
  else
    1 ≤ prefixBytes.length ∧
    prefixBytes.length ≤ 155 ∧
    1 ≤ nameBytes.length ∧
    nameBytes.length ≤ 100 ∧
    pathBytes = prefixBytes ++ 0x2F :: nameBytes ∧
    ∀ p n,
      pathBytes = p ++ 0x2F :: n →
      1 ≤ p.length → p.length ≤ 155 →
      1 ≤ n.length → n.length ≤ 100 →
      p.length ≤ prefixBytes.length

def UstarCString (field out : List UInt8) : Prop :=
  0x00 ∉ out ∧
  (field = out ∨ ∃ rest, field = out ++ 0x00 :: rest)

def headerChecksum (hdr : List UInt8) : Nat :=
  (byteSlice hdr 0 148).foldl (fun acc b => acc + b.toNat) 0 +
  8 * 0x20 +
  (byteSlice hdr 156 356).foldl (fun acc b => acc + b.toNat) 0

def Utf8String (bs : List UInt8) (s : String) : Prop :=
  String.fromUTF8? (ByteArray.mk (Array.mk bs)) = some s

def splitOnSlash : List UInt8 → List (List UInt8)
  | [] => [[]]
  | b :: rest =>
    if b = 0x2F then
      [] :: splitOnSlash rest
    else
      match splitOnSlash rest with
      | [] => [[b]]
      | seg :: segs => (b :: seg) :: segs

def ValidPathBytes (allowAbsolute allowParentTraversal : Bool) (bs : List UInt8) : Prop :=
  bs ≠ [] ∧
  bs ≠ [0x2F] ∧
  0x00 ∉ bs ∧
  (bs.head? = some 0x2F → allowAbsolute = true) ∧
  let body := match bs with | 0x2F :: rest => rest | _ => bs
  ∀ seg ∈ splitOnSlash body,
    seg ≠ [] ∧
    seg ≠ [0x2E] ∧
    (seg = [0x2E, 0x2E] → allowParentTraversal = true)

def ValidLinkTargetBytes (allowAbsolute allowParentTraversal : Bool) (bs : List UInt8) : Prop :=
  bs ≠ [] ∧
  0x00 ∉ bs ∧
  (bs.head? = some 0x2F → allowAbsolute = true) ∧
  ∀ seg ∈ splitOnSlash bs,
    seg = [0x2E, 0x2E] → allowParentTraversal = true

def stripTrailingSlashBytes (bs : List UInt8) : List UInt8 :=
  if 1 < bs.length ∧ bs.getLast? = some 0x2F then
    bs.dropLast
  else
    bs

def UstarMagicBytes : List UInt8 :=
  [0x75, 0x73, 0x74, 0x61, 0x72, 0x00]

def UstarVersionBytes : List UInt8 :=
  [0x30, 0x30]

def UstarHeader (opts : UnpackOptions) (hdr : List UInt8) (entry : TarEntry) (size : Nat) : Prop :=
  hdr.length = 512 ∧
  ¬ AllZeroBytes hdr ∧
  byteSlice hdr 257 6 = UstarMagicBytes ∧
  byteSlice hdr 263 2 = UstarVersionBytes ∧
  UstarOctalField (byteSlice hdr 148 8) (headerChecksum hdr) ∧
  ∃ modeNat nameBytes prefixBytes unameBytes gnameBytes isDir,
    UstarOctalField (byteSlice hdr 100 8) modeNat ∧
    modeNat < 0o10000 ∧
    entry.mode = UInt16.ofNat modeNat ∧
    UstarOctalField (byteSlice hdr 108 8) entry.uid ∧
    UstarOctalField (byteSlice hdr 116 8) entry.gid ∧
    UstarOctalField (byteSlice hdr 124 12) size ∧
    UstarOctalField (byteSlice hdr 136 12) entry.mtime ∧
    ((byteSlice hdr 156 1 = [0x30] ∨ byteSlice hdr 156 1 = [0x00]) ∧
      (∃ data, entry.payload = .regular data ∧ data.size = size) ∧
      isDir = false ∨
     byteSlice hdr 156 1 = [0x35] ∧
      size = 0 ∧
      entry.payload = .directory ∧
      isDir = true ∨
     byteSlice hdr 156 1 = [0x32] ∧
      size = 0 ∧
      (∃ linkBytes target,
        UstarCString (byteSlice hdr 157 100) linkBytes ∧
        ValidLinkTargetBytes opts.allowAbsolute opts.allowParentTraversal linkBytes ∧
        Utf8String linkBytes target ∧
        entry.payload = .symlink target) ∧
      isDir = false) ∧
    UstarCString (byteSlice hdr 0 100) nameBytes ∧
    nameBytes ≠ [] ∧
    UstarCString (byteSlice hdr 345 155) prefixBytes ∧
    (let combined := if prefixBytes = [] then nameBytes else prefixBytes ++ 0x2F :: nameBytes
     let pathBytes := if isDir = true then stripTrailingSlashBytes combined else combined
     ValidPathBytes opts.allowAbsolute opts.allowParentTraversal pathBytes ∧
     Utf8String pathBytes entry.path) ∧
    UstarCString (byteSlice hdr 265 32) unameBytes ∧
    Utf8String unameBytes entry.uname ∧
    UstarCString (byteSlice hdr 297 32) gnameBytes ∧
    Utf8String gnameBytes entry.gname

inductive UstarStream (opts : UnpackOptions) : List UInt8 → List TarEntry → Prop where
  | trailer (z1 z2 rest : List UInt8) :
      z1.length = 512 →
      z2.length = 512 →
      AllZeroBytes z1 →
      AllZeroBytes z2 →
      AllZeroBytes rest →
      UstarStream opts (z1 ++ z2 ++ rest) []
  | regular (hdr data pad rest : List UInt8) (entry : TarEntry) (entries : List TarEntry) :
      UstarHeader opts hdr entry data.length →
      entry.payload = .regular (ByteArray.mk (Array.mk data)) →
      pad.length = ustarPadLen data.length →
      AllZeroBytes pad →
      UstarStream opts rest entries →
      UstarStream opts (hdr ++ data ++ pad ++ rest) (entry :: entries)
  | nonRegular (hdr rest : List UInt8) (entry : TarEntry) (entries : List TarEntry) :
      UstarHeader opts hdr entry 0 →
      (entry.payload = .directory ∨ ∃ target, entry.payload = .symlink target) →
      UstarStream opts rest entries →
      UstarStream opts (hdr ++ rest) (entry :: entries)

def UstarArchive (opts : UnpackOptions) (bytes : ByteArray) (entries : Array TarEntry) : Prop :=
  bytes.size ≥ 1024 ∧
  bytes.size % 512 = 0 ∧
  entries.size ≤ opts.maxEntries ∧
  totalPayloadBytes entries ≤ opts.maxTotalBytes ∧
  UstarStream opts bytes.data.toList entries.toList

def UstarPackedHeader (opts : UnpackOptions) (hdr : List UInt8) (entry : TarEntry) (size : Nat) : Prop :=
  UstarHeader opts hdr entry size ∧
  (∃ prefixBytes nameBytes,
    UstarCanonicalPathSplit entry.path.toByteArray.data.toList prefixBytes nameBytes ∧
    UstarPackedStringField 100 100 (byteSlice hdr 0 100) nameBytes ∧
    UstarPackedStringField 155 155 (byteSlice hdr 345 155) prefixBytes) ∧
  UstarPackedOctalField 7 [0x00] (byteSlice hdr 100 8) entry.mode.toNat ∧
  UstarPackedOctalField 7 [0x00] (byteSlice hdr 108 8) entry.uid ∧
  UstarPackedOctalField 7 [0x00] (byteSlice hdr 116 8) entry.gid ∧
  UstarPackedOctalField 11 [0x00] (byteSlice hdr 124 12) size ∧
  UstarPackedOctalField 11 [0x00] (byteSlice hdr 136 12) entry.mtime ∧
  UstarPackedOctalField 6 [0x00, 0x20] (byteSlice hdr 148 8) (headerChecksum hdr) ∧
  ((byteSlice hdr 156 1 = [0x30] ∧
      (∃ data, entry.payload = .regular data ∧ data.size = size) ∧
      UstarPackedStringField 100 100 (byteSlice hdr 157 100) []) ∨
   (byteSlice hdr 156 1 = [0x35] ∧
      size = 0 ∧
      entry.payload = .directory ∧
      UstarPackedStringField 100 100 (byteSlice hdr 157 100) []) ∨
   (byteSlice hdr 156 1 = [0x32] ∧
      size = 0 ∧
      ∃ target,
        entry.payload = .symlink target ∧
        UstarPackedStringField 100 100 (byteSlice hdr 157 100) target.toByteArray.data.toList)) ∧
  UstarPackedStringField 32 31 (byteSlice hdr 265 32) entry.uname.toByteArray.data.toList ∧
  UstarPackedStringField 32 31 (byteSlice hdr 297 32) entry.gname.toByteArray.data.toList ∧
  AllZeroBytes (byteSlice hdr 329 16) ∧
  AllZeroBytes (byteSlice hdr 500 12)

def ValidPackEntry (opts : PackOptions) (entry : TarEntry) : Prop :=
  let pathBytes := entry.path.toByteArray.data.toList
  let unameBytes := entry.uname.toByteArray.data.toList
  let gnameBytes := entry.gname.toByteArray.data.toList
  ValidPathBytes opts.allowAbsolute opts.allowParentTraversal pathBytes ∧
  (∃ prefixBytes nameBytes, UstarCanonicalPathSplit pathBytes prefixBytes nameBytes) ∧
  entry.mode.toNat < 0o10000 ∧
  entry.uid < 0o10000000 ∧
  entry.gid < 0o10000000 ∧
  entry.mtime < 0o100000000000 ∧
  0x00 ∉ unameBytes ∧
  unameBytes.length ≤ 31 ∧
  0x00 ∉ gnameBytes ∧
  gnameBytes.length ≤ 31 ∧
  match entry.payload with
  | .regular data => data.size < 0o100000000000
  | .directory => True
  | .symlink target =>
    let linkBytes := target.toByteArray.data.toList
    ValidLinkTargetBytes opts.allowAbsolute opts.allowParentTraversal linkBytes ∧
    linkBytes.length ≤ 100

def UstarHeaderEnvelope (hdr : List UInt8) : Prop :=
  hdr.length = 512 ∧
  ¬ AllZeroBytes hdr ∧
  byteSlice hdr 257 6 = UstarMagicBytes ∧
  byteSlice hdr 263 2 = UstarVersionBytes ∧
  UstarOctalField (byteSlice hdr 148 8) (headerChecksum hdr)

def UstarHeaderNumerals (hdr : List UInt8) (modeNat uid gid size mtime : Nat) : Prop :=
  UstarHeaderEnvelope hdr ∧
  UstarOctalField (byteSlice hdr 100 8) modeNat ∧
  modeNat < 0o10000 ∧
  UstarOctalField (byteSlice hdr 108 8) uid ∧
  UstarOctalField (byteSlice hdr 116 8) gid ∧
  UstarOctalField (byteSlice hdr 124 12) size ∧
  UstarOctalField (byteSlice hdr 136 12) mtime

inductive UstarPackedStream (opts : UnpackOptions) : List UInt8 → List TarEntry → Prop where
  | trailer (z1 z2 : List UInt8) :
      z1.length = 512 →
      z2.length = 512 →
      AllZeroBytes z1 →
      AllZeroBytes z2 →
      UstarPackedStream opts (z1 ++ z2) []
  | regular (hdr data pad rest : List UInt8) (entry : TarEntry) (entries : List TarEntry) :
      UstarPackedHeader opts hdr entry data.length →
      entry.payload = .regular (ByteArray.mk (Array.mk data)) →
      pad.length = ustarPadLen data.length →
      AllZeroBytes pad →
      UstarPackedStream opts rest entries →
      UstarPackedStream opts (hdr ++ data ++ pad ++ rest) (entry :: entries)
  | nonRegular (hdr rest : List UInt8) (entry : TarEntry) (entries : List TarEntry) :
      UstarPackedHeader opts hdr entry 0 →
      (entry.payload = .directory ∨ ∃ target, entry.payload = .symlink target) →
      UstarPackedStream opts rest entries →
      UstarPackedStream opts (hdr ++ rest) (entry :: entries)

theorem UstarPackedStream.toUstarStream {opts : UnpackOptions} {bs : List UInt8}
    {entries : List TarEntry} (h : UstarPackedStream opts bs entries) :
    UstarStream opts bs entries := by
  induction h with
  | trailer z1 z2 h1 h2 hz1 hz2 =>
    simpa [List.append_nil] using UstarStream.trailer z1 z2 [] h1 h2 hz1 hz2 (by simp [AllZeroBytes])
  | regular hdr data pad rest entry entries hhdr hpay hpad hz _ ih =>
    exact UstarStream.regular hdr data pad rest entry entries hhdr.1 hpay hpad hz ih
  | nonRegular hdr rest entry entries hhdr hnon _ ih =>
    exact UstarStream.nonRegular hdr rest entry entries hhdr.1 hnon ih

def UstarPackedArchive (opts : UnpackOptions) (bytes : ByteArray) (entries : Array TarEntry) : Prop :=
  bytes.size ≥ 1024 ∧
  bytes.size % 512 = 0 ∧
  entries.size ≤ opts.maxEntries ∧
  totalPayloadBytes entries ≤ opts.maxTotalBytes ∧
  UstarPackedStream opts bytes.data.toList entries.toList

theorem UstarPackedArchive.toUstarArchive {opts : UnpackOptions} {bytes : ByteArray}
    {entries : Array TarEntry} (h : UstarPackedArchive opts bytes entries) :
    UstarArchive opts bytes entries :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.toUstarStream⟩

private theorem ba_emptyWithCapacity (c : Nat) :
    (ByteArray.emptyWithCapacity c).data.toList = [] := rfl

private theorem ba_push (a : ByteArray) (b : UInt8) :
    (a.push b).data.toList = a.data.toList ++ [b] := by
  simp [ByteArray.data_push]

private theorem ba_append (a b : ByteArray) :
    (a.append b).data.toList = a.data.toList ++ b.data.toList := by
  change (a ++ b).data.toList = a.data.toList ++ b.data.toList
  simp [ByteArray.data_append]

private theorem ba_extract (a : ByteArray) (s e : Nat) :
    (a.extract s e).data.toList = byteSlice a.data.toList s (e - s) := by
  simp [ByteArray.data_extract, Array.toList_extract, byteSlice]

private theorem ba_len (a : ByteArray) : a.data.toList.length = a.size := by
  rw [Array.length_toList, ByteArray.size_data]

private theorem ba_ext_list {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b :=
  ByteArray.ext (Array.ext' h)

private theorem reg_mk_toList (b : ByteArray) :
    EntryPayload.regular b = EntryPayload.regular (ByteArray.mk (Array.mk b.data.toList)) := rfl

private theorem ba_get (a : ByteArray) (i : Nat) (h : i < a.size) :
    a[i] = a.data.toList[i]'(by rwa [ba_len]) := rfl

private theorem byteSlice_zero (xs : List UInt8) (idx : Nat) :
    byteSlice xs idx 0 = [] := by
  simp [byteSlice]

private theorem byteSlice_succ (xs : List UInt8) (idx rem : Nat) (h : idx < xs.length) :
    byteSlice xs idx (rem + 1) = xs[idx] :: byteSlice xs (idx + 1) rem := by
  unfold byteSlice
  rw [List.drop_eq_getElem_cons h, List.take_succ_cons]

private theorem byteSlice_length {xs : List UInt8} {start len : Nat}
    (h : start + len ≤ xs.length) : (byteSlice xs start len).length = len := by
  simp [byteSlice]
  omega

private theorem byteSlice_sub (xs : List UInt8) (off start len total : Nat)
    (h : start + len ≤ total) :
    byteSlice (byteSlice xs off total) start len = byteSlice xs (off + start) len := by
  simp only [byteSlice, List.drop_take, List.drop_drop, List.take_take]
  congr 1
  omega

private theorem byteSlice_mid {a b c : List UInt8} {s l : Nat}
    (hs : a.length = s) (hl : b.length = l) :
    byteSlice (a ++ b ++ c) s l = b := by
  subst hs; subst hl
  simp [byteSlice, List.append_assoc]

private theorem byteSlice_prefix {a b : List UInt8} {l : Nat} (hl : a.length = l) :
    byteSlice (a ++ b) 0 l = a := by
  subst hl
  simp [byteSlice]

private theorem byteSlice_drop_eq (xs : List UInt8) (off start len : Nat) :
    byteSlice (xs.drop off) start len = byteSlice xs (off + start) len := by
  simp [byteSlice, List.drop_drop]

private theorem byteSlice_full (xs : List UInt8) : byteSlice xs 0 xs.length = xs := by
  simp [byteSlice]

private theorem byteSlice_eq_getElem {xs : List UInt8} {i : Nat} (h : i < xs.length) :
    byteSlice xs i 1 = [xs[i]] := by
  rw [byteSlice_succ xs i 0 h, byteSlice_zero]

private theorem pushZeros_toList (out : ByteArray) (n : Nat) :
    (Impl.pushZeros out n).data.toList = out.data.toList ++ List.replicate n 0x00 := by
  induction n generalizing out with
  | zero => simp [Impl.pushZeros]
  | succ n ih =>
    unfold Impl.pushZeros
    rw [ih, ba_push, List.replicate_succ, List.append_assoc, List.singleton_append]

private theorem pushRange_toList (src dst : ByteArray) (idx rem : Nat)
    (h : idx + rem ≤ src.size) :
    (Impl.pushRange src dst idx rem).data.toList =
      dst.data.toList ++ byteSlice src.data.toList idx rem := by
  induction rem generalizing dst idx with
  | zero => simp [Impl.pushRange, byteSlice]
  | succ rem ih =>
    have hilt : idx < src.size := by omega
    unfold Impl.pushRange
    simp only [hilt, ↓reduceDIte]
    rw [ih _ (idx + 1) (by omega), ba_push, ba_get src idx hilt,
      byteSlice_succ src.data.toList idx rem (by rwa [ba_len]), List.append_assoc,
      List.singleton_append]

private theorem pushPadRight_toList (src out : ByteArray) (start len width : Nat)
    (h : start + len ≤ src.size) :
    (Impl.pushPadRight src start len width out).data.toList =
      out.data.toList ++ (byteSlice src.data.toList start len ++ List.replicate (width - len) 0x00) := by
  unfold Impl.pushPadRight
  rw [pushZeros_toList, pushRange_toList src out start len h, List.append_assoc]

private def octalDigitsList (n : Nat) : Nat → List UInt8
  | 0 => []
  | k + 1 => UInt8.ofNat (0x30 + (n / 8 ^ k) % 8) :: octalDigitsList n k

private theorem pushOctalDigits_toList (n k : Nat) (out : ByteArray) :
    (Impl.pushOctalDigits n k out).data.toList = out.data.toList ++ octalDigitsList n k := by
  induction k generalizing out with
  | zero => simp [Impl.pushOctalDigits, octalDigitsList]
  | succ k ih =>
    unfold Impl.pushOctalDigits octalDigitsList
    rw [ih, ba_push, List.append_assoc, List.singleton_append]

private theorem octalDigitsList_length (n k : Nat) :
    (octalDigitsList n k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [octalDigitsList, ih]

private theorem octalDigitsList_digits (n k : Nat) :
    ∀ b ∈ octalDigitsList n k, IsOctalDigit b := by
  induction k with
  | zero => intro b hb; cases hb
  | succ k ih =>
    intro b hb
    unfold octalDigitsList at hb
    cases hb with
    | head =>
      have hd : (n / 8 ^ k) % 8 < 8 := Nat.mod_lt _ (by decide)
      exact ⟨by change 0x30 ≤ (0x30 + (n / 8 ^ k) % 8) % 256; omega,
        by change (0x30 + (n / 8 ^ k) % 8) % 256 ≤ 0x37; omega⟩
    | tail _ hr => exact ih b hr

private theorem octalDigitsList_foldl (n k acc : Nat) :
    (octalDigitsList n k).foldl (fun a b => a * 8 + (b.toNat - 0x30)) acc =
      acc * 8 ^ k + n % 8 ^ k := by
  induction k generalizing acc with
  | zero => simp [octalDigitsList, Nat.mod_one]
  | succ k ih =>
    unfold octalDigitsList
    rw [List.foldl_cons, ih]
    have hd : (n / 8 ^ k) % 8 < 8 := Nat.mod_lt _ (by decide)
    have hval : (UInt8.ofNat (0x30 + (n / 8 ^ k) % 8)).toNat = 0x30 + (n / 8 ^ k) % 8 :=
      Nat.mod_eq_of_lt (by omega)
    have hmod : n % (8 ^ k * 8) = n % 8 ^ k + 8 ^ k * ((n / 8 ^ k) % 8) := Nat.mod_mul
    rw [hval, Nat.add_sub_cancel_left, Nat.pow_succ, hmod, Nat.add_mul, Nat.mul_assoc,
      Nat.mul_comm 8 (8 ^ k), Nat.mul_comm (8 ^ k) ((n / 8 ^ k) % 8),
      Nat.add_comm (n % 8 ^ k), Nat.add_assoc]

private theorem ustarPackedOctalField_digits (n k : Nat) (trailer : List UInt8) (hn : n < 8 ^ k) :
    UstarPackedOctalField k trailer (octalDigitsList n k ++ trailer) n := by
  refine ⟨octalDigitsList n k, rfl, octalDigitsList_length n k, octalDigitsList_digits n k, ?_⟩
  simp [octalValue, octalDigitsList_foldl, Nat.mod_eq_of_lt hn]

private theorem ustarPackedOctalField_to_ustar {k : Nat} {trailer field : List UInt8} {val : Nat}
    (hk : 0 < k) (ht : ∀ b ∈ trailer, IsOctalTrailer b)
    (h : UstarPackedOctalField k trailer field val) :
    UstarOctalField field val := by
  obtain ⟨digits, rfl, hlen, hdig, hval⟩ := h
  exact ⟨[], digits, trailer, by simp, by simp, List.ne_nil_of_length_pos (by omega), hdig, ht, hval⟩

private theorem hasNoNulRange_iff (bytes : ByteArray) (idx rem : Nat)
    (h : idx + rem ≤ bytes.size) :
    Impl.hasNoNulRange bytes idx rem = true ↔ 0x00 ∉ byteSlice bytes.data.toList idx rem := by
  induction rem generalizing idx with
  | zero => simp [Impl.hasNoNulRange, byteSlice]
  | succ rem ih =>
    have hilt : idx < bytes.size := by omega
    unfold Impl.hasNoNulRange
    simp only [hilt, ↓reduceDIte]
    rw [ba_get bytes idx hilt, byteSlice_succ bytes.data.toList idx rem (by rwa [ba_len])]
    by_cases hz : bytes.data.toList[idx]'(by rwa [ba_len]) = 0x00
    · simp [hz]
    · simp only [beq_eq_false_iff_ne.mpr hz, Bool.false_eq_true, ↓reduceIte,
        ih (idx + 1) (by omega), List.mem_cons, not_or]
      exact ⟨fun hr => ⟨Ne.symm hz, hr⟩, fun ⟨_, hr⟩ => hr⟩

private theorem foldl_sum_shift (xs : List UInt8) (a b : Nat) :
    xs.foldl (fun s x => s + x.toNat) (a + b) = a + xs.foldl (fun s x => s + x.toNat) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.add_assoc]
    exact ih (b + x.toNat)

private theorem foldl_sum_le (xs : List UInt8) :
    xs.foldl (fun s x => s + x.toNat) 0 ≤ 255 * xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.foldl_cons, Nat.zero_add, ← Nat.add_zero x.toNat, foldl_sum_shift]
    have hx : x.toNat < 256 := x.toBitVec.isLt
    simp only [List.length_cons]
    omega

private theorem sumRange_eq (bytes : ByteArray) (idx rem acc : Nat)
    (h : idx + rem ≤ bytes.size) :
    Impl.sumRange bytes idx rem acc =
      acc + (byteSlice bytes.data.toList idx rem).foldl (fun s x => s + x.toNat) 0 := by
  induction rem generalizing idx acc with
  | zero => simp [Impl.sumRange, byteSlice]
  | succ rem ih =>
    have hilt : idx < bytes.size := by omega
    unfold Impl.sumRange
    simp only [hilt, ↓reduceDIte]
    rw [ih (idx + 1) _ (by omega), ba_get bytes idx hilt,
      byteSlice_succ bytes.data.toList idx rem (by rwa [ba_len]),
      List.foldl_cons, Nat.zero_add, ← Nat.add_zero (UInt8.toNat _), foldl_sum_shift,
      Nat.add_zero, Nat.add_assoc]

private theorem hasUstarMagicVersion_iff (bytes : ByteArray) (off : Nat)
    (h : off + 512 ≤ bytes.size) :
    Impl.hasUstarMagicVersion bytes off = true ↔
      byteSlice (byteSlice bytes.data.toList off 512) 257 6 = UstarMagicBytes ∧
      byteSlice (byteSlice bytes.data.toList off 512) 263 2 = UstarVersionBytes := by
  have h265 : off + 265 ≤ bytes.size := by omega
  have hlen : bytes.data.toList.length = bytes.size := ba_len bytes
  rw [byteSlice_sub _ off 257 6 512 (by omega), byteSlice_sub _ off 263 2 512 (by omega)]
  repeat rw [byteSlice_succ bytes.data.toList _ _ (by omega)]
  rw [byteSlice_zero, byteSlice_zero]
  unfold Impl.hasUstarMagicVersion UstarMagicBytes UstarVersionBytes
  simp only [h265, ↓reduceDIte, ba_get, Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true]
  grind

private def OctalStateSpec : Impl.OctalState → List UInt8 → Nat → Prop
  | .lead, xs, val => UstarOctalField xs val
  | .digits acc, xs, val =>
    ∃ digits trail,
      xs = digits ++ trail ∧
      (∀ b ∈ digits, IsOctalDigit b) ∧
      (∀ b ∈ trail, IsOctalTrailer b) ∧
      val = digits.foldl (fun a b => a * 8 + (b.toNat - 0x30)) acc
  | .trail acc, xs, val =>
    (∀ b ∈ xs, IsOctalTrailer b) ∧ val = acc

private theorem parseOctalRangeGo_iff (bytes : ByteArray) (idx rem : Nat)
    (st : Impl.OctalState) (val : Nat) (h : idx + rem ≤ bytes.size) :
    Impl.parseOctalRangeGo bytes idx rem st = some val ↔
      OctalStateSpec st (byteSlice bytes.data.toList idx rem) val := by
  induction rem generalizing idx st with
  | zero =>
    rw [byteSlice_zero]
    cases st with
    | lead =>
      simp only [Impl.parseOctalRangeGo, reduceCtorEq, OctalStateSpec, UstarOctalField, false_iff]
      rintro ⟨l, d, t, heq, _, hne, _, _, _⟩
      have : d = [] := by simp_all
      exact hne this
    | digits acc =>
      simp only [Impl.parseOctalRangeGo, Option.some.injEq, OctalStateSpec]
      constructor
      · intro heq; subst heq; exact ⟨[], [], rfl, by simp, by simp, rfl⟩
      · rintro ⟨d, t, heq, _, _, hval⟩
        have hd : d = [] := by simp_all
        simp [hd] at hval
        exact hval.symm
    | trail acc =>
      simp [Impl.parseOctalRangeGo, OctalStateSpec, eq_comm]
  | succ rem ih =>
    have hilt : idx < bytes.size := by omega
    unfold Impl.parseOctalRangeGo
    simp only [hilt, ↓reduceDIte]
    rw [ba_get bytes idx hilt, byteSlice_succ bytes.data.toList idx rem (by rwa [ba_len])]
    generalize bytes.data.toList[idx]'(by rwa [ba_len]) = b
    have ih' := fun st => ih (idx + 1) st (by omega)
    generalize byteSlice bytes.data.toList (idx + 1) rem = suf at ih' ⊢
    cases st with
    | lead =>
      by_cases hsp : b = 0x20
      · simp only [hsp, beq_self_eq_true, ↓reduceIte, ih' .lead,
          OctalStateSpec, UstarOctalField]
        constructor
        · rintro ⟨l, d, t, heq, hl, hdne, hd, ht, hv⟩
          exact ⟨0x20 :: l, d, t, by simp [heq], by intro x hx; cases hx with | head => rfl | tail _ hr => exact hl x hr,
            hdne, hd, ht, hv⟩
        · rintro ⟨l, d, t, heq, hl, hdne, hd, ht, hv⟩
          cases l with
          | nil =>
            cases d with
            | nil => exact absurd rfl hdne
            | cons d0 dr =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
              have := hd d0 List.mem_cons_self
              rw [← heq.1] at this
              exact absurd this.1 (by decide)
          | cons l0 lr =>
            simp only [List.cons_append, List.cons.injEq] at heq
            exact ⟨lr, d, t, heq.2, fun x hx => hl x (List.mem_cons_of_mem _ hx), hdne, hd, ht, hv⟩
      · by_cases hdig : 0x30 ≤ b ∧ b ≤ 0x37
        · simp only [beq_eq_false_iff_ne.mpr hsp, hdig.1, hdig.2, decide_true, Bool.and_self,
            Bool.false_eq_true, ↓reduceIte, ih' (.digits (b.toNat - 0x30)),
            OctalStateSpec, UstarOctalField]
          constructor
          · rintro ⟨d, t, heq, hd, ht, hv⟩
            refine ⟨[], b :: d, t, by simp [heq], by simp, by simp, ?_, ht, ?_⟩
            · intro x hx; cases hx with | head => exact hdig | tail _ hr => exact hd x hr
            · simpa [octalValue] using hv
          · rintro ⟨l, d, t, heq, hl, hdne, hd, ht, hv⟩
            cases l with
            | cons l0 lr =>
              simp only [List.cons_append, List.cons.injEq] at heq
              exact absurd (heq.1.trans (hl l0 List.mem_cons_self)) hsp
            | nil =>
              cases d with
              | nil => exact absurd rfl hdne
              | cons d0 dr =>
                simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
                obtain ⟨rfl, hrest⟩ := heq
                exact ⟨dr, t, hrest, fun x hx => hd x (List.mem_cons_of_mem _ hx), ht,
                  by simpa [octalValue] using hv⟩
        · have hdigB : (decide (0x30 ≤ b) && decide (b ≤ 0x37)) = false := by
            by_cases h1 : 0x30 ≤ b <;> by_cases h2 : b ≤ 0x37 <;> simp_all
          simp only [beq_eq_false_iff_ne.mpr hsp, hdigB, Bool.false_eq_true, ↓reduceIte,
            reduceCtorEq, OctalStateSpec, UstarOctalField, false_iff]
          rintro ⟨l, d, t, heq, hl, hdne, hd, _, _⟩
          cases l with
          | cons l0 lr =>
            simp only [List.cons_append, List.cons.injEq] at heq
            exact hsp (heq.1.trans (hl l0 List.mem_cons_self))
          | nil =>
            cases d with
            | nil => exact hdne rfl
            | cons d0 dr =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
              exact hdig (heq.1 ▸ hd d0 List.mem_cons_self)
    | digits acc =>
      by_cases hdig : 0x30 ≤ b ∧ b ≤ 0x37
      · simp only [hdig.1, hdig.2, decide_true, Bool.and_self, ↓reduceIte,
          ih' (.digits (acc * 8 + (b.toNat - 0x30))), OctalStateSpec]
        constructor
        · rintro ⟨d, t, heq, hd, ht, hv⟩
          exact ⟨b :: d, t, by simp [heq],
            fun x hx => (List.mem_cons.mp hx).elim (· ▸ hdig) (hd x), ht, by simpa using hv⟩
        · rintro ⟨d, t, heq, hd, ht, hv⟩
          cases d with
          | cons d0 dr =>
            simp only [List.cons_append, List.cons.injEq] at heq
            obtain ⟨rfl, hrest⟩ := heq
            exact ⟨dr, t, hrest, fun x hx => hd x (List.mem_cons_of_mem _ hx), ht, by simpa using hv⟩
          | nil =>
            cases t with
            | nil => simp at heq
            | cons t0 tr =>
              simp only [List.nil_append, List.cons.injEq] at heq
              have := ht t0 List.mem_cons_self
              rw [← heq.1] at this
              rcases this with rfl | rfl <;> exact absurd hdig.1 (by decide)
      · have hdigB : (decide (0x30 ≤ b) && decide (b ≤ 0x37)) = false := by
          by_cases h1 : 0x30 ≤ b <;> by_cases h2 : b ≤ 0x37 <;> simp_all
        by_cases htr : IsOctalTrailer b
        · have htrB : (b == 0x20 || b == 0x00) = true := by
            rcases htr with rfl | rfl <;> decide
          simp only [hdigB, htrB, Bool.false_eq_true, ↓reduceIte,
            ih' (.trail acc), OctalStateSpec]
          constructor
          · rintro ⟨ht, hv⟩
            exact ⟨[], b :: suf, rfl, by simp,
              fun x hx => (List.mem_cons.mp hx).elim (· ▸ htr) (ht x), by simpa using hv⟩
          · rintro ⟨d, t, heq, hd, ht, hv⟩
            cases d with
            | cons d0 dr =>
              simp only [List.cons_append, List.cons.injEq] at heq
              exact absurd (heq.1 ▸ hd d0 List.mem_cons_self) hdig
            | nil =>
              simp only [List.nil_append] at heq
              subst heq
              exact ⟨fun x hx => ht x (List.mem_cons_of_mem _ hx), by simpa using hv⟩
        · have htrB : (b == 0x20 || b == 0x00) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact not_or.mp htr
          simp only [hdigB, htrB, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, OctalStateSpec, false_iff]
          rintro ⟨d, t, heq, hd, ht, _⟩
          cases d with
          | cons d0 dr =>
            simp only [List.cons_append, List.cons.injEq] at heq
            exact hdig (heq.1 ▸ hd d0 List.mem_cons_self)
          | nil =>
            simp only [List.nil_append] at heq
            exact htr (ht b (heq ▸ List.mem_cons_self))
    | trail acc =>
      by_cases htr : IsOctalTrailer b
      · have htrB : (b == 0x20 || b == 0x00) = true := by
          rcases htr with rfl | rfl <;> decide
        simp only [htrB, ↓reduceIte, ih' (.trail acc), OctalStateSpec]
        exact ⟨fun ⟨ht, hv⟩ => ⟨fun x hx => (List.mem_cons.mp hx).elim (· ▸ htr) (ht x), hv⟩,
          fun ⟨ht, hv⟩ => ⟨fun x hx => ht x (List.mem_cons_of_mem _ hx), hv⟩⟩
      · have htrB : (b == 0x20 || b == 0x00) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact not_or.mp htr
        simp only [htrB, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, OctalStateSpec, false_iff]
        rintro ⟨ht, _⟩
        exact htr (ht b List.mem_cons_self)

private theorem parseOctalRange_iff (bytes : ByteArray) (start len val : Nat)
    (h : start + len ≤ bytes.size) :
    Impl.parseOctalRange bytes start len = some val ↔
      UstarOctalField (byteSlice bytes.data.toList start len) val :=
  parseOctalRangeGo_iff bytes start len .lead val h

private theorem cStringLenGo_spec (bytes : ByteArray) (idx rem count : Nat)
    (h : idx + rem ≤ bytes.size) :
    ∃ len,
      Impl.cStringLenGo bytes idx rem count = count + len ∧
      len ≤ rem ∧
      UstarCString (byteSlice bytes.data.toList idx rem) (byteSlice bytes.data.toList idx len) := by
  induction rem generalizing idx count with
  | zero =>
    exact ⟨0, rfl, Nat.le_refl 0, by simp [UstarCString, byteSlice]⟩
  | succ rem ih =>
    have hilt : idx < bytes.size := by omega
    unfold Impl.cStringLenGo
    simp only [hilt, ↓reduceDIte]
    rw [ba_get bytes idx hilt, byteSlice_succ bytes.data.toList idx rem (by rwa [ba_len])]
    generalize hb : bytes.data.toList[idx]'(by rwa [ba_len]) = b
    by_cases hz : b = 0x00
    · simp only [hz, beq_self_eq_true, ↓reduceIte]
      exact ⟨0, rfl, Nat.zero_le _, by simp [UstarCString, byteSlice]⟩
    · simp only [beq_eq_false_iff_ne.mpr hz, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨len, hres, hle, hnul, hform⟩ := ih (idx + 1) (count + 1) (by omega)
      refine ⟨len + 1, by omega, by omega, ?_, ?_⟩
      · rw [byteSlice_succ bytes.data.toList idx len (by rw [ba_len]; omega), hb]
        intro hm
        cases hm with
        | head => exact hz rfl
        | tail _ hr => exact hnul hr
      · rw [byteSlice_succ bytes.data.toList idx len (by rw [ba_len]; omega), hb]
        rcases hform with heq | ⟨rest, heq⟩
        · exact Or.inl (congrArg (b :: ·) heq)
        · exact Or.inr ⟨rest, congrArg (b :: ·) heq⟩

private theorem readCStringRange_spec (bytes : ByteArray) (start len : Nat)
    (h : start + len ≤ bytes.size) :
    UstarCString (byteSlice bytes.data.toList start len)
      (Impl.readCStringRange bytes start len).data.toList := by
  obtain ⟨clen, hres, _, hcs⟩ := cStringLenGo_spec bytes start len 0 h
  unfold Impl.readCStringRange
  rw [hres, Nat.zero_add, ba_extract, Nat.add_sub_cancel_left]
  exact hcs

private theorem ustarCString_unique {field a b : List UInt8}
    (ha : UstarCString field a) (hb : UstarCString field b) : a = b := by
  induction a generalizing field b with
  | nil =>
    cases b with
    | nil => rfl
    | cons x xs =>
      rcases ha.2 with rfl | ⟨ra, hfa⟩
      · rcases hb.2 with h | ⟨_, h⟩ <;> cases h
      · rcases hb.2 with h | ⟨_, h⟩ <;>
        · rw [hfa] at h
          exact absurd (List.cons.inj h).1.symm (fun hz => hb.1 (hz ▸ List.mem_cons_self))
  | cons x xs ih =>
    have hx : x ≠ 0x00 := fun hz => ha.1 (hz ▸ List.mem_cons_self)
    have haTail : ∀ rest, (x :: rest = field) → UstarCString rest xs := by
      intro rest hr
      refine ⟨fun hm => ha.1 (List.mem_cons_of_mem _ hm), ?_⟩
      rcases ha.2 with h | ⟨r, h⟩
      · exact Or.inl (List.cons.inj (hr.trans h)).2
      · exact Or.inr ⟨r, (List.cons.inj (hr.trans h)).2⟩
    cases b with
    | nil =>
      rcases hb.2 with rfl | ⟨_, hfb⟩
      · rcases ha.2 with h | ⟨_, h⟩ <;> cases h
      · rcases ha.2 with h | ⟨_, h⟩ <;>
        · rw [hfb] at h
          exact absurd (List.cons.inj h).1.symm hx
    | cons y ys =>
      have hy : y = x ∧ ∃ rest, field = x :: rest ∧ UstarCString rest ys := by
        rcases ha.2 with hfa | ⟨ra, hfa⟩ <;> rcases hb.2 with hfb | ⟨rb, hfb⟩
        · rw [hfa] at hfb
          obtain ⟨rfl, rfl⟩ := List.cons.inj hfb
          exact ⟨rfl, xs, hfa, fun hm => hb.1 (List.mem_cons_of_mem _ hm), Or.inl rfl⟩
        · rw [hfa] at hfb
          obtain ⟨rfl, hrest⟩ := List.cons.inj hfb
          exact ⟨rfl, xs, hfa, fun hm => hb.1 (List.mem_cons_of_mem _ hm), Or.inr ⟨rb, hrest⟩⟩
        · rw [hfa] at hfb
          obtain ⟨rfl, hrest⟩ := List.cons.inj hfb
          exact ⟨rfl, ys, hfa.trans (congrArg (x :: ·) hrest),
            fun hm => hb.1 (List.mem_cons_of_mem _ hm), Or.inl rfl⟩
        · rw [hfa] at hfb
          obtain ⟨rfl, hrest⟩ := List.cons.inj hfb
          exact ⟨rfl, ys ++ 0x00 :: rb, hfa.trans (congrArg (x :: ·) hrest),
            fun hm => hb.1 (List.mem_cons_of_mem _ hm), Or.inr ⟨rb, rfl⟩⟩
      obtain ⟨rfl, rest, hfield, hbTail⟩ := hy
      exact congrArg (y :: ·) (ih (haTail rest hfield.symm) hbTail)

private theorem ustarCString_pad {xs : List UInt8} (m : Nat) (hnul : 0x00 ∉ xs) :
    UstarCString (xs ++ List.replicate m 0x00) xs := by
  cases m with
  | zero => exact ⟨hnul, Or.inl (by simp)⟩
  | succ m' => exact ⟨hnul, Or.inr ⟨List.replicate m' 0x00, by rw [List.replicate_succ]⟩⟩

private theorem ustarPackedStringField_pad {xs : List UInt8} {width maxLen : Nat}
    (hle : xs.length ≤ maxLen) (hw : maxLen ≤ width) (hnul : 0x00 ∉ xs) :
    UstarPackedStringField width maxLen (xs ++ List.replicate (width - xs.length) 0x00) xs :=
  ⟨hle, hw, hnul, rfl⟩

private theorem stripDirTrailingSlash_toList (bs : ByteArray) :
    (Impl.stripDirTrailingSlash bs).data.toList = stripTrailingSlashBytes bs.data.toList := by
  unfold Impl.stripDirTrailingSlash stripTrailingSlashBytes
  by_cases h1 : 1 < bs.data.toList.length
  · have h1' : 1 < bs.size := by rwa [← ba_len bs]
    simp only [h1', h1, ↓reduceDIte, true_and]
    rw [ba_get bs (bs.size - 1) (by omega), List.getLast?_eq_getElem?]
    simp only [show bs.data.toList.length - 1 = bs.size - 1 by rw [ba_len],
      List.getElem?_eq_getElem (by rw [ba_len]; omega : bs.size - 1 < bs.data.toList.length),
      Option.some.injEq]
    by_cases hsl : bs.data.toList[bs.size - 1]'(by rw [ba_len]; omega) = 0x2F
    · simp [hsl, List.dropLast_eq_take]
    · have hda : bs.data[bs.size - 1]'(by rw [ByteArray.size_data]; omega) ≠ 0x2F := hsl
      simp [hda]
  · have h1' : ¬(1 < bs.size) := by rwa [← ba_len bs]
    simp [h1']

private def segPrefix : Impl.SegKind → List UInt8
  | .empty => []
  | .oneDot => [0x2E]
  | .twoDots => [0x2E, 0x2E]
  | .other => [0x61]

private def SegOk (strict allowParent : Bool) (seg : List UInt8) : Prop :=
  (strict = true → seg ≠ [] ∧ seg ≠ [0x2E]) ∧
  (seg = [0x2E, 0x2E] → allowParent = true)

private theorem segValid_iff (strict allowParent : Bool) (seg : Impl.SegKind) :
    Impl.segValid strict allowParent seg = true ↔ SegOk strict allowParent (segPrefix seg) := by
  cases strict <;> cases allowParent <;> cases seg <;> simp [Impl.segValid, SegOk, segPrefix]

private theorem splitOnSlash_ne_nil (xs : List UInt8) : splitOnSlash xs ≠ [] := by
  induction xs with
  | nil => simp [splitOnSlash]
  | cons b rest _ =>
    unfold splitOnSlash
    split
    · simp
    · split <;> simp

private theorem scanSegRange_iff (strict allowParent : Bool) (bytes : ByteArray)
    (idx rem : Nat) (seg : Impl.SegKind) (h : idx + rem ≤ bytes.size) :
    Impl.scanSegRange strict allowParent bytes idx rem seg = true ↔
      0x00 ∉ byteSlice bytes.data.toList idx rem ∧
      match splitOnSlash (byteSlice bytes.data.toList idx rem) with
      | [] => True
      | first :: rest =>
        SegOk strict allowParent (segPrefix seg ++ first) ∧
        ∀ s ∈ rest, SegOk strict allowParent s := by
  induction rem generalizing idx seg with
  | zero =>
    rw [byteSlice_zero]
    simp [Impl.scanSegRange, splitOnSlash, segValid_iff]
  | succ rem ih =>
    have hilt : idx < bytes.size := by omega
    unfold Impl.scanSegRange
    simp only [hilt, ↓reduceDIte]
    rw [ba_get bytes idx hilt, byteSlice_succ bytes.data.toList idx rem (by rwa [ba_len])]
    generalize bytes.data.toList[idx]'(by rwa [ba_len]) = b
    have ih' := fun s => ih (idx + 1) s (by omega)
    generalize byteSlice bytes.data.toList (idx + 1) rem = suf at ih' ⊢
    by_cases h0 : b = 0x00
    · simp [h0]
    · have h0' : 0x00 ≠ b := Ne.symm h0
      simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
      by_cases hsl : b = 0x2F
      · simp only [hsl, beq_self_eq_true, ↓reduceIte, splitOnSlash]
        cases hsp : splitOnSlash suf with
        | nil => exact absurd hsp (splitOnSlash_ne_nil suf)
        | cons first rest =>
          by_cases hsv : Impl.segValid strict allowParent seg = true
          · have hok := (segValid_iff strict allowParent seg).mp hsv
            simp only [hsv, ↓reduceIte, ih' .empty, hsp, segPrefix,
              List.nil_append, List.append_nil, List.mem_cons]
            exact ⟨fun ⟨hn, hf, hr⟩ => ⟨⟨by decide, hn⟩, hok, fun s hs => hs.elim (· ▸ hf) (hr s)⟩,
              fun ⟨⟨_, hn⟩, _, ha⟩ => ⟨hn, ha first (Or.inl rfl), fun s hs => ha s (Or.inr hs)⟩⟩
          · have hns := mt (segValid_iff strict allowParent seg).mpr hsv
            simp [hsv, hns]
      · simp only [beq_eq_false_iff_ne.mpr hsl, Bool.false_eq_true, ↓reduceIte]
        have hstep : ∀ next : Impl.SegKind,
            (∀ first : List UInt8,
              SegOk strict allowParent (segPrefix next ++ first) ↔
              SegOk strict allowParent (segPrefix seg ++ b :: first)) →
            (Impl.scanSegRange strict allowParent bytes (idx + 1) rem next = true ↔
              (¬0x00 = b ∧ 0x00 ∉ suf) ∧
              match splitOnSlash (b :: suf) with
              | [] => True
              | first :: rest =>
                SegOk strict allowParent (segPrefix seg ++ first) ∧
                ∀ s ∈ rest, SegOk strict allowParent s) := by
          intro next hiff
          cases hsp : splitOnSlash suf with
          | nil => exact absurd hsp (splitOnSlash_ne_nil suf)
          | cons first rest =>
            rw [ih' next, hsp]
            unfold splitOnSlash
            simp only [hsl, ↓reduceIte, hsp, h0', not_false_eq_true, true_and, hiff first]
        by_cases hdot : b = 0x2E
        · subst hdot
          simp only [beq_self_eq_true, ↓reduceIte]
          apply hstep
          intro first
          cases seg <;> cases first with
          | nil => simp [segPrefix, SegOk]
          | cons c cs => cases cs <;> simp [segPrefix, SegOk]
        · simp only [beq_eq_false_iff_ne.mpr hdot, Bool.false_eq_true, ↓reduceIte]
          apply hstep .other
          intro first
          cases seg <;> cases first <;> simp [segPrefix, SegOk, hdot]

private theorem validatePath_iff (a p : Bool) (bytes : ByteArray) :
    Impl.validatePath a p bytes = true ↔ ValidPathBytes a p bytes.data.toList := by
  unfold Impl.validatePath ValidPathBytes
  by_cases h0 : 0 < bytes.size
  · have hex : ∃ b rest, bytes.data.toList = b :: rest := by
      cases h : bytes.data.toList with
      | nil => have := ba_len bytes; rw [h] at this; simp at this; omega
      | cons b rest => exact ⟨b, rest, rfl⟩
    obtain ⟨b, rest, hlist⟩ := hex
    have hb0 : bytes[0]'h0 = b := by rw [ba_get bytes 0 h0]; simp [hlist]
    simp only [h0, ↓reduceDIte, hb0, hlist, ne_eq, reduceCtorEq, not_false_eq_true, List.head?_cons,
      Option.some.injEq, List.mem_cons, not_or, true_and]
    by_cases hsl : b = 0x2F
    · subst hsl
      simp only [beq_self_eq_true, ↓reduceIte, gt_iff_lt, List.cons.injEq, true_and,
        show (0x00 : UInt8) ≠ 0x2F by decide]
      have hlen : bytes.size = rest.length + 1 := by rw [← ba_len bytes, hlist]; rfl
      have hsuf : byteSlice bytes.data.toList 1 (bytes.size - 1) = rest := by
        rw [hlist, hlen, Nat.add_sub_cancel, byteSlice]; simp
      cases rest with
      | nil => simp [hlen]
      | cons b2 rest2 =>
        have hgt : bytes.size > 1 := by simp only [hlen, List.length_cons]; omega
        simp only [hgt, decide_true, Bool.true_and,
          Bool.and_eq_true, reduceCtorEq, not_false_eq_true,
          scanSegRange_iff true p bytes 1 (bytes.size - 1) .empty (by omega), hsuf, segPrefix,
          List.nil_append, forall_const, true_and]
        cases hsp : splitOnSlash (b2 :: rest2) with
        | nil => exact absurd hsp (splitOnSlash_ne_nil _)
        | cons f rs =>
          simp only [SegOk, true_implies, List.mem_cons]
          constructor
          · rintro ⟨ha, hnul, hf, hr⟩
            exact ⟨hnul, ha, fun s hs => hs.elim (fun he => he ▸ ⟨hf.1.1, hf.1.2, hf.2⟩)
              (fun hm => let h := hr s hm; ⟨h.1.1, h.1.2, h.2⟩)⟩
          · rintro ⟨hnul, ha, hall⟩
            have hf := hall f (Or.inl rfl)
            exact ⟨ha, hnul, ⟨⟨hf.1, hf.2.1⟩, hf.2.2⟩,
              fun s hs => let h := hall s (Or.inr hs); ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
    · have hsuf : byteSlice bytes.data.toList 0 bytes.size = b :: rest := by
        rw [← hlist, ← ba_len bytes, byteSlice_full]
      have hmatch : (match b :: rest with | 0x2F :: r => r | _ => b :: rest) = b :: rest := by
        split <;> simp_all
      simp only [beq_eq_false_iff_ne.mpr hsl, Bool.false_eq_true, ↓reduceIte,
        scanSegRange_iff true p bytes 0 bytes.size .empty (by omega), hsuf, segPrefix,
        List.nil_append, List.cons.injEq, hsl, false_and, not_false_eq_true, false_implies, true_and]
      rw [congrArg splitOnSlash hmatch]
      cases hsp : splitOnSlash (b :: rest) with
      | nil => exact absurd hsp (splitOnSlash_ne_nil _)
      | cons f rs =>
        simp only [SegOk, true_implies, List.mem_cons]
        constructor
        · rintro ⟨hnul, hf, hr⟩
          exact ⟨not_or.mp hnul, fun s hs => hs.elim (fun he => he ▸ ⟨hf.1.1, hf.1.2, hf.2⟩)
            (fun hm => let h := hr s hm; ⟨h.1.1, h.1.2, h.2⟩)⟩
        · rintro ⟨hnul, hall⟩
          have hf := hall f (Or.inl rfl)
          exact ⟨not_or.mpr hnul, ⟨⟨hf.1, hf.2.1⟩, hf.2.2⟩,
            fun s hs => let h := hall s (Or.inr hs); ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  · have hnil : bytes.data.toList = [] := List.eq_nil_of_length_eq_zero (by rw [ba_len]; omega)
    simp [h0, hnil]

private theorem validateLinkTarget_iff (a p : Bool) (bytes : ByteArray) :
    Impl.validateLinkTarget a p bytes = true ↔ ValidLinkTargetBytes a p bytes.data.toList := by
  unfold Impl.validateLinkTarget ValidLinkTargetBytes
  by_cases h0 : 0 < bytes.size
  · have hex : ∃ b rest, bytes.data.toList = b :: rest := by
      cases h : bytes.data.toList with
      | nil => have := ba_len bytes; rw [h] at this; simp at this; omega
      | cons b rest => exact ⟨b, rest, rfl⟩
    obtain ⟨b, rest, hlist⟩ := hex
    have hb0 : bytes[0]'h0 = b := by rw [ba_get bytes 0 h0]; simp [hlist]
    have hsuf : byteSlice bytes.data.toList 0 bytes.size = b :: rest := by
      rw [← hlist, ← ba_len bytes, byteSlice_full]
    have hscan := scanSegRange_iff false p bytes 0 bytes.size .empty (by omega)
    rw [hsuf] at hscan
    simp only [h0, ↓reduceDIte, hb0]
    rw [hlist]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, List.head?_cons, Option.some.injEq, true_and]
    by_cases hsl : b = 0x2F
    · simp only [hsl, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, true_implies, hscan, segPrefix,
        List.nil_append]
      cases hsp : splitOnSlash (0x2F :: rest) with
      | nil => exact absurd hsp (splitOnSlash_ne_nil _)
      | cons f rs =>
        simp only [SegOk, Bool.false_eq_true, false_implies, true_and, List.mem_cons]
        exact ⟨fun ⟨ha, hn, hf, hr⟩ => ⟨hn, ha, fun s hs => hs.elim (· ▸ hf) (hr s)⟩,
          fun ⟨hn, ha, hall⟩ => ⟨ha, hn, hall f (Or.inl rfl), fun s hs => hall s (Or.inr hs)⟩⟩
    · simp only [beq_eq_false_iff_ne.mpr hsl, Bool.false_eq_true, ↓reduceIte, hsl, false_implies,
        true_and, hscan, segPrefix, List.nil_append]
      cases hsp : splitOnSlash (b :: rest) with
      | nil => exact absurd hsp (splitOnSlash_ne_nil _)
      | cons f rs =>
        simp only [SegOk, Bool.false_eq_true, false_implies, true_and, List.mem_cons]
        exact ⟨fun ⟨hn, hf, hr⟩ => ⟨hn, fun s hs => hs.elim (· ▸ hf) (hr s)⟩,
          fun ⟨hn, hall⟩ => ⟨hn, hall f (Or.inl rfl), fun s hs => hall s (Or.inr hs)⟩⟩
  · have hnil : bytes.data.toList = [] := List.eq_nil_of_length_eq_zero (by rw [ba_len]; omega)
    simp [h0, hnil]

private theorem validPathBytes_mono {a1 a2 p1 p2 : Bool} {bs : List UInt8}
    (ha : a1 = true → a2 = true) (hp : p1 = true → p2 = true)
    (hv : ValidPathBytes a1 p1 bs) : ValidPathBytes a2 p2 bs :=
  ⟨hv.1, hv.2.1, hv.2.2.1, fun h => ha (hv.2.2.2.1 h), fun seg hs =>
    let h := hv.2.2.2.2 seg hs; ⟨h.1, h.2.1, fun h2 => hp (h.2.2 h2)⟩⟩

private theorem validLinkTargetBytes_mono {a1 a2 p1 p2 : Bool} {bs : List UInt8}
    (ha : a1 = true → a2 = true) (hp : p1 = true → p2 = true)
    (hv : ValidLinkTargetBytes a1 p1 bs) : ValidLinkTargetBytes a2 p2 bs :=
  ⟨hv.1, hv.2.1, fun h => ha (hv.2.2.1 h), fun seg hs h2 => hp (hv.2.2.2 seg hs h2)⟩

private theorem getLast_splitOnSlash_of_last_slash (xs : List UInt8)
    (h : xs.getLast? = some 0x2F) : (splitOnSlash xs).getLast? = some [] := by
  induction xs with
  | nil => simp at h
  | cons b rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      subst h
      rfl
    | cons b2 rest2 =>
      rw [List.getLast?_cons_cons] at h
      have hlast := ih h
      unfold splitOnSlash
      split
      · cases hsp : splitOnSlash (b2 :: rest2) with
        | nil => exact absurd hsp (splitOnSlash_ne_nil _)
        | cons seg segs => rw [List.getLast?_cons_cons, ← hsp]; exact hlast
      · cases hsp : splitOnSlash (b2 :: rest2) with
        | nil => exact absurd hsp (splitOnSlash_ne_nil _)
        | cons seg segs =>
          rw [hsp] at hlast
          cases segs with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlast
            have : (b2 :: rest2).getLast? ≠ some 0x2F := by
              cases rest2 with
              | nil =>
                simp only [List.getLast?_singleton, ne_eq, Option.some.injEq]
                intro hb2; subst hb2; simp [splitOnSlash] at hsp
              | cons b3 rest3 =>
                unfold splitOnSlash at hsp
                by_cases hb2 : b2 = 0x2F
                · simp only [hb2, ↓reduceIte] at hsp
                  exact absurd (List.cons.inj hsp).2 (splitOnSlash_ne_nil _)
                · simp only [hb2, ↓reduceIte] at hsp
                  cases hsp3 : splitOnSlash (b3 :: rest3) with
                  | nil => exact absurd hsp3 (splitOnSlash_ne_nil _)
                  | cons s3 ss3 =>
                    rw [hsp3] at hsp
                    have := (List.cons.inj hsp).1
                    rw [hlast] at this
                    cases this
            exact absurd h this
          | cons s2 ss => rw [List.getLast?_cons_cons] at hlast ⊢; exact hlast

private theorem nil_mem_splitOnSlash_of_last_slash (xs : List UInt8)
    (h : xs.getLast? = some 0x2F) : [] ∈ splitOnSlash xs :=
  List.mem_of_getLast? (getLast_splitOnSlash_of_last_slash xs h)

private theorem stripTrailingSlashBytes_of_valid {a p : Bool} {bs : List UInt8}
    (hv : ValidPathBytes a p bs) : stripTrailingSlashBytes bs = bs := by
  unfold stripTrailingSlashBytes
  split
  · rename_i hc
    obtain ⟨h1, hlast⟩ := hc
    cases bs with
    | nil => simp at h1
    | cons b rest =>
      by_cases hb : b = 0x2F
      · subst hb
        cases rest with
        | nil => simp at h1
        | cons b2 rest2 =>
          rw [List.getLast?_cons_cons] at hlast
          have hmem := nil_mem_splitOnSlash_of_last_slash (b2 :: rest2) hlast
          exact absurd rfl (hv.2.2.2.2 [] hmem).1
      · have hmem := nil_mem_splitOnSlash_of_last_slash (b :: rest) hlast
        have hbody := hv.2.2.2.2 []
        have hmatch : (match b :: rest with | 0x2F :: r => r | _ => b :: rest) = b :: rest := by
          split <;> simp_all
        rw [hmatch] at hbody
        exact absurd rfl (hbody hmem).1
  · rfl

private def IsValidSplitIdx (bs : List UInt8) (k : Nat) : Prop :=
  1 ≤ k ∧ k ≤ 155 ∧ 1 ≤ bs.length - k - 1 ∧ bs.length - k - 1 ≤ 100 ∧ bs[k]? = some 0x2F

private theorem isValidSplitIdx_of_append {bs p n : List UInt8}
    (heq : bs = p ++ 0x2F :: n) (hp1 : 1 ≤ p.length) (hp2 : p.length ≤ 155)
    (hn1 : 1 ≤ n.length) (hn2 : n.length ≤ 100) :
    p.length < bs.length ∧ IsValidSplitIdx bs p.length := by
  have hlen : bs.length = p.length + 1 + n.length := by simp [heq]; omega
  refine ⟨by omega, hp1, hp2, by omega, by omega, ?_⟩
  simp [heq]

private theorem findRightSlashRange_spec (bytes : ByteArray) (idx rem : Nat)
    (best : Option Nat) (h : idx + rem ≤ bytes.size)
    (hbestSome : ∀ k, best = some k → IsValidSplitIdx bytes.data.toList k)
    (hbestMax : ∀ j, j < idx → IsValidSplitIdx bytes.data.toList j →
      ∃ k, best = some k ∧ j ≤ k) :
    match Impl.findRightSlashRange bytes bytes.size idx best rem with
    | none => ∀ j, j < idx + rem → ¬ IsValidSplitIdx bytes.data.toList j
    | some out =>
      IsValidSplitIdx bytes.data.toList out ∧
      ∀ j, j < idx + rem → IsValidSplitIdx bytes.data.toList j → j ≤ out := by
  have hlen : bytes.data.toList.length = bytes.size := ba_len bytes
  induction rem generalizing idx best with
  | zero =>
    unfold Impl.findRightSlashRange
    cases best with
    | none =>
      intro j hj hval
      obtain ⟨_, hcontra, _⟩ := hbestMax j (by omega) hval
      cases hcontra
    | some out =>
      refine ⟨hbestSome out rfl, fun j hj hval => ?_⟩
      obtain ⟨k, hk, hle⟩ := hbestMax j (by omega) hval
      cases hk
      exact hle
  | succ rem ih =>
    have hilt : idx < bytes.size := by omega
    unfold Impl.findRightSlashRange
    simp only [hilt, ↓reduceDIte]
    have hcond :
        (decide (1 ≤ idx) && decide (idx ≤ 155) && (bytes[idx] == 0x2F) &&
          decide (1 ≤ bytes.size - idx - 1) && decide (bytes.size - idx - 1 ≤ 100)) = true ↔
        IsValidSplitIdx bytes.data.toList idx := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ba_get bytes idx hilt,
        IsValidSplitIdx, hlen, List.getElem?_eq_getElem (by omega : idx < bytes.data.toList.length),
        Option.some.injEq]
      exact ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨h1, h2, h4, h5, h3⟩,
        fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨⟨h1, h2⟩, h5⟩, h3⟩, h4⟩⟩
    by_cases hc : IsValidSplitIdx bytes.data.toList idx
    · simp only [hcond.mpr hc, ↓reduceIte]
      have hres := ih (idx + 1) (some idx) (by omega)
        (fun k hk => (Option.some.inj hk) ▸ hc)
        (fun j hj _ => ⟨idx, rfl, by omega⟩)
      simpa [Nat.add_assoc, Nat.add_comm 1 rem] using hres
    · have hcF :
          (decide (1 ≤ idx) && decide (idx ≤ 155) && (bytes[idx] == 0x2F) &&
            decide (1 ≤ bytes.size - idx - 1) && decide (bytes.size - idx - 1 ≤ 100)) = false :=
        Bool.eq_false_iff.mpr (mt hcond.mp hc)
      simp only [hcF, Bool.false_eq_true, ↓reduceIte]
      have hres := ih (idx + 1) best (by omega) hbestSome
        (fun j hj hval => if hje : j = idx then absurd (hje ▸ hval) hc else hbestMax j (by omega) hval)
      simpa [Nat.add_assoc, Nat.add_comm 1 rem] using hres

private theorem splitPathBounds_spec {bs : ByteArray}
    (hne : bs.data.toList ≠ []) (hnul : 0x00 ∉ bs.data.toList) :
    match Impl.splitPathBounds bs with
    | .error e =>
      e = .fieldTooLong ∧ ∀ pfx name, ¬ UstarCanonicalPathSplit bs.data.toList pfx name
    | .ok (pfxLen, nameStart) =>
      let pfx := byteSlice bs.data.toList 0 pfxLen
      let name := byteSlice bs.data.toList nameStart (bs.size - nameStart)
      pfxLen ≤ bs.size ∧ nameStart ≤ bs.size ∧
        pfxLen ≤ 155 ∧ name ≠ [] ∧ bs.size - nameStart ≤ 100 ∧
        0x00 ∉ pfx ∧ 0x00 ∉ name ∧
        UstarCanonicalPathSplit bs.data.toList pfx name ∧
        (if pfx = [] then name else pfx ++ 0x2F :: name) = bs.data.toList := by
  have hlen : bs.data.toList.length = bs.size := ba_len bs
  unfold Impl.splitPathBounds
  dsimp only
  by_cases h100 : bs.size ≤ 100
  · simp only [h100, ↓reduceIte]
    have hfull : byteSlice bs.data.toList 0 bs.size = bs.data.toList := by
      rw [← hlen, byteSlice_full]
    have hpos : 1 ≤ bs.data.toList.length := Nat.pos_of_ne_zero (mt List.eq_nil_of_length_eq_zero hne)
    refine ⟨Nat.zero_le _, Nat.zero_le _, by decide, by rwa [Nat.sub_zero, hfull], by omega,
      by simp [byteSlice_zero], by rwa [Nat.sub_zero, hfull], ?_, by rw [byteSlice_zero, Nat.sub_zero, hfull]; rfl⟩
    simp [UstarCanonicalPathSplit, hlen, h100, byteSlice_zero, hfull]
    omega
  · simp only [h100, ↓reduceIte]
    have hnot100 : ¬ bs.data.toList.length ≤ 100 := by omega
    by_cases h256 : bs.size > 256
    · simp only [h256, ↓reduceIte]
      refine ⟨trivial, fun pfx name hs => ?_⟩
      simp only [UstarCanonicalPathSplit, hnot100, ↓reduceIte] at hs
      have hcatLen := congrArg List.length hs.2.2.2.2.1
      simp only [List.length_append, List.length_cons] at hcatLen
      omega
    · simp only [h256, ↓reduceIte]
      have hfSpec := findRightSlashRange_spec bs 0 bs.size none (by omega)
        (fun _ h => by cases h) (fun _ hj => by omega)
      cases hf : Impl.findRightSlashRange bs bs.size 0 none bs.size with
      | none =>
        rw [hf, Nat.zero_add] at hfSpec
        refine ⟨rfl, fun pfx name hs => ?_⟩
        simp only [UstarCanonicalPathSplit, hnot100, ↓reduceIte] at hs
        obtain ⟨hp1, hp2, hn1, hn2, hcat, _⟩ := hs
        obtain ⟨hlt, hval⟩ := isValidSplitIdx_of_append hcat hp1 hp2 hn1 hn2
        exact hfSpec pfx.length (by omega) hval
      | some idx =>
        rw [hf, Nat.zero_add] at hfSpec
        obtain ⟨⟨h1, h2, h3, h4, hget⟩, hmax⟩ := hfSpec
        have hidxLt : idx < bs.data.toList.length := by omega
        rw [List.getElem?_eq_getElem hidxLt, Option.some.injEq] at hget
        have hpLen : (byteSlice bs.data.toList 0 idx).length = idx := byteSlice_length (by omega)
        have hnLen : (byteSlice bs.data.toList (idx + 1) (bs.size - (idx + 1))).length =
            bs.size - (idx + 1) := byteSlice_length (by omega)
        have hcat : byteSlice bs.data.toList 0 idx ++
            0x2F :: byteSlice bs.data.toList (idx + 1) (bs.size - (idx + 1)) = bs.data.toList := by
          rw [byteSlice, byteSlice, List.drop_zero,
            show bs.size - (idx + 1) = (bs.data.toList.drop (idx + 1)).length by simp [hlen],
            List.take_length, ← hget, ← List.drop_eq_getElem_cons hidxLt, List.take_append_drop]
        have hpne : byteSlice bs.data.toList 0 idx ≠ [] := by
          intro he; rw [he, List.length_nil] at hpLen; omega
        have hnne : byteSlice bs.data.toList (idx + 1) (bs.size - (idx + 1)) ≠ [] := by
          intro he; rw [he, List.length_nil] at hnLen; omega
        refine ⟨by omega, by omega, h2, hnne, by omega, ?_, ?_, ?_, by simp [hpne, hcat]⟩
        · intro hm; exact hnul (hcat ▸ List.mem_append_left _ hm)
        · intro hm; exact hnul (hcat ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hm))
        · simp only [UstarCanonicalPathSplit, hnot100, ↓reduceIte, hpLen, hnLen]
          refine ⟨h1, h2, by omega, by omega, hcat.symm, fun p n hpn hp1 hp2 hn1 hn2 => ?_⟩
          obtain ⟨hlt, hval⟩ := isValidSplitIdx_of_append hpn hp1 hp2 hn1 hn2
          exact hmax p.length (by omega) hval

private def listPayloadBytes : List TarEntry → Nat
  | [] => 0
  | e :: rest => entryPayloadSize e.payload + listPayloadBytes rest

private theorem listPayloadBytes_eq_total (entries : Array TarEntry) :
    listPayloadBytes entries.toList = totalPayloadBytes entries := by
  have go (xs : List TarEntry) (acc : Nat) :
      acc + listPayloadBytes xs = xs.foldl (fun s e => s + entryPayloadSize e.payload) acc := by
    induction xs generalizing acc with
    | nil => simp [listPayloadBytes]
    | cons e rest ih => simp [listPayloadBytes, ← ih, Nat.add_assoc]
  simpa [totalPayloadBytes, ← Array.foldl_toList] using go entries.toList 0

private theorem isZeroRange_iff_le (bytes : ByteArray) (idx rem : Nat)
    (h : idx ≤ bytes.size) :
    Impl.isZeroRange bytes idx rem = true ↔
      idx + rem ≤ bytes.size ∧ AllZeroBytes (byteSlice bytes.data.toList idx rem) := by
  induction rem generalizing idx with
  | zero => exact ⟨fun _ => ⟨by omega, by simp [byteSlice, AllZeroBytes]⟩, fun _ => rfl⟩
  | succ rem ih =>
    unfold Impl.isZeroRange
    by_cases hilt : idx < bytes.size
    · simp only [hilt, ↓reduceDIte]
      rw [ba_get bytes idx hilt, byteSlice_succ bytes.data.toList idx rem (by rwa [ba_len])]
      by_cases hz : bytes.data.toList[idx]'(by rwa [ba_len]) = 0x00
      · simp only [hz, beq_self_eq_true, ↓reduceIte, ih (idx + 1) (by omega), AllZeroBytes, List.mem_cons]
        exact ⟨fun ⟨hle, hall⟩ => ⟨by omega, fun b hb => hb.elim id (hall b)⟩,
          fun ⟨hle, hall⟩ => ⟨by omega, fun b hb => hall b (Or.inr hb)⟩⟩
      · simp only [beq_eq_false_iff_ne.mpr hz, Bool.false_eq_true, ↓reduceIte, false_iff, not_and]
        intro _ hall
        exact hz (hall _ List.mem_cons_self)
    · simp only [hilt, ↓reduceDIte, Bool.false_eq_true, false_iff, not_and]
      omega

private theorem decodeEntry_sound (opts : UnpackOptions) (bytes : ByteArray)
    (off totalBytes entryCount nextOff nextTotal : Nat) (entry : TarEntry)
    (hoff : off + 512 ≤ bytes.size)
    (hnz : ¬ AllZeroBytes (byteSlice bytes.data.toList off 512))
    (hdec : Impl.decodeEntry opts bytes off totalBytes entryCount = .ok (entry, nextOff, nextTotal)) :
    let hdr := byteSlice bytes.data.toList off 512
    entryCount < opts.maxEntries ∧
    nextTotal = totalBytes + entryPayloadSize entry.payload ∧
    (totalBytes ≤ opts.maxTotalBytes → nextTotal ≤ opts.maxTotalBytes) ∧
    nextOff ≤ bytes.size ∧
    ((∃ data pad,
        UstarHeader opts hdr entry data.length ∧
        entry.payload = .regular (ByteArray.mk (Array.mk data)) ∧
        pad.length = ustarPadLen data.length ∧
        AllZeroBytes pad ∧
        nextOff = off + 512 + data.length + pad.length ∧
        bytes.data.toList.drop off = hdr ++ data ++ pad ++ bytes.data.toList.drop nextOff) ∨
     (UstarHeader opts hdr entry 0 ∧
        (entry.payload = .directory ∨ ∃ target, entry.payload = .symlink target) ∧
        nextOff = off + 512 ∧
        bytes.data.toList.drop off = hdr ++ bytes.data.toList.drop nextOff)) := by
  have hlen : bytes.data.toList.length = bytes.size := ba_len bytes
  let hdr := byteSlice bytes.data.toList off 512
  have hhdrLen : hdr.length = 512 := byteSlice_length (by omega)
  unfold Impl.decodeEntry at hdec
  simp only [hoff, ↓reduceDIte] at hdec
  cases hmv : Impl.hasUstarMagicVersion bytes off
  · simp [hmv] at hdec
  simp only [hmv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec
  obtain ⟨hmag, hver⟩ := (hasUstarMagicVersion_iff bytes off hoff).mp hmv
  cases hchk : Impl.parseOctalRange bytes (off + 148) 8 with
  | none => simp [hchk] at hdec
  | some expectedSum =>
    simp only [hchk] at hdec
    have hchkSpec := (parseOctalRange_iff bytes (off + 148) 8 expectedSum (by omega)).mp hchk
    rw [← byteSlice_sub bytes.data.toList off 148 8 512 (by omega)] at hchkSpec
    have hsumEq : Impl.sumRange bytes (off + 156) 356 (Impl.sumRange bytes off 148 256) =
        headerChecksum hdr := by
      rw [sumRange_eq bytes off 148 256 (by omega), sumRange_eq bytes (off + 156) 356 _ (by omega)]
      simp only [headerChecksum, hdr, byteSlice_sub _ off 0 148 512 (by omega),
        byteSlice_sub _ off 156 356 512 (by omega), Nat.add_zero]
      omega
    rw [hsumEq] at hdec
    by_cases hsumNe : (headerChecksum hdr != expectedSum) = true
    · simp [hsumNe] at hdec
    simp only [hsumNe, Bool.false_eq_true, ↓reduceIte] at hdec
    have hsumMatch : expectedSum = headerChecksum hdr := (bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hsumNe)).symm
    subst hsumMatch
    by_cases hcnt : entryCount ≥ opts.maxEntries
    · simp [hcnt] at hdec
    simp only [hcnt, ↓reduceIte] at hdec
    cases hmo : Impl.parseOctalRange bytes (off + 100) 8 with
    | none => simp [hmo] at hdec
    | some modeNat =>
      cases hui : Impl.parseOctalRange bytes (off + 108) 8 with
      | none => simp [hmo, hui] at hdec
      | some uid =>
        cases hgi : Impl.parseOctalRange bytes (off + 116) 8 with
        | none => simp [hmo, hui, hgi] at hdec
        | some gid =>
          cases hsi : Impl.parseOctalRange bytes (off + 124) 12 with
          | none => simp [hmo, hui, hgi, hsi] at hdec
          | some size =>
            cases hmt : Impl.parseOctalRange bytes (off + 136) 12 with
            | none => simp [hmo, hui, hgi, hsi, hmt] at hdec
            | some mtime =>
              simp only [hmo, hui, hgi, hsi, hmt] at hdec
              by_cases hmodeBad : modeNat ≥ Impl.maxMode
              · simp [hmodeBad] at hdec
              simp only [hmodeBad, ↓reduceIte] at hdec
              have hmodeSpec := (parseOctalRange_iff bytes (off + 100) 8 modeNat (by omega)).mp hmo
              have huidSpec := (parseOctalRange_iff bytes (off + 108) 8 uid (by omega)).mp hui
              have hgidSpec := (parseOctalRange_iff bytes (off + 116) 8 gid (by omega)).mp hgi
              have hsizeSpec := (parseOctalRange_iff bytes (off + 124) 12 size (by omega)).mp hsi
              have hmtimeSpec := (parseOctalRange_iff bytes (off + 136) 12 mtime (by omega)).mp hmt
              rw [← byteSlice_sub bytes.data.toList off 100 8 512 (by omega)] at hmodeSpec
              rw [← byteSlice_sub bytes.data.toList off 108 8 512 (by omega)] at huidSpec
              rw [← byteSlice_sub bytes.data.toList off 116 8 512 (by omega)] at hgidSpec
              rw [← byteSlice_sub bytes.data.toList off 124 12 512 (by omega)] at hsizeSpec
              rw [← byteSlice_sub bytes.data.toList off 136 12 512 (by omega)] at hmtimeSpec
              let tf := bytes[off + 156]
              have htfSlice : byteSlice hdr 156 1 = [tf] := by
                rw [byteSlice_sub _ off 156 1 512 (by omega), byteSlice_eq_getElem (by omega)]
                rfl
              cases hpay : Impl.decodePayload opts bytes off totalBytes size bytes[off + 156] with
              | error e => simp [hpay] at hdec
              | ok res =>
                rcases res with ⟨payload, nOff, nTot, isDir⟩
                simp only [hpay] at hdec
                obtain ⟨nameLen, hnameRes, hnameLe, hnameCs⟩ :=
                  cStringLenGo_spec bytes off 100 0 (by omega)
                simp only [hnameRes, Nat.zero_add] at hdec
                by_cases hn0 : (nameLen == 0) = true
                · simp [hn0] at hdec
                simp only [hn0, Bool.false_eq_true, ↓reduceIte] at hdec
                obtain ⟨pfxLen, hpfxRes, hpfxLe, hpfxCs⟩ :=
                  cStringLenGo_spec bytes (off + 345) 155 0 (by omega)
                simp only [hpfxRes, Nat.zero_add] at hdec
                let nameBytes := byteSlice bytes.data.toList off nameLen
                let prefixBytes := byteSlice bytes.data.toList (off + 345) pfxLen
                have hnameNe : nameBytes ≠ [] := by
                  intro he; have := congrArg List.length he
                  rw [byteSlice_length (by omega)] at this
                  exact hn0 (beq_iff_eq.mpr this)
                let combinedBA : ByteArray :=
                  if pfxLen == 0 then
                    bytes.extract off (off + nameLen)
                  else
                    let buf := ByteArray.emptyWithCapacity (pfxLen + 1 + nameLen)
                    Impl.pushRange bytes ((Impl.pushRange bytes buf (off + 345) pfxLen).push 0x2F) off nameLen
                have hcombEq : combinedBA.data.toList =
                    if prefixBytes = [] then nameBytes else prefixBytes ++ 0x2F :: nameBytes := by
                  by_cases hp0 : pfxLen = 0
                  · simp only [combinedBA, hp0, beq_self_eq_true, ↓reduceIte, ba_extract,
                      Nat.add_sub_cancel_left, prefixBytes, byteSlice_zero, nameBytes]
                  · have hpne : prefixBytes ≠ [] := by
                      intro he; have hl0 := congrArg List.length he
                      rw [byteSlice_length (by omega), List.length_nil] at hl0
                      exact hp0 hl0
                    simp only [combinedBA, beq_eq_false_iff_ne.mpr hp0, Bool.false_eq_true, ↓reduceIte, hpne]
                    rw [pushRange_toList bytes _ off nameLen (by omega), ba_push,
                      pushRange_toList bytes _ (off + 345) pfxLen (by omega), ba_emptyWithCapacity]
                    simp [prefixBytes, nameBytes]
                let pathBA := if isDir = true then Impl.stripDirTrailingSlash combinedBA else combinedBA
                have hpathListEq : pathBA.data.toList =
                    let combined := if prefixBytes = [] then nameBytes else prefixBytes ++ 0x2F :: nameBytes
                    if isDir = true then stripTrailingSlashBytes combined else combined := by
                  cases isDir <;> simp [pathBA, stripDirTrailingSlash_toList, hcombEq]
                change (if !Impl.validatePath opts.allowAbsolute opts.allowParentTraversal pathBA then _ else _) = _ at hdec
                cases hvp : Impl.validatePath opts.allowAbsolute opts.allowParentTraversal pathBA
                · simp [hvp] at hdec
                simp only [hvp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec
                have hpathValid := (validatePath_iff opts.allowAbsolute opts.allowParentTraversal pathBA).mp hvp
                rw [hpathListEq] at hpathValid
                let unameBA := Impl.readCStringRange bytes (off + 265) 32
                let gnameBA := Impl.readCStringRange bytes (off + 297) 32
                change (match String.fromUTF8? pathBA, String.fromUTF8? unameBA, String.fromUTF8? gnameBA with
                  | some _, some _, some _ => _ | _, _, _ => _) = _ at hdec
                cases hup : String.fromUTF8? pathBA with
                | none => simp [hup] at hdec
                | some path =>
                  cases huu : String.fromUTF8? unameBA with
                  | none => simp [hup, huu] at hdec
                  | some uname =>
                    cases hug : String.fromUTF8? gnameBA with
                    | none => simp [hup, huu, hug] at hdec
                    | some gname =>
                      simp only [hup, huu, hug, Except.ok.injEq, Prod.mk.injEq] at hdec
                      obtain ⟨rfl, rfl, rfl⟩ := hdec
                      have hpathUtf : Utf8String pathBA.data.toList path := by
                        simpa [Utf8String] using hup
                      rw [hpathListEq] at hpathUtf
                      have hunameCs := readCStringRange_spec bytes (off + 265) 32 (by omega)
                      have hgnameCs := readCStringRange_spec bytes (off + 297) 32 (by omega)
                      rw [show byteSlice bytes.data.toList off 100 = byteSlice hdr 0 100 by
                        rw [byteSlice_sub bytes.data.toList off 0 100 512 (by omega), Nat.add_zero]] at hnameCs
                      rw [← byteSlice_sub bytes.data.toList off 345 155 512 (by omega)] at hpfxCs
                      rw [← byteSlice_sub bytes.data.toList off 265 32 512 (by omega)] at hunameCs
                      rw [← byteSlice_sub bytes.data.toList off 297 32 512 (by omega)] at hgnameCs
                      have hunameUtf : Utf8String unameBA.data.toList uname := by
                        simpa [Utf8String] using huu
                      have hgnameUtf : Utf8String gnameBA.data.toList gname := by
                        simpa [Utf8String] using hug
                      have mkHdr :
                          ((byteSlice hdr 156 1 = [0x30] ∨ byteSlice hdr 156 1 = [0x00]) ∧
                            (∃ data, payload = .regular data ∧ data.size = size) ∧
                            isDir = false ∨
                           byteSlice hdr 156 1 = [0x35] ∧
                            size = 0 ∧
                            payload = .directory ∧
                            isDir = true ∨
                           byteSlice hdr 156 1 = [0x32] ∧
                            size = 0 ∧
                            (∃ linkBytes target,
                              UstarCString (byteSlice hdr 157 100) linkBytes ∧
                              ValidLinkTargetBytes opts.allowAbsolute opts.allowParentTraversal linkBytes ∧
                              Utf8String linkBytes target ∧
                              payload = .symlink target) ∧
                            isDir = false) →
                          UstarHeader opts hdr (TarEntry.mk path payload (UInt16.ofNat modeNat)
                            uid gid mtime uname gname) size := by
                        intro hkind
                        exact ⟨hhdrLen, hnz, hmag, hver, hchkSpec, modeNat, nameBytes, prefixBytes,
                          unameBA.data.toList, gnameBA.data.toList, isDir, hmodeSpec,
                          by unfold Impl.maxMode at hmodeBad; omega, rfl, huidSpec, hgidSpec,
                          hsizeSpec, hmtimeSpec, hkind, hnameCs, hnameNe, hpfxCs,
                          ⟨hpathValid, hpathUtf⟩, hunameCs, hunameUtf, hgnameCs, hgnameUtf⟩
                      unfold Impl.decodePayload at hpay
                      dsimp only at hpay
                      by_cases hreg : (bytes[off + 156] == 0x30 || bytes[off + 156] == 0x00) = true
                      · simp only [hreg, ↓reduceIte] at hpay
                        by_cases htb : totalBytes + size > opts.maxTotalBytes
                        · simp [htb] at hpay
                        simp only [htb, ↓reduceIte] at hpay
                        by_cases hno : off + 512 + size + Impl.padLen size > bytes.size
                        · simp [hno] at hpay
                        simp only [hno, ↓reduceIte] at hpay
                        cases hzp : Impl.isZeroRange bytes (off + 512 + size) (Impl.padLen size)
                        · simp [hzp] at hpay
                        simp only [hzp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                          Except.ok.injEq, Prod.mk.injEq] at hpay
                        obtain ⟨rfl, rfl, rfl, rfl⟩ := hpay
                        have ⟨_, hpadZero⟩ := (isZeroRange_iff_le bytes (off + 512 + size) (Impl.padLen size) (by omega)).mp hzp
                        let dataBA := bytes.extract (off + 512) (off + 512 + size)
                        let data := dataBA.data.toList
                        let pad := byteSlice bytes.data.toList (off + 512 + size) (Impl.padLen size)
                        have hdataEq : data = byteSlice bytes.data.toList (off + 512) size := by
                          simp [data, dataBA, ba_extract]
                        have hdataLen : data.length = size := by
                          rw [hdataEq, byteSlice_length (by omega)]
                        have hdataSize : dataBA.size = size := by rw [← ba_len dataBA]; exact hdataLen
                        have hpadLen : pad.length = ustarPadLen data.length := by
                          rw [byteSlice_length (by omega), hdataLen]; rfl
                        have htfOr : byteSlice hdr 156 1 = [0x30] ∨ byteSlice hdr 156 1 = [0x00] := by
                          simp only [Bool.or_eq_true, beq_iff_eq] at hreg
                          have htf' : byteSlice hdr 156 1 = [bytes[off + 156]] := htfSlice
                          rcases hreg with h | h <;> simp [htf', h]
                        have hdrop : bytes.data.toList.drop off =
                            hdr ++ data ++ pad ++ bytes.data.toList.drop (off + 512 + size + pad.length) := by
                          have hpl : pad.length = Impl.padLen size := byteSlice_length (by omega)
                          have hd1 : bytes.data.toList.drop off = hdr ++ bytes.data.toList.drop (off + 512) := by
                            simp only [hdr, byteSlice, show bytes.data.toList.drop (off + 512) =
                              (bytes.data.toList.drop off).drop 512 by rw [List.drop_drop]]
                            exact (List.take_append_drop 512 _).symm
                          have hd2 : bytes.data.toList.drop (off + 512) = data ++ bytes.data.toList.drop (off + 512 + size) := by
                            simp only [hdataEq, byteSlice, show bytes.data.toList.drop (off + 512 + size) =
                              (bytes.data.toList.drop (off + 512)).drop size by rw [List.drop_drop]]
                            exact (List.take_append_drop size _).symm
                          have hd3 : bytes.data.toList.drop (off + 512 + size) = pad ++ bytes.data.toList.drop (off + 512 + size + pad.length) := by
                            rw [hpl, show bytes.data.toList.drop (off + 512 + size + Impl.padLen size) =
                              (bytes.data.toList.drop (off + 512 + size)).drop (Impl.padLen size) by rw [List.drop_drop]]
                            exact (List.take_append_drop (Impl.padLen size) _).symm
                          rw [hd1, hd2, hd3, List.append_assoc, List.append_assoc]
                        have hpsEq : entryPayloadSize (EntryPayload.regular dataBA) = size := hdataSize
                        have hpadEqNat : Impl.padLen size = pad.length := by
                          rw [hpadLen, hdataLen]; rfl
                        have hoffEq : off + 512 + size + Impl.padLen size = off + 512 + data.length + pad.length := by
                          rw [hdataLen, hpadEqNat]
                        refine ⟨by omega, by rw [hpsEq], fun _ => by omega,
                          by omega, Or.inl ⟨data, pad, ?_, reg_mk_toList dataBA, hpadLen, hpadZero, hoffEq, ?_⟩⟩
                        · rw [hdataLen]
                          exact mkHdr (Or.inl ⟨htfOr, ⟨dataBA, rfl, hdataSize⟩, rfl⟩)
                        · rw [show off + 512 + size + Impl.padLen size = off + 512 + size + pad.length from by
                            rw [hpadLen, hdataLen]; rfl]
                          exact hdrop
                      · simp only [hreg, Bool.false_eq_true, ↓reduceIte] at hpay
                        have hdrop : bytes.data.toList.drop off = hdr ++ bytes.data.toList.drop (off + 512) := by
                          simp only [hdr, byteSlice, show bytes.data.toList.drop (off + 512) =
                            (bytes.data.toList.drop off).drop 512 by rw [List.drop_drop]]
                          exact (List.take_append_drop 512 _).symm
                        by_cases hdir : (bytes[off + 156] == 0x35) = true
                        · simp only [hdir, ↓reduceIte] at hpay
                          by_cases hs0 : (size != 0) = true
                          · simp [hs0] at hpay
                          simp only [hs0, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hpay
                          obtain ⟨rfl, rfl, rfl, rfl⟩ := hpay
                          have hsz : size = 0 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hs0)
                          subst hsz
                          have htf' : byteSlice hdr 156 1 = [0x35] := by
                            have h1 : byteSlice hdr 156 1 = [bytes[off + 156]] := htfSlice
                            rw [h1, beq_iff_eq.mp hdir]
                          exact ⟨by omega, by simp [entryPayloadSize], fun h => h, by omega,
                            Or.inr ⟨mkHdr (Or.inr (Or.inl ⟨htf', rfl, rfl, rfl⟩)),
                              Or.inl rfl, rfl, hdrop⟩⟩
                        · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hpay
                          by_cases hlnk : (bytes[off + 156] == 0x32) = true
                          · simp only [hlnk, ↓reduceIte] at hpay
                            by_cases hs0 : (size != 0) = true
                            · simp [hs0] at hpay
                            simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hpay
                            have hsz : size = 0 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hs0)
                            subst hsz
                            let linkBA := Impl.readCStringRange bytes (off + 157) 100
                            change (if !Impl.validateLinkTarget opts.allowAbsolute opts.allowParentTraversal linkBA then _ else _) = _ at hpay
                            cases hvl : Impl.validateLinkTarget opts.allowAbsolute opts.allowParentTraversal linkBA
                            · simp [hvl] at hpay
                            simp only [hvl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpay
                            have htf' : byteSlice hdr 156 1 = [0x32] := by
                              have h1 : byteSlice hdr 156 1 = [bytes[off + 156]] := htfSlice
                              rw [h1, beq_iff_eq.mp hlnk]
                            cases hul : String.fromUTF8? (Impl.readCStringRange bytes (off + 157) 100) with
                            | none => simp [hul] at hpay
                            | some target =>
                              simp only [hul, Except.ok.injEq, Prod.mk.injEq] at hpay
                              obtain ⟨rfl, rfl, rfl, rfl⟩ := hpay
                              have hlinkCs := readCStringRange_spec bytes (off + 157) 100 (by omega)
                              rw [← byteSlice_sub bytes.data.toList off 157 100 512 (by omega)] at hlinkCs
                              have hlinkVal := (validateLinkTarget_iff opts.allowAbsolute opts.allowParentTraversal linkBA).mp hvl
                              have hlinkUtf : Utf8String linkBA.data.toList target := by simpa [Utf8String] using hul
                              exact ⟨by omega, by simp [entryPayloadSize], fun h => h, by omega,
                                Or.inr ⟨mkHdr (Or.inr (Or.inr ⟨htf', rfl,
                                  ⟨linkBA.data.toList, target, hlinkCs, hlinkVal, hlinkUtf, rfl⟩, rfl⟩)),
                                  Or.inr ⟨target, rfl⟩, rfl, hdrop⟩⟩
                          · simp [hlnk] at hpay

private theorem decodeEntry_complete (opts : UnpackOptions) (bytes : ByteArray)
    (off totalBytes entryCount size nextOff : Nat) (entry : TarEntry)
    (hdr : List UInt8)
    (hoff : off + 512 ≤ bytes.size)
    (hhdr : byteSlice bytes.data.toList off 512 = hdr)
    (hspec : UstarHeader opts hdr entry size)
    (hcnt : entryCount < opts.maxEntries)
    (hpay :
      (∃ data pad rest,
        entry.payload = .regular (ByteArray.mk (Array.mk data)) ∧
        data.length = size ∧
        pad.length = ustarPadLen size ∧
        AllZeroBytes pad ∧
        totalBytes + size ≤ opts.maxTotalBytes ∧
        nextOff = off + 512 + size + pad.length ∧
        bytes.data.toList.drop off = hdr ++ data ++ pad ++ rest) ∨
      ((entry.payload = .directory ∨ ∃ target, entry.payload = .symlink target) ∧
        size = 0 ∧
        nextOff = off + 512)) :
    Impl.decodeEntry opts bytes off totalBytes entryCount =
      .ok (entry, nextOff, totalBytes + entryPayloadSize entry.payload) := by
  have hlen : bytes.data.toList.length = bytes.size := ba_len bytes
  obtain ⟨hhdrLen, _, hmag, hver, hchkSpec, modeNat, nameBytes, prefixBytes,
    unameBytes, gnameBytes, isDir, hmodeSpec, hmodeLt, hmodeEq, huidSpec, hgidSpec,
    hsizeSpec, hmtimeSpec, hkind, hnameCs, hnameNe, hpfxCs, ⟨hpathVal, hpathUtf⟩,
    hunameCs, hunameUtf, hgnameCs, hgnameUtf⟩ := hspec
  subst hhdr
  have hmv : Impl.hasUstarMagicVersion bytes off = true :=
    (hasUstarMagicVersion_iff bytes off hoff).mpr ⟨hmag, hver⟩
  rw [byteSlice_sub _ off 148 8 512 (by omega)] at hchkSpec
  rw [byteSlice_sub _ off 100 8 512 (by omega)] at hmodeSpec
  rw [byteSlice_sub _ off 108 8 512 (by omega)] at huidSpec
  rw [byteSlice_sub _ off 116 8 512 (by omega)] at hgidSpec
  rw [byteSlice_sub _ off 124 12 512 (by omega)] at hsizeSpec
  rw [byteSlice_sub _ off 136 12 512 (by omega)] at hmtimeSpec
  rw [byteSlice_sub _ off 0 100 512 (by omega)] at hnameCs
  rw [byteSlice_sub _ off 345 155 512 (by omega)] at hpfxCs
  rw [byteSlice_sub _ off 265 32 512 (by omega)] at hunameCs
  rw [byteSlice_sub _ off 297 32 512 (by omega)] at hgnameCs
  have hsumEq : Impl.sumRange bytes (off + 156) 356 (Impl.sumRange bytes off 148 256) =
      headerChecksum (byteSlice bytes.data.toList off 512) := by
    rw [sumRange_eq bytes off 148 256 (by omega), sumRange_eq bytes (off + 156) 356 _ (by omega)]
    simp only [headerChecksum, byteSlice_sub _ off 0 148 512 (by omega),
      byteSlice_sub _ off 156 356 512 (by omega), Nat.add_zero]
    omega
  have htfEq : byteSlice (byteSlice bytes.data.toList off 512) 156 1 = [bytes[off + 156]] := by
    rw [byteSlice_sub _ off 156 1 512 (by omega), byteSlice_eq_getElem (by omega)]
    rfl
  have hpayEval : Impl.decodePayload opts bytes off totalBytes size bytes[off + 156] =
      .ok (entry.payload, nextOff, totalBytes + entryPayloadSize entry.payload, isDir) := by
    unfold Impl.decodePayload
    dsimp only
    rcases hkind with ⟨htf, ⟨d0, hpeq, _⟩, rfl⟩ | ⟨htf, rfl, hpeq, rfl⟩ | ⟨htf, rfl, ⟨lb, tgt, hlcs, hlval, hlutf, hpeq⟩, rfl⟩
    · rcases hpay with ⟨data, pad, rest, hpeq2, hdlen, hplen, hpzero, htb, hnoff, hdrop⟩ | ⟨hnon, _, _⟩
      · have hregB : (bytes[off + 156] == 0x30 || bytes[off + 156] == 0x00) = true := by
          rw [htfEq] at htf
          rcases htf with h | h <;> simp [List.cons.inj h]
        have hdropLen := congrArg List.length hdrop
        simp only [List.length_drop, List.length_append, hhdrLen, hdlen, hplen, hlen] at hdropLen
        have hpadSlice : byteSlice bytes.data.toList (off + 512 + size) (Impl.padLen size) = pad := by
          rw [show off + 512 + size = off + (512 + size) by omega, ← byteSlice_drop_eq, hdrop]
          exact byteSlice_mid (a := byteSlice bytes.data.toList off 512 ++ data) (b := pad) (c := rest)
            (s := 512 + size) (by rw [List.length_append, hhdrLen, hdlen])
            (by simpa [Impl.padLen, ustarPadLen] using hplen)
        have hdataSlice : (bytes.extract (off + 512) (off + 512 + size)).data.toList = data := by
          rw [ba_extract, Nat.add_sub_cancel_left, ← byteSlice_drop_eq, hdrop]
          have := byteSlice_mid (a := byteSlice bytes.data.toList off 512) (b := data) (c := pad ++ rest)
            hhdrLen hdlen
          simpa only [List.append_assoc] using this
        have hzp : Impl.isZeroRange bytes (off + 512 + size) (Impl.padLen size) = true :=
          (isZeroRange_iff_le bytes (off + 512 + size) (Impl.padLen size) (by omega)).mpr
            ⟨by unfold Impl.padLen; unfold ustarPadLen at hdropLen; omega, by rwa [hpadSlice]⟩
        simp only [hregB, ↓reduceIte, show ¬(totalBytes + size > opts.maxTotalBytes) by omega,
          show ¬(off + 512 + size + Impl.padLen size > bytes.size) by
            unfold Impl.padLen; unfold ustarPadLen at hdropLen; omega,
          hzp, Bool.not_true, Bool.false_eq_true, Except.ok.injEq, Prod.mk.injEq, and_true]
        refine ⟨?_, by rw [hnoff, hplen]; rfl, ?_⟩
        · rw [hpeq2]
          exact congrArg EntryPayload.regular (ba_ext_list hdataSlice)
        · rw [hpeq2]
          simp [entryPayloadSize, ByteArray.size, hdlen]
      · rw [hpeq] at hnon
        rcases hnon with h | ⟨_, h⟩ <;> cases h
    · rw [htfEq] at htf
      have htfv : bytes[off + 156] = 0x35 := (List.cons.inj htf).1
      rcases hpay with ⟨_, _, _, hpeq2, _⟩ | ⟨_, _, hnoff⟩
      · rw [hpeq] at hpeq2; cases hpeq2
      · simp [htfv, hpeq, hnoff, entryPayloadSize]
    · rw [htfEq] at htf
      have htfv : bytes[off + 156] = 0x32 := (List.cons.inj htf).1
      rcases hpay with ⟨_, _, _, hpeq2, _⟩ | ⟨_, _, hnoff⟩
      · rw [hpeq] at hpeq2; cases hpeq2
      · let linkBA := Impl.readCStringRange bytes (off + 157) 100
        rw [byteSlice_sub _ off 157 100 512 (by omega)] at hlcs
        have hlEq : linkBA.data.toList = lb :=
          ustarCString_unique (readCStringRange_spec bytes (off + 157) 100 (by omega)) hlcs
        have hvl : Impl.validateLinkTarget opts.allowAbsolute opts.allowParentTraversal linkBA = true :=
          (validateLinkTarget_iff opts.allowAbsolute opts.allowParentTraversal linkBA).mpr (hlEq ▸ hlval)
        have hul : String.fromUTF8? linkBA = some tgt := by
          have : linkBA = ByteArray.mk (Array.mk lb) := ba_ext_list hlEq
          rw [this]; exact hlutf
        simp [htfv, linkBA, hvl, hul, hpeq, hnoff, entryPayloadSize]
  obtain ⟨nameLen, hnameRes, _, hnameCs2⟩ := cStringLenGo_spec bytes off 100 0 (by omega)
  obtain ⟨pfxLen, hpfxRes, _, hpfxCs2⟩ := cStringLenGo_spec bytes (off + 345) 155 0 (by omega)
  have hnameEq : byteSlice bytes.data.toList off nameLen = nameBytes :=
    ustarCString_unique hnameCs2 hnameCs
  have hpfxEq : byteSlice bytes.data.toList (off + 345) pfxLen = prefixBytes :=
    ustarCString_unique hpfxCs2 hpfxCs
  have hn0 : (nameLen == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    intro h; subst h; rw [byteSlice_zero] at hnameEq; exact hnameNe hnameEq.symm
  let combinedBA : ByteArray :=
    if pfxLen == 0 then
      bytes.extract off (off + nameLen)
    else
      let buf := ByteArray.emptyWithCapacity (pfxLen + 1 + nameLen)
      Impl.pushRange bytes ((Impl.pushRange bytes buf (off + 345) pfxLen).push 0x2F) off nameLen
  have hcombEq : combinedBA.data.toList =
      if prefixBytes = [] then nameBytes else prefixBytes ++ 0x2F :: nameBytes := by
    by_cases hp0 : pfxLen = 0
    · have hpe : prefixBytes = [] := by rw [hp0, byteSlice_zero] at hpfxEq; exact hpfxEq.symm
      simp only [combinedBA, hp0, beq_self_eq_true, ↓reduceIte, hpe, ba_extract, Nat.add_sub_cancel_left, hnameEq]
    · have hpne : prefixBytes ≠ [] := by
        intro he; rw [he] at hpfxEq
        have hl0 := congrArg List.length hpfxEq
        rw [byteSlice_length (by omega), List.length_nil] at hl0
        exact hp0 hl0
      simp only [combinedBA, beq_eq_false_iff_ne.mpr hp0, Bool.false_eq_true, ↓reduceIte, hpne]
      rw [pushRange_toList bytes _ off nameLen (by omega), ba_push,
        pushRange_toList bytes _ (off + 345) pfxLen (by omega), ba_emptyWithCapacity,
        hpfxEq, hnameEq]
      simp
  let pathBA := if isDir = true then Impl.stripDirTrailingSlash combinedBA else combinedBA
  have hpathListEq : pathBA.data.toList =
      let combined := if prefixBytes = [] then nameBytes else prefixBytes ++ 0x2F :: nameBytes
      if isDir = true then stripTrailingSlashBytes combined else combined := by
    cases isDir <;> simp [pathBA, stripDirTrailingSlash_toList, hcombEq]
  have hvp : Impl.validatePath opts.allowAbsolute opts.allowParentTraversal pathBA = true :=
    (validatePath_iff opts.allowAbsolute opts.allowParentTraversal pathBA).mpr (hpathListEq ▸ hpathVal)
  have hup : String.fromUTF8? pathBA = some entry.path := by
    have : pathBA = ByteArray.mk (Array.mk pathBA.data.toList) := ba_ext_list rfl
    rw [this]; exact hpathListEq ▸ hpathUtf
  have hunameEq : (Impl.readCStringRange bytes (off + 265) 32).data.toList = unameBytes :=
    ustarCString_unique (readCStringRange_spec bytes (off + 265) 32 (by omega)) hunameCs
  have hgnameEq : (Impl.readCStringRange bytes (off + 297) 32).data.toList = gnameBytes :=
    ustarCString_unique (readCStringRange_spec bytes (off + 297) 32 (by omega)) hgnameCs
  have huu : String.fromUTF8? (Impl.readCStringRange bytes (off + 265) 32) = some entry.uname := by
    have : Impl.readCStringRange bytes (off + 265) 32 = ByteArray.mk (Array.mk unameBytes) := ba_ext_list hunameEq
    rw [this]; exact hunameUtf
  have hug : String.fromUTF8? (Impl.readCStringRange bytes (off + 297) 32) = some entry.gname := by
    have : Impl.readCStringRange bytes (off + 297) 32 = ByteArray.mk (Array.mk gnameBytes) := ba_ext_list hgnameEq
    rw [this]; exact hgnameUtf
  unfold Impl.decodeEntry
  simp only [hoff, ↓reduceDIte, hmv, Bool.not_true, Bool.false_eq_true,
    (parseOctalRange_iff bytes (off + 148) 8 _ (by omega)).mpr hchkSpec, hsumEq,
    bne_self_eq_false, show ¬(entryCount ≥ opts.maxEntries) by omega,
    (parseOctalRange_iff bytes (off + 100) 8 modeNat (by omega)).mpr hmodeSpec,
    (parseOctalRange_iff bytes (off + 108) 8 entry.uid (by omega)).mpr huidSpec,
    (parseOctalRange_iff bytes (off + 116) 8 entry.gid (by omega)).mpr hgidSpec,
    (parseOctalRange_iff bytes (off + 124) 12 size (by omega)).mpr hsizeSpec,
    (parseOctalRange_iff bytes (off + 136) 12 entry.mtime (by omega)).mpr hmtimeSpec,
    show ¬(modeNat ≥ Impl.maxMode) by unfold Impl.maxMode; omega,
    hpayEval, hnameRes, Nat.zero_add, hn0, hpfxRes]
  change (if !Impl.validatePath opts.allowAbsolute opts.allowParentTraversal pathBA then
      Except.error TarError.invalidPath
    else match String.fromUTF8? pathBA,
        String.fromUTF8? (Impl.readCStringRange bytes (off + 265) 32),
        String.fromUTF8? (Impl.readCStringRange bytes (off + 297) 32) with
      | some path, some uname, some gname =>
        Except.ok (TarEntry.mk path entry.payload (UInt16.ofNat modeNat)
          entry.uid entry.gid entry.mtime uname gname,
          nextOff, totalBytes + entryPayloadSize entry.payload)
      | _, _, _ => Except.error TarError.invalidUtf8) = _
  simp only [hvp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hup, huu, hug, ← hmodeEq]

private theorem unpackLoop_sound (opts : UnpackOptions) (bytes : ByteArray)
    (fuel off totalBytes : Nat) (acc out : Array TarEntry)
    (hoff : off ≤ bytes.size)
    (haccCnt : acc.size ≤ opts.maxEntries)
    (haccTot : totalBytes ≤ opts.maxTotalBytes)
    (hloop : Impl.unpackLoop opts bytes fuel off totalBytes acc = .ok out) :
    ∃ tail,
      out.toList = acc.toList ++ tail ∧
      UstarStream opts (bytes.data.toList.drop off) tail ∧
      acc.size + tail.length ≤ opts.maxEntries ∧
      totalBytes + listPayloadBytes tail ≤ opts.maxTotalBytes := by
  have hlen : bytes.data.toList.length = bytes.size := ba_len bytes
  induction fuel generalizing off totalBytes acc with
  | zero => simp [Impl.unpackLoop] at hloop
  | succ fuel ih =>
    unfold Impl.unpackLoop at hloop
    by_cases h512 : off + 512 > bytes.size
    · simp [h512] at hloop
    simp only [h512, ↓reduceIte] at hloop
    cases hz1 : Impl.isZeroRange bytes off 512
    · simp only [hz1, Bool.false_eq_true, ↓reduceIte] at hloop
      have hnz : ¬ AllZeroBytes (byteSlice bytes.data.toList off 512) := by
        intro hall
        have := (isZeroRange_iff_le bytes off 512 hoff).mpr ⟨by omega, hall⟩
        simp [hz1] at this
      cases hdec : Impl.decodeEntry opts bytes off totalBytes acc.size with
      | error e => simp [hdec] at hloop
      | ok res =>
        rcases res with ⟨entry, nextOff, nextTotal⟩
        simp only [hdec] at hloop
        obtain ⟨hcnt, hntEq, hntLe, hnoLe, hbody⟩ :=
          decodeEntry_sound opts bytes off totalBytes acc.size nextOff nextTotal entry
            (by omega) hnz hdec
        obtain ⟨tail, hout, hstream, htCnt, htTot⟩ :=
          ih nextOff nextTotal (acc.push entry) hnoLe
            (by rw [Array.size_push]; omega) (hntLe haccTot) hloop
        refine ⟨entry :: tail, by simpa [Array.toList_push, List.append_assoc] using hout, ?_,
          by rw [Array.size_push] at htCnt; simp; omega,
          by simp [listPayloadBytes]; omega⟩
        rcases hbody with ⟨data, pad, hhdr, hpeq, hplen, hpzero, _, hdrop⟩ | ⟨hhdr, hnon, _, hdrop⟩
        · rw [hdrop]
          exact .regular _ data pad _ entry tail hhdr hpeq hplen hpzero hstream
        · rw [hdrop]
          exact .nonRegular _ _ entry tail hhdr hnon hstream
    · simp only [hz1, ↓reduceIte] at hloop
      by_cases h1024 : off + 1024 > bytes.size
      · simp [h1024] at hloop
      simp only [h1024, ↓reduceIte] at hloop
      cases hz2 : Impl.isZeroRange bytes (off + 512) (bytes.size - (off + 512))
      · simp [hz2] at hloop
      simp only [hz2, ↓reduceIte, Except.ok.injEq] at hloop
      subst hloop
      have ⟨_, hall1⟩ := (isZeroRange_iff_le bytes off 512 hoff).mp hz1
      have ⟨_, hallRest⟩ := (isZeroRange_iff_le bytes (off + 512) (bytes.size - (off + 512)) (by omega)).mp hz2
      let z1 := byteSlice bytes.data.toList off 512
      let z2 := byteSlice bytes.data.toList (off + 512) 512
      let rest := bytes.data.toList.drop (off + 1024)
      have hrestEq : byteSlice bytes.data.toList (off + 512) (bytes.size - (off + 512)) = z2 ++ rest := by
        simp only [z2, rest, byteSlice, show bytes.size - (off + 512) = (bytes.data.toList.drop (off + 512)).length by
          simp [hlen], List.take_length]
        have hdrop2 : bytes.data.toList.drop (off + 1024) = (bytes.data.toList.drop (off + 512)).drop 512 := by
          rw [List.drop_drop]
        rw [hdrop2]
        exact (List.take_append_drop 512 (bytes.data.toList.drop (off + 512))).symm
      rw [hrestEq] at hallRest
      have hdrop : bytes.data.toList.drop off = z1 ++ z2 ++ rest := by
        rw [List.append_assoc, ← hrestEq]
        simp only [z1, byteSlice, show bytes.size - (off + 512) = (bytes.data.toList.drop (off + 512)).length by
          simp [hlen], List.take_length]
        rw [← List.drop_drop]
        exact (List.take_append_drop 512 (bytes.data.toList.drop off)).symm
      refine ⟨[], by simp, ?_, by simp [haccCnt], by simp [listPayloadBytes, haccTot]⟩
      rw [hdrop]
      exact .trailer z1 z2 rest (byteSlice_length (by omega)) (byteSlice_length (by omega))
        hall1 (fun b hb => hallRest b (List.mem_append_left _ hb))
        (fun b hb => hallRest b (List.mem_append_right _ hb))

private theorem unpackLoop_complete (opts : UnpackOptions) (bytes : ByteArray)
    (suf : List UInt8) (tail : List TarEntry) (hstream : UstarStream opts suf tail) :
    ∀ (off fuel totalBytes : Nat) (acc : Array TarEntry),
      off ≤ bytes.size →
      bytes.data.toList.drop off = suf →
      (bytes.size - off) / 512 ≤ fuel →
      acc.size + tail.length ≤ opts.maxEntries →
      totalBytes + listPayloadBytes tail ≤ opts.maxTotalBytes →
      Impl.unpackLoop opts bytes fuel off totalBytes acc = .ok (acc ++ tail.toArray) := by
  have hlen : bytes.data.toList.length = bytes.size := ba_len bytes
  induction hstream with
  | trailer z1 z2 rest hz1len hz2len hz1 hz2 hrest =>
    intro off fuel totalBytes acc hoff hdrop hfuel _ _
    have hdl := congrArg List.length hdrop
    simp only [List.length_drop, List.length_append, hlen, hz1len, hz2len] at hdl
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hs1 : byteSlice bytes.data.toList off 512 = z1 := by
        rw [show off = off + 0 by omega, ← byteSlice_drop_eq, hdrop, List.append_assoc]
        exact byteSlice_prefix hz1len
      have hs2 : byteSlice bytes.data.toList (off + 512) (bytes.size - (off + 512)) = z2 ++ rest := by
        rw [← byteSlice_drop_eq, hdrop, byteSlice, List.append_assoc,
          show 512 = z1.length from hz1len.symm, List.drop_left,
          show bytes.size - (off + z1.length) = (z2 ++ rest).length by simp [hz1len, hz2len]; omega,
          List.take_length]
      unfold Impl.unpackLoop
      simp only [show ¬(off + 512 > bytes.size) by omega,
        (isZeroRange_iff_le bytes off 512 hoff).mpr ⟨by omega, by rwa [hs1]⟩,
        show ¬(off + 1024 > bytes.size) by omega,
        (isZeroRange_iff_le bytes (off + 512) (bytes.size - (off + 512)) (by omega)).mpr
          ⟨by omega, by rw [hs2]; intro b hb; exact (List.mem_append.mp hb).elim (hz2 b) (hrest b)⟩,
        ↓reduceIte, Array.append_empty]
  | regular hdr data pad rest entry entries hhdr hpeq hplen hpzero _ ih =>
    intro off fuel totalBytes acc hoff hdrop hfuel hcnt htot
    have hhdrLen : hdr.length = 512 := hhdr.1
    have hdl := congrArg List.length hdrop
    simp only [List.length_drop, List.length_append, hlen, hhdrLen] at hdl
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hsHdr : byteSlice bytes.data.toList off 512 = hdr := by
        rw [show off = off + 0 by omega, ← byteSlice_drop_eq, hdrop]
        simpa [List.append_assoc] using byteSlice_prefix (a := hdr) (b := data ++ pad ++ rest) hhdrLen
      have hnz : Impl.isZeroRange bytes off 512 = false := by
        apply Bool.eq_false_iff.mpr
        intro hz
        exact hhdr.2.1 (hsHdr ▸ ((isZeroRange_iff_le bytes off 512 hoff).mp hz).2)
      have hps : entryPayloadSize entry.payload = data.length := by
        rw [hpeq]; simp [entryPayloadSize, ByteArray.size]
      simp only [listPayloadBytes, hps, List.length_cons] at htot hcnt
      let nextOff := off + 512 + data.length + pad.length
      have hdec := decodeEntry_complete opts bytes off totalBytes acc.size data.length nextOff
        entry hdr (by omega) hsHdr hhdr (by omega)
        (Or.inl ⟨data, pad, rest, hpeq, rfl, hplen, hpzero, by omega, rfl, hdrop⟩)
      have hdropNext : bytes.data.toList.drop nextOff = rest := by
        rw [show nextOff = off + (hdr ++ data ++ pad).length by simp [nextOff, hhdrLen]; omega,
          ← List.drop_drop, hdrop, List.drop_left]
      unfold Impl.unpackLoop
      simp only [show ¬(off + 512 > bytes.size) by omega, hnz, Bool.false_eq_true, ↓reduceIte, hdec, hps]
      rw [ih nextOff fuel' (totalBytes + data.length) (acc.push entry) (by omega) hdropNext
        (by omega) (by rw [Array.size_push]; omega) (by omega)]
      congr 1
      apply Array.ext'
      simp
  | nonRegular hdr rest entry entries hhdr hnon _ ih =>
    intro off fuel totalBytes acc hoff hdrop hfuel hcnt htot
    have hhdrLen : hdr.length = 512 := hhdr.1
    have hdl := congrArg List.length hdrop
    simp only [List.length_drop, List.length_append, hlen, hhdrLen] at hdl
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hsHdr : byteSlice bytes.data.toList off 512 = hdr := by
        rw [show off = off + 0 by omega, ← byteSlice_drop_eq, hdrop]
        exact byteSlice_prefix hhdrLen
      have hnz : Impl.isZeroRange bytes off 512 = false := by
        apply Bool.eq_false_iff.mpr
        intro hz
        exact hhdr.2.1 (hsHdr ▸ ((isZeroRange_iff_le bytes off 512 hoff).mp hz).2)
      have hps : entryPayloadSize entry.payload = 0 := by
        rcases hnon with h | ⟨_, h⟩ <;> simp [h, entryPayloadSize]
      simp only [listPayloadBytes, hps, Nat.zero_add, List.length_cons] at htot hcnt
      have hdec := decodeEntry_complete opts bytes off totalBytes acc.size 0 (off + 512)
        entry hdr (by omega) hsHdr hhdr (by omega) (Or.inr ⟨hnon, rfl, rfl⟩)
      have hdropNext : bytes.data.toList.drop (off + 512) = rest := by
        rw [← hhdrLen, ← List.drop_drop, hdrop, List.drop_left]
      unfold Impl.unpackLoop
      simp only [show ¬(off + 512 > bytes.size) by omega, hnz, Bool.false_eq_true, ↓reduceIte, hdec, hps, Nat.add_zero]
      rw [ih (off + 512) fuel' totalBytes (acc.push entry) (by omega) hdropNext
        (by omega) (by rw [Array.size_push]; omega) (by omega)]
      congr 1
      apply Array.ext'
      simp

theorem unpackWith_iff_ustarArchive (opts : UnpackOptions) (bytes : ByteArray)
    (entries : Array TarEntry) :
    unpackWith opts bytes = .ok entries ↔ UstarArchive opts bytes entries := by
  change Impl.unpackWith opts bytes = .ok entries ↔ UstarArchive opts bytes entries
  unfold Impl.unpackWith UstarArchive
  by_cases hsz : bytes.size < 1024 || bytes.size % 512 != 0
  · simp only [hsz, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨hge, hmod, _⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hsz
    omega
  · have hszF : (bytes.size < 1024 || bytes.size % 512 != 0) = false := Bool.eq_false_iff.mpr hsz
    simp only [hszF, Bool.false_eq_true, ↓reduceIte]
    have hge : ¬(bytes.size < 1024) := fun h => hsz (by simp [h])
    have hmod : bytes.size % 512 = 0 := Classical.byContradiction fun hne => hsz (by simp [hne])
    constructor
    · intro hloop
      obtain ⟨tail, hout, hstream, hcnt, htot⟩ :=
        unpackLoop_sound opts bytes (bytes.size / 512) 0 0 #[] entries
          (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hloop
      simp only [List.nil_append, Array.size_empty, Nat.zero_add, List.drop_zero] at hout hstream hcnt htot
      rw [← hout] at hstream hcnt htot
      exact ⟨by omega, hmod, by simpa using hcnt, by rwa [← listPayloadBytes_eq_total], hstream⟩
    · rintro ⟨_, _, hcnt, htot, hstream⟩
      have h := unpackLoop_complete opts bytes bytes.data.toList entries.toList hstream
        0 (bytes.size / 512) 0 #[] (Nat.zero_le _) List.drop_zero (by simp)
        (by simpa using hcnt) (by simpa [listPayloadBytes_eq_total] using htot)
      simpa using h

private theorem appendHeader_spec (uOpts : UnpackOptions) (out pathBytes : ByteArray)
    (nameStart nameLen prefixLen : Nat) (linkBytes unameBytes gnameBytes : ByteArray)
    (entry : TarEntry) (size : Nat) (typeflag : UInt8) (isDir : Bool)
    (hnameBound : nameStart + nameLen ≤ pathBytes.size)
    (hpfxBound : prefixLen ≤ pathBytes.size)
    (hnameNe : byteSlice pathBytes.data.toList nameStart nameLen ≠ [])
    (hnameLe : nameLen ≤ 100)
    (hnameNul : 0x00 ∉ byteSlice pathBytes.data.toList nameStart nameLen)
    (hpfxLe : prefixLen ≤ 155)
    (hpfxNul : 0x00 ∉ byteSlice pathBytes.data.toList 0 prefixLen)
    (hlinkLe : linkBytes.size ≤ 100)
    (hunameLe : unameBytes.size ≤ 31)
    (hunameNul : 0x00 ∉ unameBytes.data.toList)
    (hgnameLe : gnameBytes.size ≤ 31)
    (hgnameNul : 0x00 ∉ gnameBytes.data.toList)
    (hpathEq : pathBytes = entry.path.toByteArray)
    (hunameEq : unameBytes = entry.uname.toByteArray)
    (hgnameEq : gnameBytes = entry.gname.toByteArray)
    (hsplit : UstarCanonicalPathSplit pathBytes.data.toList
      (byteSlice pathBytes.data.toList 0 prefixLen)
      (byteSlice pathBytes.data.toList nameStart nameLen))
    (hjoin : (let pfx := byteSlice pathBytes.data.toList 0 prefixLen
              let name := byteSlice pathBytes.data.toList nameStart nameLen
              if pfx = [] then name else pfx ++ 0x2F :: name) = pathBytes.data.toList)
    (hpathVal : ValidPathBytes uOpts.allowAbsolute uOpts.allowParentTraversal pathBytes.data.toList)
    (hmodeLt : entry.mode.toNat < 0o10000)
    (huidLt : entry.uid < 8 ^ 7)
    (hgidLt : entry.gid < 8 ^ 7)
    (hsizeLt : size < 8 ^ 11)
    (hmtimeLt : entry.mtime < 8 ^ 11)
    (hkind :
      (typeflag = 0x30 ∧ linkBytes = ByteArray.empty ∧ (∃ data, entry.payload = .regular data ∧ data.size = size) ∧ isDir = false) ∨
      (typeflag = 0x35 ∧ linkBytes = ByteArray.empty ∧ size = 0 ∧ entry.payload = .directory ∧ isDir = true) ∨
      (typeflag = 0x32 ∧ size = 0 ∧
        ∃ target, linkBytes = target.toByteArray ∧
          0x00 ∉ linkBytes.data.toList ∧
          ValidLinkTargetBytes uOpts.allowAbsolute uOpts.allowParentTraversal linkBytes.data.toList ∧
          entry.payload = .symlink target ∧ isDir = false)) :
    ∃ hdr : List UInt8,
      (Impl.appendHeader out pathBytes nameStart nameLen prefixLen linkBytes unameBytes gnameBytes
        entry.mode.toNat entry.uid entry.gid size entry.mtime typeflag).data.toList =
        out.data.toList ++ hdr ∧
      UstarPackedHeader uOpts hdr entry size := by
  let name := byteSlice pathBytes.data.toList nameStart nameLen
  let pfx := byteSlice pathBytes.data.toList 0 prefixLen
  let nameF := name ++ List.replicate (100 - nameLen) 0x00
  let modeF := octalDigitsList entry.mode.toNat 7 ++ [0x00]
  let uidF := octalDigitsList entry.uid 7 ++ [0x00]
  let gidF := octalDigitsList entry.gid 7 ++ [0x00]
  let sizeF := octalDigitsList size 11 ++ [0x00]
  let mtimeF := octalDigitsList entry.mtime 11 ++ [0x00]
  let linkF := linkBytes.data.toList ++ List.replicate (100 - linkBytes.size) 0x00
  let unameF := unameBytes.data.toList ++ List.replicate (32 - unameBytes.size) 0x00
  let gnameF := gnameBytes.data.toList ++ List.replicate (32 - gnameBytes.size) 0x00
  let pfxF := pfx ++ List.replicate (155 - prefixLen) 0x00
  let hdrPreL := nameF ++ modeF ++ uidF ++ gidF ++ sizeF ++ mtimeF
  let hdrPostL := [typeflag] ++ linkF ++ UstarMagicBytes ++ UstarVersionBytes ++
    unameF ++ gnameF ++ List.replicate 16 0x00 ++ pfxF ++ List.replicate 12 0x00
  have hnameFL : nameF.length = 100 := by simp [nameF, name, byteSlice_length (by rw [ba_len]; omega)]; omega
  have hmodeFL : modeF.length = 8 := by simp [modeF, octalDigitsList_length]
  have huidFL : uidF.length = 8 := by simp [uidF, octalDigitsList_length]
  have hgidFL : gidF.length = 8 := by simp [gidF, octalDigitsList_length]
  have hsizeFL : sizeF.length = 12 := by simp [sizeF, octalDigitsList_length]
  have hmtimeFL : mtimeF.length = 12 := by simp [mtimeF, octalDigitsList_length]
  have hlinkFL : linkF.length = 100 := by simp [linkF]; omega
  have hunameFL : unameF.length = 32 := by simp [unameF]; omega
  have hgnameFL : gnameF.length = 32 := by simp [gnameF]; omega
  have hpfxFL : pfxF.length = 155 := by
    have : pfx.length = prefixLen := byteSlice_length (by rw [ba_len]; omega)
    simp [pfxF, this]; omega
  have hpreLen : hdrPreL.length = 148 := by
    simp [hdrPreL, hnameFL, hmodeFL, huidFL, hgidFL, hsizeFL, hmtimeFL]
  have hpostLen : hdrPostL.length = 356 := by
    simp [hdrPostL, hlinkFL, UstarMagicBytes, UstarVersionBytes, hunameFL, hgnameFL, hpfxFL]
  let chksum := hdrPreL.foldl (fun s b => s + b.toNat) 0 + 8 * 0x20 +
    hdrPostL.foldl (fun s b => s + b.toNat) 0
  let chkF := octalDigitsList chksum 6 ++ [0x00, 0x20]
  have hchkFL : chkF.length = 8 := by simp [chkF, octalDigitsList_length]
  have hchkLt : chksum < 8 ^ 6 := by
    have h1 := foldl_sum_le hdrPreL
    have h2 := foldl_sum_le hdrPostL
    omega
  let hdr := hdrPreL ++ chkF ++ hdrPostL
  have hhdrLen : hdr.length = 512 := by simp [hdr, hpreLen, hchkFL, hpostLen]
  have hlinkSlice : byteSlice linkBytes.data.toList 0 linkBytes.size = linkBytes.data.toList := by
    rw [← ba_len linkBytes, byteSlice_full]
  have hunameSlice : byteSlice unameBytes.data.toList 0 unameBytes.size = unameBytes.data.toList := by
    rw [← ba_len unameBytes, byteSlice_full]
  have hgnameSlice : byteSlice gnameBytes.data.toList 0 gnameBytes.size = gnameBytes.data.toList := by
    rw [← ba_len gnameBytes, byteSlice_full]
  have hpushMagic : ∀ b, (Impl.pushUstarMagic b).data.toList = b.data.toList ++ UstarMagicBytes := by
    intro b; simp [Impl.pushUstarMagic, UstarMagicBytes]
  have hpushVer : ∀ b, (Impl.pushUstarVersion b).data.toList = b.data.toList ++ UstarVersionBytes := by
    intro b; simp [Impl.pushUstarVersion, UstarVersionBytes]
  refine ⟨hdr, ?_, ?_⟩
  · unfold Impl.appendHeader
    dsimp only
    let hdrPre := ByteArray.emptyWithCapacity 148
      |> Impl.pushPadRight pathBytes nameStart nameLen 100
      |> Impl.pushOctalDigits entry.mode.toNat 7
      |> (·.push 0x00)
      |> Impl.pushOctalDigits entry.uid 7
      |> (·.push 0x00)
      |> Impl.pushOctalDigits entry.gid 7
      |> (·.push 0x00)
      |> Impl.pushOctalDigits size 11
      |> (·.push 0x00)
      |> Impl.pushOctalDigits entry.mtime 11
      |> (·.push 0x00)
    let hdrPost := ByteArray.emptyWithCapacity 356
      |> (·.push typeflag)
      |> Impl.pushPadRight linkBytes 0 linkBytes.size 100
      |> Impl.pushUstarMagic
      |> Impl.pushUstarVersion
      |> Impl.pushPadRight unameBytes 0 unameBytes.size 32
      |> Impl.pushPadRight gnameBytes 0 gnameBytes.size 32
      |> (Impl.pushZeros · 16)
      |> Impl.pushPadRight pathBytes 0 prefixLen 155
      |> (Impl.pushZeros · 12)
    have hpreEq : hdrPre.data.toList = hdrPreL := by
      simp [hdrPre, hdrPreL, nameF, modeF, uidF, gidF, sizeF, mtimeF, name,
        pushPadRight_toList pathBytes _ nameStart nameLen 100 hnameBound,
        pushOctalDigits_toList, ba_emptyWithCapacity, List.append_assoc]
    have hpostEq : hdrPost.data.toList = hdrPostL := by
      simp [hdrPost, hdrPostL, linkF, unameF, gnameF, pfxF, pfx,
        pushPadRight_toList linkBytes _ 0 linkBytes.size 100 (by omega),
        pushPadRight_toList unameBytes _ 0 unameBytes.size 32 (by omega),
        pushPadRight_toList gnameBytes _ 0 gnameBytes.size 32 (by omega),
        pushPadRight_toList pathBytes _ 0 prefixLen 155 (by omega),
        hlinkSlice, hunameSlice, hgnameSlice, hpushMagic, hpushVer,
        pushZeros_toList, ba_emptyWithCapacity, List.append_assoc]
    have hsum : Impl.sumRange hdrPost 0 356 (Impl.sumRange hdrPre 0 148 256) = chksum := by
      rw [sumRange_eq hdrPre 0 148 256 (by rw [← ba_len, hpreEq, hpreLen]; exact Nat.le_refl _),
        sumRange_eq hdrPost 0 356 _ (by rw [← ba_len, hpostEq, hpostLen]; exact Nat.le_refl _),
        hpreEq, hpostEq, show byteSlice hdrPreL 0 148 = hdrPreL by rw [← hpreLen, byteSlice_full],
        show byteSlice hdrPostL 0 356 = hdrPostL by rw [← hpostLen, byteSlice_full]]
      omega
    rw [hsum, ba_append, ba_push, ba_push, pushOctalDigits_toList, ba_append, hpreEq, hpostEq]
    simp [hdr, chkF, List.append_assoc]
  · have hsPre : byteSlice hdr 0 148 = hdrPreL := by
      simpa [hdr, List.append_assoc] using byteSlice_prefix (a := hdrPreL) (b := chkF ++ hdrPostL) hpreLen
    have hsChk : byteSlice hdr 148 8 = chkF := byteSlice_mid hpreLen hchkFL
    have hsPost : byteSlice hdr 156 356 = hdrPostL := by
      have := byteSlice_mid (a := hdrPreL ++ chkF) (b := hdrPostL) (c := []) (s := 156)
        (by simp [hpreLen, hchkFL]) hpostLen
      simpa [hdr, List.append_assoc] using this
    have hsName : byteSlice hdr 0 100 = nameF := by
      rw [← byteSlice_sub hdr 0 0 100 148 (by omega), hsPre]
      simpa [hdrPreL, List.append_assoc] using byteSlice_prefix hnameFL
    have hsMode : byteSlice hdr 100 8 = modeF := by
      rw [← byteSlice_sub hdr 0 100 8 148 (by omega), hsPre]
      simpa [hdrPreL, List.append_assoc] using byteSlice_mid hnameFL hmodeFL
    have hsUid : byteSlice hdr 108 8 = uidF := by
      rw [← byteSlice_sub hdr 0 108 8 148 (by omega), hsPre]
      simpa [hdrPreL, List.append_assoc] using
        byteSlice_mid (a := nameF ++ modeF) (by simp [hnameFL, hmodeFL]) huidFL
    have hsGid : byteSlice hdr 116 8 = gidF := by
      rw [← byteSlice_sub hdr 0 116 8 148 (by omega), hsPre]
      simpa [hdrPreL, List.append_assoc] using
        byteSlice_mid (a := nameF ++ modeF ++ uidF) (by simp [hnameFL, hmodeFL, huidFL]) hgidFL
    have hsSize : byteSlice hdr 124 12 = sizeF := by
      rw [← byteSlice_sub hdr 0 124 12 148 (by omega), hsPre]
      simpa [hdrPreL, List.append_assoc] using
        byteSlice_mid (a := nameF ++ modeF ++ uidF ++ gidF)
          (by simp [hnameFL, hmodeFL, huidFL, hgidFL]) hsizeFL
    have hsMtime : byteSlice hdr 136 12 = mtimeF := by
      rw [← byteSlice_sub hdr 0 136 12 148 (by omega), hsPre]
      simpa [hdrPreL, List.append_assoc] using
        byteSlice_mid (a := nameF ++ modeF ++ uidF ++ gidF ++ sizeF) (c := [])
          (by simp [hnameFL, hmodeFL, huidFL, hgidFL, hsizeFL]) hmtimeFL
    have hsTf : byteSlice hdr 156 1 = [typeflag] := by
      rw [show 156 = 156 + 0 by rfl, ← byteSlice_sub hdr 156 0 1 356 (by omega), hsPost]
      simpa [hdrPostL, List.append_assoc] using byteSlice_prefix (a := [typeflag]) rfl
    have hsLink : byteSlice hdr 157 100 = linkF := by
      rw [← byteSlice_sub hdr 156 1 100 356 (by omega), hsPost]
      simpa [hdrPostL, List.append_assoc] using byteSlice_mid (a := [typeflag]) rfl hlinkFL
    have hsMag : byteSlice hdr 257 6 = UstarMagicBytes := by
      rw [← byteSlice_sub hdr 156 101 6 356 (by omega), hsPost]
      simpa [hdrPostL, List.append_assoc] using
        byteSlice_mid (a := [typeflag] ++ linkF) (by simp [hlinkFL]) (l := 6) rfl
    have hsVer : byteSlice hdr 263 2 = UstarVersionBytes := by
      rw [← byteSlice_sub hdr 156 107 2 356 (by omega), hsPost]
      simpa [hdrPostL, List.append_assoc] using
        byteSlice_mid (a := [typeflag] ++ linkF ++ UstarMagicBytes)
          (by simp [hlinkFL, UstarMagicBytes]) (l := 2) rfl
    have hsUname : byteSlice hdr 265 32 = unameF := by
      rw [← byteSlice_sub hdr 156 109 32 356 (by omega), hsPost]
      simpa [hdrPostL, List.append_assoc] using
        byteSlice_mid (a := [typeflag] ++ linkF ++ UstarMagicBytes ++ UstarVersionBytes)
          (by simp [hlinkFL, UstarMagicBytes, UstarVersionBytes]) hunameFL
    have hsGname : byteSlice hdr 297 32 = gnameF := by
      rw [← byteSlice_sub hdr 156 141 32 356 (by omega), hsPost]
      simpa [hdrPostL, List.append_assoc] using
        byteSlice_mid (a := [typeflag] ++ linkF ++ UstarMagicBytes ++ UstarVersionBytes ++ unameF)
          (by simp [hlinkFL, UstarMagicBytes, UstarVersionBytes, hunameFL]) hgnameFL
    have hsDev : AllZeroBytes (byteSlice hdr 329 16) := by
      rw [← byteSlice_sub hdr 156 173 16 356 (by omega), hsPost]
      have ha : ([typeflag] ++ linkF ++ UstarMagicBytes ++ UstarVersionBytes ++ unameF ++ gnameF).length = 173 := by
        simp [hlinkFL, UstarMagicBytes, UstarVersionBytes, hunameFL, hgnameFL]
      have heq := byteSlice_mid
        (a := [typeflag] ++ linkF ++ UstarMagicBytes ++ UstarVersionBytes ++ unameF ++ gnameF)
        (b := List.replicate 16 (0x00 : UInt8)) (c := pfxF ++ List.replicate 12 0x00) ha List.length_replicate
      have hslice : byteSlice hdrPostL 173 16 = List.replicate 16 0x00 := by
        simpa only [hdrPostL, List.append_assoc] using heq
      rw [hslice]
      intro b hb
      exact List.eq_of_mem_replicate hb
    have hsPfx : byteSlice hdr 345 155 = pfxF := by
      rw [← byteSlice_sub hdr 156 189 155 356 (by omega), hsPost]
      have ha : ([typeflag] ++ linkF ++ UstarMagicBytes ++ UstarVersionBytes ++ unameF ++ gnameF ++ List.replicate 16 0x00).length = 189 := by
        simp [hlinkFL, UstarMagicBytes, UstarVersionBytes, hunameFL, hgnameFL]
      have := byteSlice_mid
        (a := [typeflag] ++ linkF ++ UstarMagicBytes ++ UstarVersionBytes ++ unameF ++ gnameF ++ List.replicate 16 0x00)
        (b := pfxF) (c := List.replicate 12 0x00) ha hpfxFL
      simpa only [hdrPostL, List.append_assoc] using this
    have hsTail : AllZeroBytes (byteSlice hdr 500 12) := by
      rw [← byteSlice_sub hdr 156 344 12 356 (by omega), hsPost]
      have ha : ([typeflag] ++ linkF ++ UstarMagicBytes ++ UstarVersionBytes ++ unameF ++ gnameF ++
          List.replicate 16 0x00 ++ pfxF).length = 344 := by
        simp [hlinkFL, UstarMagicBytes, UstarVersionBytes, hunameFL, hgnameFL, hpfxFL]
      have heq := byteSlice_mid
        (a := [typeflag] ++ linkF ++ UstarMagicBytes ++ UstarVersionBytes ++ unameF ++ gnameF ++
          List.replicate 16 0x00 ++ pfxF)
        (b := List.replicate 12 (0x00 : UInt8)) (c := []) ha List.length_replicate
      have hslice : byteSlice hdrPostL 344 12 = List.replicate 12 0x00 := by
        simpa only [hdrPostL, List.append_assoc, List.append_nil] using heq
      rw [hslice]
      intro b hb
      exact List.eq_of_mem_replicate hb
    have hnz : ¬ AllZeroBytes hdr := by
      intro hall
      have hmem : (0x75 : UInt8) ∈ hdr := by
        simp [hdr, hdrPostL, UstarMagicBytes]
      exact absurd (hall 0x75 hmem) (by decide)
    have hutf : ∀ s : String, Utf8String s.toByteArray.data.toList s := by
      intro s; simp [Utf8String, String.fromUTF8?, s.isValidUTF8]
    have hdirStrip : (if isDir = true then stripTrailingSlashBytes pathBytes.data.toList
        else pathBytes.data.toList) = pathBytes.data.toList := by
      cases isDir <;> simp [stripTrailingSlashBytes_of_valid hpathVal]
    have hmodeP : UstarPackedOctalField 7 [0x00] (byteSlice hdr 100 8) entry.mode.toNat := by
      rw [hsMode]; exact ustarPackedOctalField_digits entry.mode.toNat 7 [0x00] (by omega)
    have huidP : UstarPackedOctalField 7 [0x00] (byteSlice hdr 108 8) entry.uid := by
      rw [hsUid]; exact ustarPackedOctalField_digits entry.uid 7 [0x00] huidLt
    have hgidP : UstarPackedOctalField 7 [0x00] (byteSlice hdr 116 8) entry.gid := by
      rw [hsGid]; exact ustarPackedOctalField_digits entry.gid 7 [0x00] hgidLt
    have hsizeP : UstarPackedOctalField 11 [0x00] (byteSlice hdr 124 12) size := by
      rw [hsSize]; exact ustarPackedOctalField_digits size 11 [0x00] hsizeLt
    have hmtimeP : UstarPackedOctalField 11 [0x00] (byteSlice hdr 136 12) entry.mtime := by
      rw [hsMtime]; exact ustarPackedOctalField_digits entry.mtime 11 [0x00] hmtimeLt
    have hchkP : UstarPackedOctalField 6 [0x00, 0x20] (byteSlice hdr 148 8) (headerChecksum hdr) := by
      rw [hsChk, headerChecksum, hsPre, hsPost]
      exact ustarPackedOctalField_digits chksum 6 [0x00, 0x20] hchkLt
    have hnameLenEq : name.length = nameLen := byteSlice_length (by rw [ba_len]; omega)
    have hpfxLenEq : pfx.length = prefixLen := byteSlice_length (by rw [ba_len]; omega)
    have hnameP : UstarPackedStringField 100 100 (byteSlice hdr 0 100) name := by
      rw [hsName]
      simpa [nameF, hnameLenEq] using ustarPackedStringField_pad (xs := name) (width := 100) (maxLen := 100)
        (by omega) (Nat.le_refl _) hnameNul
    have hpfxP : UstarPackedStringField 155 155 (byteSlice hdr 345 155) pfx := by
      rw [hsPfx]
      simpa [pfxF, hpfxLenEq] using ustarPackedStringField_pad (xs := pfx) (width := 155) (maxLen := 155)
        (by omega) (Nat.le_refl _) hpfxNul
    have hunameP : UstarPackedStringField 32 31 (byteSlice hdr 265 32) entry.uname.toByteArray.data.toList := by
      rw [hsUname, ← hunameEq]
      simpa [unameF, ba_len] using ustarPackedStringField_pad (width := 32) (maxLen := 31)
        (xs := unameBytes.data.toList) (by rw [ba_len]; omega) (by decide) hunameNul
    have hgnameP : UstarPackedStringField 32 31 (byteSlice hdr 297 32) entry.gname.toByteArray.data.toList := by
      rw [hsGname, ← hgnameEq]
      simpa [gnameF, ba_len] using ustarPackedStringField_pad (width := 32) (maxLen := 31)
        (xs := gnameBytes.data.toList) (by rw [ba_len]; omega) (by decide) hgnameNul
    have hkindP :
        (byteSlice hdr 156 1 = [0x30] ∧
          (∃ data, entry.payload = .regular data ∧ data.size = size) ∧
          UstarPackedStringField 100 100 (byteSlice hdr 157 100) []) ∨
        (byteSlice hdr 156 1 = [0x35] ∧
          size = 0 ∧
          entry.payload = .directory ∧
          UstarPackedStringField 100 100 (byteSlice hdr 157 100) []) ∨
        (byteSlice hdr 156 1 = [0x32] ∧
          size = 0 ∧
          ∃ target,
            entry.payload = .symlink target ∧
            UstarPackedStringField 100 100 (byteSlice hdr 157 100) target.toByteArray.data.toList) := by
      rcases hkind with ⟨rfl, rfl, hreg, rfl⟩ | ⟨rfl, rfl, rfl, hdir, rfl⟩ |
        ⟨rfl, rfl, target, rfl, hlnul, _, hlnk, rfl⟩
      · exact Or.inl ⟨hsTf, hreg, by rw [hsLink]; exact ustarPackedStringField_pad (by decide) (by decide) (by simp)⟩
      · exact Or.inr (Or.inl ⟨hsTf, rfl, hdir, by rw [hsLink]; exact ustarPackedStringField_pad (by decide) (by decide) (by simp)⟩)
      · exact Or.inr (Or.inr ⟨hsTf, rfl, target, hlnk, by
          rw [hsLink]
          simpa [linkF, ba_len] using ustarPackedStringField_pad (width := 100) (maxLen := 100)
            (xs := target.toByteArray.data.toList) (by rw [ba_len]; omega) (Nat.le_refl _) hlnul⟩)
    refine ⟨⟨hhdrLen, hnz, hsMag, hsVer,
      ustarPackedOctalField_to_ustar (by decide) (by simp [IsOctalTrailer]) hchkP,
      entry.mode.toNat, name, pfx, unameBytes.data.toList, gnameBytes.data.toList, isDir,
      ustarPackedOctalField_to_ustar (by decide) (by simp [IsOctalTrailer]) hmodeP,
      hmodeLt, UInt16.ofNat_toNat.symm,
      ustarPackedOctalField_to_ustar (by decide) (by simp [IsOctalTrailer]) huidP,
      ustarPackedOctalField_to_ustar (by decide) (by simp [IsOctalTrailer]) hgidP,
      ustarPackedOctalField_to_ustar (by decide) (by simp [IsOctalTrailer]) hsizeP,
      ustarPackedOctalField_to_ustar (by decide) (by simp [IsOctalTrailer]) hmtimeP,
      ?_,
      by rw [hsName]; exact ustarCString_pad _ hnameNul,
      hnameNe,
      by rw [hsPfx]; exact ustarCString_pad _ hpfxNul,
      by dsimp only; rw [hjoin, hdirStrip, hpathEq]; exact ⟨hpathEq ▸ hpathVal, hutf entry.path⟩,
      by rw [hsUname]; exact ustarCString_pad _ hunameNul,
      by rw [hunameEq]; exact hutf entry.uname,
      by rw [hsGname]; exact ustarCString_pad _ hgnameNul,
      by rw [hgnameEq]; exact hutf entry.gname⟩,
      ⟨pfx, name, hpathEq ▸ hsplit, hnameP, hpfxP⟩,
      hmodeP, huidP, hgidP, hsizeP, hmtimeP, hchkP, hkindP, hunameP, hgnameP, hsDev, hsTail⟩
    · rcases hkind with ⟨rfl, rfl, hreg, rfl⟩ | ⟨rfl, rfl, rfl, hdir, rfl⟩ |
        ⟨rfl, rfl, target, rfl, hlnul, hlval, hlnk, rfl⟩
      · exact Or.inl ⟨Or.inl hsTf, hreg, rfl⟩
      · exact Or.inr (Or.inl ⟨hsTf, rfl, hdir, rfl⟩)
      · exact Or.inr (Or.inr ⟨hsTf, rfl, ⟨target.toByteArray.data.toList, target,
          by rw [hsLink]; exact ustarCString_pad _ hlnul, hlval, hutf target, hlnk⟩, rfl⟩)

private theorem packEntry_ustarStream (pOpts : PackOptions × UnpackOptions)
    (entry : TarEntry) (out out' : ByteArray)
    (hAbs : pOpts.1.allowAbsolute = true → pOpts.2.allowAbsolute = true)
    (hPar : pOpts.1.allowParentTraversal = true → pOpts.2.allowParentTraversal = true)
    (hpack : Impl.packEntry pOpts.1 entry out = .ok out') :
    ∃ chunk : List UInt8,
      out'.data.toList = out.data.toList ++ chunk ∧
      chunk.length % 512 = 0 ∧
      ∀ rest tail, UstarPackedStream pOpts.2 rest tail → UstarPackedStream pOpts.2 (chunk ++ rest) (entry :: tail) := by
  unfold Impl.packEntry at hpack
  let pathBytes := entry.path.toByteArray
  change (if !Impl.validatePath pOpts.1.allowAbsolute pOpts.1.allowParentTraversal pathBytes then _ else _) = _ at hpack
  cases hvp : Impl.validatePath pOpts.1.allowAbsolute pOpts.1.allowParentTraversal pathBytes
  · simp [hvp] at hpack
  simp only [hvp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpack
  have hpathP := (validatePath_iff pOpts.1.allowAbsolute pOpts.1.allowParentTraversal pathBytes).mp hvp
  have hpathU := validPathBytes_mono hAbs hPar hpathP
  have hspSpec := splitPathBounds_spec (bs := pathBytes) hpathP.1 hpathP.2.2.1
  cases hsp : Impl.splitPathBounds entry.path.toByteArray with
  | error e => simp [hsp] at hpack
  | ok pair =>
    rcases pair with ⟨pfxLen, nameStart⟩
    rw [hsp] at hspSpec
    simp only [hsp] at hpack
    obtain ⟨hpfxBound, hnameStartBound, hpfxLe, hnameNe, hnameLe, hpfxNul, hnameNul, hsplit, hjoin⟩ := hspSpec
    by_cases hmode : entry.mode.toNat ≥ Impl.maxMode
    · simp [hmode] at hpack
    simp only [hmode, ↓reduceIte] at hpack
    by_cases hnum : (entry.uid ≥ Impl.maxOctal7 || entry.gid ≥ Impl.maxOctal7 ||
        entry.mtime ≥ Impl.maxOctal11) = true
    · simp [hnum] at hpack
    simp only [hnum, Bool.false_eq_true, ↓reduceIte] at hpack
    simp only [Impl.maxOctal7, Impl.maxOctal11] at hnum
    have huidLt : entry.uid < 8 ^ 7 := Classical.byContradiction fun h => hnum (by simp [show entry.uid ≥ 2097152 by omega])
    have hgidLt : entry.gid < 8 ^ 7 := Classical.byContradiction fun h => hnum (by simp [show entry.gid ≥ 2097152 by omega])
    have hmtimeLt : entry.mtime < 8 ^ 11 := Classical.byContradiction fun h => hnum (by simp [show entry.mtime ≥ 8589934592 by omega])
    have hnameBound : nameStart + (pathBytes.size - nameStart) ≤ pathBytes.size :=
      Nat.le_of_eq (Nat.add_sub_cancel' hnameStartBound)
    let unameBytes := entry.uname.toByteArray
    let gnameBytes := entry.gname.toByteArray
    change (if !Impl.hasNoNulRange unameBytes 0 unameBytes.size ||
        !Impl.hasNoNulRange gnameBytes 0 gnameBytes.size then _ else _) = _ at hpack
    by_cases hnul : (!Impl.hasNoNulRange unameBytes 0 unameBytes.size ||
        !Impl.hasNoNulRange gnameBytes 0 gnameBytes.size) = true
    · simp [hnul] at hpack
    simp only [hnul, Bool.false_eq_true, ↓reduceIte] at hpack
    have hnul1 : Impl.hasNoNulRange unameBytes 0 unameBytes.size = true :=
      Classical.byContradiction fun h => hnul (by simp [Bool.eq_false_iff.mpr h])
    have hnul2 : Impl.hasNoNulRange gnameBytes 0 gnameBytes.size = true :=
      Classical.byContradiction fun h => hnul (by simp [Bool.eq_false_iff.mpr h])
    have hunameNul : 0x00 ∉ unameBytes.data.toList := by
      have := (hasNoNulRange_iff unameBytes 0 unameBytes.size (by omega)).mp hnul1
      rwa [← ba_len unameBytes, byteSlice_full] at this
    have hgnameNul : 0x00 ∉ gnameBytes.data.toList := by
      have := (hasNoNulRange_iff gnameBytes 0 gnameBytes.size (by omega)).mp hnul2
      rwa [← ba_len gnameBytes, byteSlice_full] at this
    change (if unameBytes.size > 31 || gnameBytes.size > 31 then _ else _) = _ at hpack
    by_cases hstrSz : (unameBytes.size > 31 || gnameBytes.size > 31) = true
    · simp [hstrSz] at hpack
    simp only [hstrSz, Bool.false_eq_true, ↓reduceIte] at hpack
    have hunameLe : unameBytes.size ≤ 31 := Classical.byContradiction fun h => hstrSz (by simp [show unameBytes.size > 31 by omega])
    have hgnameLe : gnameBytes.size ≤ 31 := Classical.byContradiction fun h => hstrSz (by simp [show gnameBytes.size > 31 by omega])
    cases hpay : entry.payload with
    | regular data =>
      simp only [hpay] at hpack
      by_cases hdsz : data.size ≥ Impl.maxOctal11
      · simp [hdsz] at hpack
      simp only [hdsz, ↓reduceIte, Except.ok.injEq] at hpack
      subst hpack
      obtain ⟨hdr, hhdrEq, hhdrSpec⟩ :=
        appendHeader_spec pOpts.2 out pathBytes nameStart (pathBytes.size - nameStart) pfxLen
          ByteArray.empty unameBytes gnameBytes entry data.size 0x30 false
          hnameBound hpfxBound hnameNe hnameLe hnameNul hpfxLe hpfxNul (by decide)
          hunameLe hunameNul hgnameLe hgnameNul rfl rfl rfl hsplit hjoin hpathU
          (by unfold Impl.maxMode at hmode; omega) huidLt hgidLt
          (by unfold Impl.maxOctal11 at hdsz; omega) hmtimeLt
          (Or.inl ⟨rfl, rfl, ⟨data, hpay, rfl⟩, rfl⟩)
      let pad : List UInt8 := List.replicate (ustarPadLen data.size) 0x00
      have hhdrLen : hdr.length = 512 := hhdrSpec.1.1
      have hdlen : data.data.toList.length = data.size := ba_len data
      refine ⟨hdr ++ data.data.toList ++ pad, ?_, ?_, ?_⟩
      · rw [pushZeros_toList, ba_append, hhdrEq]
        simp [pad, Impl.padLen, ustarPadLen, List.append_assoc]
      · simp only [List.length_append, hhdrLen, hdlen, pad, List.length_replicate, ustarPadLen]
        omega
      · intro rest tail hrest
        have hba : ByteArray.mk (Array.mk data.data.toList) = data := ba_ext_list rfl
        exact .regular hdr data.data.toList pad rest entry tail (hdlen ▸ hhdrSpec)
          (hba ▸ hpay) (by simp [pad, hdlen]) (by intro b hb; exact List.eq_of_mem_replicate hb) hrest
    | directory =>
      simp only [hpay, Except.ok.injEq] at hpack
      subst hpack
      obtain ⟨hdr, hhdrEq, hhdrSpec⟩ :=
        appendHeader_spec pOpts.2 out pathBytes nameStart (pathBytes.size - nameStart) pfxLen
          ByteArray.empty unameBytes gnameBytes entry 0 0x35 true
          hnameBound hpfxBound hnameNe hnameLe hnameNul hpfxLe hpfxNul (by decide)
          hunameLe hunameNul hgnameLe hgnameNul rfl rfl rfl hsplit hjoin hpathU
          (by unfold Impl.maxMode at hmode; omega) huidLt hgidLt (by decide) hmtimeLt
          (Or.inr (Or.inl ⟨rfl, rfl, rfl, hpay, rfl⟩))
      exact ⟨hdr, hhdrEq, by rw [hhdrSpec.1.1], fun rest tail hrest =>
        .nonRegular hdr rest entry tail hhdrSpec (Or.inl hpay) hrest⟩
    | symlink target =>
      simp only [hpay] at hpack
      let linkBytes := target.toByteArray
      change (if !Impl.validateLinkTarget pOpts.1.allowAbsolute pOpts.1.allowParentTraversal linkBytes then _ else _) = _ at hpack
      cases hvl : Impl.validateLinkTarget pOpts.1.allowAbsolute pOpts.1.allowParentTraversal linkBytes
      · simp [hvl] at hpack
      simp only [hvl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpack
      change (if linkBytes.size > 100 then _ else _) = _ at hpack
      by_cases hlsz : linkBytes.size > 100
      · simp [hlsz] at hpack
      simp only [hlsz, ↓reduceIte, Except.ok.injEq] at hpack
      subst hpack
      have hlinkP := (validateLinkTarget_iff pOpts.1.allowAbsolute pOpts.1.allowParentTraversal linkBytes).mp hvl
      have hlinkU := validLinkTargetBytes_mono hAbs hPar hlinkP
      obtain ⟨hdr, hhdrEq, hhdrSpec⟩ :=
        appendHeader_spec pOpts.2 out pathBytes nameStart (pathBytes.size - nameStart) pfxLen
          linkBytes unameBytes gnameBytes entry 0 0x32 false
          hnameBound hpfxBound hnameNe hnameLe hnameNul hpfxLe hpfxNul (by omega)
          hunameLe hunameNul hgnameLe hgnameNul rfl rfl rfl hsplit hjoin hpathU
          (by unfold Impl.maxMode at hmode; omega) huidLt hgidLt (by decide) hmtimeLt
          (Or.inr (Or.inr ⟨rfl, rfl, target, rfl, hlinkP.2.1, hlinkU, hpay, rfl⟩))
      exact ⟨hdr, hhdrEq, by rw [hhdrSpec.1.1], fun rest tail hrest =>
        .nonRegular hdr rest entry tail hhdrSpec (Or.inr ⟨target, hpay⟩) hrest⟩

private theorem packEntriesGo_ustarStream (pOpts : PackOptions) (uOpts : UnpackOptions)
    (entries : Array TarEntry) (i r : Nat) (out body : ByteArray)
    (hAbs : pOpts.allowAbsolute = true → uOpts.allowAbsolute = true)
    (hPar : pOpts.allowParentTraversal = true → uOpts.allowParentTraversal = true)
    (hir : i + r = entries.size)
    (hpack : Impl.packEntriesGo pOpts entries i r out = .ok body) :
    ∃ chunk : List UInt8,
      body.data.toList = out.data.toList ++ chunk ∧
      chunk.length % 512 = 0 ∧
      UstarPackedStream uOpts (chunk ++ List.replicate 1024 0x00) (entries.toList.drop i) := by
  induction r generalizing i out with
  | zero =>
    simp only [Impl.packEntriesGo, Except.ok.injEq] at hpack
    subst hpack
    refine ⟨[], by simp, by simp, ?_⟩
    have hrep1024 : List.replicate 1024 (0x00 : UInt8) =
        List.replicate 512 0x00 ++ List.replicate 512 0x00 := by
      have go (m n : Nat) : List.replicate (m + n) (0x00 : UInt8) =
          List.replicate m 0x00 ++ List.replicate n 0x00 := by
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]
      exact go 512 512
    rw [List.nil_append, List.drop_of_length_le (by simp; omega), hrep1024]
    exact .trailer _ _ List.length_replicate List.length_replicate
      (fun _ h => List.eq_of_mem_replicate h)
      (fun _ h => List.eq_of_mem_replicate h)
  | succ r ih =>
    have hilt : i < entries.size := by omega
    unfold Impl.packEntriesGo at hpack
    simp only [hilt, ↓reduceDIte] at hpack
    cases he : Impl.packEntry pOpts entries[i] out with
    | error e => simp [he] at hpack
    | ok out' =>
      simp only [he] at hpack
      obtain ⟨c1, hc1Eq, hc1Mod, hc1Stream⟩ :=
        packEntry_ustarStream (pOpts, uOpts) entries[i] out out' hAbs hPar he
      obtain ⟨c2, hc2Eq, hc2Mod, hc2Stream⟩ := ih (i + 1) out' (by omega) hpack
      refine ⟨c1 ++ c2, by rw [hc2Eq, hc1Eq, List.append_assoc], by simp; omega, ?_⟩
      rw [List.drop_eq_getElem_cons hilt, List.append_assoc]
      exact hc1Stream _ _ hc2Stream

theorem packWith_ustarArchive (pOpts : PackOptions) (uOpts : UnpackOptions)
    (entries : Array TarEntry) (archive : ByteArray)
    (hPack : packWith pOpts entries = .ok archive)
    (hAbs : pOpts.allowAbsolute = true → uOpts.allowAbsolute = true)
    (hParent : pOpts.allowParentTraversal = true → uOpts.allowParentTraversal = true)
    (hEntries : entries.size ≤ uOpts.maxEntries)
    (hBytes : totalPayloadBytes entries ≤ uOpts.maxTotalBytes) :
    UstarPackedArchive uOpts archive entries := by
  change Impl.packWith pOpts entries = .ok archive at hPack
  unfold Impl.packWith at hPack
  cases hb : Impl.packEntriesGo pOpts entries 0 entries.size ByteArray.empty with
  | error e => simp [hb] at hPack
  | ok body =>
    simp only [hb, Except.ok.injEq] at hPack
    subst hPack
    obtain ⟨chunk, hchunkEq, hchunkMod, hstream⟩ :=
      packEntriesGo_ustarStream pOpts uOpts entries 0 entries.size ByteArray.empty body hAbs hParent (by omega) hb
    have harch : (Impl.pushZeros body 1024).data.toList = chunk ++ List.replicate 1024 0x00 := by
      rw [pushZeros_toList, hchunkEq]
      rfl
    have hsz : (Impl.pushZeros body 1024).size = chunk.length + 1024 := by
      rw [← ba_len, harch, List.length_append, List.length_replicate]
    rw [List.drop_zero] at hstream
    exact ⟨by omega, by omega, hEntries, hBytes, by rw [harch]; exact hstream⟩

theorem unpackWith_packWith (pOpts : PackOptions) (uOpts : UnpackOptions)
    (entries : Array TarEntry) (archive : ByteArray)
    (hPack : packWith pOpts entries = .ok archive)
    (hAbs : pOpts.allowAbsolute = true → uOpts.allowAbsolute = true)
    (hParent : pOpts.allowParentTraversal = true → uOpts.allowParentTraversal = true)
    (hEntries : entries.size ≤ uOpts.maxEntries)
    (hBytes : totalPayloadBytes entries ≤ uOpts.maxTotalBytes) :
    unpackWith uOpts archive = .ok entries :=
  (unpackWith_iff_ustarArchive uOpts archive entries).mpr
    (packWith_ustarArchive pOpts uOpts entries archive hPack hAbs hParent hEntries hBytes).toUstarArchive

theorem packWith_injective (opts : PackOptions) (a b : Array TarEntry) (bs : ByteArray)
    (ha : packWith opts a = .ok bs) (hb : packWith opts b = .ok bs) :
    a = b := by
  let uOpts : UnpackOptions := {
    allowAbsolute := opts.allowAbsolute
    allowParentTraversal := opts.allowParentTraversal
    maxEntries := max a.size b.size
    maxTotalBytes := max (totalPayloadBytes a) (totalPayloadBytes b)
  }
  have hua := unpackWith_packWith opts uOpts a bs ha id id (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hub := unpackWith_packWith opts uOpts b bs hb id id (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  rw [hua] at hub
  exact Except.ok.inj hub

theorem packWith_size_mod_512 (opts : PackOptions) (entries : Array TarEntry)
    (archive : ByteArray) (hPack : packWith opts entries = .ok archive) :
    archive.size % 512 = 0 :=
  (packWith_ustarArchive opts {
    allowAbsolute := opts.allowAbsolute
    allowParentTraversal := opts.allowParentTraversal
    maxEntries := entries.size
    maxTotalBytes := totalPayloadBytes entries
  } entries archive hPack id id (Nat.le_refl _) (Nat.le_refl _)).2.1

theorem packWith_size_ge_1024 (opts : PackOptions) (entries : Array TarEntry)
    (archive : ByteArray) (hPack : packWith opts entries = .ok archive) :
    archive.size ≥ 1024 :=
  (packWith_ustarArchive opts {
    allowAbsolute := opts.allowAbsolute
    allowParentTraversal := opts.allowParentTraversal
    maxEntries := entries.size
    maxTotalBytes := totalPayloadBytes entries
  } entries archive hPack id id (Nat.le_refl _) (Nat.le_refl _)).1

private theorem packEntry_isOk_iff (pOpts : PackOptions) (entry : TarEntry) (out : ByteArray) :
    (∃ out', Impl.packEntry pOpts entry out = .ok out') ↔ ValidPackEntry pOpts entry := by
  have hvpIff := validatePath_iff pOpts.allowAbsolute pOpts.allowParentTraversal entry.path.toByteArray
  unfold Impl.packEntry ValidPackEntry
  dsimp only
  cases hvp : Impl.validatePath pOpts.allowAbsolute pOpts.allowParentTraversal entry.path.toByteArray
  · simp only [Bool.not_false, ↓reduceIte, reduceCtorEq, exists_false, false_iff]
    intro hv
    exact absurd (hvpIff.mpr hv.1) (by simp [hvp])
  · have hpathP : ValidPathBytes pOpts.allowAbsolute pOpts.allowParentTraversal entry.path.toByteArray.data.toList :=
      hvpIff.mp hvp
    have hspSpec := splitPathBounds_spec (bs := entry.path.toByteArray) hpathP.1 hpathP.2.2.1
    cases hsp : Impl.splitPathBounds entry.path.toByteArray with
    | error e =>
      rw [hsp] at hspSpec
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, exists_false, false_iff]
      rintro ⟨_, ⟨pfx, name, hs⟩, _⟩
      exact hspSpec.2 pfx name hs
    | ok pair =>
      rcases pair with ⟨pfxLen, nameStart⟩
      rw [hsp] at hspSpec
      have hhasSplit : ∃ pfx name, UstarCanonicalPathSplit entry.path.toByteArray.data.toList pfx name :=
        ⟨_, _, hspSpec.2.2.2.2.2.2.2.1⟩
      have hunIff := hasNoNulRange_iff entry.uname.toByteArray 0 entry.uname.toByteArray.size (by omega)
      rw [show byteSlice entry.uname.toByteArray.data.toList 0 entry.uname.toByteArray.size =
          entry.uname.toByteArray.data.toList by rw [← ba_len, byteSlice_full]] at hunIff
      have hgnIff := hasNoNulRange_iff entry.gname.toByteArray 0 entry.gname.toByteArray.size (by omega)
      rw [show byteSlice entry.gname.toByteArray.data.toList 0 entry.gname.toByteArray.size =
          entry.gname.toByteArray.data.toList by rw [← ba_len, byteSlice_full]] at hgnIff
      have hunLen : entry.uname.toByteArray.data.toList.length = entry.uname.toByteArray.size :=
        ba_len entry.uname.toByteArray
      have hgnLen : entry.gname.toByteArray.data.toList.length = entry.gname.toByteArray.size :=
        ba_len entry.gname.toByteArray
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hmode : entry.mode.toNat ≥ Impl.maxMode
      · simp only [hmode, ↓reduceIte, reduceCtorEq, exists_false, false_iff]
        unfold Impl.maxMode at hmode
        intro hv; omega
      simp only [hmode, ↓reduceIte]
      unfold Impl.maxMode at hmode
      by_cases hnum : (entry.uid ≥ Impl.maxOctal7 || entry.gid ≥ Impl.maxOctal7 || entry.mtime ≥ Impl.maxOctal11) = true
      · simp only [hnum, ↓reduceIte, reduceCtorEq, exists_false, false_iff]
        intro hv
        have h1 : decide (entry.uid ≥ Impl.maxOctal7) = false := decide_eq_false (by unfold Impl.maxOctal7; omega)
        have h2 : decide (entry.gid ≥ Impl.maxOctal7) = false := decide_eq_false (by unfold Impl.maxOctal7; omega)
        have h3 : decide (entry.mtime ≥ Impl.maxOctal11) = false := decide_eq_false (by unfold Impl.maxOctal11; omega)
        simp only [h1, h2, h3, Bool.or_self, Bool.false_eq_true] at hnum
      have hnum' : entry.uid < 0o10000000 ∧ entry.gid < 0o10000000 ∧ entry.mtime < 0o100000000000 :=
        ⟨Classical.byContradiction fun h => hnum (by simp [decide_eq_true (show entry.uid ≥ Impl.maxOctal7 by unfold Impl.maxOctal7; omega)]),
         Classical.byContradiction fun h => hnum (by simp [decide_eq_true (show entry.gid ≥ Impl.maxOctal7 by unfold Impl.maxOctal7; omega)]),
         Classical.byContradiction fun h => hnum (by simp [decide_eq_true (show entry.mtime ≥ Impl.maxOctal11 by unfold Impl.maxOctal11; omega)])⟩
      simp only [hnum, Bool.false_eq_true, ↓reduceIte]
      cases hun : Impl.hasNoNulRange entry.uname.toByteArray 0 entry.uname.toByteArray.size <;>
        cases hgn : Impl.hasNoNulRange entry.gname.toByteArray 0 entry.gname.toByteArray.size
      · simp only [Bool.not_false, Bool.or_self, ↓reduceIte, reduceCtorEq, exists_false, false_iff]
        intro hv; have ht := hunIff.mpr hv.2.2.2.2.2.2.1; rw [hun] at ht; cases ht
      · simp only [Bool.not_false, Bool.true_or, ↓reduceIte, reduceCtorEq, exists_false, false_iff]
        intro hv; have ht := hunIff.mpr hv.2.2.2.2.2.2.1; rw [hun] at ht; cases ht
      · simp only [Bool.not_false, Bool.or_true, ↓reduceIte, reduceCtorEq, exists_false, false_iff]
        intro hv; have ht := hgnIff.mpr hv.2.2.2.2.2.2.2.2.1; rw [hgn] at ht; cases ht
      · have hunOk : 0x00 ∉ entry.uname.toByteArray.data.toList := hunIff.mp hun
        have hgnOk : 0x00 ∉ entry.gname.toByteArray.data.toList := hgnIff.mp hgn
        simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        by_cases hlenUG : (entry.uname.toByteArray.size > 31 || entry.gname.toByteArray.size > 31) = true
        · simp only [hlenUG, ↓reduceIte, reduceCtorEq, exists_false, false_iff]
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hlenUG
          intro hv; omega
        have hlenUG' : entry.uname.toByteArray.data.toList.length ≤ 31 ∧
            entry.gname.toByteArray.data.toList.length ≤ 31 :=
          ⟨Classical.byContradiction fun h => hlenUG (by
              rw [decide_eq_true (show entry.uname.toByteArray.size > 31 by omega)]; rfl),
           Classical.byContradiction fun h => hlenUG (by
              rw [decide_eq_true (show entry.gname.toByteArray.size > 31 by omega)]; simp)⟩
        simp only [hlenUG, Bool.false_eq_true, ↓reduceIte]
        have hprefix :
            ∀ P : Prop,
              (ValidPathBytes pOpts.allowAbsolute pOpts.allowParentTraversal entry.path.toByteArray.data.toList ∧
                (∃ prefixBytes nameBytes, UstarCanonicalPathSplit entry.path.toByteArray.data.toList prefixBytes nameBytes) ∧
                entry.mode.toNat < 0o10000 ∧
                entry.uid < 0o10000000 ∧
                entry.gid < 0o10000000 ∧
                entry.mtime < 0o100000000000 ∧
                0x00 ∉ entry.uname.toByteArray.data.toList ∧
                entry.uname.toByteArray.data.toList.length ≤ 31 ∧
                0x00 ∉ entry.gname.toByteArray.data.toList ∧
                entry.gname.toByteArray.data.toList.length ≤ 31 ∧
                P) ↔ P := fun _ =>
          ⟨fun h => h.2.2.2.2.2.2.2.2.2.2,
           fun hp => ⟨hpathP, hhasSplit, by omega, hnum'.1, hnum'.2.1, hnum'.2.2, hunOk, hlenUG'.1, hgnOk, hlenUG'.2, hp⟩⟩
        rw [hprefix]
        cases hpay : entry.payload with
        | regular data =>
          by_cases hdsz : data.size ≥ Impl.maxOctal11 <;>
            simp [hdsz] <;> unfold Impl.maxOctal11 at hdsz <;> omega
        | directory =>
          simp
        | symlink target =>
          have hvlIff := validateLinkTarget_iff pOpts.allowAbsolute pOpts.allowParentTraversal target.toByteArray
          have hll : target.toByteArray.data.toList.length = target.toByteArray.size := ba_len target.toByteArray
          cases hvl : Impl.validateLinkTarget pOpts.allowAbsolute pOpts.allowParentTraversal target.toByteArray
          · simp only [hvl, Bool.not_false, ↓reduceIte, reduceCtorEq, exists_false, false_iff]
            intro hv; exact absurd (hvlIff.mpr hv.1) (by simp [hvl])
          · have hlinkOk := hvlIff.mp hvl
            simp only [hvl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hlsz : target.toByteArray.size > 100
            · simp only [hlsz, ↓reduceIte, reduceCtorEq, exists_false, false_iff]
              intro hv; omega
            · simp only [hlsz, ↓reduceIte, Except.ok.injEq, exists_eq', true_iff]
              exact ⟨hlinkOk, by omega⟩

private theorem packEntriesGo_isOk_iff (pOpts : PackOptions) (entries : Array TarEntry)
    (i r : Nat) (out : ByteArray) (hir : i + r = entries.size) :
    (∃ body, Impl.packEntriesGo pOpts entries i r out = .ok body) ↔
      ∀ e ∈ entries.toList.drop i, ValidPackEntry pOpts e := by
  induction r generalizing i out with
  | zero =>
    rw [List.drop_of_length_le (by rw [Array.length_toList]; omega)]
    simp [Impl.packEntriesGo]
  | succ r ih =>
    have hilt : i < entries.size := by omega
    unfold Impl.packEntriesGo
    simp only [hilt, ↓reduceDIte, List.drop_eq_getElem_cons hilt, List.mem_cons, forall_eq_or_imp]
    cases he : Impl.packEntry pOpts entries[i] out with
    | error err =>
      simp only [reduceCtorEq, exists_false, false_iff, not_and]
      intro hv
      obtain ⟨_, hcontra⟩ := (packEntry_isOk_iff pOpts entries[i] out).mpr hv
      rw [he] at hcontra
      cases hcontra
    | ok out' =>
      have hv : ValidPackEntry pOpts entries[i] := (packEntry_isOk_iff pOpts entries[i] out).mp ⟨out', he⟩
      simp [hv, ih (i + 1) out' (by omega)]

theorem packWith_isOk_iff (pOpts : PackOptions) (entries : Array TarEntry) :
    (∃ archive, packWith pOpts entries = .ok archive) ↔
      ∀ e ∈ entries.toList, ValidPackEntry pOpts e := by
  change (∃ archive, Impl.packWith pOpts entries = .ok archive) ↔ _
  unfold Impl.packWith
  rw [← List.drop_zero (l := entries.toList),
    ← packEntriesGo_isOk_iff pOpts entries 0 entries.size ByteArray.empty (Nat.zero_add _)]
  cases Impl.packEntriesGo pOpts entries 0 entries.size ByteArray.empty <;> simp

private theorem packWith_singleton_error (opts : PackOptions) (entry : TarEntry) (e : TarError)
    (h : Impl.packEntry opts entry ByteArray.empty = .error e) :
    packWith opts #[entry] = .error e := by
  change Impl.packWith opts #[entry] = .error e
  simp [Impl.packWith, Impl.packEntriesGo, h]

theorem packWith_error_invalidPath (opts : PackOptions) (entry : TarEntry)
    (h : ¬ ValidPathBytes opts.allowAbsolute opts.allowParentTraversal entry.path.toByteArray.data.toList) :
    packWith opts #[entry] = .error .invalidPath := by
  apply packWith_singleton_error
  unfold Impl.packEntry
  have hvp : Impl.validatePath opts.allowAbsolute opts.allowParentTraversal entry.path.toByteArray = false :=
    Bool.eq_false_iff.mpr (mt (validatePath_iff _ _ _).mp h)
  simp [hvp]

theorem packWith_error_fieldTooLong (opts : PackOptions) (entry : TarEntry)
    (hpath : ValidPathBytes opts.allowAbsolute opts.allowParentTraversal entry.path.toByteArray.data.toList)
    (hnosplit : ∀ p n, ¬ UstarCanonicalPathSplit entry.path.toByteArray.data.toList p n) :
    packWith opts #[entry] = .error .fieldTooLong := by
  apply packWith_singleton_error
  unfold Impl.packEntry
  have hvp := (validatePath_iff _ _ _).mpr hpath
  have hspSpec := splitPathBounds_spec (bs := entry.path.toByteArray) hpath.1 hpath.2.2.1
  cases hsp : Impl.splitPathBounds entry.path.toByteArray with
  | error e =>
    rw [hsp] at hspSpec
    simp [hvp, hsp, hspSpec.1]
  | ok pair =>
    rw [hsp] at hspSpec
    exact absurd hspSpec.2.2.2.2.2.2.2.1 (hnosplit _ _)

theorem packWith_error_invalidField (opts : PackOptions) (entry : TarEntry)
    (hpath : ValidPathBytes opts.allowAbsolute opts.allowParentTraversal entry.path.toByteArray.data.toList)
    (hsplit : ∃ p n, UstarCanonicalPathSplit entry.path.toByteArray.data.toList p n)
    (hmode : entry.mode.toNat ≥ 0o10000) :
    packWith opts #[entry] = .error .invalidField := by
  apply packWith_singleton_error
  unfold Impl.packEntry
  have hvp := (validatePath_iff _ _ _).mpr hpath
  have hspSpec := splitPathBounds_spec (bs := entry.path.toByteArray) hpath.1 hpath.2.2.1
  cases hsp : Impl.splitPathBounds entry.path.toByteArray with
  | error e =>
    rw [hsp] at hspSpec
    obtain ⟨p, n, hs⟩ := hsplit
    exact absurd hs (hspSpec.2 p n)
  | ok pair =>
    simp [hvp, hsp, Impl.maxMode, hmode]

theorem packWith_error_invalidLinkTarget (opts : PackOptions) (entry : TarEntry) (target : String)
    (hbase : ValidPackEntry opts { entry with payload := .directory })
    (hpay : entry.payload = .symlink target)
    (hbad : ¬ ValidLinkTargetBytes opts.allowAbsolute opts.allowParentTraversal target.toByteArray.data.toList) :
    packWith opts #[entry] = .error .invalidLinkTarget := by
  apply packWith_singleton_error
  obtain ⟨_, hbaseOk⟩ := (packEntry_isOk_iff opts { entry with payload := .directory } ByteArray.empty).mpr hbase
  have hvl : Impl.validateLinkTarget opts.allowAbsolute opts.allowParentTraversal target.toByteArray = false :=
    Bool.eq_false_iff.mpr (mt (validateLinkTarget_iff _ _ _).mp hbad)
  unfold Impl.packEntry at hbaseOk ⊢
  dsimp only at hbaseOk ⊢
  rw [hpay]
  split at hbaseOk
  · cases hbaseOk
  · split at hbaseOk
    · cases hbaseOk
    · split at hbaseOk
      · cases hbaseOk
      · split at hbaseOk
        · cases hbaseOk
        · split at hbaseOk
          · cases hbaseOk
          · split at hbaseOk
            · cases hbaseOk
            · simp only [*, ↓reduceIte, Bool.not_false, Bool.false_eq_true]

theorem unpackWith_error_invalidArchiveSize (opts : UnpackOptions) (bytes : ByteArray)
    (h : bytes.size < 1024 ∨ bytes.size % 512 ≠ 0) :
    unpackWith opts bytes = .error .invalidArchiveSize := by
  change Impl.unpackWith opts bytes = .error .invalidArchiveSize
  unfold Impl.unpackWith
  have hcond : (bytes.size < 1024 || bytes.size % 512 != 0) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
    exact h
  simp [hcond]

private theorem unpackWith_first_decode_error (opts : UnpackOptions) (bytes : ByteArray) (e : TarError)
    (hge : bytes.size ≥ 1024) (hmod : bytes.size % 512 = 0)
    (hnz : ¬ AllZeroBytes (byteSlice bytes.data.toList 0 512))
    (hdec : Impl.decodeEntry opts bytes 0 0 0 = .error e) :
    unpackWith opts bytes = .error e := by
  change Impl.unpackWith opts bytes = .error e
  unfold Impl.unpackWith
  have hcond : (bytes.size < 1024 || bytes.size % 512 != 0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
    omega
  have hfuel : bytes.size / 512 = (bytes.size / 512 - 1) + 1 := by omega
  have hz : Impl.isZeroRange bytes 0 512 = false :=
    Bool.eq_false_iff.mpr fun h => hnz ((isZeroRange_iff_le bytes 0 512 (Nat.zero_le _)).mp h).2
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [hfuel]
  unfold Impl.unpackLoop
  simp [show ¬(0 + 512 > bytes.size) by omega, hz, hdec]

private theorem decodeEntry_header_sum (bytes : ByteArray) (h512 : 512 ≤ bytes.size) :
    Impl.sumRange bytes (0 + 156) 356 (Impl.sumRange bytes 0 148 256) =
      headerChecksum (byteSlice bytes.data.toList 0 512) := by
  rw [Nat.zero_add, sumRange_eq bytes 0 148 256 (by omega), sumRange_eq bytes 156 356 _ (by omega)]
  simp only [headerChecksum, byteSlice_sub _ 0 0 148 512 (by omega),
    byteSlice_sub _ 0 156 356 512 (by omega), Nat.add_zero, Nat.zero_add]
  omega

private theorem decodeEntry_numerals_error (opts : UnpackOptions) (bytes : ByteArray)
    (modeNat uid gid size mtime : Nat) (e : TarError)
    (h512 : 512 ≤ bytes.size)
    (hnum : UstarHeaderNumerals (byteSlice bytes.data.toList 0 512) modeNat uid gid size mtime)
    (hmax : 0 < opts.maxEntries)
    (hrest :
      (match Impl.decodePayload opts bytes 0 0 size bytes[0 + 156] with
      | .error err => .error err
      | .ok (payload, nextOff, nextTotal, isDir) =>
        let nameLen := Impl.cStringLenGo bytes 0 100 0
        if nameLen == 0 then
          .error .invalidPath
        else
          let prefixLen := Impl.cStringLenGo bytes (0 + 345) 155 0
          let combined :=
            if prefixLen == 0 then
              bytes.extract 0 (0 + nameLen)
            else
              let buf := ByteArray.emptyWithCapacity (prefixLen + 1 + nameLen)
              Impl.pushRange bytes ((Impl.pushRange bytes buf (0 + 345) prefixLen).push 0x2F) 0 nameLen
          let pathBytes := if isDir then Impl.stripDirTrailingSlash combined else combined
          if !Impl.validatePath opts.allowAbsolute opts.allowParentTraversal pathBytes then
            .error .invalidPath
          else
            let unameBytes := Impl.readCStringRange bytes (0 + 265) 32
            let gnameBytes := Impl.readCStringRange bytes (0 + 297) 32
            match String.fromUTF8? pathBytes, String.fromUTF8? unameBytes, String.fromUTF8? gnameBytes with
            | some path, some uname, some gname =>
              .ok ({ path, payload, mode := UInt16.ofNat modeNat, uid, gid, mtime, uname, gname }, nextOff, nextTotal)
            | _, _, _ => .error .invalidUtf8 : Except TarError (TarEntry × Nat × Nat))
      = .error e) :
    Impl.decodeEntry opts bytes 0 0 0 = .error e := by
  obtain ⟨⟨_, _, hmag, hver, hchk⟩, hmo, hmoLt, hui, hgi, hsi, hmt⟩ := hnum
  have hmv := (hasUstarMagicVersion_iff bytes 0 h512).mpr ⟨hmag, hver⟩
  rw [byteSlice_sub _ 0 148 8 512 (by omega)] at hchk
  rw [byteSlice_sub _ 0 100 8 512 (by omega)] at hmo
  rw [byteSlice_sub _ 0 108 8 512 (by omega)] at hui
  rw [byteSlice_sub _ 0 116 8 512 (by omega)] at hgi
  rw [byteSlice_sub _ 0 124 12 512 (by omega)] at hsi
  rw [byteSlice_sub _ 0 136 12 512 (by omega)] at hmt
  unfold Impl.decodeEntry
  simp only [show 0 + 512 ≤ bytes.size by omega, ↓reduceDIte, hmv, Bool.not_true, Bool.false_eq_true,
    (parseOctalRange_iff bytes 148 8 _ (by omega)).mpr hchk, decodeEntry_header_sum bytes h512,
    bne_self_eq_false, show ¬(0 ≥ opts.maxEntries) by omega,
    (parseOctalRange_iff bytes 100 8 _ (by omega)).mpr hmo,
    (parseOctalRange_iff bytes 108 8 _ (by omega)).mpr hui,
    (parseOctalRange_iff bytes 116 8 _ (by omega)).mpr hgi,
    (parseOctalRange_iff bytes 124 12 _ (by omega)).mpr hsi,
    (parseOctalRange_iff bytes 136 12 _ (by omega)).mpr hmt,
    Impl.maxMode, show ¬(modeNat ≥ 0o10000) by omega]
  exact hrest

theorem unpackWith_error_missingTrailer (opts : UnpackOptions) (bytes : ByteArray) (entry : TarEntry)
    (hsz : bytes.size = 1024)
    (hhdr : UstarHeader opts (byteSlice bytes.data.toList 0 512) entry 0)
    (hnon : entry.payload = .directory ∨ ∃ target, entry.payload = .symlink target)
    (hmax : 0 < opts.maxEntries)
    (hz2 : AllZeroBytes (byteSlice bytes.data.toList 512 512)) :
    unpackWith opts bytes = .error .missingTrailer := by
  change Impl.unpackWith opts bytes = .error .missingTrailer
  unfold Impl.unpackWith
  have hnz : Impl.isZeroRange bytes 0 512 = false :=
    Bool.eq_false_iff.mpr fun h => hhdr.2.1 ((isZeroRange_iff_le bytes 0 512 (Nat.zero_le _)).mp h).2
  have hz : Impl.isZeroRange bytes 512 512 = true :=
    (isZeroRange_iff_le bytes 512 512 (by omega)).mpr ⟨by omega, hz2⟩
  have hdec := decodeEntry_complete opts bytes 0 0 0 0 512 entry
    (byteSlice bytes.data.toList 0 512) (by omega) rfl hhdr hmax (Or.inr ⟨hnon, rfl, rfl⟩)
  simp only [hsz, show (1024 < 1024 || 1024 % 512 != 0) = false by decide,
    Bool.false_eq_true, ↓reduceIte, show 1024 / 512 = 2 by decide]
  unfold Impl.unpackLoop
  simp only [show ¬(0 + 512 > bytes.size) by omega, hnz, Bool.false_eq_true, ↓reduceIte,
    Array.size_empty, hdec]
  unfold Impl.unpackLoop
  simp [hsz, hz]

theorem unpackWith_error_invalidHeader (opts : UnpackOptions) (bytes : ByteArray)
    (hge : bytes.size ≥ 1024) (hmod : bytes.size % 512 = 0)
    (hnz : ¬ AllZeroBytes (byteSlice bytes.data.toList 0 512))
    (hbad : ¬ (byteSlice (byteSlice bytes.data.toList 0 512) 257 6 = UstarMagicBytes ∧
      byteSlice (byteSlice bytes.data.toList 0 512) 263 2 = UstarVersionBytes)) :
    unpackWith opts bytes = .error .invalidHeader := by
  apply unpackWith_first_decode_error opts bytes .invalidHeader hge hmod hnz
  have hmv : Impl.hasUstarMagicVersion bytes 0 = false :=
    Bool.eq_false_iff.mpr (mt (hasUstarMagicVersion_iff bytes 0 (by omega)).mp hbad)
  unfold Impl.decodeEntry
  simp [show 0 + 512 ≤ bytes.size by omega, hmv]

theorem unpackWith_error_checksumMismatch (opts : UnpackOptions) (bytes : ByteArray) (expected : Nat)
    (hge : bytes.size ≥ 1024) (hmod : bytes.size % 512 = 0)
    (hnz : ¬ AllZeroBytes (byteSlice bytes.data.toList 0 512))
    (hmag : byteSlice (byteSlice bytes.data.toList 0 512) 257 6 = UstarMagicBytes)
    (hver : byteSlice (byteSlice bytes.data.toList 0 512) 263 2 = UstarVersionBytes)
    (hchk : UstarOctalField (byteSlice (byteSlice bytes.data.toList 0 512) 148 8) expected)
    (hne : expected ≠ headerChecksum (byteSlice bytes.data.toList 0 512)) :
    unpackWith opts bytes = .error .checksumMismatch := by
  apply unpackWith_first_decode_error opts bytes .checksumMismatch hge hmod hnz
  rw [byteSlice_sub _ 0 148 8 512 (by omega)] at hchk
  unfold Impl.decodeEntry
  simp [show 0 + 512 ≤ bytes.size by omega,
    (hasUstarMagicVersion_iff bytes 0 (by omega)).mpr ⟨hmag, hver⟩,
    (parseOctalRange_iff bytes 148 8 expected (by omega)).mpr hchk,
    decodeEntry_header_sum bytes (by omega), Ne.symm hne]

theorem unpackWith_error_tooManyEntries (opts : UnpackOptions) (bytes : ByteArray)
    (hge : bytes.size ≥ 1024) (hmod : bytes.size % 512 = 0)
    (henv : UstarHeaderEnvelope (byteSlice bytes.data.toList 0 512))
    (hmax : opts.maxEntries = 0) :
    unpackWith opts bytes = .error .tooManyEntries := by
  obtain ⟨_, hnz, hmag, hver, hchk⟩ := henv
  apply unpackWith_first_decode_error opts bytes .tooManyEntries hge hmod hnz
  rw [byteSlice_sub _ 0 148 8 512 (by omega)] at hchk
  unfold Impl.decodeEntry
  simp [show 0 + 512 ≤ bytes.size by omega,
    (hasUstarMagicVersion_iff bytes 0 (by omega)).mpr ⟨hmag, hver⟩,
    (parseOctalRange_iff bytes 148 8 _ (by omega)).mpr hchk,
    decodeEntry_header_sum bytes (by omega), hmax]

theorem unpackWith_error_tooManyBytes (opts : UnpackOptions) (bytes : ByteArray)
    (modeNat uid gid size mtime : Nat)
    (hge : bytes.size ≥ 1024) (hmod : bytes.size % 512 = 0)
    (hnum : UstarHeaderNumerals (byteSlice bytes.data.toList 0 512) modeNat uid gid size mtime)
    (hmax : 0 < opts.maxEntries)
    (htf : byteSlice (byteSlice bytes.data.toList 0 512) 156 1 = [0x30] ∨
      byteSlice (byteSlice bytes.data.toList 0 512) 156 1 = [0x00])
    (hbig : size > opts.maxTotalBytes) :
    unpackWith opts bytes = .error .tooManyBytes := by
  apply unpackWith_first_decode_error opts bytes .tooManyBytes hge hmod hnum.1.2.1
  apply decodeEntry_numerals_error opts bytes modeNat uid gid size mtime .tooManyBytes (by omega) hnum hmax
  have htfEq : byteSlice (byteSlice bytes.data.toList 0 512) 156 1 = [bytes[156]'(by omega)] := by
    rw [byteSlice_sub _ 0 156 1 512 (by omega), byteSlice_eq_getElem (by rw [ba_len]; omega)]
    rfl
  rw [htfEq] at htf
  unfold Impl.decodePayload
  rcases htf with h | h <;> simp [List.cons.inj h, hbig]

theorem unpackWith_error_nonZeroPadding (opts : UnpackOptions) (bytes : ByteArray)
    (modeNat uid gid size mtime : Nat)
    (hge : bytes.size ≥ 1024) (hmod : bytes.size % 512 = 0)
    (hnum : UstarHeaderNumerals (byteSlice bytes.data.toList 0 512) modeNat uid gid size mtime)
    (hmax : 0 < opts.maxEntries)
    (htf : byteSlice (byteSlice bytes.data.toList 0 512) 156 1 = [0x30] ∨
      byteSlice (byteSlice bytes.data.toList 0 512) 156 1 = [0x00])
    (hfit : size ≤ opts.maxTotalBytes)
    (hbound : 512 + size + ustarPadLen size ≤ bytes.size)
    (hpad : ¬ AllZeroBytes (byteSlice bytes.data.toList (512 + size) (ustarPadLen size))) :
    unpackWith opts bytes = .error .nonZeroPadding := by
  apply unpackWith_first_decode_error opts bytes .nonZeroPadding hge hmod hnum.1.2.1
  apply decodeEntry_numerals_error opts bytes modeNat uid gid size mtime .nonZeroPadding (by omega) hnum hmax
  have htfEq : byteSlice (byteSlice bytes.data.toList 0 512) 156 1 = [bytes[156]'(by omega)] := by
    rw [byteSlice_sub _ 0 156 1 512 (by omega), byteSlice_eq_getElem (by rw [ba_len]; omega)]
    rfl
  have hzp : Impl.isZeroRange bytes (512 + size) (Impl.padLen size) = false :=
    Bool.eq_false_iff.mpr fun h => hpad ((isZeroRange_iff_le bytes (512 + size) (ustarPadLen size) (by omega)).mp h).2
  rw [htfEq] at htf
  unfold Impl.decodePayload
  rcases htf with h | h <;> simp [List.cons.inj h, show ¬(size > opts.maxTotalBytes) by omega,
    show ¬(512 + size + Impl.padLen size > bytes.size) from by simpa [Impl.padLen, ustarPadLen] using Nat.not_lt.mpr hbound,
    hzp]

theorem unpackWith_error_nonZeroSize (opts : UnpackOptions) (bytes : ByteArray)
    (modeNat uid gid size mtime : Nat)
    (hge : bytes.size ≥ 1024) (hmod : bytes.size % 512 = 0)
    (hnum : UstarHeaderNumerals (byteSlice bytes.data.toList 0 512) modeNat uid gid size mtime)
    (hmax : 0 < opts.maxEntries)
    (htf : byteSlice (byteSlice bytes.data.toList 0 512) 156 1 = [0x35] ∨
      byteSlice (byteSlice bytes.data.toList 0 512) 156 1 = [0x32])
    (hsz : size ≠ 0) :
    unpackWith opts bytes = .error .nonZeroSize := by
  apply unpackWith_first_decode_error opts bytes .nonZeroSize hge hmod hnum.1.2.1
  apply decodeEntry_numerals_error opts bytes modeNat uid gid size mtime .nonZeroSize (by omega) hnum hmax
  have htfEq : byteSlice (byteSlice bytes.data.toList 0 512) 156 1 = [bytes[156]'(by omega)] := by
    rw [byteSlice_sub _ 0 156 1 512 (by omega), byteSlice_eq_getElem (by rw [ba_len]; omega)]
    rfl
  rw [htfEq] at htf
  unfold Impl.decodePayload
  rcases htf with h | h <;> simp [List.cons.inj h, hsz]

theorem unpackWith_error_unsupportedTypeFlag (opts : UnpackOptions) (bytes : ByteArray)
    (modeNat uid gid size mtime : Nat)
    (hge : bytes.size ≥ 1024) (hmod : bytes.size % 512 = 0)
    (hnum : UstarHeaderNumerals (byteSlice bytes.data.toList 0 512) modeNat uid gid size mtime)
    (hmax : 0 < opts.maxEntries)
    (h0 : byteSlice (byteSlice bytes.data.toList 0 512) 156 1 ≠ [0x30])
    (hz : byteSlice (byteSlice bytes.data.toList 0 512) 156 1 ≠ [0x00])
    (hd : byteSlice (byteSlice bytes.data.toList 0 512) 156 1 ≠ [0x35])
    (hl : byteSlice (byteSlice bytes.data.toList 0 512) 156 1 ≠ [0x32]) :
    unpackWith opts bytes = .error .unsupportedTypeFlag := by
  apply unpackWith_first_decode_error opts bytes .unsupportedTypeFlag hge hmod hnum.1.2.1
  apply decodeEntry_numerals_error opts bytes modeNat uid gid size mtime .unsupportedTypeFlag (by omega) hnum hmax
  have htfEq : byteSlice (byteSlice bytes.data.toList 0 512) 156 1 = [bytes[156]'(by omega)] := by
    rw [byteSlice_sub _ 0 156 1 512 (by omega), byteSlice_eq_getElem (by rw [ba_len]; omega)]
    rfl
  rw [htfEq] at h0 hz hd hl
  simp only [ne_eq, List.cons.injEq, and_true] at h0 hz hd hl
  have hb0 : (bytes[0 + 156]'(by omega) == 0x30) = false := beq_eq_false_iff_ne.mpr h0
  have hbz : (bytes[0 + 156]'(by omega) == 0x00) = false := beq_eq_false_iff_ne.mpr hz
  have hbd : (bytes[0 + 156]'(by omega) == 0x35) = false := beq_eq_false_iff_ne.mpr hd
  have hbl : (bytes[0 + 156]'(by omega) == 0x32) = false := beq_eq_false_iff_ne.mpr hl
  unfold Impl.decodePayload
  dsimp only
  rw [hb0, hbz, hbd, hbl]
  rfl

theorem unpackWith_error_invalidUtf8 (opts : UnpackOptions) (bytes : ByteArray)
    (modeNat uid gid mtime : Nat) (nameBytes : List UInt8)
    (hge : bytes.size ≥ 1024) (hmod : bytes.size % 512 = 0)
    (hnum : UstarHeaderNumerals (byteSlice bytes.data.toList 0 512) modeNat uid gid 0 mtime)
    (hmax : 0 < opts.maxEntries)
    (htf : byteSlice (byteSlice bytes.data.toList 0 512) 156 1 = [0x30])
    (hname : UstarCString (byteSlice (byteSlice bytes.data.toList 0 512) 0 100) nameBytes)
    (hne : nameBytes ≠ [])
    (hpfx : UstarCString (byteSlice (byteSlice bytes.data.toList 0 512) 345 155) [])
    (hvalid : ValidPathBytes opts.allowAbsolute opts.allowParentTraversal nameBytes)
    (hbad : String.fromUTF8? (ByteArray.mk (Array.mk nameBytes)) = none) :
    unpackWith opts bytes = .error .invalidUtf8 := by
  apply unpackWith_first_decode_error opts bytes .invalidUtf8 hge hmod hnum.1.2.1
  apply decodeEntry_numerals_error opts bytes modeNat uid gid 0 mtime .invalidUtf8 (by omega) hnum hmax
  have htfEq : byteSlice (byteSlice bytes.data.toList 0 512) 156 1 = [bytes[156]'(by omega)] := by
    rw [byteSlice_sub _ 0 156 1 512 (by omega), byteSlice_eq_getElem (by rw [ba_len]; omega)]
    rfl
  rw [htfEq] at htf
  obtain ⟨nameLen, hnameRes, hnameLe, hnameCs⟩ := cStringLenGo_spec bytes 0 100 0 (by omega)
  obtain ⟨pfxLen, hpfxRes, hpfxLe, hpfxCs⟩ := cStringLenGo_spec bytes 345 155 0 (by omega)
  rw [byteSlice_sub _ 0 0 100 512 (by omega), Nat.add_zero] at hname
  rw [byteSlice_sub _ 0 345 155 512 (by omega), Nat.zero_add] at hpfx
  have hnameEq : byteSlice bytes.data.toList 0 nameLen = nameBytes := ustarCString_unique hnameCs hname
  have hpfxEq : byteSlice bytes.data.toList 345 pfxLen = [] := ustarCString_unique hpfxCs hpfx
  have hn0 : nameLen ≠ 0 := by
    intro h0; subst h0; simp [byteSlice_zero] at hnameEq; exact hne hnameEq
  have hp0 : pfxLen = 0 := by
    have := congrArg List.length hpfxEq
    rwa [byteSlice_length (by rw [ba_len]; omega), List.length_nil] at this
  have hextr : bytes.extract 0 nameLen = ByteArray.mk (Array.mk nameBytes) :=
    ba_ext_list (by rw [ba_extract, Nat.sub_zero]; exact hnameEq)
  have hvp : Impl.validatePath opts.allowAbsolute opts.allowParentTraversal (ByteArray.mk (Array.mk nameBytes)) = true :=
    (validatePath_iff _ _ _).mpr hvalid
  unfold Impl.decodePayload
  simp [List.cons.inj htf, Impl.padLen, Impl.isZeroRange, show ¬(512 > bytes.size) by omega,
    hnameRes, hn0, hpfxRes, hp0, hextr, hvp, hbad]

theorem pack_empty_unpack :
    (pack #[]).bind unpack = .ok #[] := by
  have hex : ∃ a, packWith {} #[] = .ok a :=
    ⟨Impl.pushZeros ByteArray.empty 1024,
      by simp only [packWith, Impl.packWith, Impl.packEntriesGo, List.size_toArray, List.length_nil]⟩
  obtain ⟨a, ha⟩ := hex
  change (packWith {} #[]).bind (unpackWith {}) = .ok #[]
  rw [ha]
  exact unpackWith_packWith {} {} #[] a ha id id (by simp) (by simp [totalPayloadBytes])

end LeanSweProofs.Pure.Tar
