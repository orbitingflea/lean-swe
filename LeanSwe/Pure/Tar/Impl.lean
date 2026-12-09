import LeanSwe.Pure.Tar.Types

namespace LeanSwe.Pure.Tar.Impl

def maxMode : Nat := 0o10000
def maxOctal7 : Nat := 0o10000000
def maxOctal11 : Nat := 0o100000000000

def ustarMagic : List UInt8 := [0x75, 0x73, 0x74, 0x61, 0x72, 0x00]
def ustarVersion : List UInt8 := [0x30, 0x30]

def padLen (n : Nat) : Nat :=
  (512 - n % 512) % 512

def revZeros : Nat → List UInt8 → List UInt8
  | 0, acc => acc
  | r + 1, acc => revZeros r (0x00 :: acc)

def revConcatGo : List (List UInt8) → List UInt8 → List UInt8
  | [], acc => acc
  | xs :: rest, acc => revConcatGo rest (xs.reverseAux acc)

def concatLists (xss : List (List UInt8)) : List UInt8 :=
  (revConcatGo xss []).reverse

def padRight (width : Nat) (xs : List UInt8) : List UInt8 :=
  (revZeros (width - xs.length) (xs.reverseAux [])).reverse

def octalDigitsGo (n : Nat) : Nat → List UInt8 → List UInt8
  | 0, acc => acc
  | k + 1, acc => octalDigitsGo (n / 8) k (UInt8.ofNat (0x30 + n % 8) :: acc)

def sumList : List UInt8 → Nat → Nat
  | [], acc => acc
  | b :: rest, acc => sumList rest (acc + b.toNat)

def isAllZero : List UInt8 → Bool
  | [] => true
  | b :: rest => if b == 0x00 then isAllZero rest else false

def hasNoNul : List UInt8 → Bool
  | [] => true
  | b :: rest => if b == 0x00 then false else hasNoNul rest

def splitExactGo : Nat → List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, xs, revAcc => some (revAcc.reverse, xs)
  | n + 1, x :: xs, revAcc => splitExactGo n xs (x :: revAcc)
  | _ + 1, [], _ => none

def splitExact (n : Nat) (xs : List UInt8) : Option (List UInt8 × List UInt8) :=
  splitExactGo n xs []

inductive SegKind where
  | empty
  | oneDot
  | twoDots
  | other

def segValid (strict allowParent : Bool) : SegKind → Bool
  | .empty => !strict
  | .oneDot => !strict
  | .twoDots => allowParent
  | .other => true

def scanSeg (strict allowParent : Bool) : SegKind → List UInt8 → Bool
  | seg, [] => segValid strict allowParent seg
  | seg, b :: rest =>
    if b == 0x00 then
      false
    else if b == 0x2F then
      if segValid strict allowParent seg then
        scanSeg strict allowParent .empty rest
      else
        false
    else if b == 0x2E then
      let next := match seg with
        | .empty => .oneDot
        | .oneDot => .twoDots
        | _ => .other
      scanSeg strict allowParent next rest
    else
      scanSeg strict allowParent .other rest

def validatePathList (allowAbsolute allowParentTraversal : Bool) : List UInt8 → Bool
  | [] => false
  | [0x2F] => false
  | 0x2F :: rest => allowAbsolute && scanSeg true allowParentTraversal .empty rest
  | bs => scanSeg true allowParentTraversal .empty bs

def validateLinkTargetList (allowAbsolute allowParentTraversal : Bool) : List UInt8 → Bool
  | [] => false
  | bs@(0x2F :: _) => allowAbsolute && scanSeg false allowParentTraversal .empty bs
  | bs => scanSeg false allowParentTraversal .empty bs

def findRightSlash (total idx : Nat) (best : Option Nat) : List UInt8 → Option Nat
  | [] => best
  | b :: rest =>
    let best' :=
      if 1 ≤ idx && idx ≤ 155 && b == 0x2F && 1 ≤ total - idx - 1 && total - idx - 1 ≤ 100 then
        some idx
      else
        best
    findRightSlash total (idx + 1) best' rest

def splitPathList (bs : List UInt8) : Except TarError (List UInt8 × List UInt8) :=
  let n := bs.length
  if n ≤ 100 then
    .ok ([], bs)
  else if n > 256 then
    .error .fieldTooLong
  else
    match findRightSlash n 0 none bs with
    | none => .error .fieldTooLong
    | some idx =>
      match splitExact idx bs with
      | some (pfx, _ :: name) => .ok (pfx, name)
      | _ => .error .fieldTooLong

def revAppendHeader (revAcc nameBytes prefixBytes linkBytes unameBytes gnameBytes : List UInt8)
    (mode uid gid size mtime : Nat) (typeflag : UInt8) : List UInt8 :=
  let hdrPre := concatLists [
    padRight 100 nameBytes,
    octalDigitsGo mode 7 [0x00],
    octalDigitsGo uid 7 [0x00],
    octalDigitsGo gid 7 [0x00],
    octalDigitsGo size 11 [0x00],
    octalDigitsGo mtime 11 [0x00]
  ]
  let hdrPost := concatLists [
    [typeflag],
    padRight 100 linkBytes,
    ustarMagic,
    ustarVersion,
    padRight 32 unameBytes,
    padRight 32 gnameBytes,
    revZeros 16 [],
    padRight 155 prefixBytes,
    revZeros 12 []
  ]
  let chksum := sumList hdrPost (sumList hdrPre 256)
  revConcatGo [hdrPre, octalDigitsGo chksum 6 [0x00, 0x20], hdrPost] revAcc

def packEntry (opts : PackOptions) (entry : TarEntry) (revAcc : List UInt8) :
    Except TarError (List UInt8) :=
  let pathBytes := entry.path.toByteArray.data.toList
  if !validatePathList opts.allowAbsolute opts.allowParentTraversal pathBytes then
    .error .invalidPath
  else
    match splitPathList pathBytes with
    | .error e => .error e
    | .ok (prefixBytes, nameBytes) =>
      if entry.mode.toNat ≥ maxMode then
        .error .invalidField
      else if entry.uid ≥ maxOctal7 || entry.gid ≥ maxOctal7 || entry.mtime ≥ maxOctal11 then
        .error .fieldTooLong
      else
        let unameBytes := entry.uname.toByteArray.data.toList
        let gnameBytes := entry.gname.toByteArray.data.toList
        if !hasNoNul unameBytes || !hasNoNul gnameBytes then
          .error .invalidField
        else if unameBytes.length > 32 || gnameBytes.length > 32 then
          .error .fieldTooLong
        else
          match entry.payload with
          | .regular data =>
            let dataList := data.data.toList
            if dataList.length ≥ maxOctal11 then
              .error .fieldTooLong
            else
              let revHdr := revAppendHeader revAcc nameBytes prefixBytes [] unameBytes gnameBytes
                entry.mode.toNat entry.uid entry.gid dataList.length entry.mtime 0x30
              .ok (revZeros (padLen dataList.length) (dataList.reverseAux revHdr))
          | .directory =>
            .ok (revAppendHeader revAcc nameBytes prefixBytes [] unameBytes gnameBytes
              entry.mode.toNat entry.uid entry.gid 0 entry.mtime 0x35)
          | .symlink target =>
            let linkBytes := target.toByteArray.data.toList
            if !validateLinkTargetList opts.allowAbsolute opts.allowParentTraversal linkBytes then
              .error .invalidLinkTarget
            else if linkBytes.length > 100 then
              .error .fieldTooLong
            else
              .ok (revAppendHeader revAcc nameBytes prefixBytes linkBytes unameBytes gnameBytes
                entry.mode.toNat entry.uid entry.gid 0 entry.mtime 0x32)

def packEntriesGo (opts : PackOptions) (entries : Array TarEntry) (i : Nat) :
    Nat → List UInt8 → Except TarError (List UInt8)
  | 0, revAcc => .ok revAcc
  | r + 1, revAcc =>
    if h : i < entries.size then
      match packEntry opts entries[i] revAcc with
      | .error e => .error e
      | .ok revAcc' => packEntriesGo opts entries (i + 1) r revAcc'
    else
      .ok revAcc

def packWith (opts : PackOptions) (entries : Array TarEntry) : Except TarError ByteArray :=
  match packEntriesGo opts entries 0 entries.size [] with
  | .error e => .error e
  | .ok revBody => .ok (ByteArray.mk (Array.mk (revZeros 1024 revBody).reverse))

def pack (entries : Array TarEntry) : Except TarError ByteArray :=
  packWith {} entries

inductive OctalState where
  | lead
  | digits (val : Nat)
  | trail (val : Nat)

def parseOctalGo : OctalState → List UInt8 → Option Nat
  | .lead, [] => none
  | .digits val, [] => some val
  | .trail val, [] => some val
  | st, b :: rest =>
    match st with
    | .lead =>
      if b == 0x20 then
        parseOctalGo .lead rest
      else if 0x30 ≤ b && b ≤ 0x37 then
        parseOctalGo (.digits (b.toNat - 0x30)) rest
      else
        none
    | .digits val =>
      if 0x30 ≤ b && b ≤ 0x37 then
        parseOctalGo (.digits (val * 8 + (b.toNat - 0x30))) rest
      else if b == 0x20 || b == 0x00 then
        parseOctalGo (.trail val) rest
      else
        none
    | .trail val =>
      if b == 0x20 || b == 0x00 then
        parseOctalGo (.trail val) rest
      else
        none

def parseOctal (bs : List UInt8) : Option Nat :=
  parseOctalGo .lead bs

def readCStringGo : List UInt8 → List UInt8 → List UInt8
  | [], revAcc => revAcc.reverse
  | b :: rest, revAcc => if b == 0x00 then revAcc.reverse else readCStringGo rest (b :: revAcc)

def readCString (bs : List UInt8) : List UInt8 :=
  readCStringGo bs []

def stripDirTrailingSlash (xs : List UInt8) : List UInt8 :=
  match xs.reverse with
  | 0x2F :: a :: rest => (a :: rest).reverse
  | _ => xs

def decodePayload (opts : UnpackOptions) (afterHdr linkField : List UInt8)
    (totalBytes size : Nat) (typeflag : UInt8) :
    Except TarError (EntryPayload × List UInt8 × Nat × Bool) :=
  if typeflag == 0x30 || typeflag == 0x00 then
    if totalBytes + size > opts.maxTotalBytes then
      .error .tooManyBytes
    else
      match splitExact size afterHdr with
      | none => .error .missingTrailer
      | some (dataList, afterData) =>
        match splitExact (padLen size) afterData with
        | none => .error .missingTrailer
        | some (padList, nextRest) =>
          if !isAllZero padList then
            .error .nonZeroPadding
          else
            .ok (.regular (ByteArray.mk (Array.mk dataList)), nextRest, totalBytes + size, false)
  else if typeflag == 0x35 then
    if size != 0 then
      .error .nonZeroSize
    else
      .ok (.directory, afterHdr, totalBytes, true)
  else if typeflag == 0x32 then
    if size != 0 then
      .error .nonZeroSize
    else
      let linkList := readCString linkField
      if !validateLinkTargetList opts.allowAbsolute opts.allowParentTraversal linkList then
        .error .invalidLinkTarget
      else
        match String.fromUTF8? (ByteArray.mk (Array.mk linkList)) with
        | none => .error .invalidUtf8
        | some target => .ok (.symlink target, afterHdr, totalBytes, false)
  else
    .error .unsupportedTypeFlag

def decodeEntry (opts : UnpackOptions) (hdr afterHdr : List UInt8)
    (totalBytes entryCount : Nat) : Except TarError (TarEntry × List UInt8 × Nat) :=
  match splitExact 148 hdr with
  | none => .error .invalidHeader
  | some (hdrPre, r0) =>
    match splitExact 8 r0 with
    | none => .error .invalidHeader
    | some (chksumField, hdrPost) =>
      match splitExact 1 hdrPost with
      | some ([typeflag], p0) =>
        match splitExact 100 p0 with
        | some (linkField, p1) =>
          match splitExact 6 p1 with
          | some (magicField, p2) =>
            match splitExact 2 p2 with
            | some (verField, p3) =>
              if magicField != ustarMagic || verField != ustarVersion then
                .error .invalidHeader
              else
                match parseOctal chksumField with
                | none => .error .invalidField
                | some expectedSum =>
                  if sumList hdrPost (sumList hdrPre 256) != expectedSum then
                    .error .checksumMismatch
                  else if entryCount ≥ opts.maxEntries then
                    .error .tooManyEntries
                  else
                    match splitExact 100 hdrPre with
                    | some (nameField, q0) =>
                      match splitExact 8 q0 with
                      | some (modeField, q1) =>
                        match splitExact 8 q1 with
                        | some (uidField, q2) =>
                          match splitExact 8 q2 with
                          | some (gidField, q3) =>
                            match splitExact 12 q3 with
                            | some (sizeField, mtimeField) =>
                              match parseOctal modeField, parseOctal uidField, parseOctal gidField,
                                  parseOctal sizeField, parseOctal mtimeField with
                              | some modeNat, some uid, some gid, some size, some mtime =>
                                if modeNat ≥ maxMode then
                                  .error .invalidField
                                else
                                  match decodePayload opts afterHdr linkField totalBytes size typeflag with
                                  | .error e => .error e
                                  | .ok (payload, nextRest, nextTotal, isDir) =>
                                    match splitExact 32 p3 with
                                    | some (unameField, p4) =>
                                      match splitExact 32 p4 with
                                      | some (gnameField, p5) =>
                                        match splitExact 16 p5 with
                                        | some (_, p6) =>
                                          match splitExact 155 p6 with
                                          | some (prefixField, _) =>
                                            let nameList := readCString nameField
                                            if nameList.isEmpty then
                                              .error .invalidPath
                                            else
                                              let prefixList := readCString prefixField
                                              let combined :=
                                                if prefixList.isEmpty then nameList
                                                else concatLists [prefixList, [0x2F], nameList]
                                              let pathList :=
                                                if isDir then stripDirTrailingSlash combined else combined
                                              if !validatePathList opts.allowAbsolute opts.allowParentTraversal pathList then
                                                .error .invalidPath
                                              else
                                                match String.fromUTF8? (ByteArray.mk (Array.mk pathList)),
                                                    String.fromUTF8? (ByteArray.mk (Array.mk (readCString unameField))),
                                                    String.fromUTF8? (ByteArray.mk (Array.mk (readCString gnameField))) with
                                                | some path, some uname, some gname =>
                                                  .ok ({
                                                    path, payload, mode := UInt16.ofNat modeNat,
                                                    uid, gid, mtime, uname, gname
                                                  }, nextRest, nextTotal)
                                                | _, _, _ => .error .invalidUtf8
                                          | none => .error .invalidHeader
                                        | none => .error .invalidHeader
                                      | none => .error .invalidHeader
                                    | none => .error .invalidHeader
                              | _, _, _, _, _ => .error .invalidField
                            | none => .error .invalidHeader
                          | none => .error .invalidHeader
                        | none => .error .invalidHeader
                      | none => .error .invalidHeader
                    | none => .error .invalidHeader
            | none => .error .invalidHeader
          | none => .error .invalidHeader
        | none => .error .invalidHeader
      | _ => .error .invalidHeader

def unpackLoop (opts : UnpackOptions) :
    Nat → Nat → List UInt8 → Array TarEntry → Except TarError (Array TarEntry)
  | 0, _, _, _ => .error .missingTrailer
  | fuel + 1, totalBytes, rest, acc =>
    match splitExact 512 rest with
    | none => .error .missingTrailer
    | some (hdr, afterHdr) =>
      if isAllZero hdr then
        match splitExact 512 afterHdr with
        | none => .error .missingTrailer
        | some (hdr2, trailing) =>
          if isAllZero hdr2 && isAllZero trailing then
            .ok acc
          else
            .error .invalidHeader
      else
        match decodeEntry opts hdr afterHdr totalBytes acc.size with
        | .error e => .error e
        | .ok (entry, nextRest, nextTotal) =>
          unpackLoop opts fuel nextTotal nextRest (acc.push entry)

def unpackWith (opts : UnpackOptions) (bytes : ByteArray) : Except TarError (Array TarEntry) :=
  if bytes.size < 1024 || bytes.size % 512 != 0 then
    .error .invalidArchiveSize
  else
    unpackLoop opts (bytes.size / 512) 0 bytes.data.toList #[]

def unpack (bytes : ByteArray) : Except TarError (Array TarEntry) :=
  unpackWith {} bytes

end LeanSwe.Pure.Tar.Impl
