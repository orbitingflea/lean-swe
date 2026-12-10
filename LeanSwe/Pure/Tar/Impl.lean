import LeanSwe.Pure.Tar.Types

namespace LeanSwe.Pure.Tar.Impl

def maxMode : Nat := 0o10000
def maxOctal7 : Nat := 0o10000000
def maxOctal11 : Nat := 0o100000000000

def padLen (n : Nat) : Nat :=
  (512 - n % 512) % 512

def pushZeros (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | r + 1 => pushZeros (out.push 0x00) r

def pushRange (src dst : ByteArray) (idx : Nat) : Nat → ByteArray
  | 0 => dst
  | rem + 1 =>
    if h : idx < src.size then
      pushRange src (dst.push src[idx]) (idx + 1) rem
    else
      dst

def pushPadRight (src : ByteArray) (start len width : Nat) (out : ByteArray) : ByteArray :=
  pushZeros (pushRange src out start len) (width - len)

def pushOctalDigits (n : Nat) : Nat → ByteArray → ByteArray
  | 0, out => out
  | k + 1, out =>
    pushOctalDigits n k (out.push (UInt8.ofNat (0x30 + (n / 8 ^ k) % 8)))

def pushUstarMagic (out : ByteArray) : ByteArray :=
  (((((out.push 0x75).push 0x73).push 0x74).push 0x61).push 0x72).push 0x00

def pushUstarVersion (out : ByteArray) : ByteArray :=
  (out.push 0x30).push 0x30

def isZeroRange (bytes : ByteArray) (idx : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h : idx < bytes.size then
      if bytes[idx] == 0x00 then isZeroRange bytes (idx + 1) rem else false
    else
      false

def hasNoNulRange (bytes : ByteArray) (idx : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h : idx < bytes.size then
      if bytes[idx] == 0x00 then false else hasNoNulRange bytes (idx + 1) rem
    else
      false

def sumRange (bytes : ByteArray) (idx : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | rem + 1, acc =>
    if h : idx < bytes.size then
      sumRange bytes (idx + 1) rem (acc + bytes[idx].toNat)
    else
      acc

def hasUstarMagicVersion (bytes : ByteArray) (off : Nat) : Bool :=
  if h : off + 265 ≤ bytes.size then
    bytes[off + 257] == 0x75 &&
    bytes[off + 258] == 0x73 &&
    bytes[off + 259] == 0x74 &&
    bytes[off + 260] == 0x61 &&
    bytes[off + 261] == 0x72 &&
    bytes[off + 262] == 0x00 &&
    bytes[off + 263] == 0x30 &&
    bytes[off + 264] == 0x30
  else
    false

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

def scanSegRange (strict allowParent : Bool) (bytes : ByteArray) (idx : Nat) :
    Nat → SegKind → Bool
  | 0, seg => segValid strict allowParent seg
  | rem + 1, seg =>
    if h : idx < bytes.size then
      let b := bytes[idx]
      if b == 0x00 then
        false
      else if b == 0x2F then
        if segValid strict allowParent seg then
          scanSegRange strict allowParent bytes (idx + 1) rem .empty
        else
          false
      else if b == 0x2E then
        let next := match seg with
          | .empty => .oneDot
          | .oneDot => .twoDots
          | _ => .other
        scanSegRange strict allowParent bytes (idx + 1) rem next
      else
        scanSegRange strict allowParent bytes (idx + 1) rem .other
    else
      false

def validatePath (allowAbsolute allowParentTraversal : Bool) (bytes : ByteArray) : Bool :=
  if h : 0 < bytes.size then
    if bytes[0] == 0x2F then
      bytes.size > 1 && allowAbsolute &&
        scanSegRange true allowParentTraversal bytes 1 (bytes.size - 1) .empty
    else
      scanSegRange true allowParentTraversal bytes 0 bytes.size .empty
  else
    false

def validateLinkTarget (allowAbsolute allowParentTraversal : Bool) (bytes : ByteArray) : Bool :=
  if h : 0 < bytes.size then
    if bytes[0] == 0x2F then
      allowAbsolute && scanSegRange false allowParentTraversal bytes 0 bytes.size .empty
    else
      scanSegRange false allowParentTraversal bytes 0 bytes.size .empty
  else
    false

def findRightSlashRange (bytes : ByteArray) (total idx : Nat) (best : Option Nat) :
    Nat → Option Nat
  | 0 => best
  | rem + 1 =>
    if h : idx < bytes.size then
      let best' :=
        if 1 ≤ idx && idx ≤ 155 && bytes[idx] == 0x2F &&
            1 ≤ total - idx - 1 && total - idx - 1 ≤ 100 then
          some idx
        else
          best
      findRightSlashRange bytes total (idx + 1) best' rem
    else
      best

def splitPathBounds (bs : ByteArray) : Except TarError (Nat × Nat) :=
  let n := bs.size
  if n ≤ 100 then
    .ok (0, 0)
  else if n > 256 then
    .error .fieldTooLong
  else
    match findRightSlashRange bs n 0 none n with
    | none => .error .fieldTooLong
    | some idx => .ok (idx, idx + 1)

def appendHeader (out pathBytes : ByteArray) (nameStart nameLen prefixLen : Nat)
    (linkBytes unameBytes gnameBytes : ByteArray)
    (mode uid gid size mtime : Nat) (typeflag : UInt8) : ByteArray :=
  let hdrPre := ByteArray.emptyWithCapacity 148
    |> pushPadRight pathBytes nameStart nameLen 100
    |> pushOctalDigits mode 7
    |> (·.push 0x00)
    |> pushOctalDigits uid 7
    |> (·.push 0x00)
    |> pushOctalDigits gid 7
    |> (·.push 0x00)
    |> pushOctalDigits size 11
    |> (·.push 0x00)
    |> pushOctalDigits mtime 11
    |> (·.push 0x00)
  let hdrPost := ByteArray.emptyWithCapacity 356
    |> (·.push typeflag)
    |> pushPadRight linkBytes 0 linkBytes.size 100
    |> pushUstarMagic
    |> pushUstarVersion
    |> pushPadRight unameBytes 0 unameBytes.size 32
    |> pushPadRight gnameBytes 0 gnameBytes.size 32
    |> (pushZeros · 16)
    |> pushPadRight pathBytes 0 prefixLen 155
    |> (pushZeros · 12)
  let chksum := sumRange hdrPost 0 356 (sumRange hdrPre 0 148 256)
  (((pushOctalDigits chksum 6 (out.append hdrPre)).push 0x00).push 0x20).append hdrPost

def entryWireSize (entry : TarEntry) : Nat :=
  match entry.payload with
  | .regular data => if data.size < maxOctal11 then 512 + data.size + padLen data.size else 0
  | .directory => 512
  | .symlink _ => 512

def archiveSizeGo (entries : Array TarEntry) (i : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | r + 1, acc =>
    if h : i < entries.size then
      archiveSizeGo entries (i + 1) r (acc + entryWireSize entries[i])
    else
      acc

def packEntry (opts : PackOptions) (entry : TarEntry) (out : ByteArray) :
    Except TarError ByteArray :=
  let pathBytes := entry.path.toByteArray
  if !validatePath opts.allowAbsolute opts.allowParentTraversal pathBytes then
    .error .invalidPath
  else
    match splitPathBounds pathBytes with
    | .error e => .error e
    | .ok (prefixLen, nameStart) =>
      if entry.mode.toNat ≥ maxMode then
        .error .invalidField
      else if entry.uid ≥ maxOctal7 || entry.gid ≥ maxOctal7 || entry.mtime ≥ maxOctal11 then
        .error .fieldTooLong
      else
        let unameBytes := entry.uname.toByteArray
        let gnameBytes := entry.gname.toByteArray
        if !hasNoNulRange unameBytes 0 unameBytes.size ||
            !hasNoNulRange gnameBytes 0 gnameBytes.size then
          .error .invalidField
        else if unameBytes.size > 31 || gnameBytes.size > 31 then
          .error .fieldTooLong
        else
          let nameLen := pathBytes.size - nameStart
          match entry.payload with
          | .regular data =>
            if data.size ≥ maxOctal11 then
              .error .fieldTooLong
            else
              let withHdr := appendHeader out pathBytes nameStart nameLen prefixLen
                ByteArray.empty unameBytes gnameBytes
                entry.mode.toNat entry.uid entry.gid data.size entry.mtime 0x30
              .ok (pushZeros (withHdr.append data) (padLen data.size))
          | .directory =>
            .ok (appendHeader out pathBytes nameStart nameLen prefixLen
              ByteArray.empty unameBytes gnameBytes
              entry.mode.toNat entry.uid entry.gid 0 entry.mtime 0x35)
          | .symlink target =>
            let linkBytes := target.toByteArray
            if !validateLinkTarget opts.allowAbsolute opts.allowParentTraversal linkBytes then
              .error .invalidLinkTarget
            else if linkBytes.size > 100 then
              .error .fieldTooLong
            else
              .ok (appendHeader out pathBytes nameStart nameLen prefixLen
                linkBytes unameBytes gnameBytes
                entry.mode.toNat entry.uid entry.gid 0 entry.mtime 0x32)

def packEntriesGo (opts : PackOptions) (entries : Array TarEntry) (i : Nat) :
    Nat → ByteArray → Except TarError ByteArray
  | 0, out => .ok out
  | r + 1, out =>
    if h : i < entries.size then
      match packEntry opts entries[i] out with
      | .error e => .error e
      | .ok out' => packEntriesGo opts entries (i + 1) r out'
    else
      .ok out

def packWith (opts : PackOptions) (entries : Array TarEntry) : Except TarError ByteArray :=
  let cap := archiveSizeGo entries 0 entries.size 1024
  match packEntriesGo opts entries 0 entries.size (ByteArray.emptyWithCapacity cap) with
  | .error e => .error e
  | .ok body => .ok (pushZeros body 1024)

def pack (entries : Array TarEntry) : Except TarError ByteArray :=
  packWith {} entries

inductive OctalState where
  | lead
  | digits (val : Nat)
  | trail (val : Nat)

def parseOctalRangeGo (bytes : ByteArray) (idx : Nat) : Nat → OctalState → Option Nat
  | 0, .lead => none
  | 0, .digits val => some val
  | 0, .trail val => some val
  | rem + 1, st =>
    if h : idx < bytes.size then
      let b := bytes[idx]
      match st with
      | .lead =>
        if b == 0x20 then
          parseOctalRangeGo bytes (idx + 1) rem .lead
        else if 0x30 ≤ b && b ≤ 0x37 then
          parseOctalRangeGo bytes (idx + 1) rem (.digits (b.toNat - 0x30))
        else
          none
      | .digits val =>
        if 0x30 ≤ b && b ≤ 0x37 then
          parseOctalRangeGo bytes (idx + 1) rem (.digits (val * 8 + (b.toNat - 0x30)))
        else if b == 0x20 || b == 0x00 then
          parseOctalRangeGo bytes (idx + 1) rem (.trail val)
        else
          none
      | .trail val =>
        if b == 0x20 || b == 0x00 then
          parseOctalRangeGo bytes (idx + 1) rem (.trail val)
        else
          none
    else
      none

def parseOctalRange (bytes : ByteArray) (start len : Nat) : Option Nat :=
  parseOctalRangeGo bytes start len .lead

def cStringLenGo (bytes : ByteArray) (idx : Nat) : Nat → Nat → Nat
  | 0, count => count
  | rem + 1, count =>
    if h : idx < bytes.size then
      if bytes[idx] == 0x00 then count else cStringLenGo bytes (idx + 1) rem (count + 1)
    else
      count

def readCStringRange (bytes : ByteArray) (start len : Nat) : ByteArray :=
  bytes.extract start (start + cStringLenGo bytes start len 0)

def stripDirTrailingSlash (bs : ByteArray) : ByteArray :=
  if h : 1 < bs.size then
    if bs[bs.size - 1] == 0x2F then
      bs.extract 0 (bs.size - 1)
    else
      bs
  else
    bs

def decodePayload (opts : UnpackOptions) (bytes : ByteArray) (off totalBytes size : Nat)
    (typeflag : UInt8) : Except TarError (EntryPayload × Nat × Nat × Bool) :=
  let payloadStart := off + 512
  if typeflag == 0x30 || typeflag == 0x00 then
    if totalBytes + size > opts.maxTotalBytes then
      .error .tooManyBytes
    else
      let pad := padLen size
      let nextOff := payloadStart + size + pad
      if nextOff > bytes.size then
        .error .missingTrailer
      else if !isZeroRange bytes (payloadStart + size) pad then
        .error .nonZeroPadding
      else
        .ok (.regular (bytes.extract payloadStart (payloadStart + size)),
          nextOff, totalBytes + size, false)
  else if typeflag == 0x35 then
    if size != 0 then
      .error .nonZeroSize
    else
      .ok (.directory, payloadStart, totalBytes, true)
  else if typeflag == 0x32 then
    if size != 0 then
      .error .nonZeroSize
    else
      let linkBytes := readCStringRange bytes (off + 157) 100
      if !validateLinkTarget opts.allowAbsolute opts.allowParentTraversal linkBytes then
        .error .invalidLinkTarget
      else
        match String.fromUTF8? linkBytes with
        | none => .error .invalidUtf8
        | some target => .ok (.symlink target, payloadStart, totalBytes, false)
  else
    .error .unsupportedTypeFlag

def decodeEntry (opts : UnpackOptions) (bytes : ByteArray) (off totalBytes entryCount : Nat) :
    Except TarError (TarEntry × Nat × Nat) :=
  if h : off + 512 ≤ bytes.size then
    if !hasUstarMagicVersion bytes off then
      .error .invalidHeader
    else
      match parseOctalRange bytes (off + 148) 8 with
      | none => .error .invalidField
      | some expectedSum =>
        let computedSum := sumRange bytes (off + 156) 356 (sumRange bytes off 148 256)
        if computedSum != expectedSum then
          .error .checksumMismatch
        else if entryCount ≥ opts.maxEntries then
          .error .tooManyEntries
        else
          match parseOctalRange bytes (off + 100) 8,
              parseOctalRange bytes (off + 108) 8,
              parseOctalRange bytes (off + 116) 8,
              parseOctalRange bytes (off + 124) 12,
              parseOctalRange bytes (off + 136) 12 with
          | some modeNat, some uid, some gid, some size, some mtime =>
            if modeNat ≥ maxMode then
              .error .invalidField
            else
              let typeflag := bytes[off + 156]
              match decodePayload opts bytes off totalBytes size typeflag with
              | .error e => .error e
              | .ok (payload, nextOff, nextTotal, isDir) =>
                let nameLen := cStringLenGo bytes off 100 0
                if nameLen == 0 then
                  .error .invalidPath
                else
                  let prefixLen := cStringLenGo bytes (off + 345) 155 0
                  let combined :=
                    if prefixLen == 0 then
                      bytes.extract off (off + nameLen)
                    else
                      let buf := ByteArray.emptyWithCapacity (prefixLen + 1 + nameLen)
                      pushRange bytes ((pushRange bytes buf (off + 345) prefixLen).push 0x2F) off nameLen
                  let pathBytes :=
                    if isDir then stripDirTrailingSlash combined else combined
                  if !validatePath opts.allowAbsolute opts.allowParentTraversal pathBytes then
                    .error .invalidPath
                  else
                    let unameBytes := readCStringRange bytes (off + 265) 32
                    let gnameBytes := readCStringRange bytes (off + 297) 32
                    match String.fromUTF8? pathBytes,
                        String.fromUTF8? unameBytes,
                        String.fromUTF8? gnameBytes with
                    | some path, some uname, some gname =>
                      .ok ({
                        path, payload, mode := UInt16.ofNat modeNat,
                        uid, gid, mtime, uname, gname
                      }, nextOff, nextTotal)
                    | _, _, _ => .error .invalidUtf8
          | _, _, _, _, _ => .error .invalidField
  else
    .error .invalidHeader

def unpackLoop (opts : UnpackOptions) (bytes : ByteArray) :
    Nat → Nat → Nat → Array TarEntry → Except TarError (Array TarEntry)
  | 0, _, _, _ => .error .missingTrailer
  | fuel + 1, off, totalBytes, acc =>
    if off + 512 > bytes.size then
      .error .missingTrailer
    else if isZeroRange bytes off 512 then
      if off + 1024 > bytes.size then
        .error .missingTrailer
      else if isZeroRange bytes (off + 512) (bytes.size - (off + 512)) then
        .ok acc
      else
        .error .invalidHeader
    else
      match decodeEntry opts bytes off totalBytes acc.size with
      | .error e => .error e
      | .ok (entry, nextOff, nextTotal) =>
        unpackLoop opts bytes fuel nextOff nextTotal (acc.push entry)

def unpackWith (opts : UnpackOptions) (bytes : ByteArray) : Except TarError (Array TarEntry) :=
  if bytes.size < 1024 || bytes.size % 512 != 0 then
    .error .invalidArchiveSize
  else
    unpackLoop opts bytes (bytes.size / 512) 0 0 #[]

def unpack (bytes : ByteArray) : Except TarError (Array TarEntry) :=
  unpackWith {} bytes

end LeanSwe.Pure.Tar.Impl
