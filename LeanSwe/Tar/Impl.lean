import Std.Data.TreeSet.Basic
import LeanSwe.Tar.Types

namespace LeanSwe.Tar.Impl

open LeanSwe.Tar

/-- Upper exclusive bound for 64-bit unsigned metadata fields (`2^64`). -/
def u64LimitImpl : Nat := 18446744073709551616

/-- Upper exclusive bound for 32-bit unsigned mode fields (`2^32`). -/
def u32LimitImpl : Nat := 4294967296

/-- Upper exclusive bound for USTAR 7-digit octal fields `uid` and `gid` (`2^21`). -/
def ustarOctal7LimitImpl : Nat := 2097152

/-- Upper exclusive bound for USTAR 11-digit octal fields `size` and `mtime` (`2^33`). -/
def ustarOctal11LimitImpl : Nat := 8589934592

/-- Round byte count `n` up to the next 512-byte tar block boundary. -/
def pad512Impl (n : Nat) : Nat :=
  ((n + 511) / 512) * 512

/-- Zero non-deterministic metadata fields (`uid`, `gid`, `mtime`, `uname`, `gname`). -/
def zeroDeterministicMetaImpl (e : TarEntry) : TarEntry :=
  { e with uid := 0, gid := 0, mtime := 0, uname := "", gname := "" }

/-- Return `true` iff `cs` contains a NUL character (`Char.ofNat 0`). -/
def hasNulCharsImpl : List Char → Bool
  | [] => false
  | c :: cs => c == Char.ofNat 0 || hasNulCharsImpl cs

/-- Return `true` iff `s` contains a NUL character (`'\x00'`). -/
def hasNulStringImpl (s : String) : Bool :=
  hasNulCharsImpl s.toList

/-- Return `true` iff every byte in `s.toUTF8` is pure 7-bit ASCII (`< 0x80`). -/
def isAsciiStringImpl (s : String) : Bool :=
  s.toUTF8.toList.all (fun b => b < 0x80)

/-- Split `cs` on `'/'` into `'/'`-separated character segments (`""` yields `[]`). -/
def splitSlashCharsImpl : List Char → List (List Char)
  | [] => []
  | cs => go [] [] cs
where
  /-- Accumulate reversed segments and reversed current segment until end of list. -/
  go (segs : List (List Char)) (cur : List Char) : List Char → List (List Char)
    | [] => (cur.reverse :: segs).reverse
    | '/' :: rest => go (cur.reverse :: segs) [] rest
    | c :: rest => go segs (c :: cur) rest

/-- Strip all trailing `'/'` characters from `cs`. -/
def stripTrailingSlashesCharsImpl (cs : List Char) : List Char :=
  (cs.reverse.dropWhile (· == '/')).reverse

/-- Validate `'/'`-split segments for empty, `"."`, and `".."` violations. -/
def checkSegmentsImpl (allowParentTraversal : Bool) (segs : List (List Char)) :
    Except TarError Unit :=
  match segs with
  | [] => .error { kind := .invalidPath, message := "empty tar entry path" }
  | _ => go segs
where
  /-- Inspect each segment for empty, `"."`, and `".."` violations. -/
  go : List (List Char) → Except TarError Unit
    | [] => .ok ()
    | seg :: rest =>
      if seg.isEmpty then
        .error { kind := .invalidPath, message := "empty path segment in tar entry path" }
      else if seg == ['.'] then
        .error { kind := .unsafePath, message := "'.' path segment is not allowed" }
      else if seg == ['.', '.'] && !allowParentTraversal then
        .error { kind := .unsafePath, message := "'..' path segment is not allowed" }
      else
        go rest

/-- Validate and normalize an entry path in exact 5-step precedence. -/
def validateEntryPathImpl (allowAbsolute allowParentTraversal : Bool)
    (kind : EntryKind) (path : String) : Except TarError String :=
  let cs := path.toList
  if hasNulCharsImpl cs then
    .error { kind := .invalidPath, message := "tar path contains NUL byte", entryPath := some path }
  else if cs.isEmpty then
    .error { kind := .invalidPath, message := "tar path is empty", entryPath := some path }
  else
    let startsSlash := cs.head? == some '/'
    if startsSlash && !allowAbsolute then
      .error { kind := .unsafePath, message := "absolute tar path is not allowed", entryPath := some path }
    else
      let normChars? : Except TarError (List Char) :=
        match kind with
        | .directory =>
          let stripped := stripTrailingSlashesCharsImpl cs
          if stripped.isEmpty then
            .error { kind := .invalidPath, message := "directory tar path cannot be root-only", entryPath := some path }
          else
            .ok stripped
        | .regular | .symlink =>
          if cs.reverse.head? == some '/' then
            .error { kind := .invalidPath, message := "non-directory tar path cannot end with '/'", entryPath := some path }
          else
            .ok cs
      match normChars? with
      | .error e => .error e
      | .ok normChars =>
        let relChars := match normChars with | '/' :: rest => rest | other => other
        let segs := splitSlashCharsImpl relChars
        match checkSegmentsImpl allowParentTraversal segs with
        | .error e => .error { e with entryPath := some path }
        | .ok () => .ok (String.ofList normChars)

/-- Validate a symbolic link target against `entryPath` and policy flags. -/
def validateSymlinkTargetImpl (allowAbsolute allowParentTraversal : Bool)
    (entryPath linkTarget : String) : Except TarError Unit :=
  let targetCs := linkTarget.toList
  if targetCs.isEmpty then
    .error { kind := .invalidPath, message := "symlink target is empty", entryPath := some entryPath }
  else if hasNulCharsImpl targetCs then
    .error { kind := .invalidPath, message := "symlink target contains NUL byte", entryPath := some entryPath }
  else
    let startsSlash := targetCs.head? == some '/'
    if startsSlash && !allowAbsolute then
      .error { kind := .unsafePath, message := "absolute symlink target is not allowed", entryPath := some entryPath }
    else if allowParentTraversal then
      .ok ()
    else
      let startDepth :=
        if startsSlash then 0
        else
          let normEntry := match entryPath.toList with | '/' :: rest => rest | other => other
          (splitSlashCharsImpl normEntry).length - 1
      let targetSegs := splitSlashCharsImpl (match targetCs with | '/' :: rest => rest | other => other)
      walkDepth startDepth targetSegs
where
  /-- Walk `linkTarget` segments from `parentDepth`, failing immediately if `".."` escapes above depth `0`. -/
  walkDepth (depth : Nat) : List (List Char) → Except TarError Unit
    | [] => .ok ()
    | seg :: rest =>
      if seg.isEmpty || seg == ['.'] then
        walkDepth depth rest
      else if seg == ['.', '.'] then
        if depth == 0 then
          .error { kind := .unsafePath, message := "symlink target escapes archive root", entryPath := some entryPath }
        else
          walkDepth (depth - 1) rest
      else
        walkDepth (depth + 1) rest

/-- Wire path emitted for an entry (`normPath ++ "/"` for directories, `normPath` otherwise). -/
def wirePathOfImpl (kind : EntryKind) (normPath : String) : String :=
  match kind with
  | .directory => normPath ++ "/"
  | .regular | .symlink => normPath

/-- Find a valid USTAR split `(prefix, name)` at `'/'` with `1 ≤ prefix.bytes ≤ 155` and `1 ≤ name.bytes ≤ 100`. -/
def findUstarSplitImpl (wirePath : String) : Option (String × String) :=
  let totalBytes := wirePath.utf8ByteSize
  if totalBytes > 256 then none
  else go totalBytes [] 0 wirePath.toList
where
  /-- Scan `'/'` boundaries left-to-right up to 155 prefix bytes for the first valid `(prefix, name)` USTAR split. -/
  go (totalBytes : Nat) (revPrefix : List Char) (pfxBytes : Nat) : List Char → Option (String × String)
    | [] => none
    | '/' :: rest =>
      let nmBytes := totalBytes - pfxBytes - 1
      if pfxBytes > 0 && nmBytes > 0 && nmBytes ≤ 100 then
        some (String.ofList revPrefix.reverse, String.ofList rest)
      else if pfxBytes ≥ 155 then
        none
      else
        go totalBytes ('/' :: revPrefix) (pfxBytes + 1) rest
    | c :: rest =>
      let nextBytes := pfxBytes + c.utf8Size
      if nextBytes > 155 then none
      else go totalBytes (c :: revPrefix) nextBytes rest

/-- Return `true` iff `wirePath` fits in pure USTAR (`name ≤ 100` or valid `prefix`/`name` split) and is ASCII. -/
def pathFitsUstarImpl (wirePath : String) : Bool :=
  isAsciiStringImpl wirePath &&
  (wirePath.toUTF8.size ≤ 100 || (findUstarSplitImpl wirePath).isSome)

/-- Return `true` iff an entry requires a PAX `'x'` extended header for any field. -/
def needsPaxImpl (e : TarEntry) (wirePath : String) : Bool :=
  !pathFitsUstarImpl wirePath ||
  !isAsciiStringImpl e.linkTarget || e.linkTarget.toUTF8.size > 100 ||
  !isAsciiStringImpl e.uname || e.uname.toUTF8.size > 32 ||
  !isAsciiStringImpl e.gname || e.gname.toUTF8.size > 32 ||
  e.uid ≥ ustarOctal7LimitImpl ||
  e.gid ≥ ustarOctal7LimitImpl ||
  e.data.size ≥ ustarOctal11LimitImpl ||
  e.mtime ≥ ustarOctal11LimitImpl

/-- Compute decimal ASCII digits count for a positive `Nat`. -/
def decDigitsLenImpl (n : Nat) : Nat :=
  (toString n).toUTF8.size

/-- Fixed-point total PAX record byte length `<len> <key>=<value>\n` given `kvBodyLen`. -/
def paxRecordTotalLenImpl (kvBodyLen : Nat) : Nat :=
  go 1 20
where
  /-- Search for the fixed point `len = decDigitsLenImpl len + kvBodyLen`. -/
  go (digits : Nat) : Nat → Nat
    | 0 => digits + kvBodyLen
    | fuel + 1 =>
      let cand := digits + kvBodyLen
      let actual := decDigitsLenImpl cand
      if actual == digits then cand else go actual fuel

/-- Encode a single UTF-8 PAX extended header record `"<len> <key>=<value>\n"`. -/
def encodePaxRecordImpl (key value : String) : ByteArray :=
  let suffix := " " ++ key ++ "=" ++ value ++ "\n"
  let totalLen := paxRecordTotalLenImpl suffix.toUTF8.size
  (toString totalLen ++ suffix).toUTF8

/-- Encode all PAX `'x'` records needed for an entry whose wire path is `wirePath`. -/
def buildPaxPayloadImpl (e : TarEntry) (wirePath : String) : ByteArray :=
  let rPath := if !pathFitsUstarImpl wirePath then encodePaxRecordImpl "path" wirePath else ByteArray.empty
  let rLink :=
    if e.kind == .symlink && (!isAsciiStringImpl e.linkTarget || e.linkTarget.toUTF8.size > 100) then
      encodePaxRecordImpl "linkpath" e.linkTarget
    else
      ByteArray.empty
  let rUname :=
    if !isAsciiStringImpl e.uname || e.uname.toUTF8.size > 32 then
      encodePaxRecordImpl "uname" e.uname
    else
      ByteArray.empty
  let rGname :=
    if !isAsciiStringImpl e.gname || e.gname.toUTF8.size > 32 then
      encodePaxRecordImpl "gname" e.gname
    else
      ByteArray.empty
  let rSize := if e.data.size ≥ ustarOctal11LimitImpl then encodePaxRecordImpl "size" (toString e.data.size) else ByteArray.empty
  let rMtime := if e.mtime ≥ ustarOctal11LimitImpl then encodePaxRecordImpl "mtime" (toString e.mtime) else ByteArray.empty
  let rUid := if e.uid ≥ ustarOctal7LimitImpl then encodePaxRecordImpl "uid" (toString e.uid) else ByteArray.empty
  let rGid := if e.gid ≥ ustarOctal7LimitImpl then encodePaxRecordImpl "gid" (toString e.gid) else ByteArray.empty
  rPath ++ rLink ++ rUname ++ rGname ++ rSize ++ rMtime ++ rUid ++ rGid

/-- Return a 512-byte all-zero block. -/
def zeroBlockImpl : ByteArray :=
  ByteArray.mk (Array.replicate 512 0)

/-- Encode `val` as `digits` zero-padded lowercase octal ASCII bytes followed by `0x00`. -/
def encodeOctalFieldImpl (val digits : Nat) : ByteArray :=
  let rec loop (k v : Nat) (acc : List UInt8) : List UInt8 :=
    match k with
    | 0 => acc
    | k' + 1 =>
      let d : UInt8 := UInt8.ofNat (0x30 + (v % 8))
      loop k' (v / 8) (d :: acc)
  ByteArray.mk ((loop digits val [0]).toArray)

/-- Pad a `ByteArray` with `0x00` bytes to a 512-byte boundary. -/
def padBlock512Impl (bs : ByteArray) : ByteArray :=
  let rem := bs.size % 512
  if rem == 0 then bs
  else bs ++ ByteArray.mk (Array.replicate (512 - rem) 0)

/-- Pad or truncate `bs` to exact byte width `width`, right-padding with `0x00`. -/
def padRightBytes (width : Nat) (bs : ByteArray) : ByteArray :=
  if bs.size ≥ width then bs.extract 0 width
  else bs ++ ByteArray.mk (Array.replicate (width - bs.size) 0)

/-- Sum unsigned byte values over `[start .. start + 512)` treating `[start + 148 .. start + 156)` as `0x20`. -/
def ustarChecksumAt (bytes : ByteArray) (start : Nat) : Nat :=
  go 512 0 0
where
  /-- Accumulate checksum bytes over `rem` remaining positions starting at `idx`. -/
  go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | rem + 1, idx, acc =>
      let b : Nat :=
        if 148 ≤ idx && idx < 156 then 0x20
        else if h : start + idx < bytes.size then (bytes[start + idx]'h).toNat
        else 0
      go rem (idx + 1) (acc + b)

/-- Construct a 512-byte USTAR header by concatenating exact-width fields. -/
def buildUstarHeader (name : String) (mode : UInt32) (uid gid size mtime : Nat)
    (typeflag : UInt8) (linkname uname gname pfx : String) : ByteArray :=
  let fName := padRightBytes 100 name.toUTF8
  let fMode := encodeOctalFieldImpl (mode &&& 0o7777).toNat 7
  let fUid := encodeOctalFieldImpl uid 7
  let fGid := encodeOctalFieldImpl gid 7
  let fSize := encodeOctalFieldImpl size 11
  let fMtime := encodeOctalFieldImpl mtime 11
  let fChkSpaces := ByteArray.mk (Array.replicate 8 0x20)
  let fType := ByteArray.mk #[typeflag]
  let fLink := padRightBytes 100 linkname.toUTF8
  let fMagic := ByteArray.mk #[0x75, 0x73, 0x74, 0x61, 0x72, 0x00]
  let fVer := ByteArray.mk #[0x30, 0x30]
  let fUname := padRightBytes 32 uname.toUTF8
  let fGname := padRightBytes 32 gname.toUTF8
  let fDev := ByteArray.mk (Array.replicate 16 0)
  let fPrefix := padRightBytes 155 pfx.toUTF8
  let fPad := ByteArray.mk (Array.replicate 12 0)
  let hdrPre := fName ++ fMode ++ fUid ++ fGid ++ fSize ++ fMtime ++ fChkSpaces ++
    fType ++ fLink ++ fMagic ++ fVer ++ fUname ++ fGname ++ fDev ++ fPrefix ++ fPad
  let chk := ustarChecksumAt hdrPre 0
  let fChk := encodeOctalFieldImpl chk 6 ++ ByteArray.mk #[0x20]
  fName ++ fMode ++ fUid ++ fGid ++ fSize ++ fMtime ++ fChk ++
    fType ++ fLink ++ fMagic ++ fVer ++ fUname ++ fGname ++ fDev ++ fPrefix ++ fPad

/-- Replace non-ASCII characters with `'?'` and truncate to at most `maxChars` ASCII characters. -/
def asciiFallback (s : String) (maxChars : Nat) : String :=
  String.ofList ((s.toList.take maxChars).map fun c => if c.toNat < 0x80 then c else '?')

/-- Encode a single validated entry into USTAR (and optional PAX `'x'`) tar blocks. -/
def encodeEntryBlocks (e : TarEntry) (normPath : String) : Except TarError ByteArray :=
  let wp := wirePathOfImpl e.kind normPath
  let typeByte : UInt8 :=
    match e.kind with
    | .regular => 0x30
    | .directory => 0x35
    | .symlink => 0x32
  if !needsPaxImpl e wp then
    let (pfx, nm) :=
      if wp.utf8ByteSize ≤ 100 then ("", wp)
      else
        match findUstarSplitImpl wp with
        | some pair => pair
        | none => ("", wp)
    let hdr := buildUstarHeader nm e.mode e.uid e.gid e.data.size e.mtime typeByte e.linkTarget e.uname e.gname pfx
    .ok (hdr ++ padBlock512Impl e.data)
  else
    let paxPayload := buildPaxPayloadImpl e wp
    if paxPayload.size > maxPaxHeaderBytes then
      .error { kind := .resourceLimitExceeded, message := "PAX header exceeds maxPaxHeaderBytes", entryPath := some normPath }
    else
      let paxHdr := buildUstarHeader "././@PaxHeader" 0o644 0 0 paxPayload.size 0 0x78 "" "" "" ""
      let (fbPrefix, fbName) :=
        if !pathFitsUstarImpl wp then ("", asciiFallback wp 100)
        else if wp.utf8ByteSize ≤ 100 then ("", wp)
        else match findUstarSplitImpl wp with
          | some pair => pair
          | none => ("", asciiFallback wp 100)
      let fbLink := if e.kind == .symlink then asciiFallback e.linkTarget 100 else ""
      let fbUname := asciiFallback e.uname 32
      let fbGname := asciiFallback e.gname 32
      let fbUid := if e.uid < ustarOctal7LimitImpl then e.uid else 0
      let fbGid := if e.gid < ustarOctal7LimitImpl then e.gid else 0
      let fbSize := if e.data.size < ustarOctal11LimitImpl then e.data.size else 0
      let fbMtime := if e.mtime < ustarOctal11LimitImpl then e.mtime else 0
      let hdr := buildUstarHeader fbName e.mode fbUid fbGid fbSize fbMtime typeByte fbLink fbUname fbGname fbPrefix
      .ok (paxHdr ++ padBlock512Impl paxPayload ++ hdr ++ padBlock512Impl e.data)

/-- Validate a single entry for `packWith` and return its canonical normalized path. -/
def validatePackEntry (opts : PackOptions) (e : TarEntry) : Except TarError String := do
  let normPath ← validateEntryPathImpl opts.allowAbsolute opts.allowParentTraversal e.kind e.path
  match e.kind with
  | .symlink => validateSymlinkTargetImpl opts.allowAbsolute opts.allowParentTraversal normPath e.linkTarget
  | .regular | .directory => pure ()
  if e.kind != .regular && e.data.size != 0 then
    throw { kind := .invalidHeader, message := "non-regular tar entry cannot have payload data", entryPath := some e.path }
  else if e.kind != .symlink && e.linkTarget != "" then
    throw { kind := .invalidHeader, message := "non-symlink tar entry cannot have linkTarget", entryPath := some e.path }
  else if hasNulStringImpl e.uname || hasNulStringImpl e.gname then
    throw { kind := .invalidHeader, message := "uname/gname cannot contain NUL byte", entryPath := some e.path }
  else if e.uid ≥ u64LimitImpl || e.gid ≥ u64LimitImpl || e.mtime ≥ u64LimitImpl || e.data.size ≥ u64LimitImpl then
    throw { kind := .sizeOverflow, message := "tar entry numeric field exceeds 2^64 - 1", entryPath := some e.path }
  else
    pure normPath

/-- Validate entries left-to-right and serialize them into a USTAR/PAX tar archive. -/
def packWith (opts : PackOptions) (entries : List TarEntry) : Except TarError ByteArray :=
  go entries {} ByteArray.empty
where
  /-- Fold entries left-to-right checking path, symlink, metadata, and duplicate invariants. -/
  go (rest : List TarEntry) (seen : Std.TreeSet String compare) (acc : ByteArray) : Except TarError ByteArray :=
    match rest with
    | [] => .ok (acc ++ zeroBlockImpl ++ zeroBlockImpl)
    | e :: tail =>
      match validatePackEntry opts e with
      | .error err => .error err
      | .ok normPath =>
        if seen.contains normPath then
          .error { kind := .duplicatePath, message := s!"duplicate tar entry path: {normPath}", entryPath := some normPath }
        else
          let eff := if opts.deterministic then zeroDeterministicMetaImpl e else e
          match encodeEntryBlocks eff normPath with
          | .error err => .error err
          | .ok blocks => go tail (seen.insert normPath) (acc ++ blocks)

/-- Serialize entries using default `PackOptions`. -/
def pack (entries : List TarEntry) : Except TarError ByteArray :=
  packWith {} entries

/-- Return `true` iff all `len` bytes starting at `offset` in `bytes` are `0x00`. -/
def isZeroRange (bytes : ByteArray) (offset len : Nat) : Bool :=
  go len 0
where
  /-- Check `rem` remaining bytes starting at `offset + i`. -/
  go : Nat → Nat → Bool
    | 0, _ => true
    | rem + 1, i =>
      if h : offset + i < bytes.size then
        if (bytes[offset + i]'h) == 0 then go rem (i + 1) else false
      else false

/-- Verify all remaining 512-byte blocks from `offset` to `bytes.size` are all-zero. -/
def allZeroTrailer (bytes : ByteArray) (offset : Nat) : Bool :=
  go ((bytes.size - offset + 511) / 512) offset
where
  /-- Check up to `rem` trailing 512-byte blocks starting at `pos`. -/
  go : Nat → Nat → Bool
    | 0, pos => pos ≥ bytes.size
    | rem + 1, pos =>
      if pos ≥ bytes.size then true
      else isZeroRange bytes pos 512 && go rem (pos + 512)

/-- Extract bytes `[start .. stop)` up to the first `0x00` byte. -/
def extractCStringBytes (bytes : ByteArray) (start stop : Nat) : ByteArray :=
  bytes.extract start (findNul (stop - start) start)
where
  /-- Scan up to `rem` positions starting at `i` for the first `0x00` byte. -/
  findNul : Nat → Nat → Nat
    | 0, _ => stop
    | rem + 1, i =>
      if h : i < bytes.size then
        if (bytes[i]'h) == 0 then i else findNul rem (i + 1)
      else stop

/-- Decode a NUL-terminated UTF-8 field from `[start .. stop)`. -/
def decodeCStringUtf8 (bytes : ByteArray) (start stop offset : Nat) (fieldName : String) :
    Except TarError String :=
  let slice := extractCStringBytes bytes start stop
  match String.fromUTF8? slice with
  | some s => .ok s
  | none => .error { kind := .invalidEncoding, message := s!"invalid UTF-8 in USTAR {fieldName}", offset := some offset }

/-- Parse strict octal ASCII bytes `[start .. stop)` for `chksum` (no base-256, not all-NUL/space). -/
def parseChecksumOctal (bytes : ByteArray) (start stop offset : Nat) : Except TarError Nat :=
  let raw := (bytes.extract start stop).data.toList
  let afterLead := raw.dropWhile (· == 0x20)
  let digits := afterLead.takeWhile (fun b => 0x30 ≤ b && b ≤ 0x37)
  let tail := afterLead.drop digits.length
  if digits.isEmpty then
    .error { kind := .invalidHeader, message := "missing octal digits in USTAR checksum", offset := some offset }
  else if !tail.all (fun b => b == 0x20 || b == 0x00) then
    .error { kind := .invalidHeader, message := "invalid trailing byte in USTAR checksum", offset := some offset }
  else
    .ok (digits.foldl (fun acc b => acc * 8 + (b.toNat - 0x30)) 0)

/-- Parse a USTAR numeric field (octal ASCII or base-256) enforcing `limit`. -/
def parseUstarNumeric (bytes : ByteArray) (start stop offset : Nat)
    (allowAllEmpty : Bool) (limit : Nat) (fieldName : String) : Except TarError Nat :=
  let raw := (bytes.extract start stop).data.toList
  match raw with
  | [] => .error { kind := .invalidHeader, message := s!"empty USTAR {fieldName} field", offset := some offset }
  | b0 :: rest =>
    if (b0 &&& 0x80) != 0 then
      if (b0 &&& 0x40) != 0 then
        .error { kind := .sizeOverflow, message := s!"negative base-256 USTAR {fieldName}", offset := some offset }
      else
        let val := rest.foldl (fun acc b => acc * 256 + b.toNat) (b0 &&& 0x7f).toNat
        if val ≥ limit then
          .error { kind := .sizeOverflow, message := s!"USTAR {fieldName} overflows limit", offset := some offset }
        else
          .ok val
    else if raw.all (fun b => b == 0x00 || b == 0x20) then
      if allowAllEmpty then .ok 0
      else .error { kind := .invalidHeader, message := s!"missing USTAR {fieldName}", offset := some offset }
    else
      let afterLead := raw.dropWhile (· == 0x20)
      let digits := afterLead.takeWhile (fun b => 0x30 ≤ b && b ≤ 0x37)
      let tail := afterLead.drop digits.length
      if digits.isEmpty then
        .error { kind := .invalidHeader, message := s!"malformed octal USTAR {fieldName}", offset := some offset }
      else if !tail.all (fun b => b == 0x20 || b == 0x00) then
        .error { kind := .invalidHeader, message := s!"invalid trailing byte in USTAR {fieldName}", offset := some offset }
      else
        let val := digits.foldl (fun acc b => acc * 8 + (b.toNat - 0x30)) 0
        if val ≥ limit then
          .error { kind := .sizeOverflow, message := s!"USTAR {fieldName} overflows limit", offset := some offset }
        else
          .ok val

/-- Classify magic/version bytes at `[offset + 257 .. offset + 265)`: `some true` for POSIX USTAR, `some false` for old-GNU, `none` otherwise. -/
def parseHeaderMagic (bytes : ByteArray) (offset : Nat) : Option Bool :=
  let mv := (bytes.extract (offset + 257) (offset + 265)).data.toList
  if mv == [0x75, 0x73, 0x74, 0x61, 0x72, 0x00, 0x30, 0x30] then some true
  else if mv == [0x75, 0x73, 0x74, 0x61, 0x72, 0x20, 0x20, 0x00] then some false
  else none

/-- Parsed PAX per-entry overrides from a single `'x'` extended header. -/
structure PaxOverrides where
  /-- Overridden entry path (`path`). -/
  path? : Option String := none
  /-- Overridden symlink target (`linkpath`). -/
  linkpath? : Option String := none
  /-- Overridden owner user name (`uname`). -/
  uname? : Option String := none
  /-- Overridden owner group name (`gname`). -/
  gname? : Option String := none
  /-- Overridden payload byte size (`size`). -/
  size? : Option Nat := none
  /-- Overridden modification timestamp (`mtime`). -/
  mtime? : Option Nat := none
  /-- Overridden user ID (`uid`). -/
  uid? : Option Nat := none
  /-- Overridden group ID (`gid`). -/
  gid? : Option Nat := none

/-- Fold verified ASCII decimal digits into a `Nat` strictly below `u64LimitImpl`, exiting early on overflow. -/
def foldDecUnderU64 : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: rest, acc =>
    let next := acc * 10 + (c.toNat - '0'.toNat)
    if next ≥ u64LimitImpl then none
    else foldDecUnderU64 rest next

/-- Parse a non-negative ASCII decimal `Nat` (`uid`/`gid`/`size`) under `u64LimitImpl`. -/
def parsePaxNat (val : String) (offset : Nat) (key : String) : Except TarError Nat :=
  let (neg, body) := match val.toList with | '-' :: rest => (true, rest) | other => (false, other)
  if body.isEmpty || !body.all (fun c => '0' ≤ c && c ≤ '9') then
    .error { kind := .invalidHeader, message := s!"invalid PAX {key} digits", offset := some offset }
  else if neg then
    .error { kind := .sizeOverflow, message := s!"negative PAX {key}", offset := some offset }
  else
    match foldDecUnderU64 body 0 with
    | none => .error { kind := .sizeOverflow, message := s!"PAX {key} overflows 2^64", offset := some offset }
    | some n => .ok n

/-- Parse PAX `mtime` as `<digits>[.<digits>]`, returning integer seconds under `u64LimitImpl`. -/
def parsePaxMtime (val : String) (offset : Nat) : Except TarError Nat :=
  let (neg, body) := match val.toList with | '-' :: rest => (true, rest) | other => (false, other)
  let intPart := body.takeWhile (fun c => '0' ≤ c && c ≤ '9')
  let rest := body.drop intPart.length
  let fracOk :=
    match rest with
    | [] => true
    | '.' :: frac => !frac.isEmpty && frac.all (fun c => '0' ≤ c && c ≤ '9')
    | _ => false
  if intPart.isEmpty || !fracOk then
    .error { kind := .invalidHeader, message := "malformed PAX mtime", offset := some offset }
  else if neg then
    .error { kind := .sizeOverflow, message := "negative PAX mtime", offset := some offset }
  else
    match foldDecUnderU64 intPart 0 with
    | none => .error { kind := .sizeOverflow, message := "PAX mtime overflows 2^64", offset := some offset }
    | some n => .ok n

/-- Locate index of byte `target` in `bs` starting at `idx` up to `stop`. -/
def findByteIn (bs : ByteArray) (target : UInt8) (idx stop : Nat) : Option Nat :=
  go (stop - idx) idx
where
  /-- Scan up to `rem` positions starting at `i` for `target`. -/
  go : Nat → Nat → Option Nat
    | 0, _ => none
    | rem + 1, i =>
      if h : i < bs.size then
        if (bs[i]'h) == target then some i else go rem (i + 1)
      else none

/-- Parse a decimal ASCII PAX record length without leading `'0'`, bounded by `maxLen`. -/
def parsePaxLen (bs : ByteArray) (start stop maxLen : Nat) : Option Nat :=
  if start ≥ stop then none
  else go (stop - start) start 0 true
where
  /-- Accumulate decimal ASCII digits, returning `none` on leading `'0'`, non-digit, or `acc > maxLen`. -/
  go : Nat → Nat → Nat → Bool → Option Nat
    | 0, _, acc, first => if first then none else some acc
    | rem + 1, i, acc, first =>
      if h : i < bs.size then
        let b := bs[i]'h
        if first && b == 0x30 then none
        else if 0x30 ≤ b && b ≤ 0x39 then
          let next := acc * 10 + (b.toNat - 0x30)
          if next > maxLen then none
          else go rem (i + 1) next false
        else none
      else none

/-- Return `true` iff `s` starts with prefix `pfx`. -/
def startsWithStr (s pfx : String) : Bool :=
  s.toList.take pfx.toList.length == pfx.toList

/-- Apply a single validated PAX key-value record to `ov`. -/
def applyPaxKey (ov : PaxOverrides) (key val : String) (offset : Nat) : Except TarError PaxOverrides :=
  if key == "path" then .ok { ov with path? := some val }
  else if key == "linkpath" then .ok { ov with linkpath? := some val }
  else if key == "uname" then
    if hasNulStringImpl val then
      .error { kind := .invalidHeader, message := "NUL byte in PAX uname", offset := some offset }
    else
      .ok { ov with uname? := some val }
  else if key == "gname" then
    if hasNulStringImpl val then
      .error { kind := .invalidHeader, message := "NUL byte in PAX gname", offset := some offset }
    else
      .ok { ov with gname? := some val }
  else if key == "size" then
    (parsePaxNat val offset "size").map fun n => { ov with size? := some n }
  else if key == "uid" then
    (parsePaxNat val offset "uid").map fun n => { ov with uid? := some n }
  else if key == "gid" then
    (parsePaxNat val offset "gid").map fun n => { ov with gid? := some n }
  else if key == "mtime" then
    (parsePaxMtime val offset).map fun n => { ov with mtime? := some n }
  else
    .ok ov

/-- Parse all `<len> <key>=<value>\n` records from a PAX `'x'` payload. -/
def parsePaxPayload (pax : ByteArray) (offset : Nat) : Except TarError PaxOverrides :=
  go (pax.size + 1) 0 {} {}
where
  /-- Decode records sequentially from `pos` with structural recursion fuel `fuel`. -/
  go : Nat → Nat → Std.TreeSet String compare → PaxOverrides → Except TarError PaxOverrides
    | 0, _, _, _ =>
      .error { kind := .invalidHeader, message := "PAX header parsing exhausted fuel", offset := some offset }
    | fuel + 1, pos, seenKeys, ov =>
      if pos ≥ pax.size then .ok ov
      else
        match findByteIn pax 0x20 pos pax.size with
        | none =>
          .error { kind := .invalidHeader, message := "missing space in PAX record", offset := some offset }
        | some spIdx =>
          match parsePaxLen pax pos spIdx (pax.size - pos) with
          | none =>
            .error { kind := .invalidHeader, message := "invalid PAX record length", offset := some offset }
          | some recLen =>
            if recLen < 5 then
              .error { kind := .invalidHeader, message := "PAX record length < 5", offset := some offset }
            else if pos + recLen > pax.size then
              .error { kind := .invalidHeader, message := "out-of-bounds PAX record length", offset := some offset }
            else
              let recEnd := pos + recLen
              let hasNl :=
                if h : recEnd - 1 < pax.size then (pax[recEnd - 1]'h) == 0x0a else false
              if !hasNl then
                .error { kind := .invalidHeader, message := "PAX record missing trailing newline", offset := some offset }
              else
                match findByteIn pax 0x3d (spIdx + 1) (recEnd - 1) with
                | none =>
                  .error { kind := .invalidHeader, message := "PAX record missing '='", offset := some offset }
                | some eqIdx =>
                  let keyBytes := pax.extract (spIdx + 1) eqIdx
                  let valBytes := pax.extract (eqIdx + 1) (recEnd - 1)
                  match String.fromUTF8? keyBytes, String.fromUTF8? valBytes with
                  | none, _ | _, none =>
                    .error { kind := .invalidEncoding, message := "invalid UTF-8 in PAX record", offset := some offset }
                  | some key, some val =>
                    if key.isEmpty || hasNulStringImpl key || key.toList.contains '\n' then
                      .error { kind := .invalidHeader, message := "invalid PAX record key", offset := some offset }
                    else if seenKeys.contains key then
                      .error { kind := .invalidHeader, message := s!"duplicate PAX key: {key}", offset := some offset }
                    else if startsWithStr key "GNU.sparse." then
                      .error { kind := .unsupportedEntry, message := "GNU sparse PAX archives are unsupported", offset := some offset }
                    else
                      match applyPaxKey ov key val offset with
                      | .error err => .error err
                      | .ok nextOv => go fuel recEnd (seenKeys.insert key) nextOv

/-- Decoded header fields from a single validated 512-byte USTAR block. -/
structure UstarHeaderFields where
  /-- Masked or raw mode parsed from `[100..108)`. -/
  mode : Nat
  /-- Numeric UID parsed from `[108..116)`. -/
  uid : Nat
  /-- Numeric GID parsed from `[116..124)`. -/
  gid : Nat
  /-- Payload size parsed from `[124..136)`. -/
  size : Nat
  /-- Modification timestamp parsed from `[136..148)`. -/
  mtime : Nat
  /-- Entry typeflag byte at `[156]`. -/
  typeflag : UInt8
  /-- `true` for POSIX USTAR (`"ustar\0"` + `"00"`); `false` for old-GNU (`"ustar  \0"`), which has no `prefix` field. -/
  isPosixUstar : Bool

/-- Validate checksum, magic/version, and numeric fields of a non-zero 512-byte header block at `offset`. -/
def parseUstarHeader (bytes : ByteArray) (offset : Nat) : Except TarError UstarHeaderFields := do
  let storedChk ← parseChecksumOctal bytes (offset + 148) (offset + 156) offset
  if storedChk != ustarChecksumAt bytes offset then
    throw { kind := .checksumMismatch, message := "USTAR header checksum mismatch", offset := some offset }
  let some isPosixUstar := parseHeaderMagic bytes offset
    | throw { kind := .invalidHeader, message := "invalid USTAR magic or version", offset := some offset }
  let uMode ← parseUstarNumeric bytes (offset + 100) (offset + 108) offset false u32LimitImpl "mode"
  let uUid ← parseUstarNumeric bytes (offset + 108) (offset + 116) offset true u64LimitImpl "uid"
  let uGid ← parseUstarNumeric bytes (offset + 116) (offset + 124) offset true u64LimitImpl "gid"
  let uSize ← parseUstarNumeric bytes (offset + 124) (offset + 136) offset false u64LimitImpl "size"
  let uMtime ← parseUstarNumeric bytes (offset + 136) (offset + 148) offset true u64LimitImpl "mtime"
  let typeByte : UInt8 := if h : offset + 156 < bytes.size then bytes[offset + 156]'h else 0
  pure { mode := uMode, uid := uUid, gid := uGid, size := uSize, mtime := uMtime, typeflag := typeByte, isPosixUstar := isPosixUstar }

/-- Construct and validate a `TarEntry` from a non-`'x'` USTAR header and optional PAX overrides. -/
def decodeTarEntry (opts : UnpackOptions) (bytes : ByteArray) (offset : Nat)
    (hdr : UstarHeaderFields) (pendingPax : Option PaxOverrides)
    (seen : Std.TreeSet String compare) (accLen totalBytes : Nat) : Except TarError (TarEntry × Nat) :=
  let kind? : Option EntryKind :=
    if hdr.typeflag == 0x30 || hdr.typeflag == 0x00 then some .regular
    else if hdr.typeflag == 0x35 then some .directory
    else if hdr.typeflag == 0x32 then some .symlink
    else none
  match kind? with
  | none =>
    .error { kind := .unsupportedEntry, message := s!"unsupported tar entry typeflag: {hdr.typeflag.toNat}", offset := some offset }
  | some kind =>
    let pax := pendingPax.getD {}
    let effSize := pax.size?.getD hdr.size
    if kind != .regular && effSize != 0 then
      .error { kind := .invalidHeader, message := "non-regular tar entry has non-zero size", offset := some offset }
    else if accLen + 1 > opts.maxEntries then
      .error { kind := .resourceLimitExceeded, message := "tar archive exceeds maxEntries limit", offset := some offset }
    else if totalBytes + effSize > opts.maxTotalBytes then
      .error { kind := .resourceLimitExceeded, message := "tar archive exceeds maxTotalBytes limit", offset := some offset }
    else
      let padded := pad512Impl effSize
      if offset + 512 + padded > bytes.size then
        .error { kind := .truncatedArchive, message := "truncated tar entry payload", offset := some offset }
      else
        let pathRes : Except TarError String :=
          match pax.path? with
          | some p => .ok p
          | none =>
            let pfxRes :=
              if hdr.isPosixUstar then decodeCStringUtf8 bytes (offset + 345) (offset + 500) offset "prefix"
              else .ok ""
            match decodeCStringUtf8 bytes offset (offset + 100) offset "name", pfxRes with
            | .error e, _ | _, .error e => .error e
            | .ok nm, .ok pfx => .ok (if pfx.isEmpty then nm else pfx ++ "/" ++ nm)
        let linkRes : Except TarError String :=
          match kind with
          | .symlink =>
            match pax.linkpath? with
            | some l => .ok l
            | none => decodeCStringUtf8 bytes (offset + 157) (offset + 257) offset "linkname"
          | .regular | .directory => .ok ""
        let unameRes : Except TarError String :=
          match pax.uname? with
          | some u => .ok u
          | none => decodeCStringUtf8 bytes (offset + 265) (offset + 297) offset "uname"
        let gnameRes : Except TarError String :=
          match pax.gname? with
          | some g => .ok g
          | none => decodeCStringUtf8 bytes (offset + 297) (offset + 329) offset "gname"
        match pathRes, linkRes, unameRes, gnameRes with
        | .error e, _, _, _ | _, .error e, _, _ | _, _, .error e, _ | _, _, _, .error e => .error e
        | .ok rawPath, .ok rawLink, .ok uname, .ok gname =>
          match validateEntryPathImpl opts.allowAbsolute opts.allowParentTraversal kind rawPath with
          | .error err => .error { err with offset := some offset }
          | .ok normPath =>
            let symCheck : Except TarError Unit :=
              match kind with
              | .symlink => validateSymlinkTargetImpl opts.allowAbsolute opts.allowParentTraversal normPath rawLink
              | .regular | .directory => .ok ()
            match symCheck with
            | .error err => .error { err with offset := some offset }
            | .ok () =>
              if seen.contains normPath then
                .error { kind := .duplicatePath, message := s!"duplicate tar entry path: {normPath}", entryPath := some normPath, offset := some offset }
              else
                let payload := if effSize == 0 then ByteArray.empty else bytes.extract (offset + 512) (offset + 512 + effSize)
                let entry : TarEntry :=
                  { path := normPath
                  , kind := kind
                  , mode := (hdr.mode &&& 0o7777).toUInt32
                  , uid := pax.uid?.getD hdr.uid
                  , gid := pax.gid?.getD hdr.gid
                  , mtime := pax.mtime?.getD hdr.mtime
                  , uname := uname
                  , gname := gname
                  , data := payload
                  , linkTarget := rawLink
                  }
                .ok (entry, padded)

/-- Result of processing one 512-byte header (plus its payload/PAX block) during `unpackWith`. -/
inductive UnpackStep where
  /-- Archive reached valid end-of-archive trailer and produced final entries. -/
  | done (entries : List TarEntry)
  /-- Continue unpacking at `nextOffset` with updated state. -/
  | cont (nextOffset : Nat) (pendingPax : Option PaxOverrides) (seen : Std.TreeSet String compare)
      (acc : List TarEntry) (accLen totalBytes : Nat)

/-- Process a single 512-byte tar block (header + payload/PAX or trailer) at `offset`. -/
def unpackStep (opts : UnpackOptions) (bytes : ByteArray) (offset : Nat)
    (pendingPax : Option PaxOverrides) (seen : Std.TreeSet String compare)
    (acc : List TarEntry) (accLen totalBytes : Nat) : Except TarError UnpackStep :=
  if offset ≥ bytes.size then
    .error { kind := .truncatedArchive, message := "tar archive missing end-of-archive zero blocks", offset := some offset }
  else if isZeroRange bytes offset 512 then
    if pendingPax.isSome then
      .error { kind := .invalidHeader, message := "dangling PAX header before zero block", offset := some offset }
    else if offset + 512 ≥ bytes.size then
      .error { kind := .truncatedArchive, message := "tar archive has only one trailing zero block", offset := some offset }
    else if !isZeroRange bytes (offset + 512) 512 then
      .error { kind := .invalidHeader, message := "non-zero block after single zero block", offset := some (offset + 512) }
    else if !allZeroTrailer bytes (offset + 1024) then
      .error { kind := .invalidHeader, message := "non-zero garbage after tar end-of-archive marker", offset := some (offset + 1024) }
    else
      .ok (.done acc.reverse)
  else if offset + 512 > bytes.size then
    .error { kind := .truncatedArchive, message := "truncated tar header block", offset := some offset }
  else
    match parseUstarHeader bytes offset with
    | .error err => .error err
    | .ok hdr =>
      if hdr.typeflag == 0x78 then
        if pendingPax.isSome then
          .error { kind := .invalidHeader, message := "consecutive PAX 'x' headers are not allowed", offset := some offset }
        else if hdr.size > maxPaxHeaderBytes then
          .error { kind := .resourceLimitExceeded, message := "PAX header exceeds maxPaxHeaderBytes", offset := some offset }
        else
          let padded := pad512Impl hdr.size
          let nextOffset := offset + 512 + padded
          if nextOffset > bytes.size then
            .error { kind := .truncatedArchive, message := "truncated PAX extended header payload", offset := some offset }
          else
            let paxBytes := bytes.extract (offset + 512) (offset + 512 + hdr.size)
            match parsePaxPayload paxBytes offset with
            | .error err => .error err
            | .ok paxOv => .ok (.cont nextOffset (some paxOv) seen acc accLen totalBytes)
      else
        match decodeTarEntry opts bytes offset hdr pendingPax seen accLen totalBytes with
        | .error err => .error err
        | .ok (entry, padded) =>
          .ok (.cont (offset + 512 + padded) none (seen.insert entry.path) (entry :: acc) (accLen + 1) (totalBytes + entry.data.size))

/-- Structural fuel-bounded driver for `unpackLoop`. -/
def unpackLoopFuel (fuel : Nat) (opts : UnpackOptions) (bytes : ByteArray) (offset : Nat)
    (pendingPax : Option PaxOverrides) (seen : Std.TreeSet String compare)
    (acc : List TarEntry) (accLen totalBytes : Nat) : Except TarError (List TarEntry) :=
  match fuel with
  | 0 =>
    .error { kind := .truncatedArchive, message := "tar archive missing end-of-archive zero blocks", offset := some offset }
  | fuel' + 1 =>
    if offset ≥ bytes.size then
      .error { kind := .truncatedArchive, message := "tar archive missing end-of-archive zero blocks", offset := some offset }
    else
      match unpackStep opts bytes offset pendingPax seen acc accLen totalBytes with
      | .error err => .error err
      | .ok (.done res) => .ok res
      | .ok (.cont nextOffset nextPax nextSeen nextAcc nextLen nextTotal) =>
        if nextOffset > offset then
          unpackLoopFuel fuel' opts bytes nextOffset nextPax nextSeen nextAcc nextLen nextTotal
        else
          .error { kind := .invalidHeader, message := "invalid tar block advance", offset := some offset }

/-- Loop `unpackStep` until `.done` or error. -/
def unpackLoop (opts : UnpackOptions) (bytes : ByteArray) (offset : Nat)
    (pendingPax : Option PaxOverrides) (seen : Std.TreeSet String compare)
    (acc : List TarEntry) (accLen totalBytes : Nat) : Except TarError (List TarEntry) :=
  unpackLoopFuel (bytes.size - offset + 1) opts bytes offset pendingPax seen acc accLen totalBytes

/-- Deserialize a USTAR/PAX tar byte array enforcing options and safety limits. -/
def unpackWith (opts : UnpackOptions) (bytes : ByteArray) : Except TarError (List TarEntry) :=
  if bytes.size == 0 || bytes.size % 512 != 0 then
    .error { kind := .truncatedArchive, message := "tar archive is empty or not 512-byte aligned" }
  else
    unpackLoop opts bytes 0 none {} [] 0 0

/-- Deserialize a tar archive using default `UnpackOptions`. -/
def unpack (bytes : ByteArray) : Except TarError (List TarEntry) :=
  unpackWith {} bytes

end LeanSwe.Tar.Impl
