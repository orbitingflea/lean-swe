import LeanSwe.Io.Compress.Types
import LeanSwe.Io.Process.Types

/-!
Pure option validation, subprocess specification builders, RFC 1952 member and RFC 1951 DEFLATE
block framing checks (with GNU-style trailing all-zero padding), RFC 8878 frame and block-header
framing checks, and outcome classification helpers for `LeanSwe.Io.Compress`.
-/

namespace LeanSwe.Io.Compress.Impl

open LeanSwe.Io.Compress
open LeanSwe.Io.Process

private def stderrPipeSlack : Nat := 4096

private def cleanEnv : Array (ByteArray × ByteArray) :=
  #[("LC_ALL".toUTF8, "C".toUTF8)]

private def validLevel : Codec → Nat → Bool
  | .zstd, level => 1 ≤ level && level ≤ 19
  | .xz, level => level ≤ 9
  | .gzip, level => 1 ≤ level && level ≤ 9

private def validThreads : Codec → Nat → Bool
  | .zstd, threads => threads < UInt32.size
  | .xz, threads => threads ≤ 16384
  | .gzip, _ => false

private def validCommon (timeoutMs maxInputBytes maxOutputBytes : Option Nat)
    (inputSize : Nat) : Bool :=
  timeoutMs != some 0 &&
    maxOutputBytes != some 0 &&
    maxInputBytes.all (inputSize ≤ ·)

/-- Validate compression options and input byte length prior to spawning a codec tool. -/
def validCompressOptions (codec : Codec) (opts : CompressOptions) (inputSize : Nat) : Bool :=
  validCommon opts.timeoutMs opts.maxInputBytes opts.maxOutputBytes inputSize &&
    opts.level.all (validLevel codec) &&
    opts.threads.all (validThreads codec)

/-- Validate decompression options and input byte length prior to spawning a codec tool. -/
def validDecompressOptions (opts : DecompressOptions) (inputSize : Nat) : Bool :=
  validCommon opts.timeoutMs opts.maxInputBytes opts.maxOutputBytes inputSize

/-- Return the primary `/usr/bin` path and `/bin` fallback path for a codec binary. -/
def codecPaths : Codec → ByteArray × ByteArray
  | .zstd => ("/usr/bin/zstd".toUTF8, "/bin/zstd".toUTF8)
  | .xz => ("/usr/bin/xz".toUTF8, "/bin/xz".toUTF8)
  | .gzip => ("/usr/bin/gzip".toUTF8, "/bin/gzip".toUTF8)

private def pipeCap : Option Nat → Option UInt64
  | none => none
  | some cap =>
    if cap + stderrPipeSlack ≥ UInt64.size then
      none
    else
      some (UInt64.ofNat (cap + stderrPipeSlack))

private def toTimeoutU64 : Option Nat → Option UInt64
  | none => none
  | some ms => some (UInt64.ofNat (min ms (UInt64.size - 1)))

private def pushOptArg (args : Array String) (pfx : String) : Option Nat → Array String
  | none => args
  | some v => args.push s!"{pfx}{v}"

private def compressArgs (codec : Codec) (opts : CompressOptions) : Array ByteArray :=
  let base := match codec with
    | .zstd => #["-c", "-q", "--no-progress"]
    | .xz => #["-c", "-q"]
    | .gzip => #["-c", "-n", "-q"]
  let withLevel := pushOptArg base "-" opts.level
  let withThreads := match codec with
    | .gzip => withLevel
    | .zstd | .xz => pushOptArg withLevel "-T" opts.threads
  withThreads.map String.toUTF8

private def decompressArgs : Codec → Array ByteArray
  | .zstd => (#["-d", "-c", "-q", "--no-progress"]).map String.toUTF8
  | .xz => (#["-d", "-c", "-q", "-T1", "--format=xz"]).map String.toUTF8
  | .gzip => (#["-d", "-c", "-n", "-q"]).map String.toUTF8

private def mkSpec (args : Array ByteArray) (maxOutputBytes timeoutMs : Option Nat)
    (input program : ByteArray) : RunSpec :=
  {
    program
    args
    env := some cleanEnv
    stdin := input
    maxOutputBytes := pipeCap maxOutputBytes
    timeoutMs := toTimeoutU64 timeoutMs
  }

/-- Build a direct `RunSpec` for stream compression. -/
def mkCompressSpec (codec : Codec) (opts : CompressOptions) (input program : ByteArray) : RunSpec :=
  mkSpec (compressArgs codec opts) opts.maxOutputBytes opts.timeoutMs input program

/-- Build a direct `RunSpec` for stream decompression. -/
def mkDecompressSpec (codec : Codec) (opts : DecompressOptions)
    (input program : ByteArray) : RunSpec :=
  mkSpec (decompressArgs codec) opts.maxOutputBytes opts.timeoutMs input program

private def readU16LE (bs : ByteArray) (pos : Nat) : Option Nat :=
  if h : pos + 2 ≤ bs.size then
    some (bs[pos].toNat ||| (bs[pos + 1].toNat <<< 8))
  else
    none

private def finishGzipHeader (bs : ByteArray) (pos : Nat) (hasCrc : Bool) : Option Nat :=
  let p := if hasCrc then pos + 2 else pos
  if p + 10 ≤ bs.size then some p else none

/-- Cursor reading least-significant-bit-first fields from a compressed byte stream. -/
structure BitReader where
  bs : ByteArray
  bytePos : Nat
  bitBuf : UInt64
  bitCount : Nat

private def BitReader.pullByte (r : BitReader) : Option BitReader :=
  if h : r.bytePos < r.bs.size then
    let b := r.bs[r.bytePos].toUInt64
    some {
      r with
      bytePos := r.bytePos + 1
      bitBuf := r.bitBuf ||| (b <<< r.bitCount.toUInt64)
      bitCount := r.bitCount + 8
    }
  else
    none

private def BitReader.readBits (r : BitReader) (n : Nat) : Option (Nat × BitReader) :=
  if n == 0 then
    some (0, r)
  else do
    let r1 ← if r.bitCount < n then r.pullByte else some r
    let r2 ← if r1.bitCount < n then r1.pullByte else some r1
    if n > 16 || r2.bitCount < n then none
    let mask : UInt64 := ((1 : UInt64) <<< n.toUInt64) - 1
    let val := (r2.bitBuf &&& mask).toNat
    some (val, { r2 with bitBuf := r2.bitBuf >>> n.toUInt64, bitCount := r2.bitCount - n })

private def BitReader.skipBits (r : BitReader) (n : Nat) : Option BitReader :=
  (r.readBits n).map Prod.snd

/-- Canonical prefix-code lookup table for DEFLATE symbol traversal. -/
structure HuffTable where
  counts : Array Nat
  symbols : Array Nat

private def buildHuff (lengths : Array Nat) (maxBits : Nat) : Option HuffTable :=
  let counts := lengths.foldl (init := Array.replicate (maxBits + 1) 0) fun cs len =>
    if len > 0 && len ≤ maxBits then cs.setIfInBounds len (cs.getD len 0 + 1) else cs
  let rec checkSpace : Nat → Nat → Nat → Nat → Array Nat → Option (Nat × Array Nat)
    | 0, _, _, total, offs => some (total, offs)
    | rem + 1, len, left, total, offs =>
      let c := counts.getD len 0
      let nextLeft := left * 2
      if nextLeft < c then
        none
      else
        checkSpace rem (len + 1) (nextLeft - c) (total + c) (offs.setIfInBounds len total)
  let rec fill : Nat → Nat → Array Nat → Array Nat → Array Nat
    | 0, _, _, syms => syms
    | rem + 1, sym, offs, syms =>
      let len := lengths.getD sym 0
      if len > 0 && len ≤ maxBits then
        let dst := offs.getD len 0
        fill rem (sym + 1) (offs.setIfInBounds len (dst + 1)) (syms.setIfInBounds dst sym)
      else
        fill rem (sym + 1) offs syms
  match checkSpace maxBits 1 1 0 (Array.replicate (maxBits + 1) 0) with
  | none => none
  | some (total, offs) =>
    some { counts, symbols := fill lengths.size 0 offs (Array.replicate total 0) }

private def decodeSym (r : BitReader) (t : HuffTable) (maxBits : Nat) : Option (Nat × BitReader) :=
  let rec go : Nat → Nat → Nat → Nat → Nat → BitReader → Option (Nat × BitReader)
    | 0, _, _, _, _, _ => none
    | rem + 1, len, code, first, index, cur =>
      match cur.readBits 1 with
      | none => none
      | some (bit, next) =>
        let code' := (code <<< 1) ||| bit
        let count := t.counts.getD len 0
        if code' < first + count then
          some (t.symbols.getD (index + (code' - first)) 0, next)
        else
          go rem (len + 1) code' ((first + count) <<< 1) (index + count) next
  go maxBits 1 0 0 0 r

private def fixedLitTable : HuffTable :=
  let lens := Array.ofFn (n := 288) fun i =>
    let v := i.val
    if v ≤ 143 then 8 else if v ≤ 255 then 9 else if v ≤ 279 then 7 else 8
  (buildHuff lens 9).getD { counts := #[], symbols := #[] }

private def fixedDistTable : HuffTable :=
  (buildHuff (Array.replicate 32 5) 5).getD { counts := #[], symbols := #[] }

private def clOrder : Array Nat :=
  #[16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

private def lenExtraBits : Array Nat :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]

private def distExtraBits : Array Nat :=
  #[0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13]

private def pushRepeat (arr : Array Nat) (val : Nat) : Nat → Array Nat
  | 0 => arr
  | n + 1 => pushRepeat (arr.push val) val n

private def readClLengths (r : BitReader) (hclen : Nat) : Option (Array Nat × BitReader) :=
  let rec go : Nat → Nat → Array Nat → BitReader → Option (Array Nat × BitReader)
    | 0, _, lens, cur => some (lens, cur)
    | rem + 1, idx, lens, cur => do
      let (v, next) ← cur.readBits 3
      let slot := clOrder.getD idx 0
      go rem (idx + 1) (lens.setIfInBounds slot v) next
  go hclen 0 (Array.replicate 19 0) r

private def skipDynHeader (r : BitReader) : Option (HuffTable × HuffTable × BitReader) := do
  let (hlitRaw, r) ← r.readBits 5
  let (hdistRaw, r) ← r.readBits 5
  let (hclenRaw, r) ← r.readBits 4
  let hlit := hlitRaw + 257
  let hdist := hdistRaw + 1
  let hclen := hclenRaw + 4
  if hlit > 286 then none
  let (clLens, r) ← readClLengths r hclen
  let clTable ← buildHuff clLens 7
  let total := hlit + hdist
  let rec readLens : Nat → Array Nat → BitReader → Option (Array Nat × BitReader)
    | 0, out, cur => if out.size == total then some (out, cur) else none
    | rem + 1, out, cur =>
      if out.size == total then
        some (out, cur)
      else do
        let (sym, next) ← decodeSym cur clTable 7
        if sym ≤ 15 then
          readLens rem (out.push sym) next
        else
          let repeatSpec? : Option (Nat × Nat × Nat) := match sym with
            | 16 => if h : out.size > 0 then some (out[out.size - 1], 2, 3) else none
            | 17 => some (0, 3, 3)
            | 18 => some (0, 7, 11)
            | _ => none
          let (fillVal, extraBits, baseRep) ← repeatSpec?
          let (extra, next2) ← next.readBits extraBits
          let rep := extra + baseRep
          if out.size + rep > total then none
          readLens rem (pushRepeat out fillVal rep) next2
  let (allLens, r) ← readLens total (Array.emptyWithCapacity total) r
  let litTable ← buildHuff (allLens.extract 0 hlit) 15
  let distTable ← buildHuff (allLens.extract hlit total) 15
  some (litTable, distTable, r)

/-- Result of running a bounded chunk of pure container framing validation. -/
inductive ScanStep (σ : Type) where
  | done (ok : Bool)
  | more (state : σ)

/-- Incremental state for strict `gzip` member and `zstd` frame boundary scanning. -/
inductive FramingState where
  | gzMember (bs : ByteArray) (pos : Nat)
  | gzZeros (bs : ByteArray) (pos : Nat)
  | gzHeaderStr (bs : ByteArray) (pos : Nat) (nextComment : Bool) (hasCrc : Bool)
  | gzDeflateBlock (bs : ByteArray) (reader : BitReader)
  | gzHuff (bs : ByteArray) (isFinal : Bool) (reader : BitReader) (litTable distTable : HuffTable)
  | zstdFrame (bs : ByteArray) (pos : Nat)
  | zstdBlock (bs : ByteArray) (pos : Nat) (hasChecksum : Bool)

/-- Number of incremental framing transitions executed between monotonic deadline checks. -/
def framingChunkSize : Nat := 4096

/-- Finite transition bound guaranteed to terminate framing validation for `codec` on `bs`. -/
def framingFuel : Codec → ByteArray → Nat
  | .gzip, bs => bs.size * 8 + 2
  | .zstd, bs => bs.size + 1
  | .xz, _ => 0

private def isZstdSkippableMagic (b0 b1 b2 b3 : UInt8) : Bool :=
  0x50 ≤ b0 && b0 ≤ 0x5F && b1 == 0x2A && b2 == 0x4D && b3 == 0x18

private def isZstdDataMagic (b0 b1 b2 b3 : UInt8) : Bool :=
  b0 == 0x28 && b1 == 0xB5 && b2 == 0x2F && b3 == 0xFD

private def parseZstdDataHeader (bs : ByteArray) (pos : Nat) : Option (Nat × Bool) :=
  if h : pos + 5 ≤ bs.size then
    let fhd := bs[pos + 4]
    if (fhd &&& 0x08) != 0 then
      none
    else
      let fcsFlag := (fhd >>> 6).toNat
      let singleSeg := (fhd &&& 0x20) != 0
      let hasChecksum := (fhd &&& 0x04) != 0
      let dictIdFlag := (fhd &&& 0x03).toNat
      let wndBytes := if singleSeg then 0 else 1
      let dictBytes := match dictIdFlag with
        | 0 => 0
        | 1 => 1
        | 2 => 2
        | _ => 4
      let fcsBytes := match fcsFlag with
        | 0 => if singleSeg then 1 else 0
        | 1 => 2
        | 2 => 4
        | _ => 8
      let afterHdr := pos + 5 + wndBytes + dictBytes + fcsBytes
      if afterHdr ≤ bs.size then
        some (afterHdr, hasChecksum)
      else
        none
  else
    none

private def startGzipDeflate (bs : ByteArray) (pos : Nat) (hasCrc : Bool) : ScanStep FramingState :=
  match finishGzipHeader bs pos hasCrc with
  | none => .done false
  | some p => .more (.gzDeflateBlock bs { bs, bytePos := p, bitBuf := 0, bitCount := 0 })

private def finishDeflateBlock (bs : ByteArray) (isFinal : Bool) (r : BitReader) :
    ScanStep FramingState :=
  if isFinal then
    let next := r.bytePos + 8
    if next ≤ bs.size then .more (.gzMember bs next) else .done false
  else
    .more (.gzDeflateBlock bs r)

private def stepFramingOne : FramingState → ScanStep FramingState
  | .gzMember bs pos =>
    if h : pos < bs.size then
      if pos > 0 && bs[pos] == 0 then
        .more (.gzZeros bs pos)
      else if h2 : pos + 20 ≤ bs.size then
        let flg := bs[pos + 3]
        if bs[pos] != 0x1F || bs[pos + 1] != 0x8B || bs[pos + 2] != 0x08 || (flg &&& 0xE0) != 0 then
          .done false
        else
          let afterExtra? :=
            if (flg &&& 0x04) != 0 then
              match readU16LE bs (pos + 10) with
              | some xlen =>
                let next := pos + 12 + xlen
                if next ≤ bs.size then some next else none
              | none => none
            else
              some (pos + 10)
          match afterExtra? with
          | none => .done false
          | some p =>
            let hasName := (flg &&& 0x08) != 0
            let hasComment := (flg &&& 0x10) != 0
            let hasCrc := (flg &&& 0x02) != 0
            if hasName then
              .more (.gzHeaderStr bs p hasComment hasCrc)
            else if hasComment then
              .more (.gzHeaderStr bs p false hasCrc)
            else
              startGzipDeflate bs p hasCrc
      else
        .done false
    else
      .done true
  | .gzZeros bs pos =>
    if h : pos < bs.size then
      if bs[pos] == 0 then .more (.gzZeros bs (pos + 1)) else .done false
    else
      .done true
  | .gzHeaderStr bs pos nextComment hasCrc =>
    if h : pos < bs.size then
      if bs[pos] == 0 then
        let next := pos + 1
        if nextComment then
          .more (.gzHeaderStr bs next false hasCrc)
        else
          startGzipDeflate bs next hasCrc
      else
        .more (.gzHeaderStr bs (pos + 1) nextComment hasCrc)
    else
      .done false
  | .gzDeflateBlock bs cur =>
    match cur.readBits 1 with
    | none => .done false
    | some (bfinal, r1) =>
      match r1.readBits 2 with
      | none => .done false
      | some (btype, r2) =>
        let isFinal := bfinal == 1
        match btype with
        | 0 =>
          let p := r2.bytePos - r2.bitCount / 8
          match readU16LE bs p, readU16LE bs (p + 2) with
          | some len, some nlen =>
            if (len ^^^ nlen) != 0xFFFF || p + 4 + len > bs.size then
              .done false
            else
              finishDeflateBlock bs isFinal { bs, bytePos := p + 4 + len, bitBuf := 0, bitCount := 0 }
          | _, _ => .done false
        | 1 => .more (.gzHuff bs isFinal r2 fixedLitTable fixedDistTable)
        | 2 =>
          match skipDynHeader r2 with
          | none => .done false
          | some (litTable, distTable, rHdr) =>
            .more (.gzHuff bs isFinal rHdr litTable distTable)
        | _ => .done false
  | .gzHuff bs isFinal cur litTable distTable =>
    match decodeSym cur litTable 15 with
    | none => .done false
    | some (sym, next) =>
      if sym < 256 then
        .more (.gzHuff bs isFinal next litTable distTable)
      else if sym == 256 then
        finishDeflateBlock bs isFinal next
      else if sym ≤ 285 then
        match next.skipBits (lenExtraBits.getD (sym - 257) 0) with
        | none => .done false
        | some next2 =>
          match decodeSym next2 distTable 15 with
          | none => .done false
          | some (distSym, next3) =>
            if distSym ≥ 30 then
              .done false
            else
              match next3.skipBits (distExtraBits.getD distSym 0) with
              | none => .done false
              | some next4 => .more (.gzHuff bs isFinal next4 litTable distTable)
      else
        .done false
  | .zstdFrame bs pos =>
    if pos == bs.size then
      .done true
    else if h : pos + 8 ≤ bs.size then
      let b0 := bs[pos]
      let b1 := bs[pos + 1]
      let b2 := bs[pos + 2]
      let b3 := bs[pos + 3]
      if isZstdSkippableMagic b0 b1 b2 b3 then
        let frameSize :=
          bs[pos + 4].toNat |||
            (bs[pos + 5].toNat <<< 8) |||
            (bs[pos + 6].toNat <<< 16) |||
            (bs[pos + 7].toNat <<< 24)
        let next := pos + 8 + frameSize
        if next ≤ bs.size then .more (.zstdFrame bs next) else .done false
      else if isZstdDataMagic b0 b1 b2 b3 then
        match parseZstdDataHeader bs pos with
        | none => .done false
        | some (afterHdr, hasChecksum) => .more (.zstdBlock bs afterHdr hasChecksum)
      else
        .done false
    else
      .done false
  | .zstdBlock bs pos hasChecksum =>
    if h : pos + 3 ≤ bs.size then
      let bh := bs[pos].toNat ||| (bs[pos + 1].toNat <<< 8) ||| (bs[pos + 2].toNat <<< 16)
      let lastBlock := (bh &&& 1) != 0
      let blockType := (bh >>> 1) &&& 3
      let blockSize := bh >>> 3
      let payload? := match blockType with
        | 0 | 2 => some blockSize
        | 1 => some 1
        | _ => none
      match payload? with
      | none => .done false
      | some payload =>
        let next := pos + 3 + payload
        if next > bs.size then
          .done false
        else if lastBlock then
          let frameEnd := next + if hasChecksum then 4 else 0
          if frameEnd ≤ bs.size then .more (.zstdFrame bs frameEnd) else .done false
        else
          .more (.zstdBlock bs next hasChecksum)
    else
      .done false

/-- Create the initial incremental container framing state for `codec` over `input`. -/
def initFraming : Codec → ByteArray → ScanStep FramingState
  | .gzip, input => if input.isEmpty then .done false else .more (.gzMember input 0)
  | .zstd, input => if input.isEmpty then .done false else .more (.zstdFrame input 0)
  | .xz, _ => .done true

/-- Advance incremental container framing validation by at most `budget` transitions. -/
def stepFraming : Nat → FramingState → ScanStep FramingState
  | 0, st => .more st
  | rem + 1, st =>
    match stepFramingOne st with
    | .done ok => .done ok
    | .more next => stepFraming rem next

private def toAsciiLower (b : UInt8) : UInt8 :=
  if 0x41 ≤ b && b ≤ 0x5A then b + 0x20 else b

private def matchesAtAsciiLower (haystack needle : ByteArray) (start : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | rem + 1 =>
      let idx := start + rem
      if h1 : idx < haystack.size then
        if h2 : rem < needle.size then
          toAsciiLower haystack[idx] == needle[rem] && go rem
        else
          false
      else
        false
  go needle.size

private def containsAsciiLower (haystack needle : ByteArray) : Bool :=
  if needle.isEmpty then
    true
  else if needle.size > haystack.size then
    false
  else
    let rec go : Nat → Bool
      | 0 => matchesAtAsciiLower haystack needle 0
      | rem + 1 => matchesAtAsciiLower haystack needle (rem + 1) || go rem
    go (haystack.size - needle.size)

private def oomMarkers : Array ByteArray :=
  #[
    "cannot allocate memory".toUTF8,
    "memory usage limit".toUTF8,
    "out of memory".toUTF8
  ]

private def isOperationalDecompressExit (code : UInt8) (stderr : ByteArray) : Bool :=
  code == 126 || code == 127 || oomMarkers.any (containsAsciiLower stderr ·)

private def isToolMissingError : ProcessError → Bool
  | .notFound | .permissionDenied | .notDir | .notExecutable | .symlinkLoop => true
  | .invalidInput | .outputTooLarge | .timedOut => false

/-- Pre-framing classification of a decompression subprocess outcome. -/
inductive DecompressDecision where
  | done (out : Except CompressError ByteArray)
  | checkFraming (ifValid : Except CompressError ByteArray)

/-- Map a raw subprocess result from compression into `Except CompressError ByteArray`. -/
def classifyCompressResult (maxOutputBytes : Option Nat) :
    Except ProcessError RunResult → Except CompressError ByteArray
  | .error e =>
    if isToolMissingError e then .error .toolNotFound
    else match e with
      | .outputTooLarge => .error .outputTooLarge
      | .timedOut => .error .timedOut
      | _ => .error .commandFailed
  | .ok res =>
    match res.status with
    | .exited 0 =>
      if maxOutputBytes.all (res.stdout.size ≤ ·) then
        .ok res.stdout
      else
        .error .outputTooLarge
    | .exited _ | .signaled _ => .error .commandFailed

/-- Classify a raw subprocess result from decompression prior to deadline-bounded framing checks. -/
def classifyDecompressResult (maxOutputBytes : Option Nat) :
    Except ProcessError RunResult → DecompressDecision
  | .error e =>
    if isToolMissingError e then .done (.error .toolNotFound)
    else match e with
      | .outputTooLarge => .checkFraming (.error .outputTooLarge)
      | .timedOut => .done (.error .timedOut)
      | _ => .done (.error .commandFailed)
  | .ok res =>
    match res.status with
    | .exited 0 =>
      if maxOutputBytes.all (res.stdout.size ≤ ·) then
        .checkFraming (.ok res.stdout)
      else
        .checkFraming (.error .outputTooLarge)
    | .exited code =>
      .done (.error (if isOperationalDecompressExit code res.stderr then .commandFailed else .corruptData))
    | .signaled _ => .done (.error .commandFailed)

end LeanSwe.Io.Compress.Impl
