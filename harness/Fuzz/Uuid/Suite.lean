import Std.Data.HashSet
import Fuzz.Common.Coverage
import Fuzz.Common.Rng
import Fuzz.Common.Shrink
import Fuzz.Common.Suite
import LeanSwe.Uuid.Interface
import LeanSweProofs.Uuid.Model

namespace Fuzz.Uuid

open Fuzz.Common
open LeanSwe.Uuid

private def episodeLen : Nat := 200

private def exceptEq {ε α : Type} [BEq ε] [BEq α] : Except ε α → Except ε α → Bool
  | .ok a, .ok b => a == b
  | .error e1, .error e2 => e1 == e2
  | _, _ => false

private def logUuidErrHit (qualOp : String) (e : UuidError) : IO Unit :=
  let ctor := match e.kind with
    | .entropyFailed => "LeanSwe.Uuid.UuidErrorKind.entropyFailed"
    | .invalidLength => "LeanSwe.Uuid.UuidErrorKind.invalidLength"
    | .invalidFormat => "LeanSwe.Uuid.UuidErrorKind.invalidFormat"
    | .invalidVersion => "LeanSwe.Uuid.UuidErrorKind.invalidVersion"
  logErrHit qualOp ctor "real"

private inductive UuidOp where
  | drawGetUuid
  | drawV4
  | fromBytes (bs : ByteArray)
  | parseStr (s : String)
  | parseHexStr (s : String)
  | formatRaw (bs : ByteArray)
  deriving BEq

private def reprUuidOp : UuidOp → String
  | .drawGetUuid => "drawGetUuid"
  | .drawV4 => "drawV4"
  | .fromBytes bs => s!"fromBytes(len={bs.size})"
  | .parseStr s => s!"parseStr({repr s})"
  | .parseHexStr s => s!"parseHexStr({repr s})"
  | .formatRaw bs => s!"formatRaw(len={bs.size})"

private structure UuidRunState where
  model : Model.UuidModelState := {}
  seen : Std.HashSet String := {}
  tracker : CoverageTracker := CoverageTracker.empty
  steps : Nat := 0

private def requiredBuckets : Array CoverageBucket := #[
  bucket "getUuid" "ok",
  bucket "v4" "ok",
  bucket "fromRandomBytes" "ok",
  bucket "fromRandomBytes" "err.invalidLength",
  bucket "toString" "canonical16",
  bucket "toString" "non16",
  bucket "toHex" "ok",
  bucket "parse" "ok.lower",
  bucket "parse" "ok.upper",
  bucket "parse" "ok.mixed",
  bucket "parse" "err.invalidFormat.len",
  bucket "parse" "err.invalidFormat.hyphen",
  bucket "parse" "err.invalidFormat.nonhex",
  bucket "parse" "err.invalidVersion.ver",
  bucket "parse" "err.invalidVersion.var",
  bucket "parseHex" "ok.lower",
  bucket "parseHex" "ok.upper",
  bucket "parseHex" "ok.mixed",
  bucket "parseHex" "err.invalidFormat.len",
  bucket "parseHex" "err.invalidFormat.nonhex",
  bucket "parseHex" "err.invalidVersion.ver",
  bucket "parseHex" "err.invalidVersion.var",
  bucket "isValid" "true",
  bucket "isValid" "false"
]

private def classifyCaseBucket (s : String) : String :=
  let hasLower := s.toList.any fun c => 'a' ≤ c && c ≤ 'f'
  let hasUpper := s.toList.any fun c => 'A' ≤ c && c ≤ 'F'
  if hasLower && hasUpper then "ok.mixed"
  else if hasUpper then "ok.upper"
  else "ok.lower"

private def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def isHexChar (c : Char) : Bool :=
  isLowerHexChar c || ('A' ≤ c && c ≤ 'F')

private def isVariantV4Char (c : Char) : Bool :=
  c == '8' || c == '9' || c == 'a' || c == 'b' || c == 'A' || c == 'B'

private def hexDigitLower (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

private def hasCanonicalHyphens (cs : List Char) : Bool :=
  cs.length == 36 &&
  cs[8]? == some '-' &&
  cs[13]? == some '-' &&
  cs[18]? == some '-' &&
  cs[23]? == some '-'

private def expectedParseHexErr? (cs : List Char) : Option (UuidErrorKind × String) :=
  if cs.length != 32 then some (.invalidFormat, "err.invalidFormat.len")
  else if !(cs.all isHexChar) then some (.invalidFormat, "err.invalidFormat.nonhex")
  else if cs[12]? != some '4' then some (.invalidVersion, "err.invalidVersion.ver")
  else if !(match cs[16]? with | some c => isVariantV4Char c | none => false) then
    some (.invalidVersion, "err.invalidVersion.var")
  else none

private def expectedParseErr? (cs : List Char) : Option (UuidErrorKind × String) :=
  if cs.length != 36 then some (.invalidFormat, "err.invalidFormat.len")
  else if !hasCanonicalHyphens cs then some (.invalidFormat, "err.invalidFormat.hyphen")
  else
    let hex := cs.take 8 ++ (cs.drop 9).take 4 ++ (cs.drop 14).take 4 ++ (cs.drop 19).take 4 ++ cs.drop 24
    expectedParseHexErr? hex

private def checkHexMatchesBytes (bs : ByteArray) (hex : String) : IO Unit := do
  let hChars := hex.toList
  unless hChars.length == 2 * bs.size && hChars.all isLowerHexChar do
    throw (IO.userError s!"UUID_FORMAT_HEX_INVARIANT: len={bs.size} hex={repr hex}")
  let hArr := hChars.toArray
  for i in [:bs.size] do
    let b := bs[i]!
    let expHi := hexDigitLower (b.toNat / 16)
    let expLo := hexDigitLower (b.toNat % 16)
    if hArr[2 * i]? != some expHi || hArr[2 * i + 1]? != some expLo then
      throw (IO.userError s!"UUID_FORMAT_HEX_BYTE_MISMATCH idx={i}: byte={b} hex={repr hex}")

private def checkValidUuidCodec (u : Uuid) (tag : String) : IO (String × String) := do
  unless Model.isValidV4Uuid u do
    throw (IO.userError s!"UUID_INVALID_V4 ({tag}): {repr u}")
  let canon := toString u
  let hex := toHex u
  let canonChars := canon.toList
  unless canon.length == 36 && hex.length == 32 do
    throw (IO.userError s!"UUID_FORMAT_LEN ({tag}): canon={canon.length} hex={hex.length}")
  unless hasCanonicalHyphens canonChars do
    throw (IO.userError s!"UUID_HYPHEN_LAYOUT ({tag}): {repr canon}")
  checkHexMatchesBytes u.bytes hex
  let stripped := String.ofList (canonChars.filter (· != '-'))
  unless stripped == hex do
    throw (IO.userError s!"UUID_CANON_HEX_MISMATCH ({tag}): canon={repr canon} hex={repr hex}")
  unless exceptEq (parse canon) (.ok u) do
    throw (IO.userError s!"UUID_PARSE_ROUNDTRIP ({tag}): {repr canon}")
  unless exceptEq (parse canon.toUpper) (.ok u) do
    throw (IO.userError s!"UUID_PARSE_UPPER_ROUNDTRIP ({tag}): {repr canon.toUpper}")
  unless exceptEq (parseHex hex) (.ok u) do
    throw (IO.userError s!"UUID_PARSEHEX_ROUNDTRIP ({tag}): {repr hex}")
  unless exceptEq (parseHex hex.toUpper) (.ok u) do
    throw (IO.userError s!"UUID_PARSEHEX_UPPER_ROUNDTRIP ({tag}): {repr hex.toUpper}")
  unless isValid canon && isValid canon.toUpper do
    throw (IO.userError s!"UUID_ISVALID_FALSE ({tag}): {repr canon}")
  return (canon, hex)

private def checkFromRandomBytesStamp (bs : ByteArray) (u : Uuid) : IO Unit := do
  let exp6 := (bs[6]! &&& (0x0F : UInt8)) ||| (0x40 : UInt8)
  let exp8 := (bs[8]! &&& (0x3F : UInt8)) ||| (0x80 : UInt8)
  unless u.bytes.size == 16 && u.bytes[6]! == exp6 && u.bytes[8]! == exp8 do
    throw (IO.userError s!"UUID_FROMBYTES_STAMP_MISMATCH: bs={repr bs.data} u={repr u}")
  for i in [:16] do
    if i != 6 && i != 8 && u.bytes[i]! != bs[i]! then
      throw (IO.userError s!"UUID_FROMBYTES_BYTE_MISMATCH idx={i}: got={u.bytes[i]!} exp={bs[i]!}")

private def execDraw (st : UuidRunState) (req : Model.UuidReq) (label : String)
    (act : IO (Except UuidError Uuid)) : IO UuidRunState := do
  let res ← act
  match res, Model.allowedStep true st.model req res with
  | .ok u, some nextModel =>
    let (_, hex) ← checkValidUuidCodec u label
    if st.seen.contains hex then
      throw (IO.userError s!"UUID_DUPLICATE_DETECTED ({label}): {hex} after {st.seen.size} draws")
    return { st with
      model := nextModel
      seen := st.seen.insert hex
      tracker := ((st.tracker.record label "ok").record "toString" "canonical16").record "toHex" "ok" }
  | _, _ =>
    throw (IO.userError s!"UUID_MODEL_VIOLATION ({label}): res={repr res}")

private def execUuidOp (st : UuidRunState) (op : UuidOp) (emitCov : Bool := true) : IO UuidRunState := do
  let st := { st with steps := st.steps + 1 }
  match op with
  | .drawGetUuid => execDraw st .getUuid "getUuid" getUuid
  | .drawV4 => execDraw st .v4 "v4" v4
  | .fromBytes bs =>
    let actual := fromRandomBytes bs
    match actual with
    | .ok u =>
      unless bs.size == 16 do
        throw (IO.userError s!"UUID_FROMBYTES_BAD_LEN_OK: len={bs.size} actual={repr actual}")
      checkFromRandomBytesStamp bs u
      let _ ← checkValidUuidCodec u "fromRandomBytes"
      return { st with
        tracker := ((st.tracker.record "fromRandomBytes" "ok").record "toString" "canonical16").record "toHex" "ok" }
    | .error e =>
      if bs.size == 16 || e.kind != .invalidLength || e.errnoCode.isSome || e.message.isEmpty then
        throw (IO.userError s!"UUID_FROMBYTES_ERR_INVARIANT: len={bs.size} err={repr e}")
      if emitCov then
        logUuidErrHit "LeanSwe.Uuid.fromRandomBytes" e
      return { st with tracker := st.tracker.record "fromRandomBytes" "err.invalidLength" }
  | .parseStr s =>
    let actual := parse s
    let validActual := isValid s
    unless validActual == actual.isOk do
      throw (IO.userError s!"UUID_ISVALID_MISMATCH: input={repr s} actual={validActual} isOk={actual.isOk}")
    let expectedErr := expectedParseErr? s.toList
    let tr := st.tracker.record "isValid" (if validActual then "true" else "false")
    match actual, expectedErr with
    | .ok u, none =>
      let (canon, _) ← checkValidUuidCodec u "parse"
      unless canon == s.toLower do
        throw (IO.userError s!"UUID_PARSE_CANON_MISMATCH: input={repr s} canon={repr canon}")
      return { st with tracker := tr.record "parse" (classifyCaseBucket s) }
    | .error e, some (expKind, errBucket) =>
      if e.kind != expKind || e.errnoCode.isSome || e.message.isEmpty then
        throw (IO.userError s!"UUID_PARSE_ERR_INVARIANT: input={repr s} exp={repr expKind} err={repr e}")
      if emitCov then
        logUuidErrHit "LeanSwe.Uuid.parse" e
      return { st with tracker := tr.record "parse" errBucket }
    | _, _ =>
      throw (IO.userError s!"UUID_PARSE_ORACLE_MISMATCH: input={repr s} actual={repr actual} expErr={repr expectedErr}")
  | .parseHexStr s =>
    let actual := parseHex s
    let expectedErr := expectedParseHexErr? s.toList
    match actual, expectedErr with
    | .ok u, none =>
      let (_, hex) ← checkValidUuidCodec u "parseHex"
      unless hex == s.toLower do
        throw (IO.userError s!"UUID_PARSEHEX_CANON_MISMATCH: input={repr s} hex={repr hex}")
      return { st with tracker := st.tracker.record "parseHex" (classifyCaseBucket s) }
    | .error e, some (expKind, errBucket) =>
      if e.kind != expKind || e.errnoCode.isSome || e.message.isEmpty then
        throw (IO.userError s!"UUID_PARSEHEX_ERR_INVARIANT: input={repr s} exp={repr expKind} err={repr e}")
      if emitCov then
        logUuidErrHit "LeanSwe.Uuid.parseHex" e
      return { st with tracker := st.tracker.record "parseHex" errBucket }
    | _, _ =>
      throw (IO.userError s!"UUID_PARSEHEX_ORACLE_MISMATCH: input={repr s} actual={repr actual} expErr={repr expectedErr}")
  | .formatRaw bs =>
    let u : Uuid := { bytes := bs }
    let sActual := toString u
    let hActual := toHex u
    checkHexMatchesBytes bs hActual
    if bs.size == 16 then
      let cs := sActual.toList
      unless hasCanonicalHyphens cs && String.ofList (cs.filter (· != '-')) == hActual do
        throw (IO.userError s!"UUID_FORMAT_STR16_INVARIANT: str={repr sActual} hex={repr hActual}")
    else
      unless sActual == hActual do
        throw (IO.userError s!"UUID_FORMAT_STR_NON16_INVARIANT: len={bs.size} str={repr sActual} hex={repr hActual}")
    let b := if bs.size == 16 then "canonical16" else "non16"
    return { st with tracker := (st.tracker.record "toString" b).record "toHex" "ok" }

private def curatedCorpus : Array UuidOp := #[
  .drawGetUuid,
  .drawV4,
  .fromBytes ByteArray.empty,
  .fromBytes (ByteArray.mk (Array.replicate 15 0xAB)),
  .fromBytes (ByteArray.mk (Array.replicate 16 0x00)),
  .fromBytes (ByteArray.mk (Array.replicate 16 0xFF)),
  .fromBytes (ByteArray.mk (Array.replicate 17 0x5A)),
  .formatRaw ByteArray.empty,
  .formatRaw (ByteArray.mk #[0x01, 0xAF, 0x90]),
  .formatRaw (ByteArray.mk (Array.replicate 15 0x12)),
  .formatRaw (ByteArray.mk (Array.replicate 16 0x34)),
  .formatRaw (ByteArray.mk (Array.replicate 17 0x56)),
  .parseStr "550e8400-e29b-41d4-a716-446655440000",
  .parseStr "550E8400-E29B-41D4-A716-446655440000",
  .parseStr "550e8400-E29B-41d4-A716-446655440000",
  .parseStr "00000000-0000-4000-8000-000000000000",
  .parseStr "00000000-0000-4000-9000-000000000000",
  .parseStr "00000000-0000-4000-a000-000000000000",
  .parseStr "00000000-0000-4000-B000-000000000000",
  .parseStr "ffffffff-ffff-4fff-bfff-ffffffffffff",
  .parseStr "",
  .parseStr "550e8400-e29b-41d4-a716-44665544000",
  .parseStr "550e8400-e29b-41d4-a716-4466554400000",
  .parseStr "550e8400e29b41d4a716446655440000",
  .parseStr "550e8400_e29b-41d4-a716-446655440000",
  .parseStr "550e8400-e29b_41d4-a716-446655440000",
  .parseStr "550e8400-e29b-41d4_a716-446655440000",
  .parseStr "550e8400-e29b-41d4-a716_446655440000",
  .parseStr "550e840-0e29b-41d4-a716-446655440000",
  .parseStr "550e8400-e29b-41d4-a716-4466554400-0",
  .parseStr "550g8400-e29b-41d4-a716-446655440000",
  .parseStr "550e8400-e29b-41d4-a716-44665544000z",
  .parseStr "550e8400-e29b-41d4-a716-44665544000 ",
  .parseStr "550e8400-e29b-41d4-a716-44665544000é",
  .parseStr "550e8400-e29b-01d4-a716-446655440000",
  .parseStr "550e8400-e29b-31d4-a716-446655440000",
  .parseStr "550e8400-e29b-51d4-a716-446655440000",
  .parseStr "550e8400-e29b-f1d4-a716-446655440000",
  .parseStr "550e8400-e29b-41d4-0716-446655440000",
  .parseStr "550e8400-e29b-41d4-7716-446655440000",
  .parseStr "550e8400-e29b-41d4-c716-446655440000",
  .parseStr "550e8400-e29b-41d4-f716-446655440000",
  .parseHexStr "550e8400e29b41d4a716446655440000",
  .parseHexStr "550E8400E29B41D4A716446655440000",
  .parseHexStr "550e8400E29B41d4A716446655440000",
  .parseHexStr "00000000000040009000000000000000",
  .parseHexStr "",
  .parseHexStr "550e8400e29b41d4a71644665544000",
  .parseHexStr "550e8400e29b41d4a7164466554400000",
  .parseHexStr "550e8400-e29b-41d4-a716-446655440000",
  .parseHexStr "550e8400e29b41d4a71644665544000g",
  .parseHexStr "550e8400e29b41d4a71644665544000é",
  .parseHexStr "550e8400e29b11d4a716446655440000",
  .parseHexStr "550e8400e29b41d40716446655440000",
  .parseHexStr "550e8400e29b41d47716446655440000",
  .parseHexStr "550e8400e29b41d4c716446655440000",
  .parseHexStr "550e8400e29b41d4f716446655440000"
]

private def genRandomAscii (r : Rng) (minLen maxLen : Nat) : String × Rng := Id.run do
  let (len, r1) := r.nextRange minLen maxLen
  let mut cur := r1
  let mut cs : List Char := []
  let alphabet : Array Char :=
    #['0','1','2','3','4','5','6','7','8','9',
      'a','b','c','d','e','f','A','B','C','D','E','F',
      '-','_','g','G','z',' ','!','/']
  for _ in [:len] do
    let (ch, nxt) := cur.choose alphabet '0'
    cur := nxt
    cs := ch :: cs
  return (String.ofList cs.reverse, cur)

private def mutateUuidString (r : Rng) (s : String) (canonical : Bool) : String × Rng :=
  let (mode, r1) := r.nextNat 9
  let cs := s.toList
  match mode with
  | 0 => (s, r1)
  | 1 => (s.toUpper, r1)
  | 2 =>
    let mixed := cs.zipIdx.map fun (c, i) => if i % 2 == 0 then c.toUpper else c.toLower
    (String.ofList mixed, r1)
  | 3 =>
    let verIdx := if canonical then 14 else 12
    let (ch, r2) := r1.choose #['0','1','2','3','5','6','7','8','a','f','F'] '3'
    (String.ofList (cs.set verIdx ch), r2)
  | 4 =>
    let varIdx := if canonical then 19 else 16
    let (ch, r2) := r1.choose #['0','1','6','7','c','d','e','f','C','F'] 'c'
    (String.ofList (cs.set varIdx ch), r2)
  | 5 =>
    if canonical then
      let (idx, r2) := r1.choose #[8, 13, 18, 23] 8
      let (ch, r3) := r2.choose #['_',' ','0','/'] '_'
      (String.ofList (cs.set idx ch), r3)
    else
      let (idx, r2) := r1.nextNat cs.length
      let (ch, r3) := r2.choose #['g','G','z','-','_',' '] 'g'
      (String.ofList (cs.set idx ch), r3)
  | 6 =>
    let (idx, r2) := r1.nextNat cs.length
    let (ch, r3) := r2.choose #['g','G','z','_',' ','!'] 'g'
    (String.ofList (cs.set idx ch), r3)
  | 7 =>
    let (n, r2) := r1.nextRange 0 (cs.length - 1)
    (String.ofList (cs.take n), r2)
  | _ => (s ++ "0", r1)

private def genRandomOp (r : Rng) : UuidOp × Rng :=
  let (tag, r1) := r.nextNat 10
  match tag with
  | 0 | 1 => (.drawGetUuid, r1)
  | 2 | 3 => (.drawV4, r1)
  | 4 =>
    let (lenChoice, r2) := r1.nextNat 4
    let len := if lenChoice < 2 then 16 else if lenChoice == 2 then 15 else 17
    let (bs, r3) := r2.nextBytes len
    (.fromBytes bs, r3)
  | 5 =>
    let (bs, r2) := r1.nextBytesRange 0 32
    (.fromBytes bs, r2)
  | 6 =>
    let (bs, r2) := r1.nextBytes 16
    match fromRandomBytes bs with
    | .ok u =>
      let (s, r3) := mutateUuidString r2 (toString u) true
      (.parseStr s, r3)
    | .error _ => (.parseStr "", r2)
  | 7 =>
    let (s, r2) := genRandomAscii r1 0 42
    (.parseStr s, r2)
  | 8 =>
    let (bs, r2) := r1.nextBytes 16
    match fromRandomBytes bs with
    | .ok u =>
      let (s, r3) := mutateUuidString r2 (toHex u) false
      (.parseHexStr s, r3)
    | .error _ => (.parseHexStr "", r2)
  | _ =>
    let (pick, r2) := r1.nextBool
    if pick then
      let (s, r3) := genRandomAscii r2 0 38
      (.parseHexStr s, r3)
    else
      let (bs, r3) := r2.nextBytesRange 0 24
      (.formatRaw bs, r3)

private def opPayloadCandidates : UuidOp → List UuidOp
  | .drawGetUuid | .drawV4 => []
  | .fromBytes bs =>
    if bs.size == 0 then []
    else if bs.size > 17 then
      [.fromBytes ByteArray.empty, .fromBytes (bs.extract 0 17),
       .fromBytes (bs.extract 0 (bs.size / 2)), .fromBytes (bs.extract 0 (bs.size - 1))]
    else
      [.fromBytes ByteArray.empty, .fromBytes (bs.extract 0 (bs.size / 2)),
       .fromBytes (bs.extract 0 (bs.size - 1))]
  | .formatRaw bs =>
    if bs.size == 0 then []
    else [.formatRaw ByteArray.empty, .formatRaw (bs.extract 0 (bs.size / 2)),
          .formatRaw (bs.extract 0 (bs.size - 1))]
  | .parseStr s =>
    if s.isEmpty then []
    else
      let cs := s.toList
      [.parseStr "", .parseStr (String.ofList (cs.take (cs.length / 2))),
       .parseStr (String.ofList (cs.take (cs.length - 1)))]
  | .parseHexStr s =>
    if s.isEmpty then []
    else
      let cs := s.toList
      [.parseHexStr "", .parseHexStr (String.ofList (cs.take (cs.length / 2))),
       .parseHexStr (String.ofList (cs.take (cs.length - 1)))]

private def shrinkReplayTrace (fails : Array UuidOp → IO Bool)
    (trace : Array UuidOp) : IO (Array UuidOp) := do
  unless ← fails trace do
    return trace
  let sub ← shrinkTrace fails trace
  shrinkElements opPayloadCandidates fails sub

private def errTagOf (msg : String) : String :=
  (msg.splitOn ":").headD msg

private def checkReplayTrace (trace : Array UuidOp) : IO (Option String) := do
  let mut st : UuidRunState := {}
  for op in trace do
    try
      st ← execUuidOp st op false
    catch e =>
      return some (errTagOf e.toString)
  return none

private def runTrace (ops : Array UuidOp) (st0 : UuidRunState := {}) (emitCov : Bool := true) :
    IO UuidRunState := do
  let mut st := { st0 with model := {} }
  let mut epTrace : Array UuidOp := Array.mkEmpty ops.size
  for op in ops do
    epTrace := epTrace.push op
    try
      st ← execUuidOp st op emitCov
    catch e =>
      let tag := errTagOf e.toString
      let shrunk ← shrinkReplayTrace
        (fun cand => return (← checkReplayTrace cand) == some tag) epTrace
      let shown := shrunk.toList.map reprUuidOp
      throw (IO.userError s!"{e.toString} shrunk={shown}")
  return st

private def runSteps (seedVal : UInt64) (randSteps : Nat) (extraPairs : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let mut st : UuidRunState := {}
  st ← runTrace curatedCorpus st true
  let mut episodes : Nat := 1
  let mut pairRem := extraPairs
  while pairRem > 0 do
    let batch := min pairRem (episodeLen / 2)
    let mut ops : Array UuidOp := Array.mkEmpty (batch * 2)
    for _ in [:batch] do
      ops := (ops.push .drawGetUuid).push .drawV4
    st ← runTrace ops st true
    pairRem := pairRem - batch
    episodes := episodes + 1
  let mut rng := Rng.seed (seedVal ^^^ 0x4f1bbcdcbfa54001)
  let mut rem := randSteps
  while rem > 0 do
    let batch := min rem episodeLen
    let mut ops : Array UuidOp := Array.mkEmpty batch
    for _ in [:batch] do
      let (op, r') := genRandomOp rng
      rng := r'
      ops := ops.push op
    st ← runTrace ops st true
    rem := rem - batch
    episodes := episodes + 1
  recordSuiteSteps st.steps
  assertCoverage "uuid" st.tracker requiredBuckets
  let elapsedMs := max 1 ((← IO.monoMsNow) - t0)
  IO.println (st.tracker.formatReport "uuid")
  IO.println s!"FUZZ_SUMMARY suite=uuid steps={st.steps} unique_v4={st.seen.size} episodes={episodes} seed={seedVal} elapsed_ms={elapsedMs}"

private def selfTestShrinkImpl (seedVal : UInt64) : IO Unit := do
  let mut rng := Rng.seed (seedVal ^^^ 0x9e3779b97f4a7c15)
  let mut trace1 : Array UuidOp := Array.mkEmpty 24
  for _ in [:24] do
    let (op, r') := genRandomOp rng
    rng := r'
    trace1 := trace1.push op
  let fault1 : UuidOp := .parseStr "INJECTED-UUID-SINGLE-FAULT-0001"
  let (idx1, r2) := rng.nextNat trace1.size
  rng := r2
  trace1 := trace1.set! idx1 fault1
  let assertReplayClean (label : String) (xs : Array UuidOp) : IO Unit := do
    if let some bad ← checkReplayTrace xs then
      throw (IO.userError s!"UUID_SHRINK_UNEXPECTED_MODEL_FAILURE ({label}): {bad}")
  let fails1 (xs : Array UuidOp) : IO Bool := do
    assertReplayClean "single" xs
    return xs.any (· == fault1)
  let shrunk1 ← match ← verifyShrinker fails1 trace1 1 with
    | .error msg => throw (IO.userError s!"UUID_SHRINK_SINGLE_FAILED: {msg}")
    | .ok s =>
      unless s == #[fault1] do
        throw (IO.userError s!"UUID_SHRINK_SINGLE_MISMATCH: {s.toList.map reprUuidOp}")
      pure s

  let mut trace2 : Array UuidOp := Array.mkEmpty 24
  for _ in [:24] do
    let (op, r') := genRandomOp rng
    rng := r'
    trace2 := trace2.push op
  let faultA : UuidOp := .parseStr "INJECTED-UUID-PAIR-A"
  let faultB : UuidOp := .parseHexStr "INJECTED-UUID-PAIR-B"
  let (idxA, r3) := rng.nextRange 0 11
  let (idxB, _) := r3.nextRange 12 23
  trace2 := (trace2.set! idxA faultA).set! idxB faultB
  let fails2 (xs : Array UuidOp) : IO Bool := do
    assertReplayClean "pair" xs
    let mut sawA := false
    for x in xs do
      if x == faultA then sawA := true
      else if x == faultB && sawA then return true
    return false
  let shrunk2 ← match ← verifyShrinker fails2 trace2 2 with
    | .error msg => throw (IO.userError s!"UUID_SHRINK_PAIR_FAILED: {msg}")
    | .ok s =>
      unless s == #[faultA, faultB] do
        throw (IO.userError s!"UUID_SHRINK_PAIR_MISMATCH: {s.toList.map reprUuidOp}")
      pure s

  let realTrace : Array UuidOp := #[
    .drawGetUuid,
    .parseStr "550e8400-e29b-41d4-a716-446655440000",
    .drawV4,
    .fromBytes (ByteArray.mk (Array.replicate 24 0xAB)),
    .formatRaw (ByteArray.mk #[0x01, 0x02])
  ]
  if let some bad ← checkReplayTrace realTrace then
    throw (IO.userError s!"UUID_SHRINK_REAL_MODEL_FAILED: {bad}")
  let bailout ← shrinkReplayTrace (fun _ => pure false) realTrace
  unless bailout == realTrace do
    throw (IO.userError s!"UUID_SHRINK_BAILOUT_FAILED: {bailout.toList.map reprUuidOp}")
  let evalPayload (cand : Array UuidOp) : IO Bool := do
    assertReplayClean "payload" cand
    return cand.any fun
      | .fromBytes bs => bs.size > 16
      | _ => false
  let shrunkReal ← shrinkReplayTrace evalPayload realTrace
  let payloadOk := match shrunkReal.toList with
    | [.fromBytes bs] => bs.size == 17
    | _ => false
  unless payloadOk do
    throw (IO.userError s!"UUID_SHRINK_PAYLOAD_FAILED: {shrunkReal.toList.map reprUuidOp}")
  IO.println s!"SELF_TEST_SHRINK suite=uuid shrunk1={shrunk1.size} shrunk2={shrunk2.size} real_payload={shrunkReal.size}"

/-- Differential fuzz suite for `LeanSwe.Uuid` covering real OS UUIDv4 generation, uniqueness, and RFC 9562/4122 codec invariants. -/
def suite : FuzzSuite := {
  name := "uuid"
  description := "Real-OS getrandom UUIDv4 generation, uniqueness, and RFC 9562/4122 codec differential fuzzing"
  runSmoke := fun cfg => runSteps cfg.seed 0 500
  runFuzz := fun cfg => runSteps cfg.seed cfg.steps (max 500 ((cfg.steps + 1) / 2))
  selfTestShrink := selfTestShrinkImpl
}

end Fuzz.Uuid
