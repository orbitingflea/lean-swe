import LeanSwe.Io.Compress.Types
import LeanSweProofs.World

/-!
Implementation-agnostic behavioral model for `LeanSwe.Io.Compress`.

Every transition preserves the observable `LeanSweProofs.World` state (`fs.nodes`, `procs.self`,
and `procs.table`), rejecting filesystem mutations, self-process mutations (including environment
and stdio logs), and leaked live or zombie child processes across all outcomes including
`.error .outputTooLarge` and `.error .timedOut`.

A host environment supplies codec availability, a codec decoder oracle parameterized by an optional
byte output cap (constrained by `Env.decodeConsistent` and the per-codec container contracts
documented on `Env.decode`), deadline slack `timeoutSlackNs`, an optional upper bound `maxWorkNs`
on completion work (defaulting to `some 0` so timeouts fail closed beyond scheduling slack), a
codec-parameterized encoded-size bound `maxEncodedSize` (defaulting to `maxEncodedBound`), and a
per-call environmental fault flag `hostFailure` (defaulting to `false`). `step` checks world
validity and preservation first, enforces `withinDeadline`, enforces mandatory input validation
(`timeoutMs != some 0`, `maxOutputBytes != some 0`, `maxInputBytes`, and format preset `level`),
allows optional `.error .invalidInput` only when `threads` satisfies `mayRejectThreads`, delegates
unavailable codecs to `stepUnavailable` (with zero workload budget `some 0`), and otherwise checks
leading container framing via `hasCodecMagic` (and `hasCodecHeaderPrefix` for `.corruptAfterLimit`),
the `2^27`-byte declared `zstd` window ceiling via `zstdWindowsWithinBaseline` on `zstd`
compression, round-trip equivalence, `maxEncodedSize` headroom on compression
`.error .outputTooLarge`, and decoder agreement on decompression.
-/

namespace LeanSweProofs.Io.Compress.Model

open LeanSwe.Io.Compress
open LeanSweProofs.World

/-- Abstract outcome returned by the codec decoder oracle for a candidate byte stream.
`corruptAfterLimit` indicates that the stream produced more than the configured output cap before
hitting truncation, corruption, or a trailer error. -/
inductive DecodeOutcome where
  | ok (plain : ByteArray)
  | exceedsLimit
  | corruptAfterLimit
  | corrupt
  deriving BEq, DecidableEq, Inhabited

/-- Guaranteed compression output headroom ceiling in bytes for an input of `inputSize` bytes.
Strictly exceeds `ZSTD_compressBound(inputSize)`, RFC 1952 64 KiB `gzip` stored-block framing,
RFC 8878 128 KiB `zstd` raw-block framing, and XZ 64 KiB uncompressed LZMA2 chunk framing for
every `inputSize : Nat`. -/
def maxEncodedBound (inputSize : Nat) : Nat :=
  inputSize + inputSize / 128 + 1024

private def isSupportedXzCheck (flagByte : UInt8) : Bool :=
  flagByte == 0x00 || flagByte == 0x01 || flagByte == 0x04 || flagByte == 0x0A

/-- Return `true` when `bs` begins with the minimum leading container header prefix required before
uncompressed output can stream for `codec`: RFC 1952 `gzip` (`1f 8b 08`, reserved flag bits clear,
at least 10 bytes), XZ (`fd 37 7a 58 5a 00`, zero stream flag byte 0, clear reserved upper nibble
with check ID in `{0x0, 0x1, 0x4, 0xa}`, at least 12 bytes), or RFC 8878 `zstd` skippable
(`50..5f 2a 4d 18`, at least 8 bytes) or data (`28 b5 2f fd`, reserved descriptor bit `0x08` clear,
at least 9 bytes). -/
def hasCodecHeaderPrefix : Codec → ByteArray → Bool
  | .gzip, bs =>
    if h : 10 ≤ bs.size then
      bs[0] == 0x1F && bs[1] == 0x8B && bs[2] == 0x08 && (bs[3] &&& 0xE0) == 0
    else
      false
  | .xz, bs =>
    if h : 12 ≤ bs.size then
      bs[0] == 0xFD && bs[1] == 0x37 && bs[2] == 0x7A && bs[3] == 0x58 &&
        bs[4] == 0x5A && bs[5] == 0x00 && bs[6] == 0x00 && isSupportedXzCheck bs[7]
    else
      false
  | .zstd, bs =>
    if h : 8 ≤ bs.size then
      let b0 := bs[0]
      let b1 := bs[1]
      let b2 := bs[2]
      let b3 := bs[3]
      if 0x50 ≤ b0 && b0 ≤ 0x5F && b1 == 0x2A && b2 == 0x4D && b3 == 0x18 then
        true
      else if h2 : 9 ≤ bs.size then
        b0 == 0x28 && b1 == 0xB5 && b2 == 0x2F && b3 == 0xFD && (bs[4] &&& 0x08) == 0
      else
        false
    else
      false

/-- Return `true` when `bs` satisfies `hasCodecHeaderPrefix` and meets the minimum complete encoded
frame size for `codec` (20 bytes for `gzip`, 32 bytes for `xz`, 8 bytes for a `zstd` skippable
frame, or 9 bytes for a `zstd` data frame). -/
def hasCodecMagic (codec : Codec) (bs : ByteArray) : Bool :=
  let minSize := match codec with
    | .gzip => 20
    | .xz => 32
    | .zstd => 8
  minSize ≤ bs.size && hasCodecHeaderPrefix codec bs

private def zstdMaxWindowDesc : UInt8 := 0x88

private def zstdMaxWindowBytes : Nat := 134_217_728

private def readU32LE (bs : ByteArray) (pos : Nat) : Option Nat :=
  if h : pos + 4 ≤ bs.size then
    some (
      bs[pos].toNat |||
        (bs[pos + 1].toNat <<< 8) |||
        (bs[pos + 2].toNat <<< 16) |||
        (bs[pos + 3].toNat <<< 24)
    )
  else
    none

private def readU64LE (bs : ByteArray) (pos : Nat) : Option Nat := do
  let lo ← readU32LE bs pos
  let hi ← readU32LE bs (pos + 4)
  some (lo ||| (hi <<< 32))

private inductive ZstdScanState where
  | frame
  | blocks (hasChecksum : Bool)

/-- Return `true` when `bs` is a non-empty concatenation of RFC 8878 `zstd` skippable frames
(`50..5f 2a 4d 18` with a 4-byte little-endian length) and data frames (`28 b5 2f fd`, reserved
frame header descriptor bit `0x08` clear, declared window at most `2^27` bytes via
`Window_Descriptor ≤ 0x88` when `Single_Segment_Flag = 0` or `Frame_Content_Size ≤ 134_217_728`
when `Single_Segment_Flag = 1`, optional dictionary ID, 3-byte non-reserved block headers, and
optional 4-byte trailing content checksum) ending exactly at `bs.size`, without decompressing
block payloads. -/
def zstdWindowsWithinBaseline (bs : ByteArray) : Bool :=
  let rec go (pos : Nat) (state : ZstdScanState) : Bool :=
    match state with
    | .frame =>
      if pos == bs.size then
        true
      else if h : pos + 8 ≤ bs.size then
        let b0 := bs[pos]
        let b1 := bs[pos + 1]
        let b2 := bs[pos + 2]
        let b3 := bs[pos + 3]
        if 0x50 ≤ b0 && b0 ≤ 0x5F && b1 == 0x2A && b2 == 0x4D && b3 == 0x18 then
          match readU32LE bs (pos + 4) with
          | some frameSize =>
            let next := pos + 8 + frameSize
            if next ≤ bs.size then go next .frame else false
          | none => false
        else if b0 == 0x28 && b1 == 0xB5 && b2 == 0x2F && b3 == 0xFD then
          let fhd := bs[pos + 4]
          if (fhd &&& 0x08) != 0 then
            false
          else
            let fcsFlag := (fhd >>> 6).toNat
            let singleSeg := (fhd &&& 0x20) != 0
            let hasChecksum := (fhd &&& 0x04) != 0
            let dictBytes := match (fhd &&& 0x03).toNat with
              | 0 => 0
              | 1 => 1
              | 2 => 2
              | _ => 4
            let wndBytes := if singleSeg then 0 else 1
            let fcsBytes := match fcsFlag with
              | 0 => if singleSeg then 1 else 0
              | 1 => 2
              | 2 => 4
              | _ => 8
            let fcsPos := pos + 5 + wndBytes + dictBytes
            let afterHdr := fcsPos + fcsBytes
            if afterHdr ≤ bs.size then
              let windowOk : Bool :=
                if singleSeg then
                  match fcsFlag with
                  | 0 | 1 => true
                  | 2 => (readU32LE bs fcsPos).any (· ≤ zstdMaxWindowBytes)
                  | _ => (readU64LE bs fcsPos).any (· ≤ zstdMaxWindowBytes)
                else
                  decide (bs[pos + 5] ≤ zstdMaxWindowDesc)
              if windowOk then go afterHdr (.blocks hasChecksum) else false
            else
              false
        else
          false
      else
        false
    | .blocks hasChecksum =>
      if h : pos + 3 ≤ bs.size then
        let bh := bs[pos].toNat ||| (bs[pos + 1].toNat <<< 8) ||| (bs[pos + 2].toNat <<< 16)
        let lastBlock := (bh &&& 1) != 0
        let blockType := (bh >>> 1) &&& 3
        let payload? := match blockType with
          | 0 | 2 => some (bh >>> 3)
          | 1 => some 1
          | _ => none
        match payload? with
        | none => false
        | some payload =>
          let next := pos + 3 + payload
          if next > bs.size then
            false
          else if lastBlock then
            let frameEnd := next + if hasChecksum then 4 else 0
            if frameEnd ≤ bs.size then go frameEnd .frame else false
          else
            go next (.blocks hasChecksum)
      else
        false
    termination_by bs.size - pos
    decreasing_by all_goals (try split) <;> omega
  if bs.isEmpty then false else go 0 .frame

/-- Abstract per-call environment parameterizing stream compression and decompression transitions. -/
structure Env where
  available : Codec → Bool
  /-- Format decoder oracle satisfying `Env.decodeConsistent` for: strict RFC 1952 `gzip`
  (concatenated members, rejecting trailing zero bytes, zero bytes between members, legacy `.Z`,
  old gzip `1f 9e 08`, pack, lzh, PKZIP, and trailing garbage); XZ File Format `xz` (concatenated
  streams, 4-byte-aligned zero stream padding, supported integrity-check IDs `{0x0, 0x1, 0x4, 0xa}`);
  and RFC 8878 `zstd` (concatenated data and skippable frames, rejecting trailing zero or non-zero
  bytes; data frames whose declared window size, from `Window_Descriptor` when
  `Single_Segment_Flag = 0` or `Frame_Content_Size` when `Single_Segment_Flag = 1`, is at most
  `2^27` bytes (128 MiB) must be decoded per RFC 8878, while frames declaring a larger window may
  either be decoded per RFC 8878 or rejected as `.corrupt` under a decoder policy window cap of at
  least `2^27` bytes). For `some cap`, `.corruptAfterLimit` holds only when the unbounded decode is
  `.corrupt` and strictly more than `cap` uncompressed bytes are decoded before hitting truncation,
  corruption, or a trailer error. -/
  decode : Codec → Option Nat → ByteArray → DecodeOutcome
  timeoutSlackNs : Nat := 10_000_000_000
  /-- Optional upper bound in nanoseconds on operation work excluding scheduling slack. Defaults to
  `some 0` so timeouts fail closed whenever `deadlineNs > timeoutSlackNs`. When `some work`,
  `.error .timedOut` is permitted only if `deadlineNs ≤ work + timeoutSlackNs`. -/
  maxWorkNs : Option Nat := some 0
  /-- Codec-parameterized encoded size bound checked when compression returns
  `.error .outputTooLarge`. -/
  maxEncodedSize : Codec → Nat → Nat := fun _ => maxEncodedBound
  /-- Per-call environmental fault indicator. Set to `true` only when the host environment suffers
  an external execution fault on that call, such as signal termination, dynamic-loader or execution
  exit `126`/`127`, codec memory exhaustion, or `execve` `E2BIG`/`ENAMETOOLONG`. Defaults to
  `false`, forbidding `.error .commandFailed` on normal calls. -/
  hostFailure : Bool := false

/-- Consistency invariant linking unbounded and output-capped views of `Env.decode`, tying valid
decoded streams to `hasCodecMagic` and `.corruptAfterLimit` prefixes to `hasCodecHeaderPrefix`. -/
def Env.decodeConsistent (decode : Codec → Option Nat → ByteArray → DecodeOutcome) : Prop :=
  ∀ (c : Codec) (bs : ByteArray),
    (∀ p, decode c none bs = .ok p →
      hasCodecMagic c bs = true ∧
        ∀ cap, decode c (some cap) bs = if p.size ≤ cap then .ok p else .exceedsLimit) ∧
    (decode c none bs = .corrupt →
      (∀ cap,
        decode c (some cap) bs = .corrupt ∨
          (decode c (some cap) bs = .corruptAfterLimit ∧
            hasCodecHeaderPrefix c bs = true ∧
            ∀ cap', cap' ≤ cap → decode c (some cap') bs = .corruptAfterLimit)) ∧
      ∃ bound, decode c (some bound) bs = .corrupt) ∧
    decode c none bs ≠ .exceedsLimit ∧
    decode c none bs ≠ .corruptAfterLimit

/-- Operations modeled for `LeanSwe.Io.Compress`. -/
inductive Op where
  | compress (codec : Codec) (input : ByteArray)
  | decompress (codec : Codec) (input : ByteArray)
  | compressWith (codec : Codec) (opts : CompressOptions) (input : ByteArray)
  | decompressWith (codec : Codec) (opts : DecompressOptions) (input : ByteArray)

/-- Observable result type of a modeled operation. -/
abbrev Outcome := Except CompressError ByteArray

private def mapEq {κ α : Type} [BEq κ] [Hashable κ] (eq : α → α → Bool)
    (a b : Std.HashMap κ α) : Bool :=
  a.size == b.size &&
    a.fold (init := true) fun acc k va =>
      acc && match b.get? k with
        | some vb => eq va vb
        | none => false

private def fsEq (a b : FsState) : Bool :=
  mapEq (· == ·) a.nodes b.nodes

private def worldEq (w w' : LeanSweProofs.World) : Bool :=
  fsEq w.fs w'.fs && w.procs.self == w'.procs.self && mapEq (· == ·) w.procs.table w'.procs.table

private def outcomeEq : Outcome → Outcome → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

private def validLevel : Codec → Nat → Bool
  | .zstd, level => 1 ≤ level && level ≤ 19
  | .xz, level => level ≤ 9
  | .gzip, level => 1 ≤ level && level ≤ 9

/-- Return `true` when an explicit thread count lies outside the guaranteed cross-implementation
range (`0..1` for `zstd` and `xz`; `none` only for `gzip`), allowing an implementation either to
return `.error .invalidInput` or to proceed normally. -/
def mayRejectThreads : Codec → Nat → Bool
  | .zstd, threads | .xz, threads => threads > 1
  | .gzip, _ => true

/-- Return `true` when mandatory compression options and input byte length satisfy the contract. -/
def validCompressInput (codec : Codec) (opts : CompressOptions) (input : ByteArray) : Bool :=
  opts.timeoutMs != some 0 &&
    opts.maxOutputBytes != some 0 &&
    opts.maxInputBytes.all (input.size ≤ ·) &&
    opts.level.all (validLevel codec)

/-- Return `true` when decompression options and input byte length satisfy the contract. -/
def validDecompressInput (opts : DecompressOptions) (input : ByteArray) : Bool :=
  opts.timeoutMs != some 0 &&
    opts.maxOutputBytes != some 0 &&
    opts.maxInputBytes.all (input.size ≤ ·)

private def withinDeadline (timeoutMs? : Option Nat) (elapsedNs slackNs : Nat) : Bool :=
  match timeoutMs? with
  | none => true
  | some ms => elapsedNs ≤ ms * 1_000_000 + slackNs

/-- Return `true` when `.error .timedOut` is permitted for `timeoutMs?` after `elapsedNs`
nanoseconds. Enforces `deadlineNs ≤ elapsedNs ≤ deadlineNs + slackNs`, where `slackNs` bounds
launch, scheduling, and teardown slack, and requires `deadlineNs ≤ work + slackNs` whenever
`maxWorkNs = some work` (defaulting to `some 0`). -/
def timedOutAllowed (timeoutMs? : Option Nat) (elapsedNs slackNs : Nat)
    (maxWorkNs : Option Nat := some 0) : Bool :=
  match timeoutMs? with
  | none => false
  | some ms =>
    let deadlineNs := ms * 1_000_000
    maxWorkNs.all (deadlineNs ≤ · + slackNs) &&
      deadlineNs ≤ elapsedNs &&
      elapsedNs ≤ deadlineNs + slackNs

private def stepUnavailable (env : Env) (timeoutMs? : Option Nat) (elapsedNs : Nat)
    (out : Outcome) : Bool :=
  match out with
  | .error .toolNotFound => true
  | .error .timedOut =>
    timedOutAllowed timeoutMs? elapsedNs env.timeoutSlackNs (some 0)
  | .error .commandFailed =>
    env.hostFailure
  | _ => false

private def stepCompress (env : Env) (elapsedNs : Nat) (codec : Codec)
    (opts : CompressOptions) (input : ByteArray) (out : Outcome) : Bool :=
  if !withinDeadline opts.timeoutMs elapsedNs env.timeoutSlackNs then
    false
  else if !validCompressInput codec opts input then
    outcomeEq out (.error .invalidInput)
  else if opts.threads.any (mayRejectThreads codec) && outcomeEq out (.error .invalidInput) then
    true
  else if !env.available codec then
    stepUnavailable env opts.timeoutMs elapsedNs out
  else
    match out with
    | .ok comp =>
      hasCodecMagic codec comp &&
        (codec != .zstd || zstdWindowsWithinBaseline comp) &&
        opts.maxOutputBytes.all (comp.size ≤ ·) &&
        env.decode codec none comp == .ok input
    | .error .outputTooLarge =>
      match opts.maxOutputBytes with
      | some cap => cap < env.maxEncodedSize codec input.size
      | none => false
    | .error .timedOut =>
      timedOutAllowed opts.timeoutMs elapsedNs env.timeoutSlackNs env.maxWorkNs
    | .error .commandFailed =>
      env.hostFailure
    | _ => false

private def stepDecompress (env : Env) (elapsedNs : Nat) (codec : Codec)
    (opts : DecompressOptions) (input : ByteArray) (out : Outcome) : Bool :=
  if !withinDeadline opts.timeoutMs elapsedNs env.timeoutSlackNs then
    false
  else if !validDecompressInput opts input then
    outcomeEq out (.error .invalidInput)
  else if !env.available codec then
    stepUnavailable env opts.timeoutMs elapsedNs out
  else
    match out with
    | .error .timedOut =>
      timedOutAllowed opts.timeoutMs elapsedNs env.timeoutSlackNs env.maxWorkNs
    | .error .commandFailed =>
      env.hostFailure
    | _ =>
      match env.decode codec opts.maxOutputBytes input with
      | .ok plain =>
        hasCodecMagic codec input &&
          opts.maxOutputBytes.all (plain.size ≤ ·) &&
          outcomeEq out (.ok plain)
      | .exceedsLimit => opts.maxOutputBytes.isSome && outcomeEq out (.error .outputTooLarge)
      | .corruptAfterLimit =>
        opts.maxOutputBytes.isSome &&
          hasCodecHeaderPrefix codec input &&
          env.decode codec none input == .corrupt &&
          (outcomeEq out (.error .corruptData) || outcomeEq out (.error .outputTooLarge))
      | .corrupt => outcomeEq out (.error .corruptData)

/-- Check whether transitioning from valid world `w` to `w'` with result `out` after `elapsedNs`
nanoseconds satisfies the contract for `op`. -/
def step (env : Env) (w w' : LeanSweProofs.World) (elapsedNs : Nat) (op : Op)
    (out : Outcome) : Bool :=
  if !w.isValid || !w'.isValid || !worldEq w w' then
    false
  else match op with
    | .compress codec input => stepCompress env elapsedNs codec {} input out
    | .decompress codec input => stepDecompress env elapsedNs codec {} input out
    | .compressWith codec opts input => stepCompress env elapsedNs codec opts input out
    | .decompressWith codec opts input => stepDecompress env elapsedNs codec opts input out

end LeanSweProofs.Io.Compress.Model
