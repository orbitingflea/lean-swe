import LeanSwe.Io.Clock.Interface
import LeanSwe.Io.Compress.Impl
import LeanSwe.Io.Compress.Types
import LeanSwe.Io.Process.Interface

/-!
One-shot Linux stream compression and decompression over `LeanSwe.Io.Process` for `zstd`, `xz`,
and `gzip`.

Validation precedes subprocess invocation and returns `.error .invalidInput` without executing a
codec binary when `timeoutMs = some 0`, `maxOutputBytes = some 0`, `input.size > lim` for
`maxInputBytes = some lim`, or `level` is out of range (`1..19` for `zstd`, `0..9` for `xz`,
`1..9` for `gzip`). For `threads`, `none` is accepted for all codecs and `some t` with
`t ≤ 1` (where `0` auto-detects cores) is guaranteed for `zstd` and `xz`. Values above
`1` (this backend accepts up to `UInt32.size - 1` for `zstd` and `16384` for `xz`) and any
`some _` for `gzip` (rejected with `.error .invalidInput` by this backend) lie outside the
guaranteed cross-implementation range and may return `.error .invalidInput`.

Compression output headroom ceiling: for an input of `n` bytes, compression may return
`.error .outputTooLarge` only when `maxOutputBytes = some cap` and `cap < n + n / 128 + 1024`.
That ceiling strictly exceeds `ZSTD_compressBound(n)`, RFC 1952 64 KiB `gzip` stored-block
framing, RFC 8878 128 KiB `zstd` raw-block framing, and XZ 64 KiB uncompressed LZMA2 chunk framing
for every `n : Nat`.

Stream semantics per codec: concatenated members, streams, and frames are accepted. `gzip`
enforces RFC 1952 member header magic `1f 8b 08`, clear reserved flag bits (`flg &&& 0xE0 == 0`),
complete optional header fields leaving at least 10 remaining bytes for the minimum 2-byte DEFLATE
block and 8-byte trailer (at least 20 bytes total per member), and RFC 1951 DEFLATE block framing
across every concatenated member after exit `0` or `.outputTooLarge`. `gzip` rejects trailing zero
bytes (including zero bytes between concatenated members), standalone or concatenated legacy `.Z`,
old gzip `1f 9e 08`, pack (`1f 1e`), lzh (`1f a0`), and PKZIP inputs, and trailing garbage as
`.corruptData`. `xz` passes `--format=xz`, requires supported integrity-check
IDs in `{0x0, 0x1, 0x4, 0xa}`, accepts 4-byte-aligned zero stream padding between and after streams
per the XZ format, and rejects leading, misaligned, or non-zero trailing bytes as `.corruptData`.
`zstd` is invoked for decompression with `-d -c -q --no-progress` (default `2^27`-byte / 128 MiB
window limit), accepts RFC 8878 data frames whose declared decoding window size is at most `2^27`
bytes (128 MiB) and skippable frames, validates frame headers and block boundaries across every
concatenated frame after exit `0` or subprocess `.outputTooLarge` because `zstd -d` auto-detects
foreign formats, and rejects frames declaring a window larger than `2^27` bytes
(`Window_Descriptor > 0x88` when `Single_Segment_Flag = 0`, or decoded `Frame_Content_Size > 2^27`
when `Single_Segment_Flag = 1`) on both exit `0` and subprocess `.outputTooLarge`, as well as
trailing zero or non-zero bytes, as `.corruptData`.

Each call invokes `/usr/bin/<codec>` directly via `LeanSwe.Io.Process.run`, falling back to
`/bin/<codec>` only on `ProcessError.notFound`, with fixed argv arrays and clean environment
`#[("LC_ALL", "C")]` (no shell, no inherited codec environment variables, and no `environ`
inheritance precondition). When `timeoutMs = some ms`, a single monotonic deadline computed via
`LeanSwe.Io.Clock.nowMono` (saturating `ms` at `UInt64.size - 1`) governs the primary
`/usr/bin/<codec>` call, the `/bin/<codec>` fallback on `ProcessError.notFound` (returning
`.error .timedOut` immediately if expired, otherwise passing the remaining millisecond budget
rounded up so the fallback cannot time out before the caller's deadline while exceeding it by less
than 1 millisecond), and post-run framing validation (checked between 4,096-step chunks on both
`.ok (.exited 0)` and `.error .outputTooLarge` for `gzip` and `zstd`, and only on subprocess
`.error .outputTooLarge` for `xz`). When `timeoutMs = none`, the clock
is not consulted and the incremental framing validator runs to completion using its finite bound.

Error mapping: `notFound`, `permissionDenied`, `notDir`, `notExecutable`, and `symlinkLoop` map to
`.toolNotFound`; post-validation `ProcessError.invalidInput` (such as loader or stack `E2BIG` or
post-symlink `ENAMETOOLONG`), signal termination, and non-zero exit during compression map to
`.commandFailed`; during decompression, exit codes `126` and `127` and any non-zero exit whose
`stderr` contains ASCII case-insensitive `"cannot allocate memory"`, `"memory usage limit"`,
`"out of memory"`, `"not enough memory"`, `"memory_exhausted"`, or
`"failed creating i/o thread pool"` map to `.commandFailed`, while all
remaining non-zero exit codes outside `{126, 127}` without those diagnostic substrings (and
post-execution `gzip`, `xz`, or `zstd` framing rejections) map to `.corruptData`; `outputTooLarge`
(passing framing validation on decompression)
and `stdout.size > cap` map to `.outputTooLarge`; and `ProcessError.timedOut` (or monotonic
deadline expiry before the fallback call or during framing validation) maps uniformly to
`.timedOut` across all three codecs. For both compression and decompression, output capping passes
`cap + 4096` bytes to `LeanSwe.Io.Process.run` as combined `stdout + stderr` pipe slack and lifts
the subprocess pipe cap to `none` when `cap + 4096 >= UInt64.size` while still checking
`stdout.size <= cap`. On decompression `.outputTooLarge`, `gzip` and `zstd` return `.corruptData`
if outer framing fails (for example, a truncated stream or trailing garbage) and `.outputTooLarge`
when outer framing passes even if inner unchecked fields are corrupt (`gzip`: `FHCRC`, `CRC32`,
`ISIZE`, incomplete Huffman trees, and out-of-window LZ77 distances; `zstd`: `Block_Maximum_Size`,
compressed block payload, `Frame_Content_Size` decoded-length match, missing dictionary, and 4-byte
checksum), while for `xz` the incremental Lean framing scan runs only on subprocess
`ProcessError.outputTooLarge` (because exit `0` from `xz --format=xz` already rejects empty input,
foreign formats, unsupported integrity-check IDs, and leading, misaligned, or non-zero trailing
padding). On subprocess `ProcessError.outputTooLarge`, `xz` validates stream headers, block
headers, LZMA2 chunk framing, index records, footers, and 4-byte zero stream padding forward up to
the first complete LZMA2 chunk pushing cumulative uncompressed bytes past `cap` (returning
`.corruptData` when an unsupported integrity-check ID or outer framing error appears while
cumulative uncompressed bytes are at most `cap`, and `.outputTooLarge` once cumulative uncompressed
bytes in streams with valid supported headers and outer framing exceed `cap`); standalone block
check-sum, index CRC-32, and filter-property validation on completed blocks is delegated to `xz`.

Neither `compress`, `compressWith`, `decompress`, nor `decompressWith` modifies filesystem paths or
the caller's process environment, or leaves live or zombie child processes behind after return
(including on `.error .outputTooLarge` and `.error .timedOut`).

This package inherits the `LeanSwe.Io.Process` host contract: Linux `5.3+` with `SYS_pidfd_open`
is required when `timeoutMs = some _`, and fatal host errors throw `IO.Error`.
-/

namespace LeanSwe.Io.Compress

open LeanSwe.Io.Compress.Impl
open LeanSwe.Io.Process

private def startDeadline : Option Nat → BaseIO (Option Nat)
  | none => pure none
  | some ms => do
    let startNs ← LeanSwe.Io.Clock.nowMono
    pure (some (startNs + (min ms (UInt64.size - 1)) * 1_000_000))

private def runCodec (codec : Codec) (deadlineNs? initialTimeoutMs : Option Nat)
    (mkSpec : Option Nat → ByteArray → RunSpec) : IO (Except ProcessError RunResult) := do
  let (primary, fallback) := codecPaths codec
  match ← LeanSwe.Io.Process.run (mkSpec initialTimeoutMs primary) with
  | .error .notFound =>
    match deadlineNs? with
    | none => LeanSwe.Io.Process.run (mkSpec none fallback)
    | some deadlineNs =>
      let nowNs ← LeanSwe.Io.Clock.nowMono
      if nowNs ≥ deadlineNs then
        return .error .timedOut
      else
        let remMs := (deadlineNs - nowNs + 999_999) / 1_000_000
        LeanSwe.Io.Process.run (mkSpec (some remMs) fallback)
  | other => pure other

private def checkFramingWithDeadline (deadlineNs? maxOutputBytes : Option Nat) (codec : Codec)
    (input : ByteArray) : BaseIO (Except CompressError Bool) := do
  match initFraming maxOutputBytes codec input with
  | .done ok => return .ok ok
  | .more st =>
    let chunks := framingFuel codec input / framingChunkSize + 1
    let rec go : Nat → FramingState → BaseIO (Except CompressError Bool)
      | 0, _ => return .ok false
      | rem + 1, cur => do
        if let some deadlineNs := deadlineNs? then
          if (← LeanSwe.Io.Clock.nowMono) ≥ deadlineNs then
            return .error .timedOut
        match stepFraming framingChunkSize cur with
        | .done ok => return .ok ok
        | .more next => go rem next
    go chunks st

/-- Compress `input` with `codec` using explicit `opts`. -/
def compressWith (codec : Codec) (opts : CompressOptions) (input : ByteArray) :
    IO (Except CompressError ByteArray) := do
  if !validCompressOptions codec opts input.size then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  let res ← runCodec codec deadlineNs? opts.timeoutMs fun timeoutMs prog =>
    mkCompressSpec codec { opts with timeoutMs } input prog
  return classifyCompressResult opts.maxOutputBytes res

/-- Decompress `input` with `codec` using explicit `opts`. -/
def decompressWith (codec : Codec) (opts : DecompressOptions) (input : ByteArray) :
    IO (Except CompressError ByteArray) := do
  if !validDecompressOptions opts input.size then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  let res ← runCodec codec deadlineNs? opts.timeoutMs fun timeoutMs prog =>
    mkDecompressSpec codec { opts with timeoutMs } input prog
  match classifyDecompressResult codec opts.maxOutputBytes res with
  | .done out => return out
  | .checkFraming ifValid =>
    match ← checkFramingWithDeadline deadlineNs? opts.maxOutputBytes codec input with
    | .error e => return .error e
    | .ok true => return ifValid
    | .ok false => return .error .corruptData

/-- Compress `input` with `codec` using default `CompressOptions`. -/
def compress (codec : Codec) (input : ByteArray) : IO (Except CompressError ByteArray) :=
  compressWith codec {} input

/-- Decompress `input` with `codec` using default `DecompressOptions`. -/
def decompress (codec : Codec) (input : ByteArray) : IO (Except CompressError ByteArray) :=
  decompressWith codec {} input

end LeanSwe.Io.Compress
