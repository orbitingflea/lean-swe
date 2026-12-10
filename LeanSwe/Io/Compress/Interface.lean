import LeanSwe.Io.Compress.Impl
import LeanSwe.Io.Compress.Types
import LeanSwe.Io.Process.Interface

/-!
One-shot Linux stream compression and decompression over `LeanSwe.Io.Process` for `zstd`, `xz`,
and `gzip`.

Validation precedes subprocess invocation and returns `.error .invalidInput` without executing a
codec binary when `timeoutMs = some 0`, `maxOutputBytes = some 0`, `input.size > lim` for
`maxInputBytes = some lim`, `level` is out of range (`1..19` for `zstd`, `0..9` for `xz`, `1..9`
for `gzip`), or `threads` is out of range (`0..UInt32.size - 1` for `zstd`, `0..16384` for `xz`,
where `0` auto-detects cores, or any `some _` value for `gzip`).

Stream semantics per codec: concatenated members, streams, and frames are accepted. `gzip`
enforces RFC 1952 member header magic `1f 8b 08`, clear reserved flag bits (`flg &&& 0xE0 == 0`),
complete optional header fields leaving at least 10 remaining bytes for the minimum 2-byte DEFLATE
block and 8-byte trailer (at least 20 bytes total per member), and RFC 1951 DEFLATE block framing
across every concatenated member after exit `0` or `.outputTooLarge`. On `.timedOut`, `gzip` runs
that same leading RFC 1952 header check (`skipGzipHeader`) at offset `0`. `gzip` accepts trailing
all-zero EOF padding, and rejects standalone or concatenated legacy `.Z`, old gzip `1f 9e 08`,
pack (`1f 1e`), lzh (`1f a0`), and PKZIP inputs, non-zero bytes following zero padding, and
trailing garbage as `.corruptData`. `xz` passes `--format=xz`, accepts 4-byte-aligned zero stream
padding between and after streams per the XZ format, and rejects leading, misaligned, or non-zero
trailing bytes as `.corruptData`. `zstd` is invoked for decompression with `-d -c -q --no-progress`,
accepts RFC 8878 data and skippable frames, validates frame headers and block boundaries across
every concatenated frame after exit `0` or `.outputTooLarge` because `zstd -d` auto-detects foreign
formats, and rejects trailing zero or non-zero bytes as `.corruptData`. On `.timedOut`, `zstd`
accepts leading skippable frame magic with at least 8 bytes present, or leading data frame magic
with at least 9 bytes present, clear descriptor reserved bit (`fhd &&& 0x08 == 0`), and enough
bytes for the parsed frame header fields plus a 3-byte block header and optional 4-byte checksum.
Post-run `gzip` and `zstd` framing checks run in Lean after `LeanSwe.Io.Process.run` returns,
outside the subprocess `timeoutMs` timer.

Each call invokes `/usr/bin/<codec>` directly via `LeanSwe.Io.Process.run`, falling back to
`/bin/<codec>` only on `ProcessError.notFound` (starting a fresh `opts.timeoutMs` budget for the
fallback attempt), with fixed argv arrays and clean environment `#[("LC_ALL", "C")]` (no shell, no
inherited codec environment variables, and no `environ` inheritance precondition).

Error mapping: `notFound`, `permissionDenied`, `notDir`, `notExecutable`, and `symlinkLoop` map to
`.toolNotFound`; post-validation `ProcessError.invalidInput` (such as loader or stack `E2BIG` or
post-symlink `ENAMETOOLONG`), signal termination, and non-zero exit during compression map to
`.commandFailed`; non-zero exit during decompression and post-execution `gzip` or `zstd` framing
rejection (when the subprocess did not fail with `.toolNotFound` or `.commandFailed`) map to
`.corruptData`; `outputTooLarge` (passing framing validation on decompression) and `stdout.size >
cap` map to `.outputTooLarge`; and `timedOut` (passing the leading header check on decompression)
maps to `.timedOut`. For both compression and decompression, output capping passes `cap + 4096`
bytes to `LeanSwe.Io.Process.run` as combined `stdout + stderr` pipe slack, lifts the subprocess
pipe cap to `none` when `cap + 4096 >= UInt64.size` while still checking `stdout.size <= cap`, and
saturates `timeoutMs` at `UInt64.size - 1`. On decompression `.outputTooLarge`, `gzip` and `zstd`
return `.corruptData` if outer framing fails (for example, a truncated stream or trailing garbage)
and `.outputTooLarge` when outer framing passes even if inner unchecked fields are corrupt (`gzip`:
`FHCRC`, `CRC32`, `ISIZE`, incomplete Huffman trees, and out-of-window LZ77 distances; `zstd`:
`Block_Maximum_Size`, compressed block payload, `Frame_Content_Size`, missing dictionary, and
4-byte checksum), whereas `xz` returns `.outputTooLarge` whenever more than `cap + 4096` combined
bytes precede truncation, trailing-byte errors, or corruption.

This package inherits the `LeanSwe.Io.Process` host contract: Linux `5.3+` with `SYS_pidfd_open`
is required when `timeoutMs = some _`, and fatal host errors throw `IO.Error`.
-/

namespace LeanSwe.Io.Compress

open LeanSwe.Io.Compress.Impl
open LeanSwe.Io.Process

private def runCodec (codec : Codec) (mkSpec : ByteArray → RunSpec) :
    IO (Except ProcessError RunResult) := do
  let (primary, fallback) := codecPaths codec
  match ← LeanSwe.Io.Process.run (mkSpec primary) with
  | .error .notFound => LeanSwe.Io.Process.run (mkSpec fallback)
  | other => pure other

/-- Compress `input` with `codec` using explicit `opts`. -/
def compressWith (codec : Codec) (opts : CompressOptions) (input : ByteArray) :
    IO (Except CompressError ByteArray) := do
  if !validCompressOptions codec opts input.size then
    return .error .invalidInput
  let res ← runCodec codec (mkCompressSpec codec opts input)
  return classifyCompressResult opts.maxOutputBytes res

/-- Decompress `input` with `codec` using explicit `opts`. -/
def decompressWith (codec : Codec) (opts : DecompressOptions) (input : ByteArray) :
    IO (Except CompressError ByteArray) := do
  if !validDecompressOptions opts input.size then
    return .error .invalidInput
  let res ← runCodec codec (mkDecompressSpec codec opts input)
  return classifyDecompressResult codec opts.maxOutputBytes input res

/-- Compress `input` with `codec` using default `CompressOptions`. -/
def compress (codec : Codec) (input : ByteArray) : IO (Except CompressError ByteArray) :=
  compressWith codec {} input

/-- Decompress `input` with `codec` using default `DecompressOptions`. -/
def decompress (codec : Codec) (input : ByteArray) : IO (Except CompressError ByteArray) :=
  decompressWith codec {} input

end LeanSwe.Io.Compress
