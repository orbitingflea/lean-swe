import LeanSwe.Pure.Tar.Types
import LeanSwe.Pure.Tar.Impl

namespace LeanSwe.Pure.Tar

/-- Encode `entries` in the supported POSIX.1-1988 USTAR subset using default `PackOptions`. -/
def pack (entries : Array TarEntry) : Except TarError ByteArray :=
  Impl.pack entries

/--
Encode `entries` in the supported POSIX.1-1988 USTAR subset under `opts` without PAX extensions or
silent truncation, emitting zero-padded 512-byte payload blocks and two all-zero 512-byte trailer
blocks. Paths over 100 UTF-8 bytes are split at the rightmost `/` yielding a 1..155-byte `prefix`
and a 1..100-byte `name`. `uname` and `gname` allow up to 31 UTF-8 bytes without a NUL byte so the
emitted 32-byte fields (zero-based byte offsets 265 through 296 and 297 through 328 inclusive)
always end with `0x00`.
-/
def packWith (opts : PackOptions) (entries : Array TarEntry) : Except TarError ByteArray :=
  Impl.packWith opts entries

/-- Decode an archive in the supported POSIX.1-1988 USTAR subset using default `UnpackOptions`. -/
def unpack (bytes : ByteArray) : Except TarError (Array TarEntry) :=
  Impl.unpack bytes

/--
Decode an archive in the supported POSIX.1-1988 USTAR subset under `opts`. Accepts `typeflag` `'0'`
or `0x00` for regular files, `'5'` for directories (stripping a single trailing `/` when the path
is longer than 1 raw byte before path and UTF-8 validation), and `'2'` for symlinks. Accepts
full-width octal fields without a trailing terminator, reads string fields up to the first `0x00`
byte (accepting full-width fields without a trailing `0x00`, including 32-byte `uname` and `gname`),
and ignores `devmajor`/`devminor` (zero-based byte offsets 329 through 344 inclusive) and
trailing header padding (offsets 500 through 511 inclusive). Stops at two consecutive all-zero
512-byte blocks once every remaining byte is verified to be `0x00`.
-/
def unpackWith (opts : UnpackOptions) (bytes : ByteArray) : Except TarError (Array TarEntry) :=
  Impl.unpackWith opts bytes

end LeanSwe.Pure.Tar
