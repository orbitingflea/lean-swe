namespace LeanSwe.Pure.Tar

inductive EntryPayload where
  | regular (data : ByteArray)
  | directory
  | symlink (target : String)
  deriving Inhabited

instance : BEq EntryPayload where
  beq
    | .regular a, .regular b => a.data == b.data
    | .directory, .directory => true
    | .symlink a, .symlink b => a == b
    | _, _ => false

instance : Repr EntryPayload where
  reprPrec
    | .regular data, prec =>
      Repr.addAppParen
        ("LeanSwe.Pure.Tar.EntryPayload.regular (ByteArray.mk " ++ repr data.data ++ ")")
        prec
    | .directory, _ => "LeanSwe.Pure.Tar.EntryPayload.directory"
    | .symlink target, prec =>
      Repr.addAppParen ("LeanSwe.Pure.Tar.EntryPayload.symlink " ++ reprArg target) prec

structure TarEntry where
  path : String
  payload : EntryPayload
  mode : UInt16 := 0o644
  uid : Nat := 0
  gid : Nat := 0
  mtime : Nat := 0
  uname : String := ""
  gname : String := ""
  deriving Inhabited

instance : BEq TarEntry where
  beq a b :=
    a.path == b.path &&
    a.payload == b.payload &&
    a.mode == b.mode &&
    a.uid == b.uid &&
    a.gid == b.gid &&
    a.mtime == b.mtime &&
    a.uname == b.uname &&
    a.gname == b.gname

instance : Repr TarEntry where
  reprPrec e _ :=
    "{ path := " ++ repr e.path ++
    ", payload := " ++ repr e.payload ++
    ", mode := " ++ repr e.mode ++
    ", uid := " ++ repr e.uid ++
    ", gid := " ++ repr e.gid ++
    ", mtime := " ++ repr e.mtime ++
    ", uname := " ++ repr e.uname ++
    ", gname := " ++ repr e.gname ++ " }"

/-- Path and symlink-target validation policy used by `packWith`. -/
structure PackOptions where
  /-- Allow leading `/` on entry paths (other than bare `"/"`) and symlink targets. -/
  allowAbsolute : Bool := false
  /-- Allow `..` path segments in entry paths and symlink targets. -/
  allowParentTraversal : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Validation policy and decoding limits used by `unpackWith`. -/
structure UnpackOptions where
  /-- Allow leading `/` on entry paths (other than bare `"/"`) and symlink targets. -/
  allowAbsolute : Bool := false
  /-- Allow `..` path segments in entry paths and symlink targets. -/
  allowParentTraversal : Bool := false
  /--
  Maximum number of decoded entries accepted from one archive. Triggers right after validating
  header magic, version, and checksum.
  -/
  maxEntries : Nat := 100000
  /--
  Maximum cumulative byte length across regular-file payloads. Compares cumulative header-declared
  regular-file `size` before slicing payload bytes.
  -/
  maxTotalBytes : Nat := 268435456
  deriving BEq, DecidableEq, Repr, Inhabited

inductive TarError where
  /--
  Entry path is empty, bare `"/"`, ends with `/` (after stripping one trailing `/` from a directory
  path longer than 1 raw byte before path and UTF-8 validation during unpack), contains `//` or a
  `.` segment, starts with `/` while `allowAbsolute` is `false`, contains a `..` segment while
  `allowParentTraversal` is `false`, contains a NUL byte during pack, or has an empty USTAR `name`
  field (inspecting bytes up to the first `0x00` byte) during unpack.
  -/
  | invalidPath
  /--
  Symlink target is empty (inspecting bytes up to the first `0x00` byte during unpack), contains a
  NUL byte during pack, starts with `/` while `allowAbsolute` is `false`, or contains a `..`
  segment while `allowParentTraversal` is `false`.
  -/
  | invalidLinkTarget
  /--
  `uname` or `gname` contains a NUL byte during pack, `mode` is at least `0o10000`, or an octal
  header field (`chksum`, `mode`, `uid`, `gid`, `size`, or `mtime`) during unpack fails to match
  zero or more leading ASCII spaces (`0x20`), one or more ASCII octal digits (`'0'` through `'7'`),
  and zero or more trailing ASCII spaces (`0x20`) or NUL bytes (`0x00`).
  -/
  | invalidField
  /--
  During pack, `path` exceeds 100 UTF-8 bytes with no `/` split yielding a 1..155-byte prefix and
  1..100-byte name, symlink `target` exceeds 100 UTF-8 bytes, `uname` or `gname` exceeds 31 UTF-8
  bytes, `uid` or `gid` is at least `0o10000000`, or `mtime` or regular payload size is at least
  `0o100000000000`.
  -/
  | fieldTooLong
  /-- Archive length is smaller than 1024 bytes or is not a multiple of 512 bytes. -/
  | invalidArchiveSize
  /--
  Archive ends before two consecutive all-zero 512-byte trailer blocks, including a truncated
  regular-file payload block sequence or a single all-zero block at end of input.
  -/
  | missingTrailer
  /--
  Header `magic` is not `"ustar\0"`, header `version` is not `"00"`, a single all-zero 512-byte
  block is followed by a non-zero block, or a non-zero byte appears after the two all-zero trailer
  blocks.
  -/
  | invalidHeader
  /--
  Parsed header checksum differs from the unsigned sum of the 512 header bytes with zero-based byte
  offsets 148 through 155 inclusive counted as ASCII space (`0x20`).
  -/
  | checksumMismatch
  /-- Header `typeflag` byte is not `'0'`, `0x00`, `'2'`, or `'5'`. -/
  | unsupportedTypeFlag
  /-- Directory (`'5'`) or symlink (`'2'`) header declares a non-zero `size` field. -/
  | nonZeroSize
  /-- Padding bytes between the end of a regular-file payload and the next 512-byte boundary contain a non-zero byte. -/
  | nonZeroPadding
  /-- Decoded `path`, symlink `target`, `uname`, or `gname` bytes are not valid UTF-8. -/
  | invalidUtf8
  /--
  Archive holds more entries than `UnpackOptions.maxEntries`. Triggers right after validating
  header magic, version, and checksum.
  -/
  | tooManyEntries
  /--
  Cumulative header-declared regular-file `size` exceeds `UnpackOptions.maxTotalBytes`. Checked
  before slicing payload bytes.
  -/
  | tooManyBytes
  deriving BEq, DecidableEq, Hashable, Ord, Repr, Inhabited

end LeanSwe.Pure.Tar
