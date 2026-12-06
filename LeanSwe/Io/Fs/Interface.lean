import LeanSwe.Io.Fs.Types

/-!
Core Linux filesystem operations over canonical absolute raw byte paths.

Every path argument is validated before any syscall. A valid path is non-empty, starts with `'/'`,
is shorter than `4096` bytes, contains no NUL byte, and is either `"/"` or has no trailing `'/'`,
no `"//"`, no `"."` or `".."` segment, and every segment between `1` and `255` bytes. Mutating path
operations (`mkdir`, `unlink`, `rmdir`, `symlink` on `linkPath`, and both arguments of `rename`)
also reject `"/"`. The `target` argument of `symlink` stores opaque raw bytes and must be `1` to
`4095` bytes long with no NUL byte; relative paths, trailing `'/'`, `"//"`, `"."`, `".."`, and
segments longer than `255` bytes are accepted. `chmod` requires `mode <= 0o7777` (higher bits
return `.error .invalidInput` with unchanged state before calling `chmod(2)`), accepts `"/"` as a
valid path subject to ownership or privilege, and follows symlinks including the final component.
Invalid paths or targets return `.error .invalidInput` with unchanged filesystem state. Path
resolution allows at most `40` total symbolic link expansions per path argument (`rename` enforces
this limit independently on `src` and `dst`); exceeding `40` expansions returns
`.error .symlinkLoop`. Permission checks follow effective UID, effective GID, supplementary groups,
and host `fs.protected_symlinks` (enforced on trailing symlink expansion, and permitted to deny
non-trailing or parent symlink expansion), `fs.protected_regular`, and `fs.protected_fifos` sysctls
(`writeFile` opens with `O_CREAT`, applying sticky-directory open restrictions to existing entries,
including non-FIFO special files in world-writable sticky directories even when
`fs.protected_fifos = 0`). When multiple modeled error conditions hold simultaneously on an
operation, any applicable `FsError` may be returned without a fixed check order.

Modeled outcomes return `Except FsError`. Fatal host, quota, mount, and link-limit errors
(`ENOMEM`, `ENOSPC`, `EDQUOT`, `EIO`, `EMFILE`, `ENFILE`, `EFAULT`, `EROFS`, `ETXTBSY`, `EFBIG`,
`EMLINK`, and all other unmapped errnos) throw `IO.Error`, as do post-`open` syscall failures in
`readFile`, `writeFile`, and `listDir`.

Out of scope: hard-linked non-directory entries (`st_nlink > 1`), aliased bind mounts, split Linux
capabilities and `fsuid != euid` or `fsgid != egid`, driver-specific character or block device
`open` errors and side effects, non-POSIX or case-folded filesystems, synthetic virtual filesystems,
filesystems with symlink target limits below `4095` bytes (such as XFS or `fscrypt` ext4), active
swapfiles, POSIX ACLs, SELinux or LSM policies, unmapped user-namespace IDs, immutable or
append-only flags, `RLIMIT_FSIZE`, mount flags (`nosuid`, `noexec`, `nodev`, `nosymfollow`, `ro`,
`grpid`, `bsdgroups`), advisory locks, working directories unreachable from the process root
(`chroot` or mount-namespace boundaries), overmounted working directories or ancestors, concurrent
external filesystem mutations during multi-syscall `>= 4096`-byte `cwd` walks, recursive tree
operations, atomic temp-rename writes, and streaming file descriptors.

Known side effects: `writeFile` opening a reader-held FIFO delivers EOF when rejected via `fstat`
and closed; `readFile` opening a writer-held FIFO triggers `EPIPE` or `SIGPIPE` on the writer's
next write when rejected and closed. A fatal `IO.Error` in `writeFile` after `open(O_TRUNC)` may
leave the file truncated or partially written.
-/

namespace LeanSwe.Io.Fs

@[extern "leanswe_fs_cwd"]
private opaque rawCwd : IO (Except FsError ByteArray)

@[extern "leanswe_fs_read_file"]
private opaque rawReadFile (path : @& ByteArray) : IO (Except FsError ByteArray)

@[extern "leanswe_fs_write_file"]
private opaque rawWriteFile (path : @& ByteArray) (data : @& ByteArray) : IO (Except FsError Unit)

@[extern "leanswe_fs_mkdir"]
private opaque rawMkdir (path : @& ByteArray) : IO (Except FsError Unit)

@[extern "leanswe_fs_unlink"]
private opaque rawUnlink (path : @& ByteArray) : IO (Except FsError Unit)

@[extern "leanswe_fs_rmdir"]
private opaque rawRmdir (path : @& ByteArray) : IO (Except FsError Unit)

@[extern "leanswe_fs_rename"]
private opaque rawRename (src : @& ByteArray) (dst : @& ByteArray) : IO (Except FsError Unit)

@[extern "leanswe_fs_list_dir"]
private opaque rawListDir (path : @& ByteArray) : IO (Except FsError (Array ByteArray))

@[extern "leanswe_fs_stat"]
private opaque rawStat (path : @& ByteArray) : IO (Except FsError EntryInfo)

@[extern "leanswe_fs_lstat"]
private opaque rawLstat (path : @& ByteArray) : IO (Except FsError EntryInfo)

@[extern "leanswe_fs_symlink"]
private opaque rawSymlink (target : @& ByteArray) (linkPath : @& ByteArray) :
    IO (Except FsError Unit)

@[extern "leanswe_fs_read_link"]
private opaque rawReadLink (path : @& ByteArray) : IO (Except FsError ByteArray)

@[extern "leanswe_fs_chmod"]
private opaque rawChmod (path : @& ByteArray) (mode : UInt32) : IO (Except FsError Unit)

/-- Return raw absolute path bytes of the process working directory, including paths `>= 4096`
bytes when retrievable. Returns `.error .notFound` if removed, `.error .permissionDenied` if
walking an unreadable or unsearchable ancestor or unsearchable working directory is denied, and
`.error .invalidInput` if a path of `4096` bytes or more fails with `ENAMETOOLONG`. -/
def cwd : IO (Except FsError ByteArray) := rawCwd

/-- Read the full contents of the regular file at canonical absolute `path`. -/
def readFile (path : ByteArray) : IO (Except FsError ByteArray) := rawReadFile path

/-- Create or truncate the regular file at canonical absolute `path` and write all `data`. -/
def writeFile (path : ByteArray) (data : ByteArray) : IO (Except FsError Unit) :=
  rawWriteFile path data

/-- Create a directory at non-root canonical absolute `path` with mode `0o777` masked by umask. -/
def mkdir (path : ByteArray) : IO (Except FsError Unit) := rawMkdir path

/-- Remove a non-directory entry at non-root canonical absolute `path`. -/
def unlink (path : ByteArray) : IO (Except FsError Unit) := rawUnlink path

/-- Remove an empty directory at non-root canonical absolute `path`. -/
def rmdir (path : ByteArray) : IO (Except FsError Unit) := rawRmdir path

/-- Rename non-root canonical absolute `src` to non-root canonical absolute `dst`. -/
def rename (src dst : ByteArray) : IO (Except FsError Unit) := rawRename src dst

/-- List immediate entry base names in directory `path`, excluding `.` and `..`. -/
def listDir (path : ByteArray) : IO (Except FsError (Array ByteArray)) := rawListDir path

/-- Return metadata for `path`, following symlinks including the final component. -/
def stat (path : ByteArray) : IO (Except FsError EntryInfo) := rawStat path

/-- Return metadata for `path`, without following a final symlink. -/
def lstat (path : ByteArray) : IO (Except FsError EntryInfo) := rawLstat path

/-- Create a symbolic link at non-root canonical absolute `linkPath` storing opaque `target`. -/
def symlink (target linkPath : ByteArray) : IO (Except FsError Unit) :=
  rawSymlink target linkPath

/-- Read the raw target bytes stored in the symbolic link at canonical absolute `path`. -/
def readLink (path : ByteArray) : IO (Except FsError ByteArray) :=
  rawReadLink path

/-- Set the 12-bit permission and special mode bits (`mode <= 0o7777`) of `path`, following symlinks. -/
def chmod (path : ByteArray) (mode : UInt32) : IO (Except FsError Unit) :=
  rawChmod path mode

end LeanSwe.Io.Fs
