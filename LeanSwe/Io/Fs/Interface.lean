import LeanSwe.Io.Fs.Types

/-!
Core Linux filesystem operations over canonical absolute raw byte paths.

Every path argument is validated before any syscall. A valid path is non-empty, starts with `'/'`,
is shorter than `4096` bytes, contains no NUL byte, and is either `"/"` or has no trailing `'/'`,
no `"//"`, no `"."` or `".."` segment, and every segment between `1` and `255` bytes. Mutating path
operations (`mkdir`, `unlink`, `rmdir`, and both arguments of `rename`) also reject `"/"`. Invalid
paths return `.error .invalidInput` with unchanged filesystem state.

Modeled outcomes return `Except FsError`. Fatal host, quota, mount, and link-limit errors
(`ENOMEM`, `ENOSPC`, `EDQUOT`, `EIO`, `EMFILE`, `ENFILE`, `EFAULT`, `EROFS`, `ETXTBSY`, `EFBIG`,
`EMLINK`, and all other unmapped errnos) throw `IO.Error`, as do post-`open` syscall failures in
`readFile`, `writeFile`, and `listDir`.

Out of scope: hard-linked non-directory entries (`st_nlink > 1`), aliased bind mounts, split Linux
capabilities and `fsuid != euid`, driver-specific character or block device `open` errors and side
effects, non-POSIX or case-folded filesystems, synthetic virtual filesystems, active swapfiles,
POSIX ACLs, SELinux or LSM policies, unmapped user-namespace IDs, immutable or append-only flags,
`RLIMIT_FSIZE`, mount flags (`nosuid`, `noexec`, `nodev`, `nosymfollow`, `ro`), advisory locks,
recursive tree operations, atomic temp-rename writes, and streaming file descriptors.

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

/-- Return the process working directory as raw absolute path bytes. -/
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

end LeanSwe.Io.Fs
