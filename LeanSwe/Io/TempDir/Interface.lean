import LeanSwe.Io.EnvVars.Interface
import LeanSwe.Io.Fs.Types
import LeanSwe.Io.Random.Interface
import LeanSwe.Io.TempDir.Impl

/-!
Private temporary directory creation and symlink-safe recursive tree removal over canonical
absolute Linux byte paths.

`createTempDir` resolves the parent directory `root` from `root?`, falling back when `root?` is
`none` to `TMPDIR` (via `LeanSwe.Io.EnvVars.getEnv`), or `"/tmp"` when `TMPDIR` is unset or empty.
When `root?` is `none`, in-process code must not mutate POSIX `environ` during the run (matching
`LeanSwe.Io.EnvVars`; mutation breaks the constant-environment contract and concurrent mutation
risks unsynchronized data races). It validates before reading randomness or invoking `mkdir(2)` that
`root` is a canonical absolute path (shorter than `4096` bytes, no NUL byte, and either `"/"` or
free of trailing `'/'`, `"//"`, `"."`, `".."`, and segments longer than `255` bytes) and that
`dirPrefix` contains no `0x00` or `'/'` byte. It guarantees accepting valid prefixes up to `223`
bytes when `(if root == "/" then 0 else root.size) + 1 + dirPrefix.size + 32 < 4096`, and rejects
prefixes that leave fewer than `12` bytes of suffix room (`dirPrefix.size > 243` or
`(if root == "/" then 0 else root.size) + 1 + dirPrefix.size + 12 >= 4096`). This connector
enforces the `223`-byte and `32`-byte-room bounds directly, returning `.error .invalidInput` with
unchanged state on rejection. Each attempt draws `16` kernel random bytes from
`LeanSwe.Io.Random.randomBytes`, encodes them as `32` lowercase ASCII hex bytes (`0-9a-f`), and
invokes `mkdir(2)` atomically with mode `0o700`, producing mode
`(0o700 & ~umask) | (parentMode & 0o2000)` with no permissive window. Only `.error .alreadyExists`
is retried, up to `16` total attempts on `EEXIST`. Under a healthy kernel entropy pool (`16` random
bytes per attempt, up to `16` total attempts), collision exhaustion is an out-of-model entropy
failure that returns `.error .alreadyExists` only if all `16` attempts collide.

`removeTree` requires a canonical non-root absolute path (rejecting `"/"` and invalid paths with
`.error .invalidInput` and unchanged state). It opens the parent directory handle up front
(`open(2)` with `O_PATH | O_DIRECTORY | O_CLOEXEC`) so ancestor components resolve once under
standard POSIX semantics and symbolic links inside `path` traversed by its ancestors do not break
removal. Non-directory entries (regular files, symbolic links, and special files) are unlinked
directly via `unlinkat(2)`. Directories are removed iteratively using descriptor-relative calls
(`openat(2)` with `O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC`, `fstatat(2)` with
`AT_SYMLINK_NOFOLLOW`, and `unlinkat(2)`) without following symbolic links at `path` or any
descendant. Each directory first attempts `unlinkat(..., AT_REMOVEDIR)` before opening, so empty
unreadable directories are removed when parent deletion checks allow it and mount points fail
immediately without removing or descending into their contents. Concurrently open directory
descriptors are bounded regardless of tree depth by capping active `DIR` streams at `64` and
evicting older open streams if `openat(2)` hits `EMFILE` or `ENFILE` (temporarily dropping to zero
active streams if needed and reopening evicted ancestors with `O_NOFOLLOW` from the pinned parent
handle using at most two transient descriptors), so deep trees both below and above `4096` raw path
bytes do not fail with `EMFILE` when at least three free file descriptors remain available (subject
to host memory limits). Precondition: no concurrent mutation of the traversed filesystem tree by
other actors or threads. If a mapped filesystem error occurs mid-traversal, `removeTree` returns
`.error e` and entries removed earlier remain deleted. Unmapped kernel or host errors (including
`EMFILE` when even that constant minimum cannot be opened, persistent `ENFILE`, and `ENOMEM`),
`fdopendir(3)` failures, and post-`open` `readdir(3)` failures throw `IO.Error`, also leaving
earlier deletions removed.

`withTempDir` calls `createTempDir root? dirPrefix` and shares its no-in-process-`environ`-mutation
precondition when `root?` is `none`. On `.error e`, it returns `.error e` without calling `action`.
On `.ok dir`, it invokes `action dir` and performs best-effort cleanup via `removeTree dir`,
discarding any `FsError` or thrown `IO.Error` during cleanup, on both normal return (yielding
`.ok result`) and thrown `IO.Error` (rethrowing the error from `action`).

Both `createTempDir` and `removeTree` exclude out-of-scope filesystem behavior such as default POSIX
ACLs, SELinux or LSM policies, and read-only or non-POSIX filesystems.

Error mapping in both `leanswe_tempdir_mkdir` and `leanswe_tempdir_remove_tree` maps `ENOENT` to
`.notFound`, `EEXIST` to `.notEmpty` for `unlinkat(..., AT_REMOVEDIR)` and to `.alreadyExists` for
all other calls, `ENOTDIR` to `.notDir`, `EISDIR` to `.isDir`, `ENOTEMPTY` to `.notEmpty`, `EACCES`
and `EPERM` to `.permissionDenied`, `ELOOP` to `.symlinkLoop`, `EXDEV` to `.crossDevice`, `EBUSY` to
`.busy`, and `EINVAL` and `ENAMETOOLONG` to `.invalidInput`. All other kernel and host errors throw
`IO.Error`.
-/

namespace LeanSwe.Io.TempDir

open LeanSwe.Io.Fs

@[extern "leanswe_tempdir_mkdir"]
private opaque rawMkdir (path : @& ByteArray) : IO (Except FsError Unit)

@[extern "leanswe_tempdir_remove_tree"]
private opaque rawRemoveTree (path : @& ByteArray) : IO (Except FsError Unit)

private def createLoop (root dirPrefix : ByteArray) : Nat → IO (Except FsError ByteArray)
  | 0 => pure (.error .alreadyExists)
  | rem + 1 => do
    let nonce ← LeanSwe.Io.Random.randomBytes Impl.nonceBytes
    let candidate := Impl.joinPath root (dirPrefix ++ Impl.encodeHex nonce)
    match ← rawMkdir candidate with
    | .ok () => pure (.ok candidate)
    | .error .alreadyExists => createLoop root dirPrefix rem
    | .error e => pure (.error e)

/-- Atomically create a new `0o700` (masked by umask, preserving any inherited parent setgid bit)
temporary directory under `root?` (or `TMPDIR`, defaulting to `"/tmp"`) whose name begins with
`dirPrefix` followed by `32` lowercase hex bytes encoded from `16` kernel random bytes. -/
def createTempDir (root? : Option ByteArray := none) (dirPrefix : ByteArray := "tmp-".toUTF8) :
    IO (Except FsError ByteArray) := do
  let tmpDir? ← match root? with
    | some _ => pure none
    | none => LeanSwe.Io.EnvVars.getEnv Impl.tmpDirKey
  let root := Impl.resolveRoot root? tmpDir?
  if !Impl.validateAbsPath root || !Impl.validateDirPrefix dirPrefix ||
      !Impl.joinedPathOk root dirPrefix then
    return .error .invalidInput
  createLoop root dirPrefix Impl.maxCreateAttempts

/-- Remove the entry or directory tree rooted at non-root canonical absolute `path` without
following symbolic links at `path` or any descendant. -/
def removeTree (path : ByteArray) : IO (Except FsError Unit) :=
  if !Impl.validateMutAbsPath path then
    pure (.error .invalidInput)
  else
    rawRemoveTree path

/-- Run `action` with a newly created temporary directory and perform best-effort `removeTree`
cleanup on both normal return and thrown `IO.Error`. -/
def withTempDir {α : Type} (root? : Option ByteArray := none)
    (dirPrefix : ByteArray := "tmp-".toUTF8) (action : ByteArray → IO α) :
    IO (Except FsError α) := do
  match ← createTempDir root? dirPrefix with
  | .error e => pure (.error e)
  | .ok dir =>
    try
      .ok <$> action dir
    finally
      try discard (removeTree dir) catch _ => pure ()

end LeanSwe.Io.TempDir
