import LeanSwe.Io.EnvVars.Interface
import LeanSwe.Io.Fs.Interface
import LeanSwe.Io.Fs.Types
import LeanSwe.Io.Random.Interface
import LeanSwe.Io.TempDir.Impl

/-!
Private temporary directory creation and symlink-safe recursive tree removal over canonical
absolute Linux byte paths.

`createTempDir` resolves the parent directory `root` from `root?`, falling back when `root?` is
`none` to `TMPDIR` (via `LeanSwe.Io.EnvVars.getEnv`), or `"/tmp"` when `TMPDIR` is unset or empty.
When `root?` is `none`, in-process code must not mutate POSIX `environ` during the run (matching
`LeanSwe.Io.EnvVars`; mutation breaks the constant-environment model and concurrent mutation risks
unsynchronized data races). It validates before reading randomness or invoking `mkdir(2)` that
`root` is a canonical absolute path matching `LeanSwe.Io.Fs` (shorter than `4096` bytes, no NUL
byte, and either `"/"` or free of trailing `'/'`, `"//"`, `"."`, `".."`, and segments longer than
`255` bytes), that `dirPrefix` is at most `223` bytes with no `0x00` or `'/'` byte, and that the
joined candidate path `(if root == "/" then "" else root) ++ "/" ++ dirPrefix ++ hex32` is shorter
than `4096` bytes. Invalid inputs return `.error .invalidInput` with unchanged world state. Each
attempt draws `16` random bytes from `LeanSwe.Io.Random.randomBytes`, encodes them as `32`
lowercase ASCII hex bytes (`0-9a-f`), and invokes `mkdir(2)` atomically with mode `0o700`,
producing mode `(0o700 & ~umask) | (parentMode & 0o2000)` with no permissive window. Only
`.error .alreadyExists` is retried, up to `16` total attempts; exhausting all `16` attempts
returns `.error .alreadyExists`.

`removeTree` requires a canonical non-root absolute path (rejecting `"/"` and invalid paths with
`.error .invalidInput` and unchanged state) and removes the target without following symbolic links
at `path` or any descendant (ancestor components of `path` follow standard POSIX resolution as in
`LeanSwe.Io.Fs`). Non-directory entries (regular files, symbolic links, and special files) are
unlinked directly. Precondition: no concurrent mutation of the traversed filesystem tree by other
actors or threads. If any modeled operation fails mid-traversal (including a descendant whose
syntax-normalized raw joined path is `4096` bytes or longer, matching `LeanSwe.Io.Fs`, which yields
`.error .invalidInput`), `removeTree` returns `.error e` and entries removed earlier in the
traversal remain deleted. Unmapped kernel or host errors and post-`open` `listDir` failures throw
`IO.Error`, also leaving earlier deletions removed.

`withTempDir` calls `createTempDir root? dirPrefix` and shares its no-in-process-`environ`-mutation
precondition when `root?` is `none`. On `.error e`, it returns `.error e` without calling `action`.
On `.ok dir`, it invokes `action dir` and performs best-effort cleanup via `removeTree dir`,
discarding any `FsError` or thrown `IO.Error` during cleanup, on both normal return (yielding
`.ok result`) and thrown `IO.Error` (rethrowing the error from `action`).

Both `createTempDir` and `removeTree` inherit `LeanSwe.Io.Fs`'s out-of-scope filesystem caveats
(such as default POSIX ACLs, SELinux or LSM policies, and read-only or non-POSIX filesystems).

Error mapping matches `LeanSwe.Io.Fs`. In `createTempDir`, `leanswe_tempdir_mkdir` maps `EINVAL`
and `ENAMETOOLONG` to `.invalidInput`, `ENOENT` to `.notFound`, `EEXIST` to `.alreadyExists`,
`ENOTDIR` to `.notDir`, `EACCES` and `EPERM` to `.permissionDenied`, and `ELOOP` to
`.symlinkLoop`. In `removeTree`, `LeanSwe.Io.Fs` (`lstat`, `listDir`, `unlink`, and `rmdir`) maps
those errnos the same way except `EEXIST`, which maps to `.notEmpty` in `LeanSwe.Io.Fs.rmdir` (and
to `.alreadyExists` in the other `LeanSwe.Io.Fs` operations), and additionally maps `EISDIR` to
`.isDir`, `ENOTEMPTY` to `.notEmpty`, `EXDEV` to `.crossDevice`, and `EBUSY` (via `Fs.unlink` or
`Fs.rmdir`) to `.busy`. All other kernel and host errors throw `IO.Error`.
-/

namespace LeanSwe.Io.TempDir

open LeanSwe.Io.Fs

@[extern "leanswe_tempdir_mkdir"]
private opaque rawMkdir (path : @& ByteArray) : IO (Except FsError Unit)

private def createLoop (root dirPrefix : ByteArray) : Nat → IO (Except FsError ByteArray)
  | 0 => pure (.error .alreadyExists)
  | rem + 1 => do
    let nonce ← LeanSwe.Io.Random.randomBytes Impl.nonceBytes
    let candidate := Impl.joinPath root (dirPrefix ++ Impl.encodeHex nonce)
    match ← rawMkdir candidate with
    | .ok () => pure (.ok candidate)
    | .error .alreadyExists => createLoop root dirPrefix rem
    | .error e => pure (.error e)

private def removeDir : Nat → ByteArray → IO (Except FsError Unit)
  | 0, _ => pure (.error .invalidInput)
  | depth + 1, path => do
    match ← listDir path with
    | .error e => pure (.error e)
    | .ok names =>
      for name in names do
        let child := Impl.joinPath path name
        match ← lstat child with
        | .error e => return .error e
        | .ok (.dir _) =>
          match ← removeDir depth child with
          | .error e => return .error e
          | .ok () => pure ()
        | .ok _ =>
          match ← unlink child with
          | .error e => return .error e
          | .ok () => pure ()
      rmdir path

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
def removeTree (path : ByteArray) : IO (Except FsError Unit) := do
  if !Impl.validateMutAbsPath path then
    return .error .invalidInput
  match ← lstat path with
  | .error e => pure (.error e)
  | .ok (.dir _) => removeDir (Impl.maxTreeDepth path.size) path
  | .ok _ => unlink path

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
