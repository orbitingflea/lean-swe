import LeanSwe.Io.Fs.Interface
import LeanSwe.Io.Process.Interface
import LeanSwe.Io.ProcessSandbox.Impl
import LeanSwe.Io.ProcessSandbox.Types

/-!
One-shot isolated Linux command execution directly via `/usr/bin/bwrap` over `LeanSwe.Io.Fs` and
`LeanSwe.Io.Process`, with no shell and no inherited host environment variables.

Input validation runs before any host filesystem or subprocess call and rejects invalid
specifications with `.error .invalidInput` (leaving host state unchanged):
- `program` must be non-empty, shorter than `4096` bytes, and free of NUL bytes; if it begins with
  `'/'`, it must be a canonical absolute raw Linux byte path. Bare names (without `'/'`) resolve via
  `PATH` (note that glibc `execvp` searches `cwd` when `PATH` is empty, `""`), and relative names
  containing `'/'` (plus `"."` and `".."`) resolve relative to `cwd`. `program` is always passed
  after `"--"` so leading `'-'` bytes are never interpreted as wrapper options.
- Every element of `args` must be free of NUL bytes (empty elements are allowed).
- Every `(k, v)` pair in `env` must have a non-empty key free of NUL and `'='` (`0x3d`) bytes and a
  value free of NUL bytes.
- Every mount `hostPath`, mount `boxPath`, and `cwd = some p` must be a canonical absolute raw Linux
  byte path (non-empty, starting with `'/'`, shorter than `4096` bytes, no NUL byte, and either
  `"/"` or with no trailing `'/'`, no `"//"`, no `"."` or `".."` segment, and every segment `1` to
  `255` bytes). Non-canonical paths are rejected without rewriting.
- Mount `boxPath` values must be pairwise distinct and must not equal `"/"` or fall under the
  reserved top-level runtime prefixes `/usr`, `/bin`, `/sbin`, `/lib`, `/lib64`, `/etc`, `/dev`, or
  `/proc`.

Execution defaults and environment semantics:
- If no entry in `mounts` targets `"/tmp"`, an implicit writable ephemeral `scratch` `tmpfs` (mode
  `1777`) is added at `"/tmp"`. Effective mounts are applied in stable shallowest-first `boxPath`
  segment-depth order.
- For every effective mount whose deepest proper ancestor mount is a host-backed mount
  (`.readWrite` or `.readOnly`) two or more `boxPath` segments shallower, each strict intermediate
  directory between them is also bind-mounted onto itself matching the parent's access mode
  (deduplicated, in shallowest-first order; `.scratch` deepest ancestors are not pinned). These
  self-bind pins appear in `/proc/self/mountinfo`, reject direct renames, replacements, or removals
  of the pinned directories themselves (with `EBUSY` on writable paths, including overlapping
  `.readWrite` mounts, or `EROFS` on read-only paths) so the nested mount stays anchored to its
  parent dentry, and for `.readWrite` parents leave sibling entries writable while causing
  cross-mount renames or hard links across a pinned directory boundary to fail with `EXDEV`. The
  pinning parent mount's own source directory and its ancestors are not self-bound. If a
  `.readWrite` directory mount exposes an uncovered path strictly beneath its `hostPath` up through
  (inclusive of) that pinning parent's `hostPath`, renaming that exposed path can move the anchored
  subtree to a new canonical host path while keeping the nested mount anchored.
- `cwd` defaults to `"/tmp"` when `none`.
- `/usr/bin/bwrap` itself is executed with `cwd = some "/"` and an empty host environment
  (`env = some #[]`) in addition to `--clearenv`, so host environment variables never reach the
  wrapper or guest. `spec.env` is deduplicated last-write-wins preserving the last position of each
  key, `("PATH", "/usr/bin:/bin")` is appended when `"PATH"` is absent, and `bwrap --chdir` sets
  `PWD` to the logical effective `cwd` path (overwriting any caller-supplied `PWD`).
- Preset collection inspects each runtime entry via `LeanSwe.Io.Fs.lstat` (and `readLink` for
  symlinks) and skips any entry whose `lstat` or `readLink` fails. Top-level `/usr`, `/bin`,
  `/sbin`, `/lib`, and `/lib64` are mirrored as symlinks when symlinks or bound read-only when
  directories. Optional `/etc` entries `ld.so.cache`, `passwd`, `group`, `nsswitch.conf`,
  `localtime`, `os-release`, `alternatives`, `ssl/certs`, and `ssl/openssl.cnf` are mirrored as
  symlinks, files, or directories when present, with `/etc/ssl/certs` and `/etc/ssl/openssl.cnf`
  inspected directly via `lstat`. `/etc/resolv.conf` is omitted, so DNS lookup is unavailable even
  with `network = .open`, and `--share-net` exposes host loopback and abstract Unix sockets.
  `/etc/hosts` is omitted rather than synthesized or host-bound because `LeanSwe.Io.Process` does
  not pass extra file descriptors for `--ro-bind-data` and this package avoids creating host
  temporary files.
- Isolation flags always include `--proc /proc`, `--dev /dev`, `--remount-ro /`, `--unshare-all`,
  `--unshare-user`, `--disable-userns`, `--cap-drop ALL`, `--die-with-parent`, and `--new-session`
  (without `--as-pid-1`). Together with `--cap-drop ALL`, `--unshare-user` and `--disable-userns`
  prevent the guest from creating nested user or mount namespaces that could detach ancestor
  self-bind pins. The guest runs as PID `2` under
  `bwrap`'s built-in PID-1 monitor, which reaps descendants on exit and lets unhandled fatal signals
  such as `SIGTERM`, `SIGKILL`, and `SIGABRT` terminate the guest normally. `bwrap` encodes guest
  signal termination as exit status `128 + sig`; `SandboxOutcome.signaled` occurs only when `bwrap`
  itself is terminated by a signal in the host PID namespace. `--share-net` is added iff
  `network = .open`.

Host prechecks run after validation using component-wise `LeanSwe.Io.Fs.lstat` without following
symlinks:
- Every `.readOnly` and `.readWrite` mount `hostPath` must exist as a regular file or directory
  without symbolic links or non-directory intermediates. Special files (`EntryInfo.other`) are
  rejected with `.permissionDenied`.
- Every mount nested beneath an earlier host-backed mount must target an existing symlink-free
  regular file or directory inside that parent mount with matching directory-versus-non-directory
  kind (`.scratch` counts as a directory). This implementation maps a directory-versus-non-directory
  kind mismatch to `.error .notFound` and rejects `EntryInfo.other` with `.permissionDenied`,
  avoiding unexpected writes or mountpoint creation on host-backed parents.
- When the effective `cwd` falls under a host-backed mount, its relative segments are inspected via
  `LeanSwe.Io.Fs.lstat`; missing entries or non-directory targets map to `.notFound` and
  untraversable ancestors map to `.permissionDenied`. An untraversable final `cwd` directory itself
  passes the `lstat` precheck and fails inside `bwrap --chdir` (exiting non-zero). Traversal stops
  without error upon encountering a symbolic link because the target resolves relative to the
  sandbox root.
- During prechecks, `notFound` and `notDir` map to `.notFound`, `permissionDenied`, rejected
  symbolic links, and `EntryInfo.other` mount endpoints map to `.permissionDenied`, and remaining
  `FsError` values (such as joined nested subpaths reaching `4096` bytes) map to `.ioError`.

Limits, availability, and error mapping:
- `timeoutMs` (including `some 0`) and `maxOutputBytes` (including `some 0`) follow
  `LeanSwe.Io.Process.run` directly. Because `LeanSwe.Io.Process.ProcessError.timedOut` and
  `.outputTooLarge` carry no partial stream buffers, this implementation returns empty `stdout` and
  `stderr` for those outcomes. On `.timedOut` or `.outputTooLarge`, the outer `bwrap` process is
  killed and waited synchronously while `--die-with-parent` tears down the inner PID-1 monitor and
  guest PID namespace asynchronously because `LeanSwe.Io.Process` does not pass extra sync file
  descriptors.
- After host prechecks succeed and before spawning the guest, `run` executes the same availability
  probe as `isAvailable` (bounded at `5000` ms and `4096` output bytes, separate from
  `spec.timeoutMs`) and returns `.error .unavailable` without starting the guest if the probe fails.
- Launch failures (`notFound`, `permissionDenied`, `notDir`, `notExecutable`, `symlinkLoop`) apply
  to executing `/usr/bin/bwrap` itself and map to `.error .unavailable`. `ProcessError.invalidInput`
  (for example `E2BIG` or post-symlink `ENAMETOOLONG`) maps to `.error .ioError`. Once `bwrap`
  starts, exit codes (including non-zero status `1` when `program` is missing or non-executable or
  when an unmounted, scratch, or untraversable final `cwd` fails inside `bwrap`, with `bwrap` stderr
  counted toward `maxOutputBytes`) and wrapper signal numbers are returned verbatim without
  magic-code remapping.

Out of scope: Landlock, seccomp filters, cgroup resource limits, port forwarding, synthetic
`/etc/hosts`, DNS resolution via `/etc/resolv.conf`, same-host `/proc/<pid>/cmdline` visibility of
`--setenv` arguments, inherited non-`FD_CLOEXEC` file descriptors `>= 3`, pre-existing nested host
submounts under `.readOnly` bind mounts, inherited signal masks and `SIG_IGN` dispositions,
setuid-root `bwrap` installations, concurrent host filesystem or availability TOCTOU races, and
pre-existing hard-link aliases spanning mounted trees. Sandbox availability requires non-setuid
`bwrap` `0.8.0+` and headroom to create two nested user namespaces, because `--unshare-user` with
`--disable-userns` writes `user.max_user_namespaces = 1` in a new user namespace and enters a child
user namespace. When that support or headroom is absent, the availability probe fails, `isAvailable`
returns `false`, and `run` returns `.error .unavailable`. Because the availability probe sets a
`5000` ms timeout, both `isAvailable` and `run` (even when `spec.timeoutMs = none`) require Linux
`5.3+` (`pidfd_open`) support from `LeanSwe.Io.Process` and throw `IO.Error` on fatal host syscall
failures.
-/

namespace LeanSwe.Io.ProcessSandbox

open LeanSwe.Io.Fs (lstat readLink)
open LeanSwe.Io.ProcessSandbox.Impl

private def inspectPresetPath (allowFile : Bool) (path : ByteArray) : IO (List ByteArray) := do
  match ← lstat path with
  | .ok info@(.symlink _) =>
    return presetEntryFlags path info allowFile (← readLink path).toOption
  | .ok info => return presetEntryFlags path info allowFile none
  | .error _ => return []

private def collectPresetArgs : IO (List ByteArray) := do
  let roots ← osRootPaths.foldlM (init := ([] : List ByteArray)) fun acc p => do
    return acc ++ (← inspectPresetPath false p)
  etcEntryPaths.foldlM (init := roots) fun acc p => do
    return acc ++ (← inspectPresetPath true p)

private def probeWithPreset (presetArgs : List ByteArray) : IO Bool := do
  match ← LeanSwe.Io.Process.run (mkProbeRequest presetArgs) with
  | .ok res => return res.status == .exited 0
  | .error _ => return false

private def checkNoSymlinkLeaf (segs : List ByteArray) : IO (Except SandboxError Bool) := do
  match ← lstat (formatAbsSegs segs) with
  | .error e => return .error (mapFsPrecheckError e)
  | .ok (.dir _) => return .ok true
  | .ok (.file _ _) => return .ok false
  | .ok (.symlink _) | .ok (.other _) => return .error .permissionDenied

private def checkNoSymlinkPrefix (baseSegs : List ByteArray) :
    List ByteArray → IO (Except SandboxError Bool)
  | [] => checkNoSymlinkLeaf baseSegs
  | [last] => checkNoSymlinkLeaf (baseSegs ++ [last])
  | seg :: rest => do
    let nextBase := baseSegs ++ [seg]
    match ← lstat (formatAbsSegs nextBase) with
    | .error e => return .error (mapFsPrecheckError e)
    | .ok (.symlink _) => return .error .permissionDenied
    | .ok (.dir _) => checkNoSymlinkPrefix nextBase rest
    | .ok _ => return .error .notFound

private def checkMountPreconditions (sorted : List ValidMount) :
    List ValidMount → IO (Except SandboxError Unit)
  | [] => return .ok ()
  | m :: rest => do
    let srcRes ← match m.hostSegs? with
      | none => pure (.ok true)
      | some hpSegs => checkNoSymlinkPrefix [] hpSegs
    match srcRes with
    | .error e => return .error e
    | .ok srcIsDir =>
      match deepestProperAncestor sorted m.boxSegs with
      | some parent =>
        match parent.hostSegs? with
        | none => checkMountPreconditions sorted rest
        | some phpSegs =>
          let rel := m.boxSegs.drop parent.boxSegs.length
          match ← checkNoSymlinkPrefix phpSegs rel with
          | .error e => return .error e
          | .ok dstIsDir =>
            if dstIsDir != srcIsDir then return .error .notFound
            else checkMountPreconditions sorted rest
      | none => checkMountPreconditions sorted rest

private def checkDirLeafOrSymlink (segs : List ByteArray) : IO (Except SandboxError Unit) := do
  match ← lstat (formatAbsSegs segs) with
  | .error e => return .error (mapFsPrecheckError e)
  | .ok (.symlink _) | .ok (.dir _) => return .ok ()
  | .ok _ => return .error .notFound

private def checkDirPrefixStopAtSymlink (baseSegs : List ByteArray) :
    List ByteArray → IO (Except SandboxError Unit)
  | [] => checkDirLeafOrSymlink baseSegs
  | [last] => checkDirLeafOrSymlink (baseSegs ++ [last])
  | seg :: rest => do
    let nextBase := baseSegs ++ [seg]
    match ← lstat (formatAbsSegs nextBase) with
    | .error e => return .error (mapFsPrecheckError e)
    | .ok (.symlink _) => return .ok ()
    | .ok (.dir _) => checkDirPrefixStopAtSymlink nextBase rest
    | .ok _ => return .error .notFound

private def checkCwdPrecondition (sorted : List ValidMount) (cwdSegs : List ByteArray) :
    IO (Except SandboxError Unit) := do
  match deepestCoveringMount sorted cwdSegs with
  | some parent =>
    match parent.hostSegs? with
    | none => return .ok ()
    | some phpSegs =>
      checkDirPrefixStopAtSymlink phpSegs (cwdSegs.drop parent.boxSegs.length)
  | none => return .ok ()

/-- Return `true` iff `/usr/bin/bwrap` can execute a minimal probe cleanly with the read-only
OS and `/etc` runtime preset, `/proc`, `/dev`, and a scratch `/tmp`. -/
def isAvailable : IO Bool := do
  probeWithPreset (← collectPresetArgs)

/-- Validate `spec`, verify host mount preconditions, probe sandbox availability, and execute
`spec.program` inside an isolated `/usr/bin/bwrap` sandbox without a shell or inherited host
environment. -/
def run (spec : BoxSpec) : IO (Except SandboxError SandboxResult) := do
  let some valid := validateSpec spec | return .error .invalidInput
  match ← checkMountPreconditions valid.mounts valid.mounts with
  | .error e => return .error e
  | .ok () =>
    match ← checkCwdPrecondition valid.mounts valid.cwdSegs with
    | .error e => return .error e
    | .ok () =>
      let presetArgs ← collectPresetArgs
      if !(← probeWithPreset presetArgs) then
        return .error .unavailable
      match ← LeanSwe.Io.Process.run (mkBwrapRequest presetArgs valid) with
      | .error .notFound
      | .error .permissionDenied
      | .error .notDir
      | .error .notExecutable
      | .error .symlinkLoop => return .error .unavailable
      | .error .invalidInput => return .error .ioError
      | .error .timedOut =>
        return .ok { outcome := .timedOut, stdout := ByteArray.empty, stderr := ByteArray.empty }
      | .error .outputTooLarge =>
        return .ok { outcome := .outputTooLarge, stdout := ByteArray.empty, stderr := ByteArray.empty }
      | .ok raw => return .ok (classifyRunOutcome raw)

end LeanSwe.Io.ProcessSandbox
