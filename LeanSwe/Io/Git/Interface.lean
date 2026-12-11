import LeanSwe.Io.Clock.Interface
import LeanSwe.Io.EnvVars.Interface
import LeanSwe.Io.Git.Impl
import LeanSwe.Io.Git.Types
import LeanSwe.Io.Process.Interface

/-!
Local non-interactive Git repository operations executed directly via `/usr/bin/git` over
`LeanSwe.Io.Process` without a shell or `PATH` lookup.

All arguments and resource options are validated prior to reading the clock, inspecting `environ`,
or spawning `/usr/bin/git`, returning `.error .invalidInput` with unchanged repository state on
rejection. Absolute paths follow the canonical Linux byte-path contract of `LeanSwe.Io.Process`
(non-empty, starting with `'/'`, shorter than `4096` bytes, no NUL bytes, and either `"/"` or free
of trailing `'/'`, `"//"`, `"."`, `".."`, and segments longer than `255` bytes). Relative paths are
non-empty, NUL-free, slash-delimited paths without leading or trailing `'/'`, `"//"`, `"."`, or
`".."` segments. `CommitId` requires 40 or 64 lowercase ASCII hex digits. `RefName` enforces
single-branch `git-check-ref-format(1)` rules and rejects leading `'-'`, `"HEAD"`, and `"@"`.
Revisions require non-empty printable ASCII without whitespace, leading `'-'` or `'^'`, `':'`, or
`".."`. `CommitOptions` requires a non-empty NUL-free message and non-empty identities that contain
no NUL (`0x00`), `'\n'` (`0x0A`), `'<'`, `'>'`, or Unicode noncharacters (`U+FDD0`..`U+FDEF`, plus
`U+nFFFE` and `U+nFFFF` for planes `0x00`..`0x10`), and whose UTF-8 bytes neither start nor end with
a byte `≤ 0x20`, `'"'`, `'\''`, `','`, `':'`, `';'`, or `'\\'`. `committerName?` and
`committerEmail?` fall back independently to `authorName` and `authorEmail`. `WorktreeAddOptions`
requires a canonical path, forbids combining
`detach` with `newBranch?`, and requires at least one of `target?`, `newBranch?`, or `detach`.
`GitOptions` rejects `maxOutputBytes = some 0`; `maxOutputBytes` bounds exit-0 `stdout` of the
primary command with a `4096`-byte subprocess combined-pipe slack (saturated to `UInt64.size - 1`),
while internal helper calls (`rev-parse`, `symbolic-ref`, `--show-toplevel`, `cat-file -t`,
`diff --cached --quiet`, and `for-each-ref`) inside `diffNameStatus`, `showFile?`,
and `commit`, and all subprocesses of the `Unit`-returning mutating commands (`init`, `add`,
`createBranch`, `deleteBranch`, `switch`, `reset`, `worktreeAdd`, and `worktreeRemove`), run
without `maxOutputBytes` so they do not fail with `.outputTooLarge` on `Unit`-returning operations
or after mutating state. Direct calls to `repoRoot`, `commonDir`, `headState`, and `revParseCommit`
apply the caller's `opts.maxOutputBytes`. Explicit revisions passed to `createBranch`, `switch`,
and `worktreeAdd` (`newBranch?` and `detach` modes) resolve with the same precedence as
`revParseCommit`, ignoring shadowing full-OID branch names and honoring `refs/heads/` and `heads/`
prefixes. `timeoutMs = some 0` expires immediately
to `.error .timedOut` after validation passes.

Each subprocess requires Git >= 2.42 (`GIT_CONFIG_COUNT` from 2.31, `GIT_CONFIG_GLOBAL` from 2.32,
`worktree list --porcelain -z` from 2.36, and `worktree add -b` inferring `--orphan` on unborn
repositories from 2.42), runs with `cwd = "/"` (passing
`-C <repoPath>` on repository-scoped commands so missing or non-directory targets are distinguished
from a missing `/usr/bin/git` executable), and uses a sanitized environment built from
`LeanSwe.Io.EnvVars.listEnv`. All inherited `GIT_*`, `LC_*`, and `LANG` entries are stripped, and
`LC_ALL=C`, `GIT_TERMINAL_PROMPT=0`, `GIT_CONFIG_NOSYSTEM=1`, `GIT_CONFIG_GLOBAL=/dev/null`,
`GIT_ATTR_NOSYSTEM=1`, `GIT_NO_LAZY_FETCH=1`, `GIT_PAGER=cat`, `GIT_LITERAL_PATHSPECS=1`, and
`GIT_CONFIG_COUNT=7` (`GIT_CONFIG_KEY_0`..`GIT_CONFIG_KEY_6` and
`GIT_CONFIG_VALUE_0`..`GIT_CONFIG_VALUE_6` setting `safe.bareRepository=all`,
`core.quotePath=false`, `core.hooksPath=/dev/null`, `core.excludesFile=/dev/null`,
`core.attributesFile=/dev/null`, `core.fsmonitor=false`, and `commit.gpgsign=false`) are injected.
Multi-subprocess operations share a single monotonic deadline computed via `LeanSwe.Io.Clock.nowMono`,
except `withWorktree` (which gives `worktreeAdd` and cleanup `worktreeRemove` separate budgets) and
`worktreeAdd`'s rollback `worktreeRemove` when attaching `newBranch?` fails.
-/

namespace LeanSwe.Io.Git

open LeanSwe.Io.Git.Impl
open LeanSwe.Io.Process

private def uncappedOpts (opts : GitOptions) : GitOptions :=
  { opts with maxOutputBytes := none }

private def startDeadline : Option Nat → BaseIO (Option Nat)
  | none => pure none
  | some ms => do
    let startNs ← LeanSwe.Io.Clock.nowMono
    pure (some (startNs + (clampTimeoutMs ms).toNat * 1_000_000))

private def remainingTimeoutMs : Option Nat → BaseIO (Option (Option Nat))
  | none => pure (some none)
  | some deadlineNs => do
    let nowNs ← LeanSwe.Io.Clock.nowMono
    if nowNs ≥ deadlineNs then
      pure none
    else
      pure (some (some ((deadlineNs - nowNs + 999_999) / 1_000_000)))

private def runGit (args : Array ByteArray) (extraEnv : Array (ByteArray × ByteArray))
    (stdin : ByteArray) (opts : GitOptions) (deadlineNs? : Option Nat) :
    IO (Except GitError RunResult) := do
  let some remMs? ← remainingTimeoutMs deadlineNs?
    | return .error .timedOut
  let inherited ← LeanSwe.Io.EnvVars.listEnv
  let env := buildGitEnv inherited extraEnv
  let spec := mkGitSpec args env stdin opts.maxOutputBytes remMs?
  match ← LeanSwe.Io.Process.run spec with
  | .error e => return .error (mapProcessError e)
  | .ok res =>
    match res.status with
    | .exited 0 =>
      if stdoutWithinCap opts.maxOutputBytes res then
        return .ok res
      else
        return .error .outputTooLarge
    | _ => return .ok res

private def runRepo (repoPath : ByteArray) (subArgs : Array ByteArray)
    (extraEnv : Array (ByteArray × ByteArray)) (stdin : ByteArray) (opts : GitOptions)
    (deadlineNs? : Option Nat) : IO (Except GitError RunResult) :=
  runGit (repoArgs repoPath subArgs) extraEnv stdin opts deadlineNs?

private def expectUnit (res : RunResult) : Except GitError Unit :=
  match res.status with
  | .exited 0 => .ok ()
  | _ => .error (classifyGitFailure res)

private def isSilentExitOne (res : RunResult) : Bool :=
  res.status == .exited 1 && res.stdout.isEmpty && res.stderr.isEmpty

private def commitRevSpec (rev : String) : String :=
  s!"{rev}^" ++ "{commit}"

private def revParseCommitWithDeadline (repoPath : ByteArray) (rev : String) (opts : GitOptions)
    (deadlineNs? : Option Nat) : IO (Except GitError CommitId) := do
  let args := (#["rev-parse", "--verify", "--quiet", "--end-of-options", commitRevSpec rev]).map String.toUTF8
  match ← runRepo repoPath args #[] ByteArray.empty opts deadlineNs? with
  | .error e => return .error e
  | .ok res =>
    match res.status with
    | .exited 0 =>
      match parseCommitIdLine res.stdout with
      | some cid => return .ok cid
      | none => return .error .commandFailed
    | _ =>
      if res.status == .exited 1 && res.stdout.isEmpty && isOnlyPrelude res.stderr then
        return .error .notFound
      else
        return .error (classifyGitFailure res)

private def resolveHeadRefWithDeadline (repoPath : ByteArray) (opts : GitOptions)
    (deadlineNs? : Option Nat) : IO (Except GitError (Option CommitId)) := do
  let args := (#["show-ref", "--verify", "--hash", "--", "HEAD"]).map String.toUTF8
  match ← runRepo repoPath args #[] ByteArray.empty opts deadlineNs? with
  | .error e => return .error e
  | .ok res =>
    match res.status with
    | .exited 0 =>
      match parseCommitIdLine res.stdout with
      | some cid => return .ok (some cid)
      | none => return .error .commandFailed
    | _ =>
      if isMissingHeadRef res then
        return .ok none
      else
        return .error (classifyGitFailure res)

/-- Initialize a new Git repository (or bare repository when `bare = true`) at canonical `path`. -/
def init (path : ByteArray) (bare : Bool := false) (initialBranch? : Option RefName := none)
    (opts : GitOptions := {}) : IO (Except GitError Unit) := do
  if !validAbsPath path || !initialBranch?.all validRefName || !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  match ← runGit (initArgs path bare initialBranch?) #[] ByteArray.empty (uncappedOpts opts) deadlineNs? with
  | .error e => return .error e
  | .ok res => return expectUnit res

/-- Return `true` when canonical `repoPath` lies inside a Git repository or bare repository, and `false` if absent, non-directory, or outside a repository. -/
def isRepo (repoPath : ByteArray) (opts : GitOptions := {}) : IO (Except GitError Bool) := do
  if !validAbsPath repoPath || !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  let args := (#["rev-parse", "--git-dir"]).map String.toUTF8
  match ← runRepo repoPath args #[] ByteArray.empty opts deadlineNs? with
  | .error e => return .error e
  | .ok res =>
    match res.status with
    | .exited 0 => return .ok true
    | _ =>
      if isNotRepoOrMissing res then
        return .ok false
      else
        return .error (classifyGitFailure res)

private def repoRootWithDeadline (repoPath : ByteArray) (opts : GitOptions)
    (deadlineNs? : Option Nat) : IO (Except GitError ByteArray) := do
  let args := (#["rev-parse", "--path-format=absolute", "--show-toplevel"]).map String.toUTF8
  match ← runRepo repoPath args #[] ByteArray.empty opts deadlineNs? with
  | .error e => return .error e
  | .ok res =>
    match res.status with
    | .exited 0 =>
      match parseAbsPathLine res.stdout with
      | some path => return .ok path
      | none => return .error .commandFailed
    | _ => return .error (classifyGitFailure res)

/-- Return the canonical absolute working-tree root directory containing `repoPath`, failing with `.notARepo` for bare repositories and `.git` directories. -/
def repoRoot (repoPath : ByteArray) (opts : GitOptions := {}) : IO (Except GitError ByteArray) := do
  if !validAbsPath repoPath || !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  repoRootWithDeadline repoPath opts deadlineNs?

/-- Return the canonical absolute shared Git common directory for `repoPath`. -/
def commonDir (repoPath : ByteArray) (opts : GitOptions := {}) :
    IO (Except GitError ByteArray) := do
  if !validAbsPath repoPath || !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  let args := (#["rev-parse", "--path-format=absolute", "--git-common-dir"]).map String.toUTF8
  match ← runRepo repoPath args #[] ByteArray.empty opts deadlineNs? with
  | .error e => return .error e
  | .ok res =>
    match res.status with
    | .exited 0 =>
      match parseAbsPathLine res.stdout with
      | some path => return .ok path
      | none => return .error .commandFailed
    | _ => return .error (classifyGitFailure res)

private def headStateWithDeadline (repoPath : ByteArray) (opts : GitOptions)
    (deadlineNs? : Option Nat) : IO (Except GitError HeadState) := do
  let symArgs := (#["symbolic-ref", "--quiet", "HEAD"]).map String.toUTF8
  match ← runRepo repoPath symArgs #[] ByteArray.empty opts deadlineNs? with
  | .error e => return .error e
  | .ok res =>
    match res.status with
    | .exited 0 =>
      let some branch := parseHeadsRefLine res.stdout
        | return .error .commandFailed
      match ← revParseCommitWithDeadline repoPath "HEAD" opts deadlineNs? with
      | .ok cid => return .ok (.attached branch (some cid))
      | .error .notFound => return .ok (.attached branch none)
      | .error e => return .error e
    | _ =>
      if isSilentExitOne res then
        match ← revParseCommitWithDeadline repoPath "HEAD" opts deadlineNs? with
        | .ok cid => return .ok (.detached cid)
        | .error e => return .error e
      else
        return .error (classifyGitFailure res)

/-- Inspect whether `HEAD` at `repoPath` is attached to a branch (born or unborn) or detached at a commit. -/
def headState (repoPath : ByteArray) (opts : GitOptions := {}) :
    IO (Except GitError HeadState) := do
  if !validAbsPath repoPath || !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  headStateWithDeadline repoPath opts deadlineNs?

/-- Resolve revision expression `rev` in `repoPath` to a full commit ID. -/
def revParseCommit (repoPath : ByteArray) (rev : String) (opts : GitOptions := {}) :
    IO (Except GitError CommitId) := do
  if !validAbsPath repoPath || !validRev rev || !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  revParseCommitWithDeadline repoPath rev opts deadlineNs?

/-- Return `true` when commit `ancestor` is an ancestor of (or equal to) `descendant` in `repoPath`. -/
def isAncestor (repoPath : ByteArray) (ancestor descendant : CommitId)
    (opts : GitOptions := {}) : IO (Except GitError Bool) := do
  if !validAbsPath repoPath || !validCommitId ancestor || !validCommitId descendant ||
      !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  let args := (#["merge-base", "--is-ancestor", ancestor.hex, descendant.hex]).map String.toUTF8
  match ← runRepo repoPath args #[] ByteArray.empty opts deadlineNs? with
  | .error e => return .error e
  | .ok res =>
    match res.status with
    | .exited 0 => return .ok true
    | .exited 1 =>
      if res.stderr.isEmpty then
        return .ok false
      else
        return .error (classifyGitFailure res)
    | _ => return .error (classifyGitFailure res)

/-- Return a lowest common ancestor commit of `a` and `b`, or `none` when their histories are disjoint. -/
def mergeBase? (repoPath : ByteArray) (a b : CommitId) (opts : GitOptions := {}) :
    IO (Except GitError (Option CommitId)) := do
  if !validAbsPath repoPath || !validCommitId a || !validCommitId b || !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  let args := (#["merge-base", a.hex, b.hex]).map String.toUTF8
  match ← runRepo repoPath args #[] ByteArray.empty opts deadlineNs? with
  | .error e => return .error e
  | .ok res =>
    match res.status with
    | .exited 0 =>
      match parseCommitIdLine res.stdout with
      | some cid => return .ok (some cid)
      | none => return .error .commandFailed
    | _ =>
      if isSilentExitOne res then
        return .ok none
      else
        return .error (classifyGitFailure res)

/-- Return porcelain index and working-tree status entries for `repoPath` with renames disabled and untracked files expanded. -/
def status (repoPath : ByteArray) (opts : GitOptions := {}) :
    IO (Except GitError (Array StatusEntry)) := do
  if !validAbsPath repoPath || !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  let args := (#["status", "--porcelain=v1", "-z", "--no-renames", "-uall"]).map String.toUTF8
  match ← runRepo repoPath args #[] ByteArray.empty opts deadlineNs? with
  | .error e => return .error e
  | .ok res =>
    match res.status with
    | .exited 0 =>
      match parsePorcelainStatusZ res.stdout with
      | some entries => return .ok entries
      | none => return .error .commandFailed
    | _ => return .error (classifyGitFailure res)

/-- Return name-status diff entries from pre-resolved commit `revA` to pre-resolved commit `revB?` (or the working tree when `none`), scoped literally to repository-root-relative `paths` when non-empty. -/
def diffNameStatus (repoPath : ByteArray) (revA : String) (revB? : Option String := none)
    (paths : Array ByteArray := #[]) (opts : GitOptions := {}) :
    IO (Except GitError (Array DiffEntry)) := do
  if !validAbsPath repoPath || !validRev revA || !revB?.all validRev ||
      !paths.all validRelPath || !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  let helperOpts := uncappedOpts opts
  let (targetDir, cidA, cidBHex?) ← match revB? with
    | none =>
      let root ← match ← repoRootWithDeadline repoPath helperOpts deadlineNs? with
        | .error e => return .error e
        | .ok r => pure r
      let cA ← match ← revParseCommitWithDeadline root revA helperOpts deadlineNs? with
        | .error e => return .error e
        | .ok c => pure c
      pure (root, cA, none)
    | some revB =>
      let cA ← match ← revParseCommitWithDeadline repoPath revA helperOpts deadlineNs? with
        | .error e => return .error e
        | .ok c => pure c
      let cB ← match ← revParseCommitWithDeadline repoPath revB helperOpts deadlineNs? with
        | .error e => return .error e
        | .ok c => pure c
      let dir ← if paths.isEmpty then
          pure repoPath
        else match ← repoRootWithDeadline repoPath helperOpts deadlineNs? with
          | .ok r => pure r
          | .error .notARepo => pure repoPath
          | .error e => return .error e
      pure (dir, cA, some cB.hex)
  match ← runRepo targetDir (diffArgs cidA.hex cidBHex? paths) #[] ByteArray.empty opts deadlineNs? with
  | .error e => return .error e
  | .ok res =>
    match res.status with
    | .exited 0 =>
      match parseDiffNameStatusZ res.stdout with
      | some entries => return .ok entries
      | none => return .error .commandFailed
    | _ => return .error (classifyGitFailure res)

/-- Read raw blob bytes at repository-relative `relPath` in commit `rev`, returning `none` when `relPath` is absent or not a blob. -/
def showFile? (repoPath : ByteArray) (rev : String) (relPath : ByteArray)
    (opts : GitOptions := {}) : IO (Except GitError (Option ByteArray)) := do
  if !validAbsPath repoPath || !validRev rev || !validRelPath relPath || !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  let helperOpts := uncappedOpts opts
  let cid ← match ← revParseCommitWithDeadline repoPath rev helperOpts deadlineNs? with
    | .error e => return .error e
    | .ok c => pure c
  let objSpec := cid.hex.toUTF8 ++ ":".toUTF8 ++ relPath
  let typeArgs := #["cat-file".toUTF8, "-t".toUTF8, objSpec]
  match ← runRepo repoPath typeArgs #[] ByteArray.empty helperOpts deadlineNs? with
  | .error e => return .error e
  | .ok res =>
    match res.status with
    | .exited 0 =>
      if stripTrailingLf res.stdout != "blob".toUTF8 then
        return .ok none
      let blobArgs := #["cat-file".toUTF8, "blob".toUTF8, objSpec]
      match ← runRepo repoPath blobArgs #[] ByteArray.empty opts deadlineNs? with
      | .error e => return .error e
      | .ok blobRes =>
        match blobRes.status with
        | .exited 0 => return .ok (some blobRes.stdout)
        | _ => return .error (classifyGitFailure blobRes)
    | _ =>
      if isMissingTreePath res then
        return .ok none
      else
        return .error (classifyGitFailure res)

/-- Stage repository-root-relative `paths` when `all = false`, or all tracked and untracked changes across the worktree when `all = true` with empty `paths`. Combining `all = true` with non-empty `paths` (or `all = false` with empty `paths`) returns `.error .invalidInput`. -/
def add (repoPath : ByteArray) (paths : Array ByteArray := #[]) (all : Bool := false)
    (opts : GitOptions := {}) : IO (Except GitError Unit) := do
  if !validAbsPath repoPath || paths.isEmpty != all || !paths.all validRelPath ||
      !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  let helperOpts := uncappedOpts opts
  let targetDir ← if paths.isEmpty then
      pure repoPath
    else match ← repoRootWithDeadline repoPath helperOpts deadlineNs? with
      | .ok r => pure r
      | .error e => return .error e
  match ← runRepo targetDir (addArgs paths all) #[] ByteArray.empty helperOpts deadlineNs? with
  | .error e => return .error e
  | .ok res => return expectUnit res

private def hasBranchCollisionWithDeadline (repoPath : ByteArray) (branch : RefName)
    (opts : GitOptions) (deadlineNs? : Option Nat) (includeExact : Bool := false) :
    IO (Except GitError Bool) := do
  let args := (#["for-each-ref", "--format=%(refname)", "refs/heads"]).map String.toUTF8
  match ← runRepo repoPath args #[] ByteArray.empty opts deadlineNs? with
  | .error e => return .error e
  | .ok res =>
    match res.status with
    | .exited 0 => return .ok (hasBranchPrefixCollision res.stdout branch includeExact)
    | _ => return .error (classifyGitFailure res)

private def checkUnbornHeadCollisionWithDeadline (repoPath : ByteArray) (opts : GitOptions)
    (deadlineNs? : Option Nat) (skipIfEmptyIndex : Bool := false) :
    IO (Except GitError Unit) := do
  match ← headStateWithDeadline repoPath opts deadlineNs? with
  | .ok (.attached br none) =>
    if skipIfEmptyIndex then
      let stagedArgs :=
        (#["diff", "--cached", "--quiet", "--no-ext-diff", "--no-textconv"]).map String.toUTF8
      match ← runRepo repoPath stagedArgs #[] ByteArray.empty opts deadlineNs? with
      | .error e => return .error e
      | .ok res =>
        match res.status with
        | .exited 0 => return .ok ()
        | .exited 1 =>
          if !res.stderr.isEmpty then
            return .error (classifyGitFailure res)
        | _ => return .error (classifyGitFailure res)
    match ← hasBranchCollisionWithDeadline repoPath br opts deadlineNs? with
    | .ok true => return .error .alreadyExists
    | .ok false => return .ok ()
    | .error e => return .error e
  | .ok _ => return .ok ()
  | .error e => return .error e

/-- Create a commit with verbatim message and explicit author and committer environment bindings, returning the new commit ID. `committerName?` and `committerEmail?` fall back independently to `authorName` and `authorEmail`. When `HEAD` is an unborn branch colliding with an existing local branch prefix (and either `allowEmpty = true` or changes are staged), fails with `.error .alreadyExists` before invoking `git commit` so no unreachable objects are written. -/
def commit (repoPath : ByteArray) (commitOpts : CommitOptions) (opts : GitOptions := {}) :
    IO (Except GitError CommitId) := do
  if !validAbsPath repoPath || !validCommitOptions commitOpts || !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  let helperOpts := uncappedOpts opts
  let root ← match ← repoRootWithDeadline repoPath helperOpts deadlineNs? with
    | .error e => return .error e
    | .ok r => pure r
  if let .error e ← checkUnbornHeadCollisionWithDeadline root helperOpts deadlineNs?
      (!commitOpts.allowEmpty) then
    return .error e
  let extra := commitEnv commitOpts
  let stdin := commitOpts.message.toUTF8
  match ← runRepo repoPath (commitArgs commitOpts.allowEmpty) extra stdin opts deadlineNs? with
  | .error e => return .error e
  | .ok res =>
    match res.status with
    | .exited 0 => revParseCommitWithDeadline repoPath "HEAD" helperOpts deadlineNs?
    | _ => return .error (classifyGitFailure res)

/-- Create local branch `branch` at pre-resolved `startPoint?` (or `HEAD`), overwriting an unchecked-out branch when `force = true`. -/
def createBranch (repoPath : ByteArray) (branch : RefName) (startPoint? : Option String := none)
    (force : Bool := false) (opts : GitOptions := {}) : IO (Except GitError Unit) := do
  if !validAbsPath repoPath || !validRefName branch || !startPoint?.all validRev ||
      !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  let helperOpts := uncappedOpts opts
  let resolvedStart ← match startPoint? with
    | none =>
      match ← resolveHeadRefWithDeadline repoPath helperOpts deadlineNs? with
      | .error e => return .error e
      | .ok (some cid) => pure (commitRevSpec cid.hex)
      | .ok none => return .error .notFound
    | some sp =>
      match ← revParseCommitWithDeadline repoPath sp helperOpts deadlineNs? with
      | .error e => return .error e
      | .ok cid => pure (commitRevSpec cid.hex)
  let args := createBranchArgs branch (some resolvedStart) force
  match ← runRepo repoPath args #[] ByteArray.empty helperOpts deadlineNs? with
  | .error e => return .error e
  | .ok res => return expectUnit res

/-- Delete local branch `branch`. Unless `force = true`, Git requires the branch to be fully merged into `HEAD` (or into its repo-configured upstream when set), returning `.error .dirtyWorktree` otherwise. -/
def deleteBranch (repoPath : ByteArray) (branch : RefName) (force : Bool := false)
    (opts : GitOptions := {}) : IO (Except GitError Unit) := do
  if !validAbsPath repoPath || !validRefName branch || !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  let args := deleteBranchArgs branch force
  match ← runRepo repoPath args #[] ByteArray.empty (uncappedOpts opts) deadlineNs? with
  | .error e => return .error e
  | .ok res => return expectUnit res

/-- Switch the working tree at `repoPath` to an existing branch, newly created/reset branch (with explicit `startPoint?`, or born `HEAD` when omitted, pre-resolved to a peeled commit spec), or detached pre-resolved revision. Creating a branch from an explicit start point fails with `.error .alreadyExists` before invoking Git when it collides with an existing local branch prefix so the index and working tree remain unchanged. -/
def switch (repoPath : ByteArray) (target : SwitchTarget) (force : Bool := false)
    (opts : GitOptions := {}) : IO (Except GitError Unit) := do
  if !validAbsPath repoPath || !validSwitchTarget target || !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  let helperOpts := uncappedOpts opts
  let (resolvedTarget, effectiveForce) ← match target with
    | .create br (some sp) resetBranch =>
      if let .error e ← repoRootWithDeadline repoPath helperOpts deadlineNs? then
        return .error e
      match ← hasBranchCollisionWithDeadline repoPath br helperOpts deadlineNs? with
      | .error e => return .error e
      | .ok true => return .error .alreadyExists
      | .ok false => pure ()
      match ← revParseCommitWithDeadline repoPath sp helperOpts deadlineNs? with
      | .error e => return .error e
      | .ok cid => pure (.create br (some (commitRevSpec cid.hex)) resetBranch, force)
    | .create br none resetBranch =>
      if let .error e ← repoRootWithDeadline repoPath helperOpts deadlineNs? then
        return .error e
      match ← resolveHeadRefWithDeadline repoPath helperOpts deadlineNs? with
      | .error e => return .error e
      -- Omit --force when starting from born HEAD so Git preserves local modifications.
      | .ok (some cid) => pure (.create br (some (commitRevSpec cid.hex)) resetBranch, false)
      | .ok none => pure (target, force)
    | .detach rev =>
      if let .error e ← repoRootWithDeadline repoPath helperOpts deadlineNs? then
        return .error e
      match ← revParseCommitWithDeadline repoPath rev helperOpts deadlineNs? with
      | .error e => return .error e
      | .ok cid => pure (.detach (commitRevSpec cid.hex), force)
    | .branch _ => pure (target, force)
  let args := switchArgs resolvedTarget effectiveForce
  match ← runRepo repoPath args #[] ByteArray.empty helperOpts deadlineNs? with
  | .error e => return .error e
  | .ok res => return expectUnit res

/-- Reset `HEAD` (and index/working tree according to `mode`) at `repoPath` to commit revision `rev`. When `HEAD` is an unborn branch colliding with an existing local branch prefix and `mode` is valid for the repository layout, fails with `.error .alreadyExists` before invoking `git reset` so the index and working tree remain unchanged. -/
def reset (repoPath : ByteArray) (mode : ResetMode) (rev : String) (opts : GitOptions := {}) :
    IO (Except GitError Unit) := do
  if !validAbsPath repoPath || !validRev rev || !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  let helperOpts := uncappedOpts opts
  let cid ← match ← revParseCommitWithDeadline repoPath rev helperOpts deadlineNs? with
    | .error e => return .error e
    | .ok c => pure c
  let canReset ← match mode with
    | .soft => pure true
    | .mixed =>
      match ← runRepo repoPath ((#["rev-parse", "--is-bare-repository"]).map String.toUTF8)
          #[] ByteArray.empty helperOpts deadlineNs? with
      | .error e => return .error e
      | .ok res =>
        match res.status with
        | .exited 0 => pure (stripTrailingLf res.stdout == "false".toUTF8)
        | _ => return .error (classifyGitFailure res)
    | .hard =>
      match ← repoRootWithDeadline repoPath helperOpts deadlineNs? with
      | .ok _ => pure true
      | .error .notARepo => pure false
      | .error e => return .error e
  if canReset then
    if let .error e ← checkUnbornHeadCollisionWithDeadline repoPath helperOpts deadlineNs? then
      return .error e
  match ← runRepo repoPath (resetArgs mode cid) #[] ByteArray.empty helperOpts deadlineNs? with
  | .error e => return .error e
  | .ok res => return expectUnit res

private def listWorktreesWithDeadline (repoPath : ByteArray) (opts : GitOptions)
    (deadlineNs? : Option Nat) : IO (Except GitError (Array WorktreeInfo)) := do
  let args := (#["worktree", "list", "--porcelain", "-z"]).map String.toUTF8
  match ← runRepo repoPath args #[] ByteArray.empty opts deadlineNs? with
  | .error e => return .error e
  | .ok res =>
    match res.status with
    | .exited 0 =>
      match parseWorktreeListPorcelainZ res.stdout with
      | some wts => return .ok wts
      | none => return .error .commandFailed
    | _ => return .error (classifyGitFailure res)

/-- List all registered worktrees sharing `repoPath`'s common directory. -/
def listWorktrees (repoPath : ByteArray) (opts : GitOptions := {}) :
    IO (Except GitError (Array WorktreeInfo)) := do
  if !validAbsPath repoPath || !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  listWorktreesWithDeadline repoPath opts deadlineNs?

/-- Register and check out a linked worktree described by `wtOpts`. When `newBranch?` starts from a resolved commit, blocked target paths fail without creating `refs/heads/<branch>` or materializing a peer worktree's unborn `HEAD`, and existing or prefix-colliding branch names fail before touching `wtOpts.path`. When `newBranch?` is `some br` and `force = false`, `br` attached as an unborn `HEAD` in a non-bare worktree returns `.error .branchInUse`, and a `wtOpts.path` matching a registered worktree's reported physical path returns `.error .alreadyExists`. -/
def worktreeAdd (repoPath : ByteArray) (wtOpts : WorktreeAddOptions) (opts : GitOptions := {}) :
    IO (Except GitError Unit) := do
  if !validAbsPath repoPath || !validWorktreeAddOptions wtOpts || !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  let helperOpts := uncappedOpts opts
  if let some br := wtOpts.newBranch? then
    let startCid? ← match wtOpts.target? with
      | some sp =>
        match ← revParseCommitWithDeadline repoPath sp helperOpts deadlineNs? with
        | .ok cid => pure (some cid)
        | .error e => return .error e
      | none =>
        match ← resolveHeadRefWithDeadline repoPath helperOpts deadlineNs? with
        | .ok cid? => pure cid?
        | .error e => return .error e
    if !wtOpts.force then
      match ← listWorktreesWithDeadline repoPath helperOpts deadlineNs? with
      | .error e => return .error e
      | .ok wts =>
        if wts.any (fun wt => !wt.isBare && wt.head?.isNone && wt.branch? == some br) then
          return .error .branchInUse
        if wts.any (fun wt => wt.path == wtOpts.path) then
          return .error .alreadyExists
    if let some cid := startCid? then
      match ← hasBranchCollisionWithDeadline repoPath br helperOpts deadlineNs? true with
      | .error e => return .error e
      | .ok true => return .error .alreadyExists
      | .ok false => pure ()
      let detachedOpts : WorktreeAddOptions := {
        path := wtOpts.path
        target? := some (commitRevSpec cid.hex)
        detach := true
        force := wtOpts.force
      }
      match ← runRepo repoPath (worktreeAddArgs detachedOpts) #[] ByteArray.empty helperOpts deadlineNs? with
      | .error e => return .error e
      | .ok res =>
        if let .error e := expectUnit res then
          return .error e
      let swRes ← runRepo wtOpts.path (switchArgs (.create br (some (commitRevSpec cid.hex)) false) false)
        #[] ByteArray.empty helperOpts deadlineNs?
      match swRes.bind expectUnit with
      | .ok () => return .ok ()
      | .error e =>
        let rollbackDeadlineNs? ← startDeadline opts.timeoutMs
        discard (runRepo repoPath (worktreeRemoveArgs wtOpts.path true) #[] ByteArray.empty
          helperOpts rollbackDeadlineNs?)
        return .error e
  let effectiveOpts ← if wtOpts.detach then
      match wtOpts.target? with
      | some sp =>
        match ← revParseCommitWithDeadline repoPath sp helperOpts deadlineNs? with
        | .ok cid => pure { wtOpts with target? := some (commitRevSpec cid.hex) }
        | .error e => return .error e
      | none => pure wtOpts
    else
      pure wtOpts
  match ← runRepo repoPath (worktreeAddArgs effectiveOpts) #[] ByteArray.empty helperOpts deadlineNs? with
  | .error e => return .error e
  | .ok res => return expectUnit res

/-- Remove linked worktree `wtPath` (using at most a single `--force`, leaving locked worktrees protected). -/
def worktreeRemove (repoPath wtPath : ByteArray) (force : Bool := false)
    (opts : GitOptions := {}) : IO (Except GitError Unit) := do
  if !validAbsPath repoPath || !validAbsPath wtPath || !validGitOptions opts then
    return .error .invalidInput
  let deadlineNs? ← startDeadline opts.timeoutMs
  let args := worktreeRemoveArgs wtPath force
  match ← runRepo repoPath args #[] ByteArray.empty (uncappedOpts opts) deadlineNs? with
  | .error e => return .error e
  | .ok res => return expectUnit res

/-- Add a temporary linked worktree, run `action` with its path, and force-remove it afterward, giving `worktreeAdd` and cleanup `worktreeRemove` separate `opts.timeoutMs` budgets. When `action` throws an `IO.Error`, cleanup results and cleanup `IO.Error` exceptions are ignored so `action`'s exception propagates. When `action` returns normally, a cleanup `.error e` discards `action`'s return value and returns `.error e`, and a cleanup `IO.Error` propagates. -/
def withWorktree {α : Type} (repoPath : ByteArray) (wtOpts : WorktreeAddOptions)
    (opts : GitOptions := {}) (action : ByteArray → IO α) : IO (Except GitError α) := do
  match ← worktreeAdd repoPath wtOpts opts with
  | .error e => return .error e
  | .ok () =>
    let value ←
      try
        action wtOpts.path
      catch err =>
        try discard (worktreeRemove repoPath wtOpts.path true opts) catch _ => pure ()
        throw err
    match ← worktreeRemove repoPath wtOpts.path true opts with
    | .ok () => return .ok value
    | .error e => return .error e

end LeanSwe.Io.Git
