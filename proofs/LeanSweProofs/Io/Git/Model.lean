import LeanSwe.Io.Git.Types
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

/-!
Implementation-agnostic logical behavioral model for `LeanSwe.Io.Git`.

Repositories are keyed by canonical `commonDir` path and store an acyclic commit DAG mapping
`CommitId` to parent lists and repository-relative regular-file trees, local branches mapping
`RefName` to existing commit IDs, and registered worktrees keyed by canonical root path. Non-repo
host paths relevant to lookup and collision checks (`file`, `emptyDir`, `nonEmptyDir`) are tracked
separately in `WorldState.otherPaths`.

Every exported operation in `LeanSwe.Io.Git` is covered by `step`. Hash generation (`commit`),
default initial branch naming and canonical `commonDir` selection (`init`; re-init matches an
existing non-bare worktree when `bare = false`, an existing bare repository at `mainPath` when
`bare = true`, and converts a non-bare repository's `commonDir` to bare when `bare = true`),
lowest-common-ancestor tie breaking (`mergeBase?`), and output traversal order (`status`,
`diffNameStatus`, `listWorktrees`) remain intentionally unconstrained beyond their logical
contracts. Operational faults (`.toolNotFound`, `.outputTooLarge`, `.timedOut`, and
`.commandFailed`) are gated strictly behind the explicit boolean flags in `Env`, except that
`opts.timeoutMs = some 0` yields `.error .timedOut` with unchanged state immediately after input
validation, and the `Unit`-returning mutating operations (`init`, `add`, `createBranch`,
`deleteBranch`, `switch`, `reset`, `worktreeAdd`, `worktreeRemove`, and transitively
`withWorktree`) never allow `.outputTooLarge`. Executable file modes, symlinks, submodules/gitlinks, ignore rules, configured branch
upstreams, unmerged index stages, extended revision syntax such as peels/reflogs/tags, and host
process, environment, or stdio state stay outside this logical model.
-/

namespace LeanSweProofs.Io.Git.Model

open LeanSwe.Io.Git

/-- Map from normalized repository-relative file path bytes to raw blob bytes. -/
abbrev FileMap := Std.HashMap ByteArray ByteArray

/-- Logical state of a single commit vertex in a repository DAG. -/
structure CommitNode where
  parents : List CommitId := []
  tree : FileMap := {}
  message : String := ""
  authorName : String := ""
  authorEmail : String := ""
  committerName : String := ""
  committerEmail : String := ""
  deriving Inhabited

/-- Logical state of a registered main or linked Git worktree. -/
structure WorktreeState where
  head : HeadState
  isBare : Bool := false
  isLocked : Bool := false
  lockReason : Option ByteArray := none
  isPrunable : Bool := false
  pruneReason : Option ByteArray := none
  index : FileMap := {}
  files : FileMap := {}
  emptyDirs : Std.HashSet ByteArray := {}
  deriving Inhabited

/-- Logical state of one Git repository sharing a single `commonDir`. -/
structure RepoState where
  mainPath : ByteArray
  commits : Std.HashMap CommitId CommitNode := {}
  branches : Std.HashMap RefName CommitId := {}
  worktrees : Std.HashMap ByteArray WorktreeState := {}
  deriving Inhabited

/-- Non-repository filesystem entry class relevant to path resolution and worktree creation. -/
inductive PathKind where
  | file
  | emptyDir
  | nonEmptyDir
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Collection of logical Git repositories indexed by canonical `commonDir`. -/
structure WorldState where
  repos : Std.HashMap ByteArray RepoState := {}
  otherPaths : Std.HashMap ByteArray PathKind := {}
  deriving Inhabited

/-- Explicit environmental fault flags gating non-domain failures. -/
structure Env where
  toolAvailable : Bool := true
  outputLimitHit : Bool := false
  timedOut : Bool := false
  hostFailure : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Recorded callback execution trace for `withWorktree`. -/
structure WithWorktreeTrace (α ε : Type) where
  calls : Nat
  path? : Option ByteArray
  pre? : Option WorldState
  post : WorldState
  result? : Option (Except ε α)

/-- Observable outcome of `withWorktree`, distinguishing clean returns, thrown errors, and `GitError`. -/
inductive WithWorktreeOutcome (α ε : Type) where
  | ok (value : α)
  | threw (err : ε)
  | err (e : GitError)
  deriving BEq, DecidableEq

/-- All 21 exported `LeanSwe.Io.Git` operations. -/
inductive Op (α ε : Type) where
  | init (path : ByteArray) (bare : Bool := false) (initialBranch? : Option RefName := none)
      (opts : GitOptions := {})
  | isRepo (repoPath : ByteArray) (opts : GitOptions := {})
  | repoRoot (repoPath : ByteArray) (opts : GitOptions := {})
  | commonDir (repoPath : ByteArray) (opts : GitOptions := {})
  | headState (repoPath : ByteArray) (opts : GitOptions := {})
  | revParseCommit (repoPath : ByteArray) (rev : String) (opts : GitOptions := {})
  | isAncestor (repoPath : ByteArray) (ancestor descendant : CommitId) (opts : GitOptions := {})
  | mergeBase? (repoPath : ByteArray) (a b : CommitId) (opts : GitOptions := {})
  | status (repoPath : ByteArray) (opts : GitOptions := {})
  | diffNameStatus (repoPath : ByteArray) (revA : String) (revB? : Option String := none)
      (paths : Array ByteArray := #[]) (opts : GitOptions := {})
  | showFile? (repoPath : ByteArray) (rev : String) (relPath : ByteArray)
      (opts : GitOptions := {})
  | add (repoPath : ByteArray) (paths : Array ByteArray := #[]) (all : Bool := false)
      (opts : GitOptions := {})
  | commit (repoPath : ByteArray) (commitOpts : CommitOptions) (opts : GitOptions := {})
  | createBranch (repoPath : ByteArray) (branch : RefName) (startPoint? : Option String := none)
      (force : Bool := false) (opts : GitOptions := {})
  | deleteBranch (repoPath : ByteArray) (branch : RefName) (force : Bool := false)
      (opts : GitOptions := {})
  | switch (repoPath : ByteArray) (target : SwitchTarget) (force : Bool := false)
      (opts : GitOptions := {})
  | reset (repoPath : ByteArray) (mode : ResetMode) (rev : String) (opts : GitOptions := {})
  | listWorktrees (repoPath : ByteArray) (opts : GitOptions := {})
  | worktreeAdd (repoPath : ByteArray) (wtOpts : WorktreeAddOptions) (opts : GitOptions := {})
  | worktreeRemove (repoPath wtPath : ByteArray) (force : Bool := false)
      (opts : GitOptions := {})
  | withWorktree (repoPath : ByteArray) (wtOpts : WorktreeAddOptions) (opts : GitOptions := {})
      (cleanupEnv : Env := {}) (trace : WithWorktreeTrace α ε)

inductive Outcome (α ε : Type) where
  | unit (res : Except GitError Unit)
  | bool (res : Except GitError Bool)
  | bytes (res : Except GitError ByteArray)
  | optBytes (res : Except GitError (Option ByteArray))
  | head (res : Except GitError HeadState)
  | commit (res : Except GitError CommitId)
  | optCommit (res : Except GitError (Option CommitId))
  | status (res : Except GitError (Array StatusEntry))
  | diff (res : Except GitError (Array DiffEntry))
  | worktrees (res : Except GitError (Array WorktreeInfo))
  | withWorktree (res : WithWorktreeOutcome α ε)

private def allBytes (bs : ByteArray) (p : UInt8 → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | rem + 1 => if h : rem < bs.size then p bs[rem] && go rem else false
  go bs.size

private def anyByte (bs : ByteArray) (p : UInt8 → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | rem + 1 => if h : rem < bs.size then p bs[rem] || go rem else false
  go bs.size

private def startsWithBytes (bs pfx : ByteArray) : Bool :=
  if pfx.size > bs.size then
    false
  else
    let rec go : Nat → Bool
      | 0 => true
      | rem + 1 =>
        if h1 : rem < bs.size then
          if h2 : rem < pfx.size then bs[rem] == pfx[rem] && go rem else false
        else false
    go pfx.size

private def endsWithBytesAt (bs sfx : ByteArray) (start stop : Nat) : Bool :=
  if stop < start || stop - start < sfx.size then
    false
  else
    let base := stop - sfx.size
    let rec go : Nat → Bool
      | 0 => true
      | rem + 1 =>
        let idx := base + rem
        if h1 : idx < bs.size then
          if h2 : rem < sfx.size then bs[idx] == sfx[rem] && go rem else false
        else false
    go sfx.size

private def isDotOrDotDot (bs : ByteArray) (start stop : Nat) : Bool :=
  let len := stop - start
  (len == 1 && bs[start]? == some 0x2E) ||
    (len == 2 && bs[start]? == some 0x2E && bs[start + 1]? == some 0x2E)

private def validSegments (bs : ByteArray) (initStart : Nat) (maxSeg? : Option Nat) : Bool :=
  let checkSeg (start stop : Nat) : Bool :=
    let len := stop - start
    len > 0 && maxSeg?.all (len ≤ ·) && !isDotOrDotDot bs start stop
  let rec go : Nat → Nat → Nat → Bool
    | 0, _, segStart => checkSeg segStart bs.size
    | rem + 1, idx, segStart =>
      if h : idx < bs.size then
        let b := bs[idx]
        if b == 0 then false
        else if b == 0x2F then checkSeg segStart idx && go rem (idx + 1) (idx + 1)
        else go rem (idx + 1) segStart
      else checkSeg segStart bs.size
  go (bs.size - initStart) initStart initStart

private def validAbsPath (p : ByteArray) : Bool :=
  if h : 1 ≤ p.size then
    p.size < 4096 && p[0] == 0x2F && (p.size == 1 || validSegments p 1 (some 255))
  else
    false

private def validRelPath (p : ByteArray) : Bool :=
  !p.isEmpty && validSegments p 0 none

private def isLowerHex (b : UInt8) : Bool :=
  (0x30 ≤ b && b ≤ 0x39) || (0x61 ≤ b && b ≤ 0x66)

private def validCommitId (c : CommitId) : Bool :=
  let bs := c.hex.toUTF8
  (bs.size == 40 || bs.size == 64) && allBytes bs isLowerHex

private def isForbiddenRefByte (b : UInt8) : Bool :=
  b ≤ 0x20 || b == 0x7F || b == 0x7E || b == 0x5E || b == 0x3A ||
    b == 0x3F || b == 0x2A || b == 0x5B || b == 0x5C

private def validRefName (r : RefName) : Bool :=
  let bs := r.raw.toUTF8
  let lockSfx := ".lock".toUTF8
  if h : 0 < bs.size then
    if bs[0] == 0x2D || bs[0] == 0x2F || bs[bs.size - 1]? == some 0x2F ||
        bs[bs.size - 1]? == some 0x2E || r.raw == "HEAD" || r.raw == "@" then
      false
    else
      let checkComp (start stop : Nat) : Bool :=
        stop > start && bs[start]? != some 0x2E && !endsWithBytesAt bs lockSfx start stop
      let rec go : Nat → Nat → Nat → UInt8 → Bool
        | 0, _, compStart, _ => checkComp compStart bs.size
        | rem + 1, idx, compStart, prev =>
          if h2 : idx < bs.size then
            let b := bs[idx]
            if isForbiddenRefByte b then false
            else if idx > 0 && ((prev == 0x2E && b == 0x2E) || (prev == 0x40 && b == 0x7B) ||
                (prev == 0x2F && b == 0x2F)) then false
            else if b == 0x2F then checkComp compStart idx && go rem (idx + 1) (idx + 1) b
            else go rem (idx + 1) compStart b
          else checkComp compStart bs.size
      go bs.size 0 0 0
  else
    false

private def validRev (rev : String) : Bool :=
  let bs := rev.toUTF8
  if h : 0 < bs.size then
    if bs[0] == 0x2D || bs[0] == 0x5E then false
    else
      let rec go : Nat → Nat → UInt8 → Bool
        | 0, _, _ => true
        | rem + 1, idx, prev =>
          if h2 : idx < bs.size then
            let b := bs[idx]
            if b < 0x21 || b > 0x7E || b == 0x3A || (idx > 0 && prev == 0x2E && b == 0x2E) then
              false
            else
              go rem (idx + 1) b
          else true
      go bs.size 0 0
  else
    false

private def isIdentCrudByte (b : UInt8) : Bool :=
  b ≤ 0x20 || b == 0x22 || b == 0x27 || b == 0x2C || b == 0x3A ||
    b == 0x3B || b == 0x3C || b == 0x3E || b == 0x5C

private def isForbiddenIdentChar (c : Char) : Bool :=
  let n := c.val
  n == 0 || n == 0x0A || n == 0x3C || n == 0x3E ||
    (0xFDD0 ≤ n && n ≤ 0xFDEF) || (n &&& 0xFFFE) == 0xFFFE

private def validIdent (s : String) : Bool :=
  let bs := s.toUTF8
  if h : 0 < bs.size then
    !isIdentCrudByte bs[0] && !isIdentCrudByte bs[bs.size - 1] &&
      s.all (!isForbiddenIdentChar ·)
  else
    false

private def validCommitOptions (c : CommitOptions) : Bool :=
  let msg := c.message.toUTF8
  !msg.isEmpty && !anyByte msg (· == 0) &&
    validIdent c.authorName && validIdent c.authorEmail &&
    c.committerName?.all validIdent && c.committerEmail?.all validIdent

private def validSwitchTarget : SwitchTarget → Bool
  | .branch name => validRefName name
  | .create name startPoint? _ => validRefName name && startPoint?.all validRev
  | .detach rev => validRev rev

private def validWorktreeAddOptions (o : WorktreeAddOptions) : Bool :=
  validAbsPath o.path &&
    !(o.detach && o.newBranch?.isSome) &&
    (o.target?.isSome || o.newBranch?.isSome || o.detach) &&
    o.target?.all validRev &&
    o.newBranch?.all validRefName

private def validGitOptions (opts : GitOptions) : Bool :=
  opts.maxOutputBytes != some 0

private def mapEq {κ α : Type} [BEq κ] [Hashable κ] (eq : α → α → Bool)
    (a b : Std.HashMap κ α) : Bool :=
  a.size == b.size &&
    a.fold (init := true) fun acc k va =>
      acc && match b.get? k with
        | some vb => eq va vb
        | none => false

private def relSuffix? (base child : ByteArray) : Option ByteArray :=
  if base == "/".toUTF8 && child.size > 1 && child[0]? == some 0x2F then
    some (child.extract 1 child.size)
  else if base.size < child.size && startsWithBytes child base && child[base.size]? == some 0x2F then
    some (child.extract (base.size + 1) child.size)
  else
    none

private def isPathUnder (base child : ByteArray) : Bool :=
  base == child || (relSuffix? base child).isSome

private def pathsOverlap (a b : ByteArray) : Bool :=
  a != b && (isPathUnder a b || isPathUnder b a)

private def branchNamesCollide (a b : RefName) : Bool :=
  pathsOverlap a.raw.toUTF8 b.raw.toUTF8

private def branchCollides (branches : Std.HashMap RefName CommitId) (br : RefName) : Bool :=
  branches.fold (init := false) fun acc existing _ => acc || branchNamesCollide existing br

private def hasFileOverlap (fm : FileMap) (p : ByteArray) : Bool :=
  fm.fold (init := false) fun acc k _ => acc || pathsOverlap p k

private def addStrictPrefixes (acc : Std.HashSet ByteArray) (rel : ByteArray) :
    Std.HashSet ByteArray :=
  let rec go : Nat → Nat → Std.HashSet ByteArray → Std.HashSet ByteArray
    | 0, _, s => s
    | rem + 1, idx, s =>
      if h : idx < rel.size then
        let s' := if rel[idx] == 0x2F && idx > 0 then s.insert (rel.extract 0 idx) else s
        go rem (idx + 1) s'
      else
        s
  go rel.size 0 acc

private def allWtDirs (files : FileMap) (emptyDirs : Std.HashSet ByteArray) :
    Std.HashSet ByteArray :=
  let fromFiles := files.fold (init := ({} : Std.HashSet ByteArray)) fun acc k _ =>
    addStrictPrefixes acc k
  emptyDirs.fold (init := fromFiles) fun acc d => addStrictPrefixes (acc.insert d) d

private def setEq (a b : Std.HashSet ByteArray) : Bool :=
  a.size == b.size && a.fold (init := true) fun acc k => acc && b.contains k

private def fileMapEq (a b : FileMap) : Bool :=
  mapEq (· == ·) a b

private def commitNodeEq (a b : CommitNode) : Bool :=
  a.parents == b.parents && fileMapEq a.tree b.tree &&
    a.message == b.message && a.authorName == b.authorName && a.authorEmail == b.authorEmail &&
    a.committerName == b.committerName && a.committerEmail == b.committerEmail

private def worktreeEqNoDirs (a b : WorktreeState) : Bool :=
  a.head == b.head && a.isBare == b.isBare && a.isLocked == b.isLocked &&
    a.lockReason == b.lockReason && a.isPrunable == b.isPrunable &&
    a.pruneReason == b.pruneReason && fileMapEq a.index b.index && fileMapEq a.files b.files

private def worktreeEq (a b : WorktreeState) : Bool :=
  worktreeEqNoDirs a b && setEq (allWtDirs a.files a.emptyDirs) (allWtDirs b.files b.emptyDirs)

private def emptyDirsAfterFileChange (oldIndex newIndex oldFiles newFiles : FileMap)
    (oldEmpty newEmpty : Std.HashSet ByteArray) : Bool :=
  let oldDirs := allWtDirs oldFiles oldEmpty
  let newDirs := allWtDirs newFiles newEmpty
  let vacatedCandidates := oldIndex.fold (init := allWtDirs oldFiles {}) fun acc k _ =>
    if newIndex.contains k then acc else addStrictPrefixes acc k
  let newFileDirs := allWtDirs newFiles {}
  let blockedByNewFile (d : ByteArray) : Bool :=
    newFiles.fold (init := false) fun acc f _ => acc || isPathUnder f d
  newDirs.fold (init := true) (fun acc d =>
    acc && (newFileDirs.contains d || (oldDirs.contains d && !blockedByNewFile d))) &&
  oldDirs.fold (init := true) fun acc d =>
    acc && (blockedByNewFile d || vacatedCandidates.contains d || newDirs.contains d)

private def repoEq (a b : RepoState) : Bool :=
  a.mainPath == b.mainPath && mapEq commitNodeEq a.commits b.commits &&
    mapEq (· == ·) a.branches b.branches && mapEq worktreeEq a.worktrees b.worktrees

private def worldEq (a b : WorldState) : Bool :=
  mapEq repoEq a.repos b.repos && mapEq (· == ·) a.otherPaths b.otherPaths

private def otherMapPreserved {α : Type} (eq : α → α → Bool) (exempt? : Option ByteArray)
    (a b : Std.HashMap ByteArray α) : Bool :=
  a.fold (init := true) (fun acc k va =>
    acc && (exempt? == some k || (b.get? k).any (eq va))) &&
  b.fold (init := true) fun acc k vb =>
    acc && (exempt? == some k || (a.get? k).any (eq · vb))

private def otherStatePreserved (exemptCd? exemptPath? : Option ByteArray)
    (a b : WorldState) : Bool :=
  otherMapPreserved repoEq exemptCd? a.repos b.repos &&
    otherMapPreserved (· == ·) exemptPath? a.otherPaths b.otherPaths

private def noDup {α : Type} [BEq α] (xs : Array α) : Bool :=
  let rec go : Nat → Array α → Bool
    | 0, _ => true
    | rem + 1, seen =>
      let idx := xs.size - rem - 1
      match xs[idx]? with
      | none => true
      | some x => !seen.contains x && go rem (seen.push x)
  go xs.size #[]

private def isAcyclic (commits : Std.HashMap CommitId CommitNode) : Bool :=
  let rec step (fuel : Nat) (resolved : Std.HashSet CommitId) : Bool :=
    if resolved.size == commits.size then
      true
    else match fuel with
      | 0 => false
      | rem + 1 =>
        let next := commits.fold (init := resolved) fun acc cid node =>
          if acc.contains cid then acc
          else if node.parents.all acc.contains then acc.insert cid
          else acc
        if next.size == resolved.size then false else step rem next
  step commits.size {}

private def validFileMap (fm : FileMap) : Bool :=
  fm.fold (init := true) fun acc k _ => acc && validRelPath k && !hasFileOverlap fm k

private def RepoState.isValid (r : RepoState) : Bool :=
  validAbsPath r.mainPath &&
    r.worktrees.contains r.mainPath &&
    r.commits.fold (init := true) (fun acc cid node =>
      acc && validCommitId cid && noDup node.parents.toArray &&
        node.parents.all r.commits.contains && validFileMap node.tree) &&
    isAcyclic r.commits &&
    r.branches.fold (init := true) (fun acc br cid =>
      acc && validRefName br && r.commits.contains cid && !branchCollides r.branches br) &&
    r.worktrees.fold (init := true) fun acc wtPath wt =>
      let headOk := match wt.head with
        | .attached br (some cid) => validRefName br && r.branches.get? br == some cid
        | .attached br none => validRefName br && !r.branches.contains br
        | .detached cid => r.commits.contains cid
      let bareOk := !wt.isBare || (wt.index.isEmpty && wt.files.isEmpty && wt.emptyDirs.isEmpty)
      let dirsOk := wt.emptyDirs.fold (init := true) fun ok d =>
        ok && validRelPath d && !wt.files.contains d && !hasFileOverlap wt.files d
      acc && validAbsPath wtPath && headOk && bareOk && dirsOk &&
        validFileMap wt.index && validFileMap wt.files

private def WorldState.isValid (w : WorldState) : Bool :=
  let initSeen : Std.HashSet (ByteArray × Bool) := {}
  let initPaths : Std.HashSet ByteArray := {}
  let (ok, _, wtPaths) := w.repos.fold (init := (true, initSeen, initPaths)) fun (acc, seen, paths) cd r =>
    if !acc || !validAbsPath cd || !r.isValid then
      (false, seen, paths)
    else
      r.worktrees.fold (init := (true, seen, paths)) fun (okWt, s, ps) wtPath wt =>
        let key := (wtPath, wt.isBare)
        if !okWt || s.contains key then (false, s, ps)
        else (true, s.insert key, ps.insert wtPath)
  ok && w.otherPaths.fold (init := true) fun acc p _ =>
    acc && validAbsPath p && !w.repos.contains p && !wtPaths.contains p

private def isWorktreeFile (w : WorldState) (path : ByteArray) : Bool :=
  w.repos.fold (init := false) fun acc _ r =>
    acc || r.worktrees.fold (init := false) fun accWt wtPath wt =>
      accWt || (!wt.isBare && !wt.isPrunable && match relSuffix? wtPath path with
        | some rel => wt.files.contains rel
        | none => false)

private def hasOtherFileAncestor (w : WorldState) (path : ByteArray) : Bool :=
  w.otherPaths.fold (init := false) fun acc p kind =>
    acc || (kind == .file && (relSuffix? p path).isSome)

private def hasWorktreeFileAncestor (w : WorldState) (path : ByteArray) : Bool :=
  w.repos.fold (init := false) fun acc _ r =>
    acc || r.worktrees.fold (init := false) fun accWt wtPath wt =>
      accWt || (!wt.isBare && !wt.isPrunable && match relSuffix? wtPath path with
        | some rel => wt.files.fold (init := false) fun hit fk _ => hit || (relSuffix? fk rel).isSome
        | none => false)

private def hasFileAncestor (w : WorldState) (path : ByteArray) : Bool :=
  hasOtherFileAncestor w path || hasWorktreeFileAncestor w path

private def hasWorktreeDescendant (w : WorldState) (path : ByteArray) : Bool :=
  w.repos.fold (init := false) fun acc _ r =>
    acc || r.worktrees.fold (init := false) fun accWt wtPath wt =>
      accWt || (!wt.isBare && !wt.isPrunable && match relSuffix? wtPath path with
        | some rel => wt.files.fold (init := false) fun hit fk _ => hit || (relSuffix? rel fk).isSome
        | none => false)

private def hasBareWorktreeAt (w : WorldState) (path : ByteArray) : Bool :=
  w.repos.fold (init := false) fun acc _ r =>
    acc || (r.worktrees.get? path).any (·.isBare)

private def locateRepo (w : WorldState) (repoPath : ByteArray) :
    Option (ByteArray × RepoState × Option (ByteArray × WorktreeState)) :=
  if w.otherPaths.get? repoPath == some .file || isWorktreeFile w repoPath ||
      hasFileAncestor w repoPath then
    none
  else
    let pickBetter
        (cur : Option (Nat × Nat × ByteArray × RepoState × Option (ByteArray × WorktreeState)))
        (len rank : Nat) (cd : ByteArray) (r : RepoState)
        (wt? : Option (ByteArray × WorktreeState)) :=
      match cur with
      | none => some (len, rank, cd, r, wt?)
      | some (bestLen, bestRank, _, _, _) =>
        if len > bestLen || (len == bestLen && rank > bestRank) then
          some (len, rank, cd, r, wt?)
        else
          cur
    let best := w.repos.fold (init := none) fun acc cd r =>
      let acc1 :=
        if isPathUnder cd repoPath then
          match r.worktrees.get? cd with
          | some wt =>
            if wt.isBare then pickBetter acc cd.size 1 cd r (some (cd, wt))
            else pickBetter acc cd.size 0 cd r none
          | none => pickBetter acc cd.size 0 cd r none
        else
          acc
      r.worktrees.fold (init := acc1) fun cur wtPath wt =>
        if wt.isPrunable then cur
        else
          let matched := wtPath == repoPath || (isPathUnder wtPath repoPath && (
            wt.isBare ||
            match relSuffix? wtPath repoPath with
            | some rel =>
              (allWtDirs wt.files wt.emptyDirs).contains rel ||
                w.otherPaths.get? repoPath == some .emptyDir ||
                w.otherPaths.get? repoPath == some .nonEmptyDir
            | none => false))
          if matched then
            pickBetter cur wtPath.size (if wt.isBare then 1 else 2) cd r (some (wtPath, wt))
          else
            cur
    best.map fun (_, _, cd, r, wt?) => (cd, r, wt?)

private def headCommit? : HeadState → Option CommitId
  | .attached _ c? => c?
  | .detached c => some c

private def commitTree (r : RepoState) (cid : CommitId) : FileMap :=
  (r.commits.get? cid).map (·.tree) |>.getD {}

private def headTree (r : RepoState) (wt : WorktreeState) : FileMap :=
  (headCommit? wt.head).map (commitTree r) |>.getD {}

private def parseNatDigits (cs : List Char) : Option (Nat × List Char) :=
  let rec go (acc : Nat) (seen : Bool) : List Char → Option (Nat × List Char)
    | c :: rest =>
      if '0' ≤ c && c ≤ '9' then
        go (acc * 10 + (c.toNat - '0'.toNat)) true rest
      else if seen then some (acc, c :: rest) else none
    | [] => if seen then some (acc, []) else none
  go 0 false cs

private def stepFirstParent (r : RepoState) (cid : CommitId) : Nat → Option CommitId
  | 0 => some cid
  | n + 1 => do
    let node ← r.commits.get? cid
    let p ← node.parents.head?
    stepFirstParent r p n

private def applyRevSuffixes (r : RepoState) : Nat → CommitId → List Char → Option CommitId
  | _, cid, [] => some cid
  | 0, _, _ => none
  | fuel + 1, cid, '~' :: rest =>
    match parseNatDigits rest with
    | some (n, rem) => (stepFirstParent r cid n).bind (applyRevSuffixes r fuel · rem)
    | none => (stepFirstParent r cid 1).bind (applyRevSuffixes r fuel · rest)
  | fuel + 1, cid, '^' :: rest =>
    let (idx, rem) := match parseNatDigits rest with
      | some pair => pair
      | none => (1, rest)
    let next? :=
      if idx == 0 then some cid
      else (r.commits.get? cid).bind fun node => node.parents[idx - 1]?
    next?.bind (applyRevSuffixes r fuel · rem)
  | _, _, _ => none

private def isAsciiHex (b : UInt8) : Bool :=
  isLowerHex b || (0x41 ≤ b && b ≤ 0x46)

private def toLowerAsciiHexChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'F' then Char.ofNat (c.toNat + 0x20) else c

private def hasCommitHexLen (r : RepoState) (len : Nat) : Bool :=
  r.commits.fold (init := false) fun acc cid _ => acc || cid.hex.utf8ByteSize == len

private def resolveBaseRev (r : RepoState) (wt? : Option WorktreeState) (base : String) :
    Option CommitId :=
  if base == "HEAD" || base == "@" then
    wt?.bind fun wt => headCommit? wt.head
  else
    let bs := base.toUTF8
    let lower := base.map toLowerAsciiHexChar
    let allHex := allBytes bs isAsciiHex
    if (bs.size == 40 || bs.size == 64) && allHex && hasCommitHexLen r bs.size then
      let cid : CommitId := { hex := lower }
      if r.commits.contains cid then some cid else none
    else
      let byRef :=
        ((base.dropPrefix? "refs/heads/").bind fun short =>
          r.branches.get? { raw := short.toString }) <|>
        ((base.dropPrefix? "heads/").bind fun short =>
          r.branches.get? { raw := short.toString }) <|>
        r.branches.get? { raw := base }
      match byRef with
      | some cid => some cid
      | none =>
        if bs.size ≥ 4 && allHex then
          let matches_ := r.commits.fold (init := #[]) fun acc cid _ =>
            if cid.hex.startsWith lower then acc.push cid else acc
          if h : matches_.size = 1 then some matches_[0] else none
        else
          none

/-- Resolve a local revision expression (`HEAD`, `@`, full ASCII hex commit ID matching the repository hash length, `refs/heads/...`, `heads/...`, branch name, or unique ASCII hex prefix of length at least 4, followed by `~`/`^` ancestry suffixes). -/
def resolveRev (r : RepoState) (wt? : Option WorktreeState) (rev : String) : Option CommitId :=
  let chars := rev.toList
  let baseChars := chars.takeWhile fun c => c != '~' && c != '^'
  let suffixChars := chars.drop baseChars.length
  if baseChars.isEmpty then none
  else
    (resolveBaseRev r wt? (String.ofList baseChars)).bind
      (applyRevSuffixes r suffixChars.length · suffixChars)

private def ancestors (r : RepoState) (start : CommitId) : Std.HashSet CommitId :=
  let rec go : Nat → List CommitId → Std.HashSet CommitId → Std.HashSet CommitId
    | 0, _, vis => vis
    | _, [], vis => vis
    | fuel + 1, cur :: rest, vis =>
      if vis.contains cur then
        go fuel rest vis
      else
        let ps := (r.commits.get? cur).map (·.parents) |>.getD []
        go fuel (ps ++ rest) (vis.insert cur)
  go (r.commits.size * r.commits.size + r.commits.size + 1) [start] {}

private def isAncestorRel (r : RepoState) (anc desc : CommitId) : Bool :=
  (ancestors r desc).contains anc

private def commonAncestorSet (r : RepoState) (a b : CommitId) : Std.HashSet CommitId :=
  let ancB := ancestors r b
  (ancestors r a).fold (init := {}) fun acc c => if ancB.contains c then acc.insert c else acc

/-- Return `true` when `cand?` is a valid lowest-common-ancestor result for `a` and `b` in `r`. -/
def validMergeBase (r : RepoState) (a b : CommitId) (cand? : Option CommitId) : Bool :=
  let common := commonAncestorSet r a b
  match cand? with
  | none => common.isEmpty
  | some c =>
    common.contains c &&
      common.fold (init := true) fun acc d => acc && (d == c || !isAncestorRel r c d)

private def allKeys (maps : List FileMap) : Std.HashSet ByteArray :=
  maps.foldl (init := {}) fun acc m => m.fold (init := acc) fun s k _ => s.insert k

private def matchesPathFilters (filters : Array ByteArray) (p : ByteArray) : Bool :=
  filters.isEmpty || filters.any fun f => isPathUnder f p

private def expectedStatus (r : RepoState) (wt : WorktreeState) : Array StatusEntry :=
  let tree := headTree r wt
  let keys := allKeys [tree, wt.index, wt.files]
  keys.fold (init := #[]) fun acc p =>
    match tree.get? p, wt.index.get? p, wt.files.get? p with
    | none, none, some _ =>
      acc.push { indexStatus := none, worktreeStatus := some .untracked, path := p }
    | some _, none, some _ =>
      acc
        |>.push { indexStatus := some .deleted, worktreeStatus := none, path := p }
        |>.push { indexStatus := none, worktreeStatus := some .untracked, path := p }
    | t?, i?, f? =>
      let ix := match t?, i? with
        | none, some _ => some .added
        | some _, none => some .deleted
        | some a, some b => if a != b then some .modified else none
        | none, none => none
      let wtk := match i?, f? with
        | some _, none => some .deleted
        | some a, some b => if a != b then some .modified else none
        | _, _ => none
      if ix.isSome || wtk.isSome then
        acc.push { indexStatus := ix, worktreeStatus := wtk, path := p }
      else
        acc

private def expectedDiffTrees (tA tB : FileMap) (paths : Array ByteArray) : Array DiffEntry :=
  (allKeys [tA, tB]).fold (init := #[]) fun acc p =>
    if !matchesPathFilters paths p then acc
    else match tA.get? p, tB.get? p with
      | none, some _ => acc.push { kind := .added, path := p }
      | some _, none => acc.push { kind := .deleted, path := p }
      | some a, some b => if a != b then acc.push { kind := .modified, path := p } else acc
      | none, none => acc

private def expectedDiffWorktree (tA : FileMap) (wt : WorktreeState) (paths : Array ByteArray) :
    Array DiffEntry :=
  (allKeys [tA, wt.index]).fold (init := #[]) fun acc p =>
    if !matchesPathFilters paths p then acc
    else
      let tracked? := if wt.index.contains p then wt.files.get? p else none
      match tA.get? p, tracked? with
      | none, some _ => acc.push { kind := .added, path := p }
      | some _, none => acc.push { kind := .deleted, path := p }
      | some a, some b => if a != b then acc.push { kind := .modified, path := p } else acc
      | none, none => acc

private def expectedWorktrees (r : RepoState) : Array WorktreeInfo :=
  r.worktrees.fold (init := #[]) fun acc path wt =>
    let (head?, branch?, isDetached) :=
      if wt.isBare then (none, none, false)
      else match wt.head with
        | .attached br c? => (c?, some br, false)
        | .detached cid => (some cid, none, true)
    acc.push {
      path
      head?
      branch?
      isBare := wt.isBare
      isDetached
      isLocked := wt.isLocked
      lockReason := wt.lockReason
      isPrunable := wt.isPrunable
      pruneReason := wt.pruneReason
    }

private def sameSet {α : Type} [BEq α] (expected actual : Array α) : Bool :=
  noDup actual && expected.size == actual.size && expected.all actual.contains

private def branchCheckedOut (r : RepoState) (br : RefName) : Bool :=
  r.worktrees.fold (init := false) fun acc _ wt =>
    acc || (!wt.isBare && match wt.head with
      | .attached b _ => b == br
      | .detached _ => false)

private def clearBareBranchHeads (r : RepoState) (br : RefName) : RepoState :=
  let wts := r.worktrees.fold (init := r.worktrees) fun acc p wt =>
    let onBranch := match wt.head with
      | .attached b _ => b == br
      | .detached _ => false
    if wt.isBare && onBranch then
      acc.insert p { wt with head := .attached br none }
    else
      acc
  { r with branches := r.branches.erase br, worktrees := wts }

private def updateBranchHeads (r : RepoState) (br : RefName) (cid : CommitId) : RepoState :=
  let wts := r.worktrees.fold (init := r.worktrees) fun acc p wt =>
    match wt.head with
    | .attached b _ => if b == br then acc.insert p { wt with head := .attached br (some cid) } else acc
    | .detached _ => acc
  { r with branches := r.branches.insert br cid, worktrees := wts }

private def setRepo (w : WorldState) (cd : ByteArray) (r : RepoState) : WorldState :=
  { w with repos := w.repos.insert cd r }

private def setWorktree (w : WorldState) (cd : ByteArray) (r : RepoState)
    (wtPath : ByteArray) (wt : WorktreeState) : WorldState :=
  setRepo w cd { r with worktrees := r.worktrees.insert wtPath wt }

private def worldEqWithFlexEmptyDirs (w : WorldState) (cd : ByteArray) (r1 : RepoState)
    (wtPath : ByteArray) (oldWt wtExp : WorktreeState) (w' : WorldState) : Bool :=
  otherStatePreserved (some cd) none w w' &&
    match w'.repos.get? cd with
    | none => false
    | some r' =>
      r1.mainPath == r'.mainPath &&
        mapEq commitNodeEq r1.commits r'.commits &&
        mapEq (· == ·) r1.branches r'.branches &&
        otherMapPreserved worktreeEq (some wtPath) r1.worktrees r'.worktrees &&
        match r'.worktrees.get? wtPath with
        | none => false
        | some wtActual =>
          worktreeEqNoDirs wtExp wtActual &&
            emptyDirsAfterFileChange oldWt.index wtExp.index oldWt.files wtExp.files
              oldWt.emptyDirs wtActual.emptyDirs

private def switchWouldClobber (curTree tgtTree : FileMap) (wt : WorktreeState) : Bool :=
  let present := allKeys [wt.index, wt.files]
  let cleanlyRemoved (q : ByteArray) : Bool :=
    let cq := curTree.get? q
    cq.isSome && (tgtTree.get? q).isNone &&
      wt.index.get? q == cq && (wt.files.get? q == cq || (wt.files.get? q).isNone)
  let hasDfConflict (p : ByteArray) : Bool :=
    present.fold (init := false) fun hit q =>
      hit || (pathsOverlap p q && !cleanlyRemoved q)
  (allKeys [curTree, tgtTree, wt.index, wt.files]).fold (init := false) fun dirty p =>
    if dirty then true
    else
      let c := curTree.get? p
      let t := tgtTree.get? p
      let i := wt.index.get? p
      let f := wt.files.get? p
      if c == t then false
      else
        let entryOk := (i == c && (f == c || f.isNone)) || (i == t && (t.isSome || f.isNone))
        !entryOk || hasDfConflict p

private def applyHardResetFiles (tgtTree : FileMap) (wt : WorktreeState) : FileMap :=
  (allKeys [tgtTree, wt.index, wt.files]).fold (init := {}) fun acc p =>
    match tgtTree.get? p with
    | some v => acc.insert p v
    | none =>
      if wt.index.contains p || hasFileOverlap tgtTree p then acc
      else match wt.files.get? p with
        | some v => acc.insert p v
        | none => acc

private def applySwitchTrees (curTree tgtTree : FileMap) (wt : WorktreeState) (resetWt : Bool) :
    FileMap × FileMap :=
  if resetWt then
    (tgtTree, applyHardResetFiles tgtTree wt)
  else
    let keys := allKeys [curTree, tgtTree, wt.index, wt.files]
    keys.fold (init := ({}, {})) fun (ix, fl) p =>
      let c := curTree.get? p
      let t := tgtTree.get? p
      let i := wt.index.get? p
      if c == t || i == t then
        let ix' := match i with | some v => ix.insert p v | none => ix
        let fl' := match wt.files.get? p with | some v => fl.insert p v | none => fl
        (ix', fl')
      else match t with
        | some v => (ix.insert p v, fl.insert p v)
        | none => (ix, fl)

private def pathOccupiedByRepo (w : WorldState) (path : ByteArray) : Bool :=
  w.repos.contains path ||
    w.repos.fold (init := false) fun acc _ r => acc || r.worktrees.contains path

private def missingRepoErr (w : WorldState) (repoPath : ByteArray) : GitError :=
  match w.otherPaths.get? repoPath with
  | some .emptyDir | some .nonEmptyDir | some .file => .notARepo
  | none =>
    if isWorktreeFile w repoPath || hasFileAncestor w repoPath then .notARepo else .notFound

private inductive InitTarget where
  | reinit (cd : ByteArray)
  | convertBare (cd : ByteArray) (r : RepoState)
  | freshOnNonBare (existCd : ByteArray) (existR : RepoState)
  | fresh (allowInitialFiles : Bool)

private def findInitTarget (w : WorldState) (path : ByteArray) (bare : Bool) : InitTarget :=
  let matched := w.repos.fold (init := (none : Option InitTarget)) fun acc cd r =>
    match acc with
    | some _ => acc
    | none =>
      if !bare then
        if (r.worktrees.get? path).any (!·.isBare) then some (.reinit cd) else none
      else if r.mainPath == path && (r.worktrees.get? path).any (·.isBare) then
        some (.reinit cd)
      else if cd == path && (r.worktrees.get? path).isNone then
        some (.convertBare cd r)
      else if (r.worktrees.get? path).any (!·.isBare) then
        some (.freshOnNonBare cd r)
      else
        none
  match matched with
  | some t => t
  | none =>
    let allowInitialFiles :=
      w.otherPaths.get? path == some .nonEmptyDir ||
        w.repos.contains path ||
        hasBareWorktreeAt w path ||
        hasWorktreeDescendant w path
    .fresh allowInitialFiles

private def pushIf (cond : Bool) (e : GitError) (es : List GitError) : List GitError :=
  if cond && !es.contains e then e :: es else es

private def isSinglePathRepo (path : ByteArray) (w' : WorldState) (cd? : Option ByteArray) : Bool :=
  match cd? with
  | none => true
  | some cd =>
    (w'.repos.get? cd).all fun r' =>
      r'.worktrees.fold (init := true) fun ok p _ => ok && p == path

private def otherReposPreserved2 (ex1? ex2? : Option ByteArray)
    (a b : Std.HashMap ByteArray RepoState) : Bool :=
  a.fold (init := true) (fun acc k va =>
    acc && (ex1? == some k || ex2? == some k || (b.get? k).any (repoEq va))) &&
  b.fold (init := true) fun acc k vb =>
    acc && (ex1? == some k || ex2? == some k || (a.get? k).any (repoEq · vb))

private def fileMapSubset (sub sup : FileMap) : Bool :=
  sub.fold (init := true) fun acc k v => acc && sup.get? k == some v

private def isTimedOutRes {β : Type} : Except GitError β → Bool
  | .error .timedOut => true
  | _ => false

private def checkFault (env : Env) (opts : GitOptions) (mutating : Bool)
    (exemptCd? exemptPath? : Option ByteArray) (w w' : WorldState) (err : GitError)
    (allowOutputTooLarge : Bool := true) :
    Option Bool :=
  match err with
  | .timedOut =>
    if env.timedOut && opts.timeoutMs.isSome then
      some (if mutating then otherStatePreserved exemptCd? exemptPath? w w' else worldEq w w')
    else
      some false
  | .outputTooLarge =>
    if allowOutputTooLarge && env.outputLimitHit && opts.maxOutputBytes.isSome then
      some (if mutating then otherStatePreserved exemptCd? exemptPath? w w' else worldEq w w')
    else
      some false
  | .commandFailed =>
    if env.hostFailure then
      some (if mutating then otherStatePreserved exemptCd? exemptPath? w w' else worldEq w w')
    else
      some false
  | .toolNotFound =>
    some (!env.toolAvailable && worldEq w w')
  | _ =>
    if !env.toolAvailable then some false else none

private def checkRead {β : Type} (env : Env) (opts : GitOptions) (w w' : WorldState)
    (res : Except GitError β) (checkOk : β → Bool) (expectedErr? : Option GitError) : Bool :=
  if opts.timeoutMs == some 0 then
    isTimedOutRes res && worldEq w w'
  else match res with
    | .error e =>
      match checkFault env opts false none none w w' e with
      | some ok => ok
      | none => worldEq w w' && expectedErr? == some e
    | .ok v =>
      env.toolAvailable && worldEq w w' && expectedErr?.isNone && checkOk v

private def checkMut {β : Type} (env : Env) (opts : GitOptions) (exemptCd? : Option ByteArray)
    (w w' : WorldState) (res : Except GitError β) (body : β → Bool)
    (allowedErrs : List GitError) (exemptPath? : Option ByteArray := none)
    (allowOutputTooLarge : Bool := false) : Bool :=
  if opts.timeoutMs == some 0 then
    isTimedOutRes res && worldEq w w'
  else match res with
    | .error e =>
      match checkFault env opts true exemptCd? exemptPath? w w' e allowOutputTooLarge with
      | some ok => ok
      | none => worldEq w w' && allowedErrs.contains e
    | .ok v =>
      env.toolAvailable && allowedErrs.isEmpty && body v

private def isInvalidRes {β : Type} : Except GitError β → Bool
  | .error .invalidInput => true
  | _ => false

private def stepWorktreeAddCore (env : Env) (w w' : WorldState) (repoPath : ByteArray)
    (wtOpts : WorktreeAddOptions) (opts : GitOptions) (res : Except GitError Unit) : Bool :=
  if !validAbsPath repoPath || !validWorktreeAddOptions wtOpts || !validGitOptions opts then
    isInvalidRes res && worldEq w w'
  else
    let loc? := locateRepo w repoPath
    let exempt? := loc?.map Prod.fst
    match loc? with
    | none =>
      checkMut env opts none w w' res (fun _ => false) [missingRepoErr w repoPath] none
    | some (cd, r, wt?) =>
      let srcWt? := (wt?.map Prod.snd) <|> r.worktrees.get? r.mainPath
      let fileBlocked := w.otherPaths.get? wtOpts.path == some .file ||
        isWorktreeFile w wtOpts.path || hasFileAncestor w wtOpts.path
      let pathBlocked := pathOccupiedByRepo w wtOpts.path || fileBlocked ||
        w.otherPaths.get? wtOpts.path == some .nonEmptyDir
      let exemptPath? := if fileBlocked then none else some wtOpts.path
      let pathErrs : List GitError := if pathBlocked then [.alreadyExists] else []
      let (errs, repo'?) : List GitError × Option RepoState :=
        if wtOpts.detach then
          match resolveRev r srcWt? (wtOpts.target?.getD "HEAD") with
          | none => (pushIf true .notFound pathErrs, none)
          | some cid =>
            let t := commitTree r cid
            let nw : WorktreeState := { head := .detached cid, index := t, files := t }
            (pathErrs, some { r with worktrees := r.worktrees.insert wtOpts.path nw })
        else if let some br := wtOpts.newBranch? then
          let nameTaken := r.branches.contains br || branchCollides r.branches br
          let inUse := !wtOpts.force && branchCheckedOut r br
          match wtOpts.target? with
          | some sp =>
            let resolved? := resolveRev r srcWt? sp
            let es := pathErrs |> pushIf nameTaken .alreadyExists |> pushIf inUse .branchInUse
              |> pushIf resolved?.isNone .notFound
            let next? := resolved?.map fun cid =>
              let t := commitTree r cid
              let r1 := updateBranchHeads r br cid
              let nw : WorktreeState := { head := .attached br (some cid), index := t, files := t }
              { r1 with worktrees := r1.worktrees.insert wtOpts.path nw }
            (es, next?)
          | none =>
            match srcWt?.bind fun s => headCommit? s.head with
            | some cid =>
              let es := pathErrs |> pushIf nameTaken .alreadyExists |> pushIf inUse .branchInUse
              let t := commitTree r cid
              let r1 := updateBranchHeads r br cid
              let nw : WorktreeState := { head := .attached br (some cid), index := t, files := t }
              (es, some { r1 with worktrees := r1.worktrees.insert wtOpts.path nw })
            | none =>
              if r.branches.isEmpty then
                let es := pushIf inUse .branchInUse pathErrs
                let nw : WorktreeState := { head := .attached br none }
                (es, some { r with worktrees := r.worktrees.insert wtOpts.path nw })
              else
                let es := pathErrs |> pushIf nameTaken .alreadyExists |> pushIf inUse .branchInUse
                  |> pushIf true .notFound
                (es, none)
        else match wtOpts.target? with
          | none => ([.invalidInput], none)
          | some sp =>
            let br : RefName := { raw := sp }
            match r.branches.get? br with
            | some cid =>
              let es := pushIf (!wtOpts.force && branchCheckedOut r br) .branchInUse pathErrs
              let t := commitTree r cid
              let nw : WorktreeState := { head := .attached br (some cid), index := t, files := t }
              (es, some { r with worktrees := r.worktrees.insert wtOpts.path nw })
            | none =>
              match resolveRev r srcWt? sp with
              | none => (pushIf true .notFound pathErrs, none)
              | some cid =>
                let t := commitTree r cid
                let nw : WorktreeState := { head := .detached cid, index := t, files := t }
                (pathErrs, some { r with worktrees := r.worktrees.insert wtOpts.path nw })
      if !errs.isEmpty then
        checkMut env opts exempt? w w' res (fun _ => false) errs exemptPath?
      else match repo'? with
        | none => false
        | some r' =>
          let exp : WorldState := {
            repos := w.repos.insert cd r'
            otherPaths := w.otherPaths.erase wtOpts.path
          }
          checkMut env opts exempt? w w' res (fun _ => worldEq exp w') [] exemptPath?

private def stepWorktreeRemoveCore (env : Env) (w w' : WorldState)
    (repoPath wtPath : ByteArray) (force : Bool) (opts : GitOptions)
    (res : Except GitError Unit) : Bool :=
  if !validAbsPath repoPath || !validAbsPath wtPath || !validGitOptions opts then
    isInvalidRes res && worldEq w w'
  else
    let loc? := locateRepo w repoPath
    let exempt? := loc?.map Prod.fst
    match loc? with
    | none => checkMut env opts none w w' res (fun _ => false) [missingRepoErr w repoPath]
    | some (cd, r, _) =>
      match r.worktrees.get? wtPath with
      | none => checkMut env opts exempt? w w' res (fun _ => false) [.notFound]
      | some targetWt =>
        if wtPath == r.mainPath || targetWt.isLocked then
          checkMut env opts exempt? w w' res (fun _ => false) [.branchInUse]
        else if !force && !targetWt.isPrunable && !(expectedStatus r targetWt).isEmpty then
          checkMut env opts exempt? w w' res (fun _ => false) [.dirtyWorktree]
        else
          let exp := setRepo w cd { r with worktrees := r.worktrees.erase wtPath }
          checkMut env opts exempt? w w' res (fun _ => worldEq exp w') []

private def allErrorVariants : List GitError :=
  [
    .invalidInput, .toolNotFound, .notARepo, .notFound, .alreadyExists, .dirtyWorktree,
    .nothingToCommit, .branchInUse, .conflict, .outputTooLarge, .timedOut, .commandFailed
  ]

/-- Check whether transitioning from valid state `w` to valid state `w'` with result `out` under fault profile `env` obeys the behavioral contract of `op`. -/
def step {α ε : Type} [BEq α] [BEq ε] (env : Env) (w w' : WorldState) (op : Op α ε)
    (out : Outcome α ε) : Bool :=
  if !w.isValid || !w'.isValid then
    false
  else match op, out with
    | .init path bare initialBranch? opts, .unit res =>
      if !validAbsPath path || !initialBranch?.all validRefName || !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else if w.otherPaths.get? path == some .file || isWorktreeFile w path ||
          hasFileAncestor w path then
        checkMut env opts none w w' res (fun _ => false) [.alreadyExists] none
      else
        let findNewCd : Option ByteArray :=
          w'.repos.fold (init := none) fun acc cd r' =>
            match acc with
            | some _ => acc
            | none => if !w.repos.contains cd && r'.mainPath == path then some cd else none
        let validFreshRepo (cd : ByteArray) (allowInitialFiles : Bool) (r' : RepoState) : Bool :=
          validAbsPath cd && !w.repos.contains cd && r'.mainPath == path &&
            r'.commits.isEmpty && r'.branches.isEmpty && r'.worktrees.size == 1 &&
            match r'.worktrees.get? path with
            | some wt =>
              match wt.head with
              | .attached br none =>
                validRefName br &&
                  initialBranch?.all (· == br) &&
                  wt.isBare == bare &&
                  !wt.isLocked && wt.lockReason.isNone &&
                  !wt.isPrunable && wt.pruneReason.isNone &&
                  wt.index.isEmpty &&
                  (if !bare && allowInitialFiles then true else wt.files.isEmpty && wt.emptyDirs.isEmpty)
              | _ => false
            | none => false
        match findInitTarget w path bare with
        | .reinit cd =>
          checkMut env opts (some cd) w w' res (fun _ => worldEq w w') [] none
        | .convertBare cd r =>
          let okBody (_ : Unit) : Bool :=
            match r.worktrees.get? r.mainPath with
            | none => false
            | some mainWt =>
              let bareWt : WorktreeState :=
                { mainWt with isBare := true, index := {}, files := {}, emptyDirs := {} }
              worldEq (setWorktree w cd r r.mainPath bareWt) w'
          checkMut env opts (some cd) w w' res okBody [] none
        | .freshOnNonBare existCd existR =>
          let newCd? := findNewCd
          let singlePathOk := isSinglePathRepo path w' newCd?
          if opts.timeoutMs == some 0 then
            isTimedOutRes res && worldEq w w'
          else match res with
            | .error e =>
              let faultAllowed := match e with
                | .timedOut => env.timedOut && opts.timeoutMs.isSome
                | .commandFailed => env.hostFailure
                | .toolNotFound => !env.toolAvailable && worldEq w w'
                | _ => false
              faultAllowed && singlePathOk &&
                otherReposPreserved2 newCd? (some existCd) w.repos w'.repos &&
                mapEq (· == ·) w.otherPaths w'.otherPaths
            | .ok () =>
              env.toolAvailable && singlePathOk &&
                otherReposPreserved2 newCd? (some existCd) w.repos w'.repos &&
                mapEq (· == ·) w.otherPaths w'.otherPaths &&
                match newCd? with
                | none => false
                | some cd =>
                  (w'.repos.get? cd).any (validFreshRepo cd false) &&
                    match existR.worktrees.get? path, w'.repos.get? existCd with
                    | some oldWt, some existR' =>
                      existR.mainPath == existR'.mainPath &&
                        mapEq commitNodeEq existR.commits existR'.commits &&
                        mapEq (· == ·) existR.branches existR'.branches &&
                        otherMapPreserved worktreeEq (some path) existR.worktrees existR'.worktrees &&
                        match existR'.worktrees.get? path with
                        | none => false
                        | some newWt =>
                          oldWt.head == newWt.head && oldWt.isBare == newWt.isBare &&
                            oldWt.isLocked == newWt.isLocked && oldWt.lockReason == newWt.lockReason &&
                            oldWt.isPrunable == newWt.isPrunable && oldWt.pruneReason == newWt.pruneReason &&
                            fileMapEq oldWt.index newWt.index && fileMapSubset oldWt.files newWt.files
                    | _, _ => false
        | .fresh allowInitialFiles =>
          let newCd? := findNewCd
          isSinglePathRepo path w' newCd? &&
            checkMut env opts newCd? w w' res (fun _ =>
              match newCd? with
              | none => false
              | some cd =>
                match w'.repos.get? cd with
                | none => false
                | some r' =>
                  validFreshRepo cd allowInitialFiles r' &&
                    otherMapPreserved repoEq (some cd) w.repos w'.repos &&
                    mapEq (· == ·) (w.otherPaths.erase path) w'.otherPaths) [] (some path)
    | .isRepo repoPath opts, .bool res =>
      if !validAbsPath repoPath || !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else
        checkRead env opts w w' res (· == (locateRepo w repoPath).isSome) none
    | .repoRoot repoPath opts, .bytes res =>
      if !validAbsPath repoPath || !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkRead env opts w w' res (fun _ => false) (some (missingRepoErr w repoPath))
        | some (_, _, some (wtPath, wt)) =>
          if wt.isBare then checkRead env opts w w' res (fun _ => false) (some .notARepo)
          else checkRead env opts w w' res (fun p => p == wtPath && opts.maxOutputBytes.all (p.size ≤ ·)) none
        | some (_, _, none) => checkRead env opts w w' res (fun _ => false) (some .notARepo)
    | .commonDir repoPath opts, .bytes res =>
      if !validAbsPath repoPath || !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkRead env opts w w' res (fun _ => false) (some (missingRepoErr w repoPath))
        | some (cd, _, _) =>
          checkRead env opts w w' res (fun p => p == cd && opts.maxOutputBytes.all (p.size ≤ ·)) none
    | .headState repoPath opts, .head res =>
      if !validAbsPath repoPath || !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkRead env opts w w' res (fun _ => false) (some (missingRepoErr w repoPath))
        | some (_, r, wt?) =>
          let target? := (wt?.map Prod.snd) <|> r.worktrees.get? r.mainPath
          match target? with
          | none => checkRead env opts w w' res (fun _ => false) (some .notARepo)
          | some wt => checkRead env opts w w' res (· == wt.head) none
    | .revParseCommit repoPath rev opts, .commit res =>
      if !validAbsPath repoPath || !validRev rev || !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkRead env opts w w' res (fun _ => false) (some (missingRepoErr w repoPath))
        | some (_, r, wt?) =>
          let target? := (wt?.map Prod.snd) <|> r.worktrees.get? r.mainPath
          match resolveRev r target? rev with
          | none => checkRead env opts w w' res (fun _ => false) (some .notFound)
          | some cid =>
            checkRead env opts w w' res (fun c => c == cid && opts.maxOutputBytes.all (c.hex.toUTF8.size ≤ ·)) none
    | .isAncestor repoPath ancestor descendant opts, .bool res =>
      if !validAbsPath repoPath || !validCommitId ancestor || !validCommitId descendant ||
          !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkRead env opts w w' res (fun _ => false) (some (missingRepoErr w repoPath))
        | some (_, r, _) =>
          if !r.commits.contains ancestor || !r.commits.contains descendant then
            checkRead env opts w w' res (fun _ => false) (some .notFound)
          else
            checkRead env opts w w' res (· == isAncestorRel r ancestor descendant) none
    | .mergeBase? repoPath a b opts, .optCommit res =>
      if !validAbsPath repoPath || !validCommitId a || !validCommitId b ||
          !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkRead env opts w w' res (fun _ => false) (some (missingRepoErr w repoPath))
        | some (_, r, _) =>
          if !r.commits.contains a || !r.commits.contains b then
            checkRead env opts w w' res (fun _ => false) (some .notFound)
          else
            checkRead env opts w w' res (validMergeBase r a b) none
    | .status repoPath opts, .status res =>
      if !validAbsPath repoPath || !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkRead env opts w w' res (fun _ => false) (some (missingRepoErr w repoPath))
        | some (_, r, some (_, wt)) =>
          if wt.isBare then checkRead env opts w w' res (fun _ => false) (some .notARepo)
          else checkRead env opts w w' res (sameSet (expectedStatus r wt)) none
        | some (_, _, none) => checkRead env opts w w' res (fun _ => false) (some .notARepo)
    | .diffNameStatus repoPath revA revB? paths opts, .diff res =>
      if !validAbsPath repoPath || !validRev revA || !revB?.all validRev ||
          !paths.all validRelPath || !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkRead env opts w w' res (fun _ => false) (some (missingRepoErr w repoPath))
        | some (_, r, wt?) =>
          let target? := (wt?.map Prod.snd) <|> r.worktrees.get? r.mainPath
          match revB? with
          | some revB =>
            match resolveRev r target? revA, resolveRev r target? revB with
            | some cA, some cB =>
              let exp := expectedDiffTrees (commitTree r cA) (commitTree r cB) paths
              checkRead env opts w w' res (sameSet exp) none
            | _, _ => checkRead env opts w w' res (fun _ => false) (some .notFound)
          | none =>
            match wt? with
            | some (_, wt) =>
              if wt.isBare then
                checkRead env opts w w' res (fun _ => false) (some .notARepo)
              else match resolveRev r (some wt) revA with
                | none => checkRead env opts w w' res (fun _ => false) (some .notFound)
                | some cA =>
                  let exp := expectedDiffWorktree (commitTree r cA) wt paths
                  checkRead env opts w w' res (sameSet exp) none
            | none => checkRead env opts w w' res (fun _ => false) (some .notARepo)
    | .showFile? repoPath rev relPath opts, .optBytes res =>
      if !validAbsPath repoPath || !validRev rev || !validRelPath relPath ||
          !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkRead env opts w w' res (fun _ => false) (some (missingRepoErr w repoPath))
        | some (_, r, wt?) =>
          let target? := (wt?.map Prod.snd) <|> r.worktrees.get? r.mainPath
          match resolveRev r target? rev with
          | none => checkRead env opts w w' res (fun _ => false) (some .notFound)
          | some cid =>
            checkRead env opts w w' res (fun out? =>
              out? == (commitTree r cid).get? relPath &&
                out?.all fun b => opts.maxOutputBytes.all (b.size ≤ ·)) none
    | .add repoPath paths all opts, .unit res =>
      if !validAbsPath repoPath || paths.isEmpty != all || !paths.all validRelPath ||
          !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkMut env opts none w w' res (fun _ => false) [missingRepoErr w repoPath]
        | some (cd, r, some (wtPath, wt)) =>
          if wt.isBare then
            checkMut env opts (some cd) w w' res (fun _ => false) [.notARepo]
          else
            let known := allKeys [wt.index, wt.files]
            let wtDirs := allWtDirs wt.files wt.emptyDirs
            let dotGit := ".git".toUTF8
            let definitelyMatches (f : ByteArray) : Bool :=
              known.fold (init := false) (fun ok k => ok || isPathUnder f k) ||
                wtDirs.contains f || f == dotGit
            let isDotGitSub (f : ByteArray) : Bool :=
              wtPath == r.mainPath && (relSuffix? dotGit f).isSome
            let definitelyMissing := paths.any fun f => !definitelyMatches f && !isDotGitSub f
            let maybeMissing := paths.any fun f => !definitelyMatches f && isDotGitSub f
            let newIndex := known.fold (init := ({} : FileMap)) fun acc k =>
              let src? := if matchesPathFilters paths k then wt.files.get? k else wt.index.get? k
              match src? with
              | some v => acc.insert k v
              | none => acc
            let exp := setWorktree w cd r wtPath { wt with index := newIndex }
            if !paths.isEmpty && definitelyMissing then
              checkMut env opts (some cd) w w' res (fun _ => false) [.notFound]
            else if !paths.isEmpty && maybeMissing then
              checkMut env opts (some cd) w w' res (fun _ => worldEq exp w') [] ||
                checkMut env opts (some cd) w w' res (fun _ => false) [.notFound]
            else
              checkMut env opts (some cd) w w' res (fun _ => worldEq exp w') []
        | some (cd, _, none) =>
          checkMut env opts (some cd) w w' res (fun _ => false) [.notARepo]
    | .commit repoPath commitOpts opts, .commit res =>
      if !validAbsPath repoPath || !validCommitOptions commitOpts || !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none =>
          checkMut env opts none w w' res (fun _ => false) [missingRepoErr w repoPath]
            (allowOutputTooLarge := true)
        | some (cd, r, some (wtPath, wt)) =>
          if wt.isBare then
            checkMut env opts (some cd) w w' res (fun _ => false) [.notARepo]
              (allowOutputTooLarge := true)
          else
            let nothing := !commitOpts.allowEmpty && fileMapEq wt.index (headTree r wt)
            let refCollides := match wt.head with
              | .attached br none => branchCollides r.branches br
              | _ => false
            let errs := [] |> pushIf nothing .nothingToCommit |> pushIf refCollides .alreadyExists
            if !errs.isEmpty then
              checkMut env opts (some cd) w w' res (fun _ => false) errs
                (allowOutputTooLarge := true)
            else
              checkMut env opts (some cd) w w' res (fun cid =>
                let parents := (headCommit? wt.head).toList
                let node : CommitNode := {
                  parents
                  tree := wt.index
                  message := commitOpts.message
                  authorName := commitOpts.authorName
                  authorEmail := commitOpts.authorEmail
                  committerName := commitOpts.committerName?.getD commitOpts.authorName
                  committerEmail := commitOpts.committerEmail?.getD commitOpts.authorEmail
                }
                let cidOk := validCommitId cid && match r.commits.get? cid with
                  | none => true
                  | some existing => commitNodeEq existing node
                if !cidOk then false
                else
                  let r1 := { r with commits := r.commits.insert cid node }
                  let r2 := match wt.head with
                    | .attached br _ => updateBranchHeads r1 br cid
                    | .detached _ =>
                      { r1 with worktrees := r1.worktrees.insert wtPath { wt with head := .detached cid } }
                  worldEq (setRepo w cd r2) w') [] (allowOutputTooLarge := true)
        | some (cd, _, none) =>
          checkMut env opts (some cd) w w' res (fun _ => false) [.notARepo]
            (allowOutputTooLarge := true)
    | .createBranch repoPath branch startPoint? force opts, .unit res =>
      if !validAbsPath repoPath || !validRefName branch || !startPoint?.all validRev ||
          !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkMut env opts none w w' res (fun _ => false) [missingRepoErr w repoPath]
        | some (cd, r, wt?) =>
          let target? := (wt?.map Prod.snd) <|> r.worktrees.get? r.mainPath
          let resolved? := resolveRev r target? (startPoint?.getD "HEAD")
          let existsBr := r.branches.contains branch
          let collides := branchCollides r.branches branch
          let errs := []
            |> pushIf ((existsBr && !force) || collides) .alreadyExists
            |> pushIf (existsBr && branchCheckedOut r branch) .branchInUse
            |> pushIf resolved?.isNone .notFound
          if !errs.isEmpty then
            checkMut env opts (some cd) w w' res (fun _ => false) errs
          else match resolved? with
            | none => false
            | some cid =>
              let exp := setRepo w cd (updateBranchHeads r branch cid)
              checkMut env opts (some cd) w w' res (fun _ => worldEq exp w') []
    | .deleteBranch repoPath branch force opts, .unit res =>
      if !validAbsPath repoPath || !validRefName branch || !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkMut env opts none w w' res (fun _ => false) [missingRepoErr w repoPath]
        | some (cd, r, wt?) =>
          if branchCheckedOut r branch then
            checkMut env opts (some cd) w w' res (fun _ => false) [.branchInUse]
          else match r.branches.get? branch with
            | none => checkMut env opts (some cd) w w' res (fun _ => false) [.notFound]
            | some branchCid =>
              let target? := (wt?.map Prod.snd) <|> r.worktrees.get? r.mainPath
              let merged := match target?.bind fun wt => headCommit? wt.head with
                | some headCid => isAncestorRel r branchCid headCid
                | none => false
              if !force && !merged then
                checkMut env opts (some cd) w w' res (fun _ => false) [.dirtyWorktree]
              else
                let exp := setRepo w cd (clearBareBranchHeads r branch)
                checkMut env opts (some cd) w w' res (fun _ => worldEq exp w') []
    | .switch repoPath target force opts, .unit res =>
      if !validAbsPath repoPath || !validSwitchTarget target || !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkMut env opts none w w' res (fun _ => false) [missingRepoErr w repoPath]
        | some (cd, r, some (wtPath, wt)) =>
          if wt.isBare then
            checkMut env opts (some cd) w w' res (fun _ => false) [.notARepo]
          else
            let curTree := headTree r wt
            let sameBranch (br : RefName) : Bool :=
              match wt.head with
              | .attached cur _ => cur == br
              | .detached _ => false
            let (planErrs, plan?) : List GitError × Option (RepoState × HeadState × FileMap) :=
              match target with
              | .branch br =>
                match r.branches.get? br with
                | none => ([.notFound], none)
                | some cid =>
                  if !sameBranch br && branchCheckedOut r br then ([.branchInUse], none)
                  else ([], some (r, .attached br (some cid), commitTree r cid))
              | .create br startPoint? resetBranch =>
                let existing? := r.branches.get? br
                let collides := branchCollides r.branches br
                let inUse := existing?.isSome && !sameBranch br && branchCheckedOut r br
                match startPoint? with
                | some sp =>
                  let resolved? := resolveRev r (some wt) sp
                  let es := []
                    |> pushIf ((existing?.isSome && !resetBranch) || collides) .alreadyExists
                    |> pushIf inUse .branchInUse
                    |> pushIf resolved?.isNone .notFound
                  let p? := resolved?.map fun cid =>
                    (updateBranchHeads r br cid, .attached br (some cid), commitTree r cid)
                  (es, p?)
                | none =>
                  match headCommit? wt.head with
                  | some cid =>
                    let es := []
                      |> pushIf ((existing?.isSome && !resetBranch) || collides) .alreadyExists
                      |> pushIf inUse .branchInUse
                    (es, some (updateBranchHeads r br cid, .attached br (some cid), commitTree r cid))
                  | none =>
                    match existing? with
                    | some existingCid =>
                      let es := []
                        |> pushIf (!resetBranch) .alreadyExists
                        |> pushIf inUse .branchInUse
                      (es, some (r, .attached br (some existingCid), curTree))
                    | none => ([], some (r, .attached br none, curTree))
              | .detach rev =>
                match resolveRev r (some wt) rev with
                | none => ([.notFound], none)
                | some cid => ([], some (r, .detached cid, commitTree r cid))
            if !planErrs.isEmpty then
              checkMut env opts (some cd) w w' res (fun _ => false) planErrs
            else match plan? with
              | none => false
              | some (r1, newHead, tgtTree) =>
                if !force && switchWouldClobber curTree tgtTree wt then
                  checkMut env opts (some cd) w w' res (fun _ => false) [.dirtyWorktree]
                else
                  let resetWt := force && !(target matches .create _ none _)
                  let (newIndex, newFiles) := applySwitchTrees curTree tgtTree wt resetWt
                  let wtExp := { wt with head := newHead, index := newIndex, files := newFiles }
                  checkMut env opts (some cd) w w' res
                    (fun _ => worldEqWithFlexEmptyDirs w cd r1 wtPath wt wtExp w') []
        | some (cd, _, none) =>
          checkMut env opts (some cd) w w' res (fun _ => false) [.notARepo]
    | .reset repoPath mode rev opts, .unit res =>
      if !validAbsPath repoPath || !validRev rev || !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkMut env opts none w w' res (fun _ => false) [missingRepoErr w repoPath]
        | some (cd, r, wt?) =>
          let target? := wt? <|> (r.worktrees.get? r.mainPath).map (r.mainPath, ·)
          match target? with
          | none => checkMut env opts (some cd) w w' res (fun _ => false) [.notARepo]
          | some (wtPath, wt) =>
            match resolveRev r (some wt) rev with
            | none => checkMut env opts (some cd) w w' res (fun _ => false) [.notFound]
            | some cid =>
              if (wt.isBare && mode != .soft) || (wt?.isNone && mode == .hard) then
                checkMut env opts (some cd) w w' res (fun _ => false) [.notARepo]
              else if (match wt.head with | .attached br none => branchCollides r.branches br | _ => false) then
                checkMut env opts (some cd) w w' res (fun _ => false) [.alreadyExists]
              else
                let tgtTree := commitTree r cid
                let r1 := match wt.head with
                  | .attached br _ => updateBranchHeads r br cid
                  | .detached _ =>
                    { r with worktrees := r.worktrees.insert wtPath { wt with head := .detached cid } }
                let wt1 := (r1.worktrees.get? wtPath).getD wt
                match mode with
                | .soft =>
                  checkMut env opts (some cd) w w' res (fun _ => worldEq (setWorktree w cd r1 wtPath wt1) w') []
                | .mixed =>
                  let wt2 := { wt1 with index := tgtTree }
                  checkMut env opts (some cd) w w' res (fun _ => worldEq (setWorktree w cd r1 wtPath wt2) w') []
                | .hard =>
                  let wt2 := { wt1 with index := tgtTree, files := applyHardResetFiles tgtTree wt1 }
                  checkMut env opts (some cd) w w' res
                    (fun _ => worldEqWithFlexEmptyDirs w cd r1 wtPath wt1 wt2 w') []
    | .listWorktrees repoPath opts, .worktrees res =>
      if !validAbsPath repoPath || !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkRead env opts w w' res (fun _ => false) (some (missingRepoErr w repoPath))
        | some (_, r, _) => checkRead env opts w w' res (sameSet (expectedWorktrees r)) none
    | .worktreeAdd repoPath wtOpts opts, .unit res =>
      stepWorktreeAddCore env w w' repoPath wtOpts opts res
    | .worktreeRemove repoPath wtPath force opts, .unit res =>
      stepWorktreeRemoveCore env w w' repoPath wtPath force opts res
    | .withWorktree repoPath wtOpts opts cleanupEnv trace, .withWorktree res =>
      let cleanTrace :=
        trace.calls == 0 && trace.path?.isNone && trace.pre?.isNone &&
          trace.result?.isNone && worldEq trace.post w
      if trace.calls > 1 then
        false
      else match trace.pre? with
        | none =>
          match res with
          | .err e => cleanTrace && stepWorktreeAddCore env w w' repoPath wtOpts opts (.error e)
          | _ => false
        | some pre =>
          if trace.calls != 1 || trace.path? != some wtOpts.path ||
              !pre.isValid || !trace.post.isValid ||
              !stepWorktreeAddCore env w pre repoPath wtOpts opts (.ok ()) then
            false
          else
            let exempt? := (locateRepo trace.post repoPath).map Prod.fst
            match trace.result?, res with
            | some (.ok expected), .ok actual =>
              expected == actual &&
                stepWorktreeRemoveCore cleanupEnv trace.post w' repoPath wtOpts.path true opts (.ok ())
            | some (.ok _), .err ce =>
              stepWorktreeRemoveCore cleanupEnv trace.post w' repoPath wtOpts.path true opts (.error ce)
            | some (.ok _), .threw _ =>
              cleanupEnv.hostFailure && otherStatePreserved exempt? none trace.post w'
            | some (.error expectedErr), .threw actualErr =>
              expectedErr == actualErr &&
                (stepWorktreeRemoveCore cleanupEnv trace.post w' repoPath wtOpts.path true opts (.ok ()) ||
                  allErrorVariants.any (fun ce =>
                    stepWorktreeRemoveCore cleanupEnv trace.post w' repoPath wtOpts.path true opts (.error ce)) ||
                  (cleanupEnv.hostFailure && otherStatePreserved exempt? none trace.post w'))
            | _, _ => false
    | _, _ => false

end LeanSweProofs.Io.Git.Model
