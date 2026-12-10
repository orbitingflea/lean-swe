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
default initial branch naming and canonical `commonDir` selection (`init`; re-init matches by
`mainPath`, or `commonDir` when `bare = true`), lowest-common-ancestor tie
breaking (`mergeBase?`), and output traversal order (`status`, `diffNameStatus`, `listWorktrees`)
remain intentionally unconstrained beyond their logical contracts. Operational faults
(`.toolNotFound`, `.outputTooLarge`, `.timedOut`, and `.commandFailed`) are gated strictly behind
the explicit boolean flags in `Env`, except that `opts.timeoutMs = some 0` yields `.error .timedOut`
with unchanged state immediately after input validation.
-/

namespace LeanSweProofs.Io.Git.Model

open LeanSwe.Io.Git

/-- Map from normalized repository-relative file path bytes to raw blob bytes. -/
abbrev FileMap := Std.HashMap ByteArray ByteArray

/-- Logical state of a single commit vertex in a repository DAG. -/
structure CommitNode where
  parents : List CommitId := []
  tree : FileMap := {}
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

private def isIdentContentByte (b : UInt8) : Bool :=
  0x21 ≤ b && b ≤ 0x7E &&
    b != 0x22 && b != 0x27 && b != 0x2C && b != 0x3A &&
    b != 0x3B && b != 0x3C && b != 0x3E && b != 0x5C

private def validIdent (s : String) : Bool :=
  let bs := s.toUTF8
  !bs.isEmpty && !anyByte bs (· == 0) && anyByte bs isIdentContentByte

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

private def fileMapEq (a b : FileMap) : Bool :=
  mapEq (· == ·) a b

private def commitNodeEq (a b : CommitNode) : Bool :=
  a.parents == b.parents && fileMapEq a.tree b.tree

private def worktreeEq (a b : WorktreeState) : Bool :=
  a.head == b.head && a.isBare == b.isBare && a.isLocked == b.isLocked &&
    a.lockReason == b.lockReason && a.isPrunable == b.isPrunable &&
    a.pruneReason == b.pruneReason && fileMapEq a.index b.index && fileMapEq a.files b.files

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
  fm.fold (init := true) fun acc k _ => acc && validRelPath k

private def RepoState.isValid (r : RepoState) : Bool :=
  validAbsPath r.mainPath &&
    r.worktrees.contains r.mainPath &&
    r.commits.fold (init := true) (fun acc cid node =>
      acc && validCommitId cid && noDup node.parents.toArray &&
        node.parents.all r.commits.contains && validFileMap node.tree) &&
    isAcyclic r.commits &&
    r.branches.fold (init := true) (fun acc br cid =>
      acc && validRefName br && r.commits.contains cid) &&
    r.worktrees.fold (init := true) fun acc wtPath wt =>
      let headOk := match wt.head with
        | .attached br (some cid) => validRefName br && r.branches.get? br == some cid
        | .attached br none => validRefName br && !r.branches.contains br
        | .detached cid => r.commits.contains cid
      let bareOk := !wt.isBare || (wt.index.isEmpty && wt.files.isEmpty)
      acc && validAbsPath wtPath && headOk && bareOk &&
        validFileMap wt.index && validFileMap wt.files

private def WorldState.isValid (w : WorldState) : Bool :=
  let (ok, _) := w.repos.fold (init := (true, ({} : Std.HashSet ByteArray))) fun (acc, seen) cd r =>
    if !acc || !validAbsPath cd || !r.isValid then
      (false, seen)
    else
      r.worktrees.fold (init := (true, seen)) fun (okWt, s) wtPath _ =>
        if !okWt || s.contains wtPath then (false, s) else (true, s.insert wtPath)
  ok && w.otherPaths.fold (init := true) fun acc p _ => acc && validAbsPath p

private def relSuffix? (base child : ByteArray) : Option ByteArray :=
  if base == "/".toUTF8 && child.size > 1 && child[0]? == some 0x2F then
    some (child.extract 1 child.size)
  else if base.size < child.size && startsWithBytes child base && child[base.size]? == some 0x2F then
    some (child.extract (base.size + 1) child.size)
  else
    none

private def isPathUnder (base child : ByteArray) : Bool :=
  base == child || (relSuffix? base child).isSome

private def isWorktreeFile (w : WorldState) (path : ByteArray) : Bool :=
  w.repos.fold (init := false) fun acc _ r =>
    acc || r.worktrees.fold (init := false) fun accWt wtPath wt =>
      accWt || (!wt.isBare && match relSuffix? wtPath path with
        | some rel => wt.files.contains rel
        | none => false)

private def locateRepo (w : WorldState) (repoPath : ByteArray) :
    Option (ByteArray × RepoState × Option (ByteArray × WorktreeState)) :=
  match w.repos.get? repoPath with
  | some r =>
    match r.worktrees.get? repoPath with
    | some wt => some (repoPath, r, some (repoPath, wt))
    | none => some (repoPath, r, none)
  | none =>
    let best := w.repos.fold (init := none) fun acc cd r =>
      r.worktrees.fold (init := acc) fun cur wtPath wt =>
        let matched := wtPath == repoPath || (!wt.isBare && isPathUnder wtPath repoPath)
        if !matched then cur
        else match cur with
          | none => some (cd, r, wtPath, wt)
          | some (_, _, bestPath, _) =>
            if wtPath.size > bestPath.size then some (cd, r, wtPath, wt) else cur
    best.bind fun (cd, r, wtPath, wt) =>
      match relSuffix? wtPath repoPath with
      | some rel =>
        if w.otherPaths.get? repoPath == some .file || wt.files.contains rel then none
        else some (cd, r, some (wtPath, wt))
      | none => some (cd, r, some (wtPath, wt))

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

private def resolveBaseRev (r : RepoState) (wt? : Option WorktreeState) (base : String) :
    Option CommitId :=
  if base == "HEAD" || base == "@" then
    wt?.bind fun wt => headCommit? wt.head
  else if let some cid := r.branches.get? { raw := base } then
    some cid
  else if let some short := base.dropPrefix? "refs/heads/" then
    r.branches.get? { raw := short.toString }
  else if validCommitId { hex := base } && r.commits.contains { hex := base } then
    some { hex := base }
  else
    let bs := base.toUTF8
    if bs.size ≥ 4 && allBytes bs isLowerHex then
      let matches_ := r.commits.fold (init := #[]) fun acc cid _ =>
        if cid.hex.startsWith base then acc.push cid else acc
      if h : matches_.size = 1 then some matches_[0] else none
    else
      none

/-- Resolve a local revision expression (`HEAD`, `@`, branch name, `refs/heads/...`, full or unique hex prefix, and `~`/`^` ancestry suffixes). -/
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
    acc || match wt.head with
      | .attached b _ => b == br
      | .detached _ => false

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

private def switchWouldClobber (curTree tgtTree : FileMap) (wt : WorktreeState) : Bool :=
  (allKeys [curTree, tgtTree, wt.index, wt.files]).fold (init := false) fun dirty p =>
    if dirty then true
    else
      let c := curTree.get? p
      let t := tgtTree.get? p
      let i := wt.index.get? p
      let f := wt.files.get? p
      if c == t then false
      else !(i == c && f == c) && !(i == t && f == t) && !(t.isNone && i == c && f.isNone)

private def applyHardResetFiles (tgtTree : FileMap) (wt : WorktreeState) : FileMap :=
  (allKeys [tgtTree, wt.index, wt.files]).fold (init := {}) fun acc p =>
    match tgtTree.get? p with
    | some v => acc.insert p v
    | none =>
      if wt.index.contains p then acc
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
      if curTree.get? p == tgtTree.get? p then
        let ix' := match wt.index.get? p with | some v => ix.insert p v | none => ix
        let fl' := match wt.files.get? p with | some v => fl.insert p v | none => fl
        (ix', fl')
      else match tgtTree.get? p with
        | some v => (ix.insert p v, fl.insert p v)
        | none => (ix, fl)

private def pathOccupiedByRepo (w : WorldState) (path : ByteArray) : Bool :=
  w.repos.contains path ||
    w.repos.fold (init := false) fun acc _ r => acc || r.worktrees.contains path

private def missingRepoErr (w : WorldState) (repoPath : ByteArray) : GitError :=
  match w.otherPaths.get? repoPath with
  | some .emptyDir | some .nonEmptyDir | some .file => .notARepo
  | none => if isWorktreeFile w repoPath then .notARepo else .notFound

private def findInitRepo (w : WorldState) (path : ByteArray) (bare : Bool) :
    Option (ByteArray × RepoState) :=
  w.repos.fold (init := none) fun acc cd r =>
    match acc with
    | some _ => acc
    | none => if r.mainPath == path || (bare && cd == path) then some (cd, r) else none

private def isTimedOutRes {β : Type} : Except GitError β → Bool
  | .error .timedOut => true
  | _ => false

private def checkFault (env : Env) (opts : GitOptions) (mutating : Bool)
    (exemptCd? exemptPath? : Option ByteArray) (w w' : WorldState) (err : GitError) :
    Option Bool :=
  match err with
  | .timedOut =>
    if env.timedOut && opts.timeoutMs.isSome then
      some (if mutating then otherStatePreserved exemptCd? exemptPath? w w' else worldEq w w')
    else
      some false
  | .outputTooLarge =>
    if env.outputLimitHit && opts.maxOutputBytes.isSome then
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
    (expectedErr? : Option GitError) (exemptPath? : Option ByteArray := none) : Bool :=
  if opts.timeoutMs == some 0 then
    isTimedOutRes res && worldEq w w'
  else match res with
    | .error e =>
      match checkFault env opts true exemptCd? exemptPath? w w' e with
      | some ok => ok
      | none => worldEq w w' && expectedErr? == some e
    | .ok v =>
      env.toolAvailable && expectedErr?.isNone && body v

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
      checkMut env opts none w w' res (fun _ => false) (some (missingRepoErr w repoPath))
        (some wtOpts.path)
    | some (cd, r, wt?) =>
      let blocked := pathOccupiedByRepo w wtOpts.path ||
        match w.otherPaths.get? wtOpts.path with
        | some .file | some .nonEmptyDir => true
        | some .emptyDir | none => false
      if blocked then
        checkMut env opts exempt? w w' res (fun _ => false) (some .alreadyExists) (some wtOpts.path)
      else
        let next? : Except GitError RepoState :=
          if wtOpts.detach then
            match resolveRev r (wt?.map Prod.snd) (wtOpts.target?.getD "HEAD") with
            | none => .error .notFound
            | some cid =>
              let t := commitTree r cid
              let nw : WorktreeState := { head := .detached cid, index := t, files := t }
              .ok { r with worktrees := r.worktrees.insert wtOpts.path nw }
          else if let some br := wtOpts.newBranch? then
            if r.branches.contains br then
              .error .alreadyExists
            else match wtOpts.target? with
              | some sp =>
                match resolveRev r (wt?.map Prod.snd) sp with
                | none => .error .notFound
                | some cid =>
                  let t := commitTree r cid
                  let r1 := updateBranchHeads r br cid
                  let nw : WorktreeState := { head := .attached br (some cid), index := t, files := t }
                  .ok { r1 with worktrees := r1.worktrees.insert wtOpts.path nw }
              | none =>
                match wt?.bind fun p => headCommit? p.2.head with
                | some cid =>
                  let t := commitTree r cid
                  let r1 := updateBranchHeads r br cid
                  let nw : WorktreeState := { head := .attached br (some cid), index := t, files := t }
                  .ok { r1 with worktrees := r1.worktrees.insert wtOpts.path nw }
                | none =>
                  let nw : WorktreeState := { head := .attached br none }
                  .ok { r with worktrees := r.worktrees.insert wtOpts.path nw }
          else match wtOpts.target? with
            | none => .error .invalidInput
            | some sp =>
              let br : RefName := { raw := sp }
              match r.branches.get? br with
              | some cid =>
                if !wtOpts.force && branchCheckedOut r br then
                  .error .branchInUse
                else
                  let t := commitTree r cid
                  let nw : WorktreeState := { head := .attached br (some cid), index := t, files := t }
                  .ok { r with worktrees := r.worktrees.insert wtOpts.path nw }
              | none =>
                match resolveRev r (wt?.map Prod.snd) sp with
                | none => .error .notFound
                | some cid =>
                  let t := commitTree r cid
                  let nw : WorktreeState := { head := .detached cid, index := t, files := t }
                  .ok { r with worktrees := r.worktrees.insert wtOpts.path nw }
        match next? with
        | .error e =>
          checkMut env opts exempt? w w' res (fun _ => false) (some e) (some wtOpts.path)
        | .ok r' =>
          let exp : WorldState := {
            repos := w.repos.insert cd r'
            otherPaths := w.otherPaths.erase wtOpts.path
          }
          checkMut env opts exempt? w w' res (fun _ => worldEq exp w') none (some wtOpts.path)

private def stepWorktreeRemoveCore (env : Env) (w w' : WorldState)
    (repoPath wtPath : ByteArray) (force : Bool) (opts : GitOptions)
    (res : Except GitError Unit) : Bool :=
  if !validAbsPath repoPath || !validAbsPath wtPath || !validGitOptions opts then
    isInvalidRes res && worldEq w w'
  else
    let loc? := locateRepo w repoPath
    let exempt? := loc?.map Prod.fst
    match loc? with
    | none => checkMut env opts none w w' res (fun _ => false) (some (missingRepoErr w repoPath))
    | some (cd, r, _) =>
      match r.worktrees.get? wtPath with
      | none => checkMut env opts exempt? w w' res (fun _ => false) (some .notFound)
      | some targetWt =>
        if wtPath == r.mainPath || targetWt.isLocked then
          checkMut env opts exempt? w w' res (fun _ => false) (some .branchInUse)
        else if !force && !(expectedStatus r targetWt).isEmpty then
          checkMut env opts exempt? w w' res (fun _ => false) (some .dirtyWorktree)
        else
          let exp := setRepo w cd { r with worktrees := r.worktrees.erase wtPath }
          checkMut env opts exempt? w w' res (fun _ => worldEq exp w') none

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
      else
        match w.otherPaths.get? path with
        | some .file =>
          checkMut env opts none w w' res (fun _ => false) (some .alreadyExists) (some path)
        | _ =>
          match findInitRepo w path bare with
          | some (cd, _) =>
            checkMut env opts (some cd) w w' res (fun _ => worldEq w w') none (some path)
          | none =>
            let newCd? := w'.repos.fold (init := none) fun acc cd r' =>
              match acc with
              | some _ => acc
              | none => if !w.repos.contains cd && r'.mainPath == path then some cd else none
            checkMut env opts newCd? w w' res (fun _ =>
              match newCd? with
              | none => false
              | some cd =>
                match w'.repos.get? cd with
                | none => false
                | some r' =>
                  validAbsPath cd && !w.repos.contains cd && r'.mainPath == path &&
                    match r'.worktrees.get? path with
                    | some wt =>
                      match wt.head with
                      | .attached br none =>
                        validRefName br &&
                          initialBranch?.all (· == br) &&
                          let expRepo : RepoState := {
                            mainPath := path
                            worktrees := ({} : Std.HashMap ByteArray WorktreeState).insert path
                              { head := .attached br none, isBare := bare }
                          }
                          let expWorld : WorldState := {
                            repos := w.repos.insert cd expRepo
                            otherPaths := w.otherPaths.erase path
                          }
                          worldEq expWorld w'
                      | _ => false
                    | none => false) none (some path)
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
          else checkRead env opts w w' res (· == wtPath) none
        | some (_, _, none) => checkRead env opts w w' res (fun _ => false) (some .notARepo)
    | .commonDir repoPath opts, .bytes res =>
      if !validAbsPath repoPath || !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkRead env opts w w' res (fun _ => false) (some (missingRepoErr w repoPath))
        | some (cd, _, _) => checkRead env opts w w' res (· == cd) none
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
          | some cid => checkRead env opts w w' res (· == cid) none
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
        | none => checkMut env opts none w w' res (fun _ => false) (some (missingRepoErr w repoPath))
        | some (cd, r, some (wtPath, wt)) =>
          if wt.isBare then
            checkMut env opts (some cd) w w' res (fun _ => false) (some .notARepo)
          else
            let known := allKeys [wt.index, wt.files]
            let allMatched := paths.all fun f => known.fold (init := false) fun ok k => ok || isPathUnder f k
            if !paths.isEmpty && !allMatched then
              checkMut env opts (some cd) w w' res (fun _ => false) (some .notFound)
            else
              let newIndex := known.fold (init := ({} : FileMap)) fun acc k =>
                let src? := if matchesPathFilters paths k then wt.files.get? k else wt.index.get? k
                match src? with
                | some v => acc.insert k v
                | none => acc
              let exp := setWorktree w cd r wtPath { wt with index := newIndex }
              checkMut env opts (some cd) w w' res (fun _ => worldEq exp w') none
        | some (cd, _, none) =>
          checkMut env opts (some cd) w w' res (fun _ => false) (some .notARepo)
    | .commit repoPath commitOpts opts, .commit res =>
      if !validAbsPath repoPath || !validCommitOptions commitOpts || !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkMut env opts none w w' res (fun _ => false) (some (missingRepoErr w repoPath))
        | some (cd, r, some (wtPath, wt)) =>
          if wt.isBare then
            checkMut env opts (some cd) w w' res (fun _ => false) (some .notARepo)
          else if !commitOpts.allowEmpty && fileMapEq wt.index (headTree r wt) then
            checkMut env opts (some cd) w w' res (fun _ => false) (some .nothingToCommit)
          else
            checkMut env opts (some cd) w w' res (fun cid =>
              let parents := (headCommit? wt.head).toList
              let node : CommitNode := { parents, tree := wt.index }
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
                worldEq (setRepo w cd r2) w') none
        | some (cd, _, none) =>
          checkMut env opts (some cd) w w' res (fun _ => false) (some .notARepo)
    | .createBranch repoPath branch startPoint? force opts, .unit res =>
      if !validAbsPath repoPath || !validRefName branch || !startPoint?.all validRev ||
          !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkMut env opts none w w' res (fun _ => false) (some (missingRepoErr w repoPath))
        | some (cd, r, wt?) =>
          if r.branches.contains branch && !force then
            checkMut env opts (some cd) w w' res (fun _ => false) (some .alreadyExists)
          else if r.branches.contains branch && branchCheckedOut r branch then
            checkMut env opts (some cd) w w' res (fun _ => false) (some .branchInUse)
          else
            let target? := (wt?.map Prod.snd) <|> r.worktrees.get? r.mainPath
            match resolveRev r target? (startPoint?.getD "HEAD") with
            | none => checkMut env opts (some cd) w w' res (fun _ => false) (some .notFound)
            | some cid =>
              let exp := setRepo w cd (updateBranchHeads r branch cid)
              checkMut env opts (some cd) w w' res (fun _ => worldEq exp w') none
    | .deleteBranch repoPath branch force opts, .unit res =>
      if !validAbsPath repoPath || !validRefName branch || !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkMut env opts none w w' res (fun _ => false) (some (missingRepoErr w repoPath))
        | some (cd, r, wt?) =>
          if branchCheckedOut r branch then
            checkMut env opts (some cd) w w' res (fun _ => false) (some .branchInUse)
          else match r.branches.get? branch with
            | none => checkMut env opts (some cd) w w' res (fun _ => false) (some .notFound)
            | some branchCid =>
              let target? := (wt?.map Prod.snd) <|> r.worktrees.get? r.mainPath
              let merged := match target?.bind fun wt => headCommit? wt.head with
                | some headCid => isAncestorRel r branchCid headCid
                | none => false
              if !force && !merged then
                checkMut env opts (some cd) w w' res (fun _ => false) (some .dirtyWorktree)
              else
                let exp := setRepo w cd { r with branches := r.branches.erase branch }
                checkMut env opts (some cd) w w' res (fun _ => worldEq exp w') none
    | .switch repoPath target force opts, .unit res =>
      if !validAbsPath repoPath || !validSwitchTarget target || !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkMut env opts none w w' res (fun _ => false) (some (missingRepoErr w repoPath))
        | some (cd, r, some (wtPath, wt)) =>
          if wt.isBare then
            checkMut env opts (some cd) w w' res (fun _ => false) (some .notARepo)
          else
            let curTree := headTree r wt
            let sameBranch (br : RefName) : Bool :=
              match wt.head with
              | .attached cur _ => cur == br
              | .detached _ => false
            let plan? : Except GitError (RepoState × HeadState × FileMap) :=
              match target with
              | .branch br =>
                match r.branches.get? br with
                | none => .error .notFound
                | some cid =>
                  if !sameBranch br && branchCheckedOut r br then .error .branchInUse
                  else .ok (r, .attached br (some cid), commitTree r cid)
              | .create br startPoint? resetBranch =>
                if r.branches.contains br && !resetBranch then
                  .error .alreadyExists
                else if resetBranch && !sameBranch br && branchCheckedOut r br then
                  .error .branchInUse
                else match startPoint? with
                  | some sp =>
                    match resolveRev r (some wt) sp with
                    | none => .error .notFound
                    | some cid =>
                      let r' := updateBranchHeads r br cid
                      .ok (r', .attached br (some cid), commitTree r cid)
                  | none =>
                    match headCommit? wt.head with
                    | some cid =>
                      let r' := updateBranchHeads r br cid
                      .ok (r', .attached br (some cid), commitTree r cid)
                    | none => .ok (r, .attached br none, {})
              | .detach rev =>
                match resolveRev r (some wt) rev with
                | none => .error .notFound
                | some cid => .ok (r, .detached cid, commitTree r cid)
            match plan? with
            | .error e => checkMut env opts (some cd) w w' res (fun _ => false) (some e)
            | .ok (r1, newHead, tgtTree) =>
              if !force && switchWouldClobber curTree tgtTree wt then
                checkMut env opts (some cd) w w' res (fun _ => false) (some .dirtyWorktree)
              else
                let resetWt := force && !(target matches .create _ none _)
                let (newIndex, newFiles) := applySwitchTrees curTree tgtTree wt resetWt
                let wt' := { wt with head := newHead, index := newIndex, files := newFiles }
                let exp := setWorktree w cd r1 wtPath wt'
                checkMut env opts (some cd) w w' res (fun _ => worldEq exp w') none
        | some (cd, _, none) =>
          checkMut env opts (some cd) w w' res (fun _ => false) (some .notARepo)
    | .reset repoPath mode rev opts, .unit res =>
      if !validAbsPath repoPath || !validRev rev || !validGitOptions opts then
        isInvalidRes res && worldEq w w'
      else match locateRepo w repoPath with
        | none => checkMut env opts none w w' res (fun _ => false) (some (missingRepoErr w repoPath))
        | some (cd, r, wt?) =>
          let target? := wt? <|> (r.worktrees.get? r.mainPath).map (r.mainPath, ·)
          match target? with
          | none => checkMut env opts (some cd) w w' res (fun _ => false) (some .notARepo)
          | some (wtPath, wt) =>
            match resolveRev r (some wt) rev with
            | none => checkMut env opts (some cd) w w' res (fun _ => false) (some .notFound)
            | some cid =>
              if wt.isBare && mode != .soft then
                checkMut env opts (some cd) w w' res (fun _ => false) (some .notARepo)
              else
                let tgtTree := commitTree r cid
                let r1 := match wt.head with
                  | .attached br _ => updateBranchHeads r br cid
                  | .detached _ =>
                    { r with worktrees := r.worktrees.insert wtPath { wt with head := .detached cid } }
                let wt1 := (r1.worktrees.get? wtPath).getD wt
                let wt2 := match mode with
                  | .soft => wt1
                  | .mixed => { wt1 with index := tgtTree }
                  | .hard => { wt1 with index := tgtTree, files := applyHardResetFiles tgtTree wt1 }
                let exp := setWorktree w cd r1 wtPath wt2
                checkMut env opts (some cd) w w' res (fun _ => worldEq exp w') none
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
            | some (.error expectedErr), .threw actualErr =>
              expectedErr == actualErr &&
                (stepWorktreeRemoveCore cleanupEnv trace.post w' repoPath wtOpts.path true opts (.ok ()) ||
                  allErrorVariants.any (fun ce =>
                    stepWorktreeRemoveCore cleanupEnv trace.post w' repoPath wtOpts.path true opts (.error ce)) ||
                  (cleanupEnv.hostFailure && otherStatePreserved exempt? none trace.post w'))
            | _, _ => false
    | _, _ => false

end LeanSweProofs.Io.Git.Model
