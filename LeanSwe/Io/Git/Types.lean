namespace LeanSwe.Io.Git

/-- Raw carrier for a 40- or 64-character lowercase ASCII hexadecimal commit ID; validated on entry to `LeanSwe.Io.Git` operations rather than by its constructor. -/
structure CommitId where
  hex : String
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

/-- Raw carrier for a single local Git branch reference name under `refs/heads/`; validated on entry to `LeanSwe.Io.Git` operations rather than by its constructor. -/
structure RefName where
  raw : String
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

inductive HeadState where
  | attached (branch : RefName) (commit? : Option CommitId)
  | detached (commit : CommitId)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive StatusKind where
  | modified
  | added
  | deleted
  | typeChanged
  | untracked
  | unmerged
  deriving Repr, BEq, DecidableEq, Inhabited

structure StatusEntry where
  indexStatus : Option StatusKind
  worktreeStatus : Option StatusKind
  path : ByteArray
  deriving BEq, DecidableEq, Inhabited

inductive DiffKind where
  | added
  | modified
  | deleted
  | typeChanged
  | unmerged
  deriving Repr, BEq, DecidableEq, Inhabited

structure DiffEntry where
  kind : DiffKind
  path : ByteArray
  deriving BEq, DecidableEq, Inhabited

structure WorktreeInfo where
  path : ByteArray
  head? : Option CommitId
  branch? : Option RefName
  isBare : Bool
  isDetached : Bool
  isLocked : Bool
  lockReason : Option ByteArray
  isPrunable : Bool
  pruneReason : Option ByteArray
  deriving BEq, DecidableEq, Inhabited

inductive ResetMode where
  | soft
  | mixed
  | hard
  deriving Repr, BEq, DecidableEq, Inhabited

inductive SwitchTarget where
  | branch (name : RefName)
  | create (name : RefName) (startPoint? : Option String := none) (reset : Bool := false)
  | detach (rev : String)
  deriving Repr, BEq, DecidableEq, Inhabited

structure CommitOptions where
  message : String
  authorName : String
  authorEmail : String
  committerName? : Option String := none
  committerEmail? : Option String := none
  allowEmpty : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

structure WorktreeAddOptions where
  path : ByteArray
  target? : Option String := none
  newBranch? : Option RefName := none
  detach : Bool := false
  force : Bool := false
  deriving BEq, DecidableEq, Inhabited

structure GitOptions where
  timeoutMs : Option Nat := some 30000
  maxOutputBytes : Option Nat := some (64 * 1024 * 1024)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive GitError where
  | invalidInput
  | toolNotFound
  | notARepo
  | notFound
  | alreadyExists
  | dirtyWorktree
  | nothingToCommit
  | branchInUse
  | conflict
  | outputTooLarge
  | timedOut
  | commandFailed
  deriving Repr, BEq, DecidableEq, Inhabited

end LeanSwe.Io.Git
