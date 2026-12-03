import LeanSweProofs.World.Path
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

/-!
Filesystem slice (`fs`) of the shared `LeanSweProofs.World` state.

Maps normalized absolute byte paths directly to files (bytes + 12-bit POSIX mode bits),
directories (12-bit POSIX mode bits), or symlinks (raw target bytes), together with per-path
advisory locks (`unlocked`, `shared`, or `exclusive`). Hard links, raw inode numbers, UID/GID
ownership / ACLs, and timestamps are intentionally omitted.
-/

namespace LeanSweProofs.World

/-- Bitmask for POSIX permission and special mode bits (`0o7777`; excludes `S_IFMT` type). -/
def modeBitsMask : UInt32 := 0o7777

/-- Opaque identifier for the holder of an advisory lock (not tied to process IDs). -/
abbrev LockOwner := Nat

/-- Advisory lock state attached to a path. -/
inductive LockState where
  | unlocked
  | shared (owners : Std.HashSet LockOwner)
  | exclusive (owner : LockOwner)
  deriving Inhabited

/-- True iff `lock` is well-formed (a `.shared` lock has at least one owner). -/
def LockState.isValid : LockState → Bool
  | .unlocked => true
  | .shared owners => !owners.isEmpty
  | .exclusive _ => true

/-- Logical filesystem node stored at a normalized absolute path. -/
inductive Node where
  | file (data : ByteArray) (mode : UInt32)
  | dir (mode : UInt32)
  | symlink (target : ByteArray)
  deriving BEq, DecidableEq

/-- True iff mode bits fit in `0o7777` and symlink targets are non-empty and NUL-free. -/
def Node.isValid : Node → Bool
  | .file _ mode | .dir mode => mode <= modeBitsMask
  | .symlink target => !target.isEmpty && !target.data.contains 0

/-- Logical filesystem slice: path-to-node tree plus per-path advisory locks. -/
structure FsState where
  nodes : Std.HashMap AbsPath Node := ({} : Std.HashMap AbsPath Node).insert .root (.dir 0o755)
  locks : Std.HashMap AbsPath LockState := {}

instance : Inhabited FsState := ⟨{}⟩

/-- Initial valid filesystem containing only the root directory `/` (`0o755`) and no locks. -/
def FsState.empty : FsState := {}

/-- Look up the advisory lock state at `p` (absent entries denote `.unlocked`). -/
def FsState.lockAt (fs : FsState) (p : AbsPath) : LockState :=
  fs.locks.getD p .unlocked

/--
True iff `/` is a directory, every node entry has a valid path, valid node, and an existing
parent directory, and every lock entry has a valid path, valid lock state, and (when held)
targets an existing file or directory.
-/
def FsState.isValid (fs : FsState) : Bool :=
  let rootOk := match fs.nodes.get? .root with
    | some (.dir _) => true
    | _ => false
  let nodesOk := fs.nodes.fold (init := true) fun acc p node =>
    acc && p.isValid && node.isValid &&
      match p.parent? with
      | none => true
      | some parent => match fs.nodes.get? parent with
        | some (.dir _) => true
        | _ => false
  let locksOk := fs.locks.fold (init := true) fun acc p lock =>
    acc && p.isValid && lock.isValid &&
      match lock with
      | .unlocked => true
      | .shared _ | .exclusive _ => match fs.nodes.get? p with
        | some (.file _ _) | some (.dir _) => true
        | _ => false
  rootOk && nodesOk && locksOk

end LeanSweProofs.World
