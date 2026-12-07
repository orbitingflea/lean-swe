import LeanSweProofs.World.Path
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

namespace LeanSweProofs.World

def modeBitsMask : UInt32 := 0o7777

abbrev LockOwner := Nat

inductive LockState where
  | unlocked
  | shared (owners : Std.HashSet LockOwner)
  | exclusive (owner : LockOwner)
  deriving Inhabited

def LockState.isValid : LockState → Bool
  | .unlocked => true
  | .shared owners => !owners.isEmpty
  | .exclusive _ => true

inductive Node where
  | file (data : ByteArray) (mode : UInt32)
  | dir (mode : UInt32)
  | symlink (target : ByteArray)
  deriving BEq, DecidableEq

def Node.isValid : Node → Bool
  | .file _ mode | .dir mode => mode <= modeBitsMask
  | .symlink target => !target.isEmpty && !target.data.contains 0

structure FsState where
  nodes : Std.HashMap AbsPath Node := ({} : Std.HashMap AbsPath Node).insert .root (.dir 0o755)
  locks : Std.HashMap AbsPath LockState := {}

instance : Inhabited FsState := ⟨{}⟩

def FsState.empty : FsState := {}

def FsState.lockAt (fs : FsState) (p : AbsPath) : LockState :=
  fs.locks.getD p .unlocked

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
      | .unlocked => false
      | .shared _ | .exclusive _ => match fs.nodes.get? p with
        | some (.file _ _) | some (.dir _) => true
        | _ => false
  rootOk && nodesOk && locksOk

end LeanSweProofs.World
