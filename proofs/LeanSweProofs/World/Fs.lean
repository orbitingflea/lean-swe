import LeanSweProofs.World.Path
import Std.Data.HashMap.Basic

namespace LeanSweProofs.World

def modeBitsMask : UInt32 := 0o7777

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

instance : Inhabited FsState := ⟨{}⟩

def FsState.empty : FsState := {}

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
  rootOk && nodesOk

end LeanSweProofs.World
