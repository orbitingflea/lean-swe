import LeanSwe.Io.Process.Types
import LeanSweProofs.World

namespace LeanSweProofs.Io.Process.Model

open LeanSwe.Io.Process LeanSweProofs.World

private def slashByte : UInt8 := 0x2f
private def dotSeg : ByteArray := ⟨#[0x2e]⟩
private def dotDotSeg : ByteArray := ⟨#[0x2e, 0x2e]⟩
private def pathLimit : Nat := 4096
private def segLimit : Nat := 255

private def splitSlash (p : ByteArray) (start : Nat) : List ByteArray := Id.run do
  let mut out : Array ByteArray := #[]
  let mut i := start
  let mut segStart := start
  while i < p.size do
    if p.get! i == slashByte then
      out := out.push (p.extract segStart i)
      i := i + 1
      segStart := i
    else
      i := i + 1
  out := out.push (p.extract segStart p.size)
  return out.toList

def validateAbsPath (p : ByteArray) : Bool :=
  if p.isEmpty || p.get! 0 != slashByte || p.size >= pathLimit || p.data.contains 0 then false
  else if p.size == 1 then true
  else if p.get! (p.size - 1) == slashByte then false
  else (splitSlash p 1).all fun seg =>
    !seg.isEmpty && seg.size <= segLimit && seg != dotSeg && seg != dotDotSeg

def validateArg (a : ByteArray) : Bool :=
  !a.data.contains 0

def validateEnvPair (kv : ByteArray × ByteArray) : Bool :=
  isValidEnvKey kv.1 && !kv.2.data.contains 0

def validateSpec (spec : RunSpec) : Bool :=
  validateAbsPath spec.program &&
    spec.args.all validateArg &&
    spec.cwd.all validateAbsPath &&
    spec.env.all (·.all validateEnvPair)

private def mapEq {κ α : Type} [BEq κ] [Hashable κ] (eq : α → α → Bool)
    (a b : Std.HashMap κ α) : Bool :=
  a.size == b.size &&
    a.fold (init := true) fun acc k va =>
      acc && match b.get? k with
        | some vb => eq va vb
        | none => false

private def setEq {α : Type} [BEq α] [Hashable α] (a b : Std.HashSet α) : Bool :=
  a.size == b.size && a.fold (init := true) fun acc x => acc && b.contains x

private def lockEq : LockState → LockState → Bool
  | .unlocked, .unlocked => true
  | .shared a, .shared b => setEq a b
  | .exclusive a, .exclusive b => a == b
  | _, _ => false

private def locksEq (a b : FsState) : Bool :=
  a.locks.fold (init := true) (fun acc p _ => acc && lockEq (a.lockAt p) (b.lockAt p)) &&
    b.locks.fold (init := true) (fun acc p _ => acc && lockEq (a.lockAt p) (b.lockAt p))

private def fsEq (a b : FsState) : Bool :=
  mapEq (· == ·) a.nodes b.nodes && locksEq a b

private def worldEq (w w' : World) : Bool :=
  fsEq w.fs w'.fs && w.procs.self == w'.procs.self && mapEq (· == ·) w.procs.table w'.procs.table

inductive ExecPlan where
  | preExecErr (allowed : List ProcessError)
  | exec (accept : RunResult → World → Bool)

instance : Inhabited ExecPlan := ⟨.preExecErr []⟩

def ExecPlan.exact (res : RunResult) : ExecPlan :=
  .exec fun r _ => r == res

abbrev ChildOracle :=
  FsState → AbsPath → ByteArray → Array ByteArray → Option ByteArray → Array EnvEntry → ByteArray → ExecPlan

def effectiveEnv (self : Proc) (spec : RunSpec) : Array EnvEntry :=
  match spec.env with
  | none => self.env
  | some pairs => pairs.map fun (k, v) => ⟨k, v⟩

def step (oracle : ChildOracle) (w : World) (spec : RunSpec)
    (out : Except ProcessError RunResult) (w' : World) : Bool :=
  if !w.isValid || !w'.isValid then false
  else match w.procs.selfProc? with
    | none => false
    | some self =>
      if !validateSpec spec then
        worldEq w w' && match out with
          | .error .invalidInput => true
          | _ => false
      else
        match oracle w.fs self.cwd spec.program spec.args spec.cwd (effectiveEnv self spec) spec.stdin with
        | .preExecErr allowed =>
          worldEq w w' && match out with
            | .error e => allowed.contains e
            | .ok _ => false
        | .exec accept =>
          World.externalStep w w' && match out with
            | .ok r => accept r w'
            | .error _ => false

end LeanSweProofs.Io.Process.Model
