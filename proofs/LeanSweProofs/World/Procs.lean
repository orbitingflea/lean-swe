import LeanSweProofs.World.Path
import Std.Data.HashMap.Basic

namespace LeanSweProofs.World

abbrev Pid := Nat

structure EnvEntry where
  key : ByteArray
  value : ByteArray
  deriving BEq, DecidableEq, Inhabited

def isValidEnvKey (k : ByteArray) : Bool :=
  !k.isEmpty && !k.data.contains 0 && !k.data.contains 0x3d

def EnvEntry.isValid (e : EnvEntry) : Bool :=
  isValidEnvKey e.key && !e.value.data.contains 0

structure InStream where
  unread : ByteArray := ByteArray.empty
  eof : Bool := false
  closed : Bool := false
  deriving BEq, DecidableEq, Inhabited

/-- Per-channel output stream state where `written` logs emitted bytes rather than a separate file on disk. -/
structure OutStream where
  written : ByteArray := ByteArray.empty
  closed : Bool := false
  deriving BEq, DecidableEq, Inhabited

structure Proc where
  cwd : AbsPath := .root
  env : Array EnvEntry := #[]
  pgid : Pid := 0
  zombie : Bool := false
  stdin : InStream := {}
  stdout : OutStream := {}
  stderr : OutStream := {}
  deriving BEq, DecidableEq, Inhabited

def Proc.isValid (p : Proc) : Bool :=
  p.cwd.isValid && p.env.all EnvEntry.isValid

structure ProcsState where
  self : Pid := 0
  table : Std.HashMap Pid Proc := ({} : Std.HashMap Pid Proc).insert 0 {}

instance : Inhabited ProcsState := ⟨{}⟩

def ProcsState.single (self : Pid := 0) (proc : Proc := {}) : ProcsState :=
  { self, table := ({} : Std.HashMap Pid Proc).insert self proc }

def ProcsState.selfProc? (ps : ProcsState) : Option Proc :=
  ps.table.get? ps.self

def ProcsState.selfEnv? (ps : ProcsState) : Option (Array EnvEntry) :=
  ps.selfProc?.map (·.env)

def ProcsState.isValid (ps : ProcsState) : Bool :=
  (match ps.selfProc? with | some p => !p.zombie | none => false) &&
    ps.table.fold (init := true) fun acc _ proc => acc && proc.isValid

def ProcsState.hasLivePgid (ps : ProcsState) (g : Pid) : Bool :=
  ps.table.fold (init := false) fun acc _ p => acc || (!p.zombie && p.pgid == g)

def ProcsState.isFreshGroup (ps : ProcsState) (g : Pid) : Bool :=
  g > 1 && g != ps.self &&
    ps.table.fold (init := true) fun acc pid p => acc && pid != g && p.pgid != g

def ProcsState.nextFreshPid (ps : ProcsState) : Pid :=
  1 + ps.table.fold (init := max 1 ps.self) fun acc pid p => max acc (max pid p.pgid)

end LeanSweProofs.World
