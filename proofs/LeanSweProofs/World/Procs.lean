import LeanSweProofs.World.Path
import Std.Data.HashMap.Basic

/-!
Process-table slice (`procs`) of the shared `LeanSweProofs.World` state.

Tracks the active process ID `self` together with per-process working directory (`cwd`),
read-only ordered `(key, value)` environment pairs, unread `stdin` bytes (with end-of-file and
closed flags), and per-channel `stdout`/`stderr` byte logs (with closed flags).

`stdout.written` and `stderr.written` record the exact byte sequences emitted by the active process
to output channel `1` and channel `2` respectively — not separate files on disk — so this model
remains valid even when both channels point to a shared terminal, merged log, or discard stream.
-/

namespace LeanSweProofs.World

/-- Logical process identifier. -/
abbrev Pid := Nat

/-- One raw-byte `(key, value)` environment variable entry. -/
structure EnvEntry where
  key : ByteArray
  value : ByteArray
  deriving BEq, DecidableEq, Inhabited

/-- True iff `k` is a valid environment variable key (non-empty, no NUL or `'='`). -/
def isValidEnvKey (k : ByteArray) : Bool :=
  !k.isEmpty && !k.data.contains 0 && !k.data.contains 0x3d

/-- True iff `e` has a valid key and a NUL-free value (matching POSIX `environ` strings). -/
def EnvEntry.isValid (e : EnvEntry) : Bool :=
  isValidEnvKey e.key && !e.value.data.contains 0

/-- Logical sequential input byte stream (`stdin`). -/
structure InStream where
  unread : ByteArray := ByteArray.empty
  eof : Bool := false
  closed : Bool := false
  deriving BEq, DecidableEq, Inhabited

/-- Logical sequential output byte stream (`stdout` / `stderr`). -/
structure OutStream where
  written : ByteArray := ByteArray.empty
  closed : Bool := false
  deriving BEq, DecidableEq, Inhabited

/-- Per-process metadata stored in `ProcsState`. -/
structure Proc where
  cwd : AbsPath := .root
  env : Array EnvEntry := #[]
  stdin : InStream := {}
  stdout : OutStream := {}
  stderr : OutStream := {}
  deriving BEq, DecidableEq, Inhabited

/--
True iff `p.cwd` is a valid normalized path and every environment entry is valid.
`p.cwd` need not remain present in `FsState.nodes`, because Linux allows another process to
remove a directory while it is a process's working directory.
-/
def Proc.isValid (p : Proc) : Bool :=
  p.cwd.isValid && p.env.all EnvEntry.isValid

/-- Process-table slice identifying the active process `self` and per-process metadata. -/
structure ProcsState where
  self : Pid := 0
  table : Std.HashMap Pid Proc := ({} : Std.HashMap Pid Proc).insert 0 {}

instance : Inhabited ProcsState := ⟨{}⟩

/-- Construct a process slice containing only active process `self` with metadata `proc`. -/
def ProcsState.single (self : Pid := 0) (proc : Proc := {}) : ProcsState :=
  { self, table := ({} : Std.HashMap Pid Proc).insert self proc }

/-- Metadata for the active process `self`, if present. -/
def ProcsState.selfProc? (ps : ProcsState) : Option Proc :=
  ps.table.get? ps.self

/-- Read-only environment of the active process `self`, if present. -/
def ProcsState.selfEnv? (ps : ProcsState) : Option (Array EnvEntry) :=
  ps.selfProc?.map (·.env)

/-- True iff the active process `self` exists in `table` and every process entry is valid. -/
def ProcsState.isValid (ps : ProcsState) : Bool :=
  ps.table.contains ps.self &&
    ps.table.fold (init := true) fun acc _ proc => acc && proc.isValid

end LeanSweProofs.World
