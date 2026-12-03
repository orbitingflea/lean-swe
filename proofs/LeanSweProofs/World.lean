import LeanSweProofs.World.Fs
import LeanSweProofs.World.Procs

/-!
Shared two-part OS world model for public-state behavior models (`EnvVars`, `Stdio`, `Fs`,
`Process`, and `Sqlite` via paths in `fs`; `Clock` and `Random` remain standalone).

Between any two calls, outside processes may transition `World` to any other valid `World`
preserving the active process ID `self` and `self`'s read-only environment `env`. Caller proofs
add local exclusivity assumptions only where needed (for example, inside a private directory).
-/

namespace LeanSweProofs

/-- Shared logical OS world state combining the `fs` and `procs` slices. -/
structure World where
  fs : LeanSweProofs.World.FsState := {}
  procs : LeanSweProofs.World.ProcsState := {}

instance : Inhabited World := ⟨{}⟩

namespace World

/-- Initial valid world with only `/` (`0o755`) and a single default active process. -/
def empty : World := {}

/-- True iff both the `fs` and `procs` slices satisfy their state invariants. -/
def isValid (w : World) : Bool :=
  w.fs.isValid && w.procs.isValid

/--
True iff `w'` is reachable from `w` via outside-process changes between two calls: both worlds
are valid, the active process ID `self` is unchanged, and `self`'s read-only `env` is preserved.
-/
def externalStep (w w' : World) : Bool :=
  w.isValid && w'.isValid &&
    w'.procs.self == w.procs.self &&
    w'.procs.selfEnv? == w.procs.selfEnv?

end World

end LeanSweProofs
