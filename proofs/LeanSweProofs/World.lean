import LeanSweProofs.World.Fs
import LeanSweProofs.World.Procs

/-!
Shared two-part OS world model for public-state behavior models (`EnvVars`, `Stdio`, `Fs`,
`Process`, and `Sqlite` via paths in `fs`; `Clock` and `Random` remain standalone).

Between any two calls, outside processes may transition `World` to any other valid `World`
preserving the active process ID `self`, `self`'s read-only environment `env`, and `self`'s emitted
output logs (`stdout.written` and `stderr.written`). Input stream state (`stdin.unread`,
`stdin.eof`, `stdin.closed`) and output `closed` flags remain changeable by outside processes;
`cwd` stability is deferred until `Fs`. Caller proofs add local exclusivity assumptions only where
needed (for example, inside a private directory).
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
True iff `w'` is reachable from `w` via outside-process changes between two calls: both worlds are
valid, and the active process keeps its `self` ID, read-only `env`, and emitted `stdout.written` /
`stderr.written` logs.
-/
def externalStep (w w' : World) : Bool :=
  w.isValid && w'.isValid && w'.procs.self == w.procs.self &&
    match w.procs.selfProc?, w'.procs.selfProc? with
    | some p, some p' =>
      p'.env == p.env &&
        p'.stdout.written == p.stdout.written &&
        p'.stderr.written == p.stderr.written
    | _, _ => false

end World

end LeanSweProofs
