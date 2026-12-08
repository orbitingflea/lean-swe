import LeanSweProofs.World.Fs
import LeanSweProofs.World.Procs

namespace LeanSweProofs

structure World where
  fs : LeanSweProofs.World.FsState := {}
  procs : LeanSweProofs.World.ProcsState := {}

instance : Inhabited World := ⟨{}⟩

namespace World

def empty : World := {}

def isValid (w : World) : Bool :=
  w.fs.isValid && w.procs.isValid

/-- Requires no concurrent mutation of `self`'s `env`, `pgid`, or emitted output logs during the
modeled step; stream `.closed` flags are monotonic (excluding reopening a named FIFO or PTY slave). -/
def externalStep (w w' : World) : Bool :=
  w.isValid && w'.isValid && w'.procs.self == w.procs.self &&
    match w.procs.selfProc?, w'.procs.selfProc? with
    | some p, some p' =>
      p'.env == p.env &&
        p'.pgid == p.pgid &&
        p'.stdout.written == p.stdout.written &&
        p'.stderr.written == p.stderr.written &&
        (!p.stdin.closed || p'.stdin.closed) &&
        (!p.stdout.closed || p'.stdout.closed) &&
        (!p.stderr.closed || p'.stderr.closed)
    | _, _ => false

end World

end LeanSweProofs
