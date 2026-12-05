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
