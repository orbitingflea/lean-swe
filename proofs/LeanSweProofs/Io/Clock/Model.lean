namespace LeanSweProofs.Io.Clock

def sleepNanosLimit : Nat := 1 <<< 62

inductive Op where
  | nowWall
  | nowMono
  | sleep (nanos : UInt64)
  deriving Repr, BEq

inductive Outcome where
  | wall (ns : Int)
  | mono (ns : Nat)
  | slept
  | invalidInput
  deriving Repr, BEq

structure State where
  minMono : Nat := 0
  deriving Repr, BEq, Inhabited

def step (s : State) (op : Op) (out : Outcome) : Option State :=
  match op, out with
  | .nowWall, .wall _ => some s
  | .nowMono, .mono ns => if ns >= s.minMono then some { minMono := ns } else none
  | .sleep nanos, .invalidInput => if nanos.toNat >= sleepNanosLimit then some s else none
  | .sleep nanos, .slept =>
    if nanos.toNat < sleepNanosLimit then some { minMono := s.minMono + nanos.toNat } else none
  | _, _ => none

end LeanSweProofs.Io.Clock
