import Std.Data.HashSet.Basic

namespace LeanSweProofs.Io.Random.Model

def randomBytesLimit : Nat := 1 <<< 62

def uniqueThreshold : Nat := 10

inductive Outcome where
  | ok (bytes : ByteArray)
  | invalidInput
  deriving BEq, DecidableEq

structure State where
  seen : Std.HashSet ByteArray := {}
  deriving Inhabited

def State.empty : State := {}

def step (s : State) (n : Nat) (out : Outcome) : Option State :=
  match out with
  | .invalidInput => if n >= randomBytesLimit then some s else none
  | .ok bytes =>
    if n >= randomBytesLimit || bytes.size != n then
      none
    else if n >= uniqueThreshold then
      if s.seen.contains bytes then none
      else some { seen := s.seen.insert bytes }
    else
      some s

end LeanSweProofs.Io.Random.Model
