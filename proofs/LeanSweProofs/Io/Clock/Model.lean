/-!
Logical behavior model for `LeanSwe.Io.Clock` (`nowWall`, `nowMono`, `sleep`).
- `nowMono` never decreases (`ns >= state.minMono`).
- `sleep nanos` advances `nowMono` by at least `nanos` nanoseconds.
- `nowWall` returns signed nanoseconds since `1970-01-01T00:00:00Z` and may jump arbitrarily.
- Calls return `.osError` iff an OS fault fails the call (`fault = true`), preserving `minMono`.
Alignment of `nowWall` with external UTC and physical sleep rate are left unmodeled here and
sanity-checked in the fuzz suite.
-/

namespace LeanSweProofs.Io.Clock

/-- Callable operations on `LeanSwe.Io.Clock`. -/
inductive Op where
  | nowWall
  | nowMono
  | sleep (nanos : UInt64)
  deriving Repr, BEq

/-- Observable outcome of a single clock operation. -/
inductive Outcome where
  | wall (ns : Int)
  | mono (ns : Nat)
  | slept
  | osError
  deriving Repr, BEq

/-- Standalone model state tracking the tightest proven lower bound on `nowMono`. -/
structure State where
  minMono : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Validate one observed transition; returns `none` when `out` violates the contract. -/
def step (s : State) (fault : Bool) (op : Op) (out : Outcome) : Option State :=
  match fault, op, out with
  | true, _, .osError => some s
  | false, .nowWall, .wall _ => some s
  | false, .nowMono, .mono ns => if ns >= s.minMono then some { minMono := ns } else none
  | false, .sleep nanos, .slept => some { minMono := s.minMono + nanos.toNat }
  | _, _, _ => none

end LeanSweProofs.Io.Clock
