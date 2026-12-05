/-!
Logical behavior model for `LeanSwe.Io.Clock` (`nowWall`, `nowMono`, `sleep`).
- `nowMono` never decreases (`ns >= state.minMono`).
- `sleep nanos` declines `nanos >= maxSleepNanos` (`2^62` ns, ~146 years) with `.invalidInput`
  (preserving `minMono`), and otherwise succeeds and advances `nowMono` by at least `nanos`.
- `nowWall` returns signed nanoseconds since `1970-01-01T00:00:00Z` and may jump arbitrarily.

OS assumption: a healthy machine with monotonic uptime below `maxSleepNanos` (`2^62` ns). Reading
wall or monotonic time takes no caller input and never fails under this assumption. Alignment of
`nowWall` with external UTC and physical sleep rate are left unmodeled here and sanity-checked in
the fuzz suite.
-/

namespace LeanSweProofs.Io.Clock

/-- Exclusive upper bound (`2^62` ns, ~146 years) on accepted `sleep` durations. -/
def sleepNanosLimit : Nat := 1 <<< 62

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
  | invalidInput
  deriving Repr, BEq

/-- Standalone model state tracking the tightest proven lower bound on `nowMono`. -/
structure State where
  minMono : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Validate one observed transition; returns `none` when `out` violates the contract. -/
def step (s : State) (op : Op) (out : Outcome) : Option State :=
  match op, out with
  | .nowWall, .wall _ => some s
  | .nowMono, .mono ns => if ns >= s.minMono then some { minMono := ns } else none
  | .sleep nanos, .invalidInput => if nanos.toNat >= sleepNanosLimit then some s else none
  | .sleep nanos, .slept =>
    if nanos.toNat < sleepNanosLimit then some { minMono := s.minMono + nanos.toNat } else none
  | _, _ => none

end LeanSweProofs.Io.Clock
