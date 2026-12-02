import Std.Data.HashSet.Basic

/-!
Logical behavior model for `LeanSwe.Io.Random.randomBytes`.

Each `randomBytes n` call either returns an OS error (leaving session state unchanged) or a
`ByteArray` of exact length `n`. Full returned outputs of at least `uniqueThreshold` bytes
(`10` bytes, `80` bits) never repeat within a session; outputs of `0` to `9` bytes may repeat.

Uniform randomness and cryptographic unpredictability are intentionally left unmodeled (for
example, a deterministic counter satisfies non-repetition).
-/

namespace LeanSweProofs.Io.Random.Model

/-- Minimum byte length (`10` bytes, `80` bits) guaranteed not to repeat within a session. -/
def uniqueThreshold : Nat := 10

/-- Logical outcome of one `randomBytes` call, abstracting away OS-specific error encodings. -/
inductive Outcome where
  | ok (bytes : ByteArray)
  | err
  deriving BEq, DecidableEq

/-- Session state tracking previously returned outputs of at least `uniqueThreshold` bytes. -/
structure State where
  seen : Std.HashSet ByteArray := {}
  deriving Inhabited

/-- Initial empty session state. -/
def State.empty : State := {}

/-- Advance `s` for one `randomBytes n` call; returns `none` if `out` violates the contract. -/
def step (s : State) (n : Nat) : Outcome → Option State
  | .err => some s
  | .ok bytes =>
    if bytes.size != n then
      none
    else if n >= uniqueThreshold then
      if s.seen.contains bytes then none
      else some { seen := s.seen.insert bytes }
    else
      some s

end LeanSweProofs.Io.Random.Model
