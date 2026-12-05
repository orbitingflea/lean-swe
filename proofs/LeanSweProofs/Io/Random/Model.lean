import Std.Data.HashSet.Basic

/-!
Logical behavior model for `LeanSwe.Io.Random.randomBytes`.

Each `randomBytes n` call returns `.invalidInput` iff `n >= maxRandomBytes` (`2^62` bytes),
preserving session state, and `.ok bytes` of exact length `n` iff `n < maxRandomBytes`. Full
returned outputs of at least `uniqueThreshold` bytes (`10` bytes, `80` bits) never repeat within a
session; outputs of `0` to `9` bytes may repeat.

OS assumption: a healthy kernel and unlimited memory. Fatal host `getrandom(2)` failures are left
outside this model, and like other Lean `ByteArray` allocations, host out-of-memory inside the Lean
allocator aborts the process.

Uniform randomness and cryptographic unpredictability are intentionally left unmodeled (for
example, a deterministic counter satisfies non-repetition).
-/

namespace LeanSweProofs.Io.Random.Model

/-- Exclusive upper bound (`2^62` bytes) on accepted `randomBytes` lengths. -/
def randomBytesLimit : Nat := 1 <<< 62

/-- Minimum byte length (`10` bytes, `80` bits) guaranteed not to repeat within a session. -/
def uniqueThreshold : Nat := 10

/-- Logical outcome of one `randomBytes` call, abstracting away OS-specific error encodings. -/
inductive Outcome where
  | ok (bytes : ByteArray)
  | invalidInput
  deriving BEq, DecidableEq

/-- Session state tracking previously returned outputs of at least `uniqueThreshold` bytes. -/
structure State where
  seen : Std.HashSet ByteArray := {}
  deriving Inhabited

/-- Initial empty session state. -/
def State.empty : State := {}

/--
Advance `s` for one `randomBytes n` call: `.invalidInput` iff `n >= maxRandomBytes` (preserving
`s`), and `.ok bytes` of length `n` iff `n < maxRandomBytes` (distinct when `n >= uniqueThreshold`).
-/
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
