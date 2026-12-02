import Fuzz.Common.Rng
import Fuzz.Common.Suite
import LeanSwe.Io.Random.Interface
import LeanSweProofs.Io.Random.Model

/-! Real-execution fuzz suite checking `LeanSwe.Io.Random.randomBytes` against its model. -/

namespace Fuzz.Random

open Fuzz.Common
open LeanSwe.Io.Random
open LeanSweProofs.Io.Random.Model

private def edgeLengths : Array Nat :=
  #[0, 0, 1, 1, 9, 9, 10, 10, 11, 14, 14, 16, 16, 32, 255, 256, 257, 4096, 65536]

private def overflowLengths : Array Nat :=
  #[1 <<< 63, 1 <<< 64]

private def pickLength (rng : Rng) : Nat × Rng :=
  let (bucket, rng) := rng.nextNat 10
  if bucket < 4 then
    rng.nextRange 8 16
  else if bucket < 8 then
    rng.nextRange 0 64
  else
    rng.nextRange 65 4096

private def checkCall (label : String) (seed : UInt64) (s : State) (n : Nat) :
    IO (State × ByteArray) := do
  let bytes ← try randomBytes n catch e =>
    throw (IO.userError s!"{label} seed={seed} n={n}: unexpected error: {e}")
  match step s n (.ok bytes) with
  | some next => return (next, bytes)
  | none =>
    if bytes.size != n then
      throw (IO.userError s!"{label} seed={seed} n={n}: got length {bytes.size}")
    let msg := s!"{label} seed={seed} n={n}: duplicate output at length >= {uniqueThreshold}"
    throw (IO.userError msg)

private def runSuite (seed : UInt64) (steps : Nat) : IO Unit := do
  let mut state := State.empty
  for h : i in [0 : edgeLengths.size] do
    let n := edgeLengths[i]
    let (next, bytes) ← checkCall s!"edge[{i}]" seed state n
    if n == 32 && !bytes.data.any (· != 0) then
      throw (IO.userError s!"edge[{i}] seed={seed}: 32-byte sample was all zeros")
    state := next
  for huge in overflowLengths do
    let out ← try
      let b ← randomBytes huge
      pure (Outcome.ok b)
    catch _ =>
      pure Outcome.err
    match out with
    | .ok b =>
      let msg := s!"overflow seed={seed} n={huge}: expected error, got {b.size} bytes"
      throw (IO.userError msg)
    | .err =>
      match step state huge .err with
      | some next => state := next
      | none => throw (IO.userError s!"overflow seed={seed} n={huge}: model rejected error")
  let mut rng := Rng.seed seed
  for i in [0 : steps] do
    let (n, nextRng) := pickLength rng
    rng := nextRng
    let (next, _) ← checkCall s!"step[{i}]" seed state n
    state := next

/-- Registered fuzz suite for `LeanSwe.Io.Random`. -/
def suite : FuzzSuite := { name := "random", run := runSuite }

end Fuzz.Random
