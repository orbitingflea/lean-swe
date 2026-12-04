import Fuzz.Common.Rng
import Fuzz.Common.Suite
import LeanSwe.Io.Random.Interface
import LeanSweProofs.Io.Random.Model

/-! Real-execution fuzz suite checking `LeanSwe.Io.Random.randomBytes` against its model. -/

namespace Fuzz.Random

open Fuzz.Common
open LeanSwe.Io.Random
open LeanSweProofs.Io.Random.Model

-- Linux `asm-generic/errno-base.h` value (`x86_64` and `aarch64`).
private def einvalCode : UInt32 := 22

private def isEinval : IO.Error → Bool
  | .invalidArgument none code _ => code == einvalCode
  | _ => false

private def edgeLengths : Array Nat :=
  #[0, 0, 1, 1, 9, 9, 10, 10, 11, 14, 14, 16, 16, 32, 255, 256, 257, 4096, 65536]

private def invalidLengths : Array Nat :=
  #[1 <<< 62, (1 <<< 62) + 1, (1 <<< 63) - 24, (1 <<< 63) - 1, 1 <<< 63, 1 <<< 64]

private def multiChunkLen : Nat := 33_554_433

private def hasNonZero (bs : ByteArray) (start stop : Nat) : Bool :=
  (bs.extract start stop).data.any (· != 0)

private def pickLength (rng : Rng) : Nat × Rng :=
  let (bucket, rng) := rng.nextNat 10
  if bucket < 4 then
    rng.nextRange 8 16
  else if bucket < 8 then
    rng.nextRange 0 64
  else
    rng.nextRange 65 4096

private def checkCall (label : String) (seed : UInt64) (s : State) (n : Nat) :
    IO (State × Option ByteArray) := do
  let (out, errMsg) ← try
    pure (Outcome.ok (← randomBytes n), "")
  catch e =>
    if isEinval e then pure (Outcome.invalidInput, e.toString)
    else throw (IO.userError s!"{label} seed={seed} n={n}: expected EINVAL, got {e}")
  match step s n out with
  | some next =>
    match out with
    | .ok bytes => return (next, some bytes)
    | .invalidInput => return (next, none)
  | none =>
    let detail := match out with
      | .invalidInput => s!"unexpected EINVAL: {errMsg}"
      | .ok bytes =>
        if n >= maxRandomBytes then s!"expected EINVAL, got {bytes.size} bytes"
        else if bytes.size != n then s!"got length {bytes.size}"
        else s!"duplicate output at length >= {uniqueThreshold}"
    throw (IO.userError s!"{label} seed={seed} n={n}: {detail}")

private def runSuite (seed : UInt64) (steps : Nat) : IO Unit := do
  let mut state := State.empty
  for h : i in [0 : edgeLengths.size] do
    let n := edgeLengths[i]
    let (next, bytes?) ← checkCall s!"edge[{i}]" seed state n
    let bs := bytes?.getD ByteArray.empty
    if n == 32 && !hasNonZero bs 0 32 then
      throw (IO.userError s!"edge[{i}] seed={seed}: 32-byte sample was all zeros")
    if n == 65536 && !hasNonZero bs (bs.size - 32) bs.size then
      throw (IO.userError s!"edge[{i}] seed={seed}: final 32 bytes of 65536-byte read were zero")
    state := next
  let (nextBig, big?) ← checkCall "multi_chunk" seed state multiChunkLen
  let big := big?.getD ByteArray.empty
  if !hasNonZero big 0 32 || !hasNonZero big (big.size - 32) big.size then
    throw (IO.userError s!"multi_chunk seed={seed}: first or last 32 bytes were all zeros")
  state := nextBig
  for huge in invalidLengths do
    let (next, _) ← checkCall "invalid" seed state huge
    state := next
  let mut rng := Rng.seed seed
  for i in [0 : steps] do
    let (n, nextRng) := pickLength rng
    rng := nextRng
    let (next, _) ← checkCall s!"step[{i}]" seed state n
    state := next

/-- Registered fuzz suite for `LeanSwe.Io.Random`. -/
def suite : FuzzSuite := { name := "random", run := runSuite }

end Fuzz.Random
