import Fuzz.Common.Rng
import Fuzz.Common.SigPump
import Fuzz.Common.Suite
import LeanSwe.Io.Random.Interface
import LeanSweProofs.Io.Random.Model

namespace Fuzz.Random

open Fuzz.Common
open LeanSwe.Io.Random
open LeanSweProofs.Io.Random.Model

@[extern "leanswe_fuzz_random_start_raw"]
private opaque rawRandomStartRaw : IO Unit

@[extern "leanswe_fuzz_random_stop_raw"]
private opaque rawRandomStopRaw : IO Unit

@[extern "leanswe_fuzz_random_start_eintr"]
private opaque rawRandomStartEintr (count : UInt32) : IO Unit

@[extern "leanswe_fuzz_random_stop_eintr"]
private opaque rawRandomStopEintr : IO UInt32

private def withRawGetrandom {α : Type} (act : IO α) : IO α := do
  rawRandomStartRaw
  try
    let res ← act
    rawRandomStopRaw
    pure res
  catch e =>
    try rawRandomStopRaw catch _ => pure ()
    throw e

private def withGetrandomEintr {α : Type} (count : UInt32) (act : IO α) : IO (α × UInt32) := do
  rawRandomStartEintr count
  try
    let res ← act
    let rem ← rawRandomStopEintr
    pure (res, count - rem)
  catch e =>
    try discard rawRandomStopEintr catch _ => pure ()
    throw e

private def einvalCode : UInt32 := 22
private def ebusyCode : UInt32 := 16

private def isEinval : IO.Error → Bool
  | .invalidArgument none code _ => code == einvalCode
  | _ => false

private def isEbusy : IO.Error → Bool
  | .resourceBusy code _ => code == ebusyCode
  | _ => false

private def edgeLengths : Array Nat :=
  #[0, 0, 1, 1, 11, 11, 12, 12, 13, 14, 14, 16, 16, 32, 255, 256, 257, 4096, 65536]

private def invalidLengths : Array Nat :=
  #[1 <<< 62, (1 <<< 62) + 1, (1 <<< 63) - 24, (1 <<< 63) - 1, 1 <<< 63, 1 <<< 64]

-- `2^25 + 32` so the final 32 bytes have zero overlap with chunk 1 even on `< 5.18` kernels.
private def multiChunkLen : Nat := 33_554_464

private def hasNonZero (bs : ByteArray) (start stop : Nat) : Bool :=
  (bs.extract start stop).data.any (· != 0)

private def popcount (bs : ByteArray) : Nat :=
  bs.data.foldl (init := 0) fun acc b =>
    let x := b.toNat
    let x := x - ((x >>> 1) &&& 0x55)
    let x := (x &&& 0x33) + ((x >>> 2) &&& 0x33)
    acc + ((x + (x >>> 4)) &&& 0x0f)

private def pickLength (rng : Rng) : Nat × Rng :=
  let (bucket, rng) := rng.nextNat 10
  if bucket < 4 then
    rng.nextRange 10 18
  else if bucket < 8 then
    rng.nextRange 0 64
  else
    rng.nextRange 65 4096

private def callRandom (label : String) (seed : UInt64) (n : Nat) : IO (Outcome × String) := do
  try
    pure (Outcome.ok (← randomBytes n), "")
  catch e =>
    if isEinval e then pure (Outcome.invalidInput, e.toString)
    else throw (IO.userError s!"{label} seed={seed} n={n}: expected EINVAL, got {e}")

private def stepRandom (label : String) (seed : UInt64) (s : State) (n : Nat)
    (out : Outcome) (errMsg : String) : IO (State × Option ByteArray) := do
  match step s n out with
  | some next =>
    match out with
    | .ok bytes => return (next, some bytes)
    | .invalidInput => return (next, none)
  | none =>
    let detail := match out with
      | .invalidInput => s!"unexpected EINVAL: {errMsg}"
      | .ok bytes =>
        if n >= randomBytesLimit then s!"expected EINVAL, got {bytes.size} bytes"
        else if bytes.size != n then s!"got length {bytes.size}"
        else s!"duplicate output at length >= {uniqueThreshold}"
    throw (IO.userError s!"{label} seed={seed} n={n}: {detail}")

private def checkCall (label : String) (seed : UInt64) (s : State) (n : Nat) :
    IO (State × Option ByteArray) := do
  let (out, errMsg) ← callRandom label seed n
  stepRandom label seed s n out errMsg

private def runSuite (seed : UInt64) (steps : Nat) : IO Unit := do
  let mut state := State.empty
  for h : i in [0 : edgeLengths.size] do
    let n := edgeLengths[i]
    let (next, bytes?) ← checkCall s!"edge[{i}]" seed state n
    let bs := bytes?.getD ByteArray.empty
    if n == 32 && !hasNonZero bs 0 32 then
      throw (IO.userError s!"edge[{i}] seed={seed}: 32-byte sample was all zeros")
    if n == 65536 then
      for off in #[0, 32768, 65504] do
        if !hasNonZero bs off (off + 32) then
          throw (IO.userError s!"edge[{i}] seed={seed}: 32-byte slice at offset {off} was zero")
      let ones := popcount bs
      if ones < 245_000 || ones > 279_000 then
        throw (IO.userError s!"edge[{i}] seed={seed}: 65536-byte popcount {ones} outside [245000, 279000]")
    state := next
  let mut firstByte? : Option UInt8 := none
  let mut allSame := true
  for i in [:64] do
    let (next, bytes?) ← checkCall s!"one_byte[{i}]" seed state 1
    let some b := bytes?.bind (·.data[0]?)
      | throw (IO.userError s!"one_byte[{i}] seed={seed}: missing byte")
    match firstByte? with
    | none => firstByte? := some b
    | some fb => if b != fb then allSame := false
    state := next
  if allSame then
    throw (IO.userError s!"one_byte seed={seed}: all 64 1-byte reads were identical")
  let ((outEintr, errEintr), fired) ← withGetrandomEintr 3 do
    let mut nestedBusy := false
    try discard <| withGetrandomEintr 1 (pure ())
    catch e => if isEbusy e then nestedBusy := true else throw e
    if !nestedBusy then
      throw (IO.userError s!"eintr seed={seed}: nested withGetrandomEintr succeeded")
    callRandom "eintr" seed 64
  if fired != 3 then
    throw (IO.userError s!"eintr seed={seed}: expected 3 EINTR injections, got {fired}")
  let (nextEintr, eintr?) ← stepRandom "eintr" seed state 64 outEintr errEintr
  let eintrBs := eintr?.getD ByteArray.empty
  if !hasNonZero eintrBs 0 32 || !hasNonZero eintrBs 32 64 then
    throw (IO.userError s!"eintr seed={seed}: 32-byte half of 64-byte sample was zero")
  state := nextEintr
  for huge in invalidLengths do
    let (next, _) ← checkCall "invalid" seed state huge
    state := next
  let mut rng := Rng.seed seed
  for i in [0 : steps] do
    let (n, nextRng) := pickLength rng
    rng := nextRng
    let (next, _) ← checkCall s!"step[{i}]" seed state n
    state := next
  let mut sawSig := false
  for attempt in [:4] do
    let lbl := s!"multi_chunk[{attempt}]"
    let ((out, errMsg), hits) ← withRawGetrandom <| withSigalrm 50_000 do
      callRandom lbl seed multiChunkLen
    let (nextBig, big?) ← stepRandom lbl seed state multiChunkLen out errMsg
    let big := big?.getD ByteArray.empty
    for off in #[0, 16_777_216, 33_554_400, 33_554_432] do
      if !hasNonZero big off (off + 32) then
        throw (IO.userError s!"{lbl} seed={seed}: 32-byte slice at offset {off} was zero")
    state := nextBig
    if hits > 0 then
      sawSig := true
      break
  if !sawSig then
    throw (IO.userError s!"multi_chunk seed={seed}: 0 SIGALRM deliveries across 4 attempts")

def suite : FuzzSuite := { name := "random", run := runSuite }

end Fuzz.Random
