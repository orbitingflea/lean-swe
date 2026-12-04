import Fuzz.Common.Rng
import Fuzz.Common.Suite
import LeanSwe.Io.Stdio.Interface
import LeanSweProofs.Io.Stdio.Model

/-! Deterministic child-probe fuzz suite for `LeanSwe.Io.Stdio`. -/

namespace Fuzz.Stdio

open Fuzz.Common LeanSwe.Io.Stdio LeanSweProofs LeanSweProofs.World LeanSweProofs.Io.Stdio.Model

@[extern "leanswe_fuzz_stdio_init_sigpipe"] private opaque initSigpipe : IO Unit
@[extern "leanswe_fuzz_stdio_sigpipe_clean"] private opaque sigpipeClean : IO Bool
@[extern "leanswe_fuzz_stdio_run"]
private opaque runProbe (exe seed idx : @& String) (stdin : @& ByteArray)
    (chunkCap flags cutOut cutErr : UInt32) : IO (UInt32 × ByteArray × ByteArray)

private structure Case where
  stdin : ByteArray := ByteArray.empty
  chunkCap : UInt32 := 0
  flags : UInt32 := 0
  cutOut : UInt32 := 0
  cutErr : UInt32 := 0
  ops : Array Op := #[]

private def repPat (pat : ByteArray) (n : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn fun (i : Fin n) => pat.get! (i.val % pat.size))
private def isClosed (flags mask : UInt32) : Bool := (flags &&& mask) != 0

private def mkWorld (c : Case) : World :=
  { procs := ProcsState.single 0 {
      stdin := { unread := c.stdin, eof := true, closed := isClosed c.flags 1 }
      stdout := { closed := isClosed c.flags (2 ||| 8) }
      stderr := { closed := isClosed c.flags (4 ||| 16) } } }

private def writeSpec (c : Case) (p : Proc) (oLen eLen : Nat) : Op → Option (Outcome × Option Nat)
  | .readStdin _ => none
  | .writeStdout bs => some <| one bs c.cutOut p.stdout.closed oLen
  | .writeStderr bs => some <| one bs c.cutErr p.stderr.closed eLen
where one bs cut closed n :=
  if bs.isEmpty then (.written, none)
  else if !closed && cut > 0 then (.closed, some n)
  else (if closed then .closed else .written, none)

private def genRandom : StateM Rng Case := do
  let flags ← if (← modifyGet (·.nextNat 10)) >= 6
    then Nat.toUInt32 <$> modifyGet (·.nextNat 32) else pure 0
  let stdin ← modifyGet (·.nextBytes (← modifyGet (·.nextRange 0 12288)))
  let chunkCap ← Nat.toUInt32 <$> modifyGet (·.choose #[0, 1, 7, 64, 513, 4096] 0)
  let mut ops : Array Op := #[]
  for _ in [:(← modifyGet (·.nextRange 10 20))] do
    let (kind, bkt) := (← modifyGet (·.nextNat 3), ← modifyGet (·.nextNat 12))
    let op ← if kind == 0 then
      .readStdin <$> if bkt <= 1 then pure bkt else if bkt == 11 then pure (1 <<< 64)
        else if bkt == 10 then modifyGet (·.nextRange 65536 100000)
        else modifyGet (if bkt < 6 then (·.nextRange 2 64) else (·.nextRange 65 4096))
    else
      let closed := isClosed flags (if kind == 1 then 2 ||| 8 else 4 ||| 16)
      let n ← if bkt == 0 then pure 0
        else if bkt == 11 && !closed then modifyGet (·.nextRange 70000 90000)
        else modifyGet (if bkt < 7 then (·.nextRange 1 64) else (·.nextRange 65 4096))
      pure <| (if kind == 1 then Op.writeStdout else Op.writeStderr) (← modifyGet (·.nextBytes n))
    ops := ops.push op
  return { stdin, chunkCap, flags, ops }

private def buildCase (seed : UInt64) (idx : Nat) : Case :=
  let (pat, _) := (Rng.seed (seed ^^^ idx.toUInt64)).nextBytes 251
  let e := ByteArray.empty
  match idx with
  | 0 =>
    let all := ByteArray.mk (Array.ofFn fun (i : Fin 256) => i.val.toUInt8)
    let big := repPat pat 131072
    { stdin := all ++ repPat pat 80000 ++ "tail".toUTF8, chunkCap := 513
      ops := #[.readStdin 0, .writeStdout e, .writeStderr e, .readStdin 1, .readStdin (1 <<< 64),
        .writeStdout all, .writeStderr all, .writeStdout big, .writeStderr big] }
  | 1 => { flags := 1 ||| 2 ||| 4, ops := #[.readStdin 0, .readStdin 1, .readStdin (1 <<< 64),
      .writeStdout e, .writeStdout "x".toUTF8, .writeStderr e, .writeStderr "x".toUTF8] }
  | 2 => { stdin := "hi".toUTF8, flags := 8 ||| 16, ops := #[.writeStdout e,
      .writeStdout "boom".toUTF8, .writeStderr e, .writeStderr "boom".toUTF8, .readStdin 10] }
  | 3 => { cutOut := 1024, ops := #[.writeStdout (repPat pat 2097152), .writeStderr "ok".toUTF8] }
  | 4 => { cutErr := 2048, ops := #[.writeStderr (repPat pat 2097152), .writeStdout "ok".toUTF8] }
  | _ => (genRandom.run (Rng.seed (seed ^^^ (idx.toUInt64 * 0x9e3779b97f4a7c15)))).1

private def execOp : Op → IO Outcome
  | .readStdin n => try pure (.read (← readStdin n)) catch _ => pure .closed
  | .writeStdout bs => try writeStdout bs; pure .written catch _ => pure .closed
  | .writeStderr bs => try writeStderr bs; pure .written catch _ => pure .closed

/-- Child entrypoint invoked by `leanswe-stdio-probe` for case `(seed, idx)`. -/
def probeMain (args : List String) : IO UInt32 := do
  initSigpipe
  let [sStr, iStr] := args | return 2
  let (some sNat, some idx) := (sStr.toNat?, iStr.toNat?) | return 3
  if sNat >= UInt64.size then return 4
  let c := buildCase sNat.toUInt64 idx
  let mut w := mkWorld c
  for op in c.ops do
    let out ← execOp op
    if !(← sigpipeClean) then return 5
    let some p := w.procs.selfProc? | return 6
    let some w' := step w op out ((writeSpec c p 0 0 op).bind (·.2)) | return 7
    if !w'.isValid then return 8
    w := w'
  if !isClosed c.flags 1 && c.cutOut == 0 && c.cutErr == 0 then
    while !(w.procs.selfProc?.map (·.stdin.unread.isEmpty)).getD true do
      match step w (.readStdin 4096) (← execOp (.readStdin 4096)) with
      | some w' => w := w' | none => return 9
    for n in #[1, 64, 1 <<< 64] do
      if (step w (.readStdin n) (← execOp (.readStdin n))).isNone then return 10
  return 0

private def checkParent (label : String) (c : Case) (gotOut gotErr : ByteArray) : IO Unit := do
  let mut w := mkWorld c
  for op in c.ops do
    let some p := w.procs.selfProc? | throw (IO.userError s!"{label}: missing self")
    if let some (o, m) := writeSpec c p gotOut.size gotErr.size op then
      w ← (step w op o m).getDM (throw (IO.userError s!"{label}: model mismatch"))
  let some p := w.procs.selfProc? | throw (IO.userError s!"{label}: missing self")
  if (c.cutOut > 0 && gotOut.size != c.cutOut.toNat) || gotOut != p.stdout.written then
    throw (IO.userError s!"{label}: stdout mismatch got={gotOut.size} exp={p.stdout.written.size}")
  if (c.cutErr > 0 && gotErr.size != c.cutErr.toNat) || gotErr != p.stderr.written then
    throw (IO.userError s!"{label}: stderr mismatch got={gotErr.size} exp={p.stderr.written.size}")

private def runStdio (seed : UInt64) (steps : Nat) : IO Unit := do
  let exe := ((← IO.appDir) / "leanswe-stdio-probe").toString
  for idx in [:5 + (steps + 9) / 10] do
    let c := buildCase seed idx
    let (code, gotOut, gotErr) ←
      runProbe exe (toString seed) (toString idx) c.stdin c.chunkCap c.flags c.cutOut c.cutErr
    if code != 0 then throw (IO.userError s!"seed={seed} case={idx}: probe exit {code}")
    checkParent s!"seed={seed} case={idx}" c gotOut gotErr
/-- Registered fuzz suite for `LeanSwe.Io.Stdio`. -/
def suite : FuzzSuite := { name := "stdio", run := runStdio }
end Fuzz.Stdio
