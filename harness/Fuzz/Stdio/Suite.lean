import Fuzz.Common.Rng
import Fuzz.Common.SigPump
import Fuzz.Common.Suite
import LeanSwe.Io.Stdio.Interface
import LeanSweProofs.Io.Stdio.Model

namespace Fuzz.Stdio

open Fuzz.Common LeanSwe.Io.Stdio LeanSweProofs LeanSweProofs.World LeanSweProofs.Io.Stdio.Model

@[extern "leanswe_fuzz_stdio_init_sigpipe"] private opaque initSigpipe (mode : UInt32) : IO Unit
@[extern "leanswe_fuzz_stdio_sigpipe_state"] private opaque sigpipeState : IO UInt32
@[extern "leanswe_fuzz_stdio_run"]
private opaque runProbe (exe seed idx : @& String) (stdin : @& ByteArray)
    (chunkCap flags cutOut cutErr : UInt32) : IO (UInt32 × ByteArray × ByteArray)
@[extern "leanswe_fuzz_stdio_run_fifo"]
private opaque runFifo (exe seed : @& String) (cutBytes : UInt32) :
    IO (UInt32 × ByteArray × ByteArray)
@[extern "leanswe_fuzz_stdio_run_pty"]
private opaque runPty (exe seed : @& String) (stallMs : UInt32) :
    IO (UInt32 × Bool × UInt32 × UInt32 × ByteArray)
@[extern "leanswe_fuzz_stdio_run_tcp_errq"]
private opaque runTcpErrq (exe seed : @& String) (isWrite : Bool) (input : @& ByteArray)
    (stallMs : UInt32) : IO (UInt32 × Bool × UInt32 × UInt32 × ByteArray)
@[extern "leanswe_fuzz_stdio_run_reg"]
private opaque runReg (exe seed : @& String) (input : @& ByteArray) :
    IO (UInt32 × ByteArray × ByteArray)
@[extern "leanswe_fuzz_stdio_run_closed_peer"]
private opaque runClosedPeer (exe seed : @& String) (mode : UInt32) : IO UInt32

private structure Case where
  stdin : ByteArray := ByteArray.empty
  chunkCap : UInt32 := 0
  flags : UInt32 := 0
  cutOut : UInt32 := 0
  cutErr : UInt32 := 0
  ops : Array Op := #[]

private def repPat (pat : ByteArray) (n : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn fun (i : Fin n) => pat.get! (i.val % pat.size))

private def flagCloseIn : UInt32 := 1
private def flagCloseOut : UInt32 := 2
private def flagCloseErr : UInt32 := 4
private def flagBreakOut : UInt32 := 8
private def flagBreakErr : UInt32 := 16
private def flagWrongIn : UInt32 := 32
private def flagWrongOut : UInt32 := 64
private def flagWrongErr : UInt32 := 128
private def flagNonBlock : UInt32 := 256
private def flagSigalrm : UInt32 := 512
private def flagBlockSigpipe : UInt32 := 1024
private def flagPendingSigpipe : UInt32 := 2048
private def flagDirIn : UInt32 := 4096

private def hasFlag (flags mask : UInt32) : Bool := (flags &&& mask) != 0
private def isRemappedNull (flags bit : UInt32) : Bool := hasFlag flags bit
private def isWrongMode (flags nullBit badBit : UInt32) : Bool :=
  !hasFlag flags nullBit && hasFlag flags badBit
private def isBrokenPipe (flags nullBit badBit pipeBit : UInt32) : Bool :=
  !hasFlag flags nullBit && !hasFlag flags badBit && hasFlag flags pipeBit

private def isClosedIn (flags : UInt32) : Bool :=
  !hasFlag flags flagCloseIn && (hasFlag flags flagWrongIn || hasFlag flags flagDirIn)
private def isClosedOut (flags : UInt32) : Bool :=
  isWrongMode flags flagCloseOut flagWrongOut ||
    isBrokenPipe flags flagCloseOut flagWrongOut flagBreakOut
private def isClosedErr (flags : UInt32) : Bool :=
  isWrongMode flags flagCloseErr flagWrongErr ||
    isBrokenPipe flags flagCloseErr flagWrongErr flagBreakErr

private def mkWorld (c : Case) : World :=
  { procs := ProcsState.single 0 {
      stdin := {
        unread := if isRemappedNull c.flags flagCloseIn then ByteArray.empty else c.stdin
        eof := true
        closed := isClosedIn c.flags
      }
      stdout := { closed := isClosedOut c.flags }
      stderr := { closed := isClosedErr c.flags } } }

private def writeSpec (c : Case) (p : Proc) (oLen eLen : Nat) : Op → Option (Outcome × Option Nat)
  | .readStdin _ => none
  | .writeStdout bs =>
    some <| one bs (isRemappedNull c.flags flagCloseOut) c.cutOut p.stdout.closed oLen
  | .writeStderr bs =>
    some <| one bs (isRemappedNull c.flags flagCloseErr) c.cutErr p.stderr.closed eLen
where one bs isNull cut closed n :=
  if bs.isEmpty then (.written, none)
  else if !closed && !isNull && cut > 0 then (.closed, some n)
  else (if closed then .closed else .written, none)

private def genRandom : StateM Rng Case := do
  let flags ← if (← modifyGet (·.nextNat 10)) >= 6 then
    let m0 ← modifyGet (·.choose #[0, flagCloseIn, flagWrongIn, flagDirIn] 0)
    let m1 ← modifyGet (·.choose #[0, flagCloseOut, flagBreakOut, flagWrongOut] 0)
    let m2 ← modifyGet (·.choose #[0, flagCloseErr, flagBreakErr, flagWrongErr] 0)
    pure (m0 ||| m1 ||| m2)
  else
    pure 0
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
      let closed := if kind == 1 then isClosedOut flags else isClosedErr flags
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
  | 1 =>
    let big := repPat pat 80000
    { flags := flagCloseIn ||| flagCloseOut ||| flagCloseErr
      ops := #[.readStdin 0, .readStdin 1, .readStdin (1 <<< 64),
        .writeStdout e, .writeStdout "x".toUTF8, .writeStdout big,
        .writeStderr e, .writeStderr "x".toUTF8, .writeStderr big] }
  | 2 => { stdin := "hi".toUTF8, flags := flagBreakOut ||| flagBreakErr
           ops := #[.writeStdout e, .writeStdout "boom".toUTF8, .writeStderr e,
             .writeStderr "boom".toUTF8, .readStdin 10] }
  | 3 => { cutOut := 1024, ops := #[.writeStdout (repPat pat 2097152), .writeStderr "ok".toUTF8] }
  | 4 => { cutErr := 2048, ops := #[.writeStderr (repPat pat 2097152), .writeStdout "ok".toUTF8] }
  | 5 => { flags := flagWrongIn ||| flagWrongOut ||| flagWrongErr
           ops := #[.readStdin 0, .readStdin 1, .readStdin (1 <<< 64), .writeStdout e,
             .writeStdout "x".toUTF8, .writeStderr e, .writeStderr "x".toUTF8] }
  | 6 =>
    let big := repPat pat 2097152
    { stdin := repPat pat 8192, chunkCap := 513, flags := flagNonBlock
      ops := #[.writeStdout "R".toUTF8, .readStdin 4096, .writeStdout big, .writeStderr big] }
  | 7 =>
    let big := repPat pat 2097152
    { stdin := repPat pat 8192, chunkCap := 513, flags := flagSigalrm
      ops := #[.writeStdout "R".toUTF8, .readStdin 4096, .writeStdout big, .writeStderr big] }
  | 8 => { flags := flagBreakOut ||| flagBreakErr ||| flagBlockSigpipe
           ops := #[.writeStdout "boom".toUTF8, .writeStderr "boom".toUTF8] }
  | 9 => { flags := flagBreakOut ||| flagBreakErr ||| flagPendingSigpipe
           ops := #[.writeStdout "boom".toUTF8, .writeStderr "boom".toUTF8] }
  | 10 =>
    let big := repPat pat 2097152
    { stdin := repPat pat 8192, chunkCap := 513, flags := flagNonBlock ||| flagSigalrm
      ops := #[.writeStdout "R".toUTF8, .readStdin 4096, .writeStdout big, .writeStderr big] }
  | 11 =>
    { flags := flagBreakOut ||| flagBreakErr ||| flagNonBlock
      ops := #[.writeStdout e, .writeStdout "boom".toUTF8, .writeStdout e,
        .writeStdout "boom".toUTF8, .writeStderr e, .writeStderr "boom".toUTF8,
        .writeStderr e, .writeStderr "boom".toUTF8] }
  | 12 =>
    { flags := flagDirIn
      ops := #[.readStdin 0, .readStdin 1, .readStdin 0, .readStdin 1, .readStdin (1 <<< 64)] }
  | _ => (genRandom.run (Rng.seed (seed ^^^ (idx.toUInt64 * 0x9e3779b97f4a7c15)))).1

-- Exceeds Linux default pipe/FIFO capacity (`16 * PAGE_SIZE`) even on 64 KiB-page `aarch64`.
private def fifoPayload (seed : UInt64) : ByteArray :=
  let (pat, _) := (Rng.seed (seed ^^^ 0x4649464f)).nextBytes 251
  repPat pat 2097152

private def backoffPayload (seed salt : UInt64) (n : Nat) : ByteArray :=
  let (pat, _) := (Rng.seed (seed ^^^ salt)).nextBytes 251
  repPat pat n

private def stallWriteSize : Nat := 65536
private def stallReadSize : Nat := 8192
private def backoffStallMs : UInt32 := 200
private def maxBackoffCpuMs : UInt32 := 50

private def regInPayload (seed : UInt64) : ByteArray :=
  backoffPayload seed 0x52454749 20000

private def regErrPayload (seed : UInt64) : ByteArray :=
  backoffPayload seed 0x52454745 12345

private def execOp : Op → IO Outcome
  | .readStdin n => do
    match ← readStdin n with
    | .ok bs => pure (.read bs)
    | .error .closed => pure .closed
  | .writeStdout bs => do
    match ← writeStdout bs with
    | .ok () => pure .written
    | .error .closed => pure .closed
  | .writeStderr bs => do
    match ← writeStderr bs with
    | .ok () => pure .written
    | .error .closed => pure .closed

def probeMain (args : List String) : IO UInt32 := do
  let [sStr, iStr] := args | return 2
  let some sNat := sStr.toNat? | return 3
  if sNat >= UInt64.size then return 4
  if iStr == "fifo" then
    initSigpipe 0
    let payload := fifoPayload sNat.toUInt64
    match ← writeStdout payload with
    | .ok () => return if (← sigpipeState) == 0 then 0 else 5
    | .error .closed => return if (← sigpipeState) == 0 then 10 else 5
  if iStr == "stall_write" then
    initSigpipe 0
    let .ok () ← writeStderr "R".toUTF8 | return 11
    let .ok () ← writeStdout (backoffPayload sNat.toUInt64 0x5354414c stallWriteSize) | return 11
    return if (← sigpipeState) == 0 then 0 else 5
  if iStr == "stall_read" then
    initSigpipe 0
    let .ok () ← writeStderr "R".toUTF8 | return 11
    repeat
      let .ok chunk ← readStdin 4096 | return 11
      if chunk.isEmpty then break
      let .ok () ← writeStdout chunk | return 11
    return if (← sigpipeState) == 0 then 0 else 5
  if iStr == "reg" then
    initSigpipe 0
    let seed := sNat.toUInt64
    let .ok z ← readStdin 0 | return 11
    if !z.isEmpty then return 12
    let .ok () ← writeStdout ByteArray.empty | return 11
    let .ok () ← writeStderr ByteArray.empty | return 11
    let mut acc := ByteArray.empty
    repeat
      let .ok chunk ← readStdin 4096 | return 11
      if chunk.isEmpty then break
      acc := acc ++ chunk
    let .ok eof1 ← readStdin 64 | return 11
    let .ok eof2 ← readStdin (1 <<< 64) | return 11
    if !eof1.isEmpty || !eof2.isEmpty then return 13
    let .ok () ← writeStdout acc | return 11
    let .ok () ← writeStderr (regErrPayload seed) | return 11
    return if (← sigpipeState) == 0 then 0 else 5
  if iStr == "tcp_rst_read" || iStr == "pty_master_read_closed_slave" then
    let .ok z0 ← readStdin 0 | return 11
    if !z0.isEmpty then return 12
    let .error .closed ← readStdin 16 | return 13
    let .ok z1 ← readStdin 0 | return 14
    if !z1.isEmpty then return 15
    let .error .closed ← readStdin 16 | return 16
    return 0
  if iStr == "tcp_rst_write" then
    initSigpipe 0
    let .ok () ← writeStdout ByteArray.empty | return 11
    let .error .closed ← writeStdout "boom".toUTF8 | return 12
    let .ok () ← writeStdout ByteArray.empty | return 13
    let .error .closed ← writeStdout "boom".toUTF8 | return 14
    return if (← sigpipeState) == 0 then 0 else 5
  if iStr == "pty_slave_closed_master" then
    initSigpipe 0
    let .ok eof ← readStdin 16 | return 11
    if !eof.isEmpty then return 12
    let .ok () ← writeStdout ByteArray.empty | return 13
    let .error .closed ← writeStdout "boom".toUTF8 | return 14
    let .ok () ← writeStdout ByteArray.empty | return 15
    let .error .closed ← writeStdout "boom".toUTF8 | return 16
    return if (← sigpipeState) == 0 then 0 else 5
  let some idx := iStr.toNat? | return 3
  let c := buildCase sNat.toUInt64 idx
  let sigMode : UInt32 :=
    if hasFlag c.flags flagPendingSigpipe then 2
    else if hasFlag c.flags flagBlockSigpipe then 1
    else 0
  let wantSig : UInt32 :=
    if hasFlag c.flags flagPendingSigpipe then 3
    else if hasFlag c.flags flagBlockSigpipe then 1
    else 0
  initSigpipe sigMode
  let runBody : IO UInt32 := do
    let mut w := mkWorld c
    for op in c.ops do
      let out ← execOp op
      if (← sigpipeState) != wantSig then return 5
      let some p := w.procs.selfProc? | return 6
      let some w' := step w op out ((writeSpec c p 0 0 op).bind (·.2)) | return 7
      if !w'.isValid then return 8
      w := w'
    if !isClosedIn c.flags && c.cutOut == 0 && c.cutErr == 0 then
      while !(w.procs.selfProc?.map (·.stdin.unread.isEmpty)).getD true do
        let out ← execOp (.readStdin 4096)
        match step w (.readStdin 4096) out with
        | some w' => w := w' | none => return 9
      for n in #[1, 64, 1 <<< 64] do
        let out ← execOp (.readStdin n)
        if (step w (.readStdin n) out).isNone then return 10
    return 0
  if hasFlag c.flags flagSigalrm then
    let (code, hits) ← withSigalrm 200_000 runBody
    return if code == 0 && hits == 0 then 12 else code
  runBody

private def checkParent (label : String) (c : Case) (gotOut gotErr : ByteArray) : IO Unit := do
  let mut w := mkWorld c
  for op in c.ops do
    let some p := w.procs.selfProc? | throw (IO.userError s!"{label}: missing self")
    if let some (o, m) := writeSpec c p gotOut.size gotErr.size op then
      w ← (step w op o m).getDM (throw (IO.userError s!"{label}: model mismatch"))
  let some p := w.procs.selfProc? | throw (IO.userError s!"{label}: missing self")
  let expOut := if isRemappedNull c.flags flagCloseOut then ByteArray.empty else p.stdout.written
  let expErr := if isRemappedNull c.flags flagCloseErr then ByteArray.empty else p.stderr.written
  let cutOutHit := !isRemappedNull c.flags flagCloseOut && !isClosedOut c.flags && c.cutOut > 0
  let cutErrHit := !isRemappedNull c.flags flagCloseErr && !isClosedErr c.flags && c.cutErr > 0
  if (cutOutHit && gotOut.size != c.cutOut.toNat) || gotOut != expOut then
    throw (IO.userError s!"{label}: stdout mismatch got={gotOut.size} exp={expOut.size}")
  if (cutErrHit && gotErr.size != c.cutErr.toNat) || gotErr != expErr then
    throw (IO.userError s!"{label}: stderr mismatch got={gotErr.size} exp={expErr.size}")

private def checkFifo (exe : String) (seed : UInt64) : IO Unit := do
  let payload := fifoPayload seed
  let w0 : World := { procs := ProcsState.single 0 {} }
  let mut sawWritten := false
  for trial in [:24] do
    let (code, r1, r2) ← runFifo exe (toString seed) 4096
    let got := r1 ++ r2
    let tag := s!"seed={seed} fifo[{trial}]"
    if code == 0 then
      if got != payload || (step w0 (.writeStdout payload) .written).isNone then
        throw (IO.userError s!"{tag}: .written mismatch r1={r1.size} r2={r2.size}")
      sawWritten := true
    else if code == 10 then
      if got.size >= payload.size || payload.extract 0 got.size != got ||
          (step w0 (.writeStdout payload) .closed (some got.size)).isNone then
        throw (IO.userError s!"{tag}: .closed mismatch r1={r1.size} r2={r2.size}")
    else
      throw (IO.userError s!"{tag}: probe exit {code}")
    if trial + 1 >= 4 && sawWritten then break
  if !sawWritten then
    throw (IO.userError s!"seed={seed} fifo: 0 of 24 trials hit mid-write reopen (.written)")

private def checkBackoffRes (tag : String) (want : ByteArray) (wantErrq? : Option UInt32)
    (res : UInt32 × Bool × UInt32 × UInt32 × ByteArray) : IO Unit := do
  let (code, stalled, cpuMs, errq, got) := res
  if code != 0 then throw (IO.userError s!"{tag}: probe exit {code}")
  if !stalled then throw (IO.userError s!"{tag}: exited before {backoffStallMs}ms stall")
  if cpuMs >= maxBackoffCpuMs then
    throw (IO.userError s!"{tag}: cpu={cpuMs}ms >= {maxBackoffCpuMs}ms in {backoffStallMs}ms")
  if let some exp := wantErrq? then
    if errq != exp then throw (IO.userError s!"{tag}: errqueue count got={errq} exp={exp}")
  if got != want then
    throw (IO.userError s!"{tag}: byte mismatch got={got.size} exp={want.size}")

private def checkBackoff (exe : String) (seed : UInt64) : IO Unit := do
  let wPayload := backoffPayload seed 0x5354414c stallWriteSize
  let rPayload := backoffPayload seed 0x54435052 stallReadSize
  let w0 : World := { procs := ProcsState.single 0 {} }
  let ptyRes ← runPty exe (toString seed) backoffStallMs
  checkBackoffRes s!"seed={seed} pty_write" wPayload none ptyRes
  if (step w0 (.writeStdout wPayload) .written).isNone then
    throw (IO.userError s!"seed={seed} pty_write: model mismatch")
  let tcpReadRes ← runTcpErrq exe (toString seed) false rPayload backoffStallMs
  checkBackoffRes s!"seed={seed} tcp_errq_read" rPayload (some 1) tcpReadRes
  let tcpWriteRes ← runTcpErrq exe (toString seed) true ByteArray.empty backoffStallMs
  checkBackoffRes s!"seed={seed} tcp_errq_write" wPayload (some 1) tcpWriteRes

private def checkRegularFiles (exe : String) (seed : UInt64) : IO Unit := do
  let inp := regInPayload seed
  let expErr := regErrPayload seed
  let (code, gotOut, gotErr) ← runReg exe (toString seed) inp
  if code != 0 then throw (IO.userError s!"seed={seed} reg: probe exit {code}")
  if gotOut != inp then
    throw (IO.userError s!"seed={seed} reg: stdout mismatch got={gotOut.size} exp={inp.size}")
  if gotErr != expErr then
    throw (IO.userError s!"seed={seed} reg: stderr mismatch got={gotErr.size} exp={expErr.size}")

private def checkClosedPeers (exe : String) (seed : UInt64) : IO Unit := do
  let names := #["tcp_rst_read", "tcp_rst_write", "pty_master_read_closed_slave",
    "pty_slave_closed_master"]
  for (name, mode) in names.zipIdx do
    let code ← runClosedPeer exe (toString seed) mode.toUInt32
    if code != 0 then
      throw (IO.userError s!"seed={seed} {name}: probe exit {code}")

private def runStdio (seed : UInt64) (steps : Nat) : IO Unit := do
  let exe := ((← IO.appDir) / "leanswe-stdio-probe").toString
  for idx in [:13 + (steps + 9) / 10] do
    let c := buildCase seed idx
    let (code, gotOut, gotErr) ←
      runProbe exe (toString seed) (toString idx) c.stdin c.chunkCap c.flags c.cutOut c.cutErr
    if code != 0 then throw (IO.userError s!"seed={seed} case={idx}: probe exit {code}")
    checkParent s!"seed={seed} case={idx}" c gotOut gotErr
  checkFifo exe seed
  checkBackoff exe seed
  checkRegularFiles exe seed
  checkClosedPeers exe seed
def suite : FuzzSuite := { name := "stdio", run := runStdio }
end Fuzz.Stdio
