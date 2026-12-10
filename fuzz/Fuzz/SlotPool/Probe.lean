import LeanSwe.Io.Clock.Interface
import LeanSwe.Io.Fs.Interface
import LeanSwe.Io.SlotPool.Interface

open LeanSwe.Io.Clock LeanSwe.Io.Fs LeanSwe.Io.SlotPool

@[extern "leanswe_fuzz_fs_drop_creds"]
private opaque rawDropCreds (uid gid : UInt32) (groups : @& Array UInt32) : IO Bool

private def maxSleepNanos : Nat := (1 <<< 62) - 1

private def emitLine (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

private def hexVal (b : UInt8) : Option UInt8 :=
  if 0x30 <= b && b <= 0x39 then some (b - 0x30)
  else if 0x61 <= b && b <= 0x66 then some (b - 0x61 + 10)
  else if 0x41 <= b && b <= 0x46 then some (b - 0x41 + 10)
  else none

private def fromHex? (s : String) : Option ByteArray := do
  let raw := s.toUTF8
  guard (raw.size % 2 == 0)
  let count := raw.size / 2
  let mut out := ByteArray.emptyWithCapacity count
  for i in [:count] do
    let hi ← hexVal (raw.get! (2 * i))
    let lo ← hexVal (raw.get! (2 * i + 1))
    out := out.push ((hi <<< 4) ||| lo)
  return out

private def errTag : SlotPoolError → String
  | .invalidInput => "invalidInput"
  | .notFound => "notFound"
  | .permissionDenied => "permissionDenied"
  | .notDir => "notDir"
  | .symlinkLoop => "symlinkLoop"
  | .unsupported => "unsupported"

private def clampHoldNanos (holdMs : Nat) : UInt64 :=
  UInt64.ofNat (min (holdMs * 1_000_000) maxSleepNanos)

private def runHold (poolDir : ByteArray) (totalSlots holdMs : Nat) : IO UInt32 := do
  let cfg : PoolConfig := { poolDir, totalSlots, pollIntervalMs := 1 }
  match ← withSlot cfg .noWait fun slotIdx => do
      emitLine s!"LOCKED {slotIdx}"
      let line ← (← IO.getStdin).getLine
      if holdMs > 0 && !line.isEmpty then
        sleep (clampHoldNanos holdMs) with
  | .ok (.leased _ _) => pure 0
  | .ok .noSlot =>
    emitLine "NOSLOT"
    pure 2
  | .error e =>
    emitLine s!"ERR {errTag e}"
    pure 3

private def collectFreeSlots (cfg : PoolConfig) : Nat → List Nat → IO (Option (List Nat))
  | 0, _ => pure none
  | fuel + 1, acc => do
    match ← withSlot cfg .noWait fun slotIdx => collectFreeSlots cfg fuel (slotIdx :: acc) with
    | .ok (.leased _ res) => pure res
    | .ok .noSlot => pure (some acc.reverse)
    | .error _ => pure none

private def runWorker (poolDir : ByteArray) (totalSlots : Nat) : IO UInt32 := do
  let cfg : PoolConfig := { poolDir, totalSlots, pollIntervalMs := 1 }
  let stdin ← IO.getStdin
  let mut exitCode : UInt32 := 0
  repeat do
    let raw ← stdin.getLine
    let cmd := raw.trimAscii.toString
    if raw.isEmpty || cmd == "quit" then
      break
    else if cmd == "acquire" then
      match ← withSlot cfg .noWait fun slotIdx => do
          emitLine s!"LOCKED {slotIdx}"
          let relRaw ← stdin.getLine
          let relCmd := relRaw.trimAscii.toString
          pure (relRaw.isEmpty || relCmd == "quit") with
      | .ok (.leased _ shouldQuit) =>
        if shouldQuit then
          break
        emitLine "RELEASED"
      | .ok .noSlot =>
        emitLine "NOSLOT"
      | .error e =>
        emitLine s!"ERR {errTag e}"
        exitCode := 3
        break
    else
      emitLine s!"BADCMD {cmd}"
      exitCode := 4
      break
  pure exitCode

private def runObserver : IO UInt32 := do
  let stdin ← IO.getStdin
  let mut exitCode : UInt32 := 0
  repeat do
    let raw ← stdin.getLine
    let line := raw.trimAscii.toString
    if raw.isEmpty || line == "quit" then
      break
    match line.splitOn " " with
    | ["probe", hexDir, totalStr] =>
      let (some dir, some total) := (fromHex? hexDir, totalStr.toNat?)
        | do
          emitLine s!"BADCMD {line}"
          exitCode := 4
          break
      let cfg : PoolConfig := { poolDir := dir, totalSlots := total, pollIntervalMs := 1 }
      match ← collectFreeSlots cfg (total + 1) [] with
      | some slots =>
        let body := " ".intercalate (slots.map toString)
        emitLine (if body.isEmpty then "FREE" else s!"FREE {body}")
      | none =>
        emitLine "PROBE_ERR"
        exitCode := 7
        break
    | _ =>
      emitLine s!"BADCMD {line}"
      exitCode := 4
      break
  pure exitCode

private def runInodeRace (lockPath : ByteArray) (iters : Nat) : IO UInt32 := do
  let tmpPath := lockPath ++ ".tmp".toUTF8
  emitLine "READY"
  for i in [:iters] do
    if i % 2 == 0 then
      try discard (unlink lockPath) catch _ => pure ()
    else
      try
        match ← writeFile tmpPath ByteArray.empty with
        | .ok () => discard (rename tmpPath lockPath)
        | .error _ => pure ()
      catch _ => pure ()
    sleep 100_000
  try discard (unlink tmpPath) catch _ => pure ()
  pure 0

private def runUnprivDenied (poolDir : ByteArray) : IO UInt32 := do
  if !(← rawDropCreds 65534 65534 #[]) then
    emitLine "DROP_FAILED"
    return 6
  let cfg : PoolConfig := { poolDir, totalSlots := 1, pollIntervalMs := 1 }
  let t0 ← nowMono
  let res ← withSlot cfg .noWait fun _ => pure ()
  let t1 ← nowMono
  let elapsed := t1 - t0
  match res with
  | .error e =>
    emitLine s!"ERR {errTag e} {elapsed}"
    pure 0
  | .ok .noSlot =>
    emitLine s!"NOSLOT {elapsed}"
    pure 0
  | .ok (.leased idx _) =>
    emitLine s!"LEASED {idx} {elapsed}"
    pure 0

private def decodeDirArg (hexDir : String) : IO ByteArray := do
  match fromHex? hexDir with
  | some dir => pure dir
  | none => throw (IO.userError "invalid hex path argument")

def main (args : List String) : IO UInt32 := do
  match args with
  | ["hold", hexDir, totalStr, msStr] =>
    let dir ← decodeDirArg hexDir
    let (some total, some ms) := (totalStr.toNat?, msStr.toNat?)
      | throw (IO.userError "invalid hold arguments")
    runHold dir total ms
  | ["worker", hexDir, totalStr] =>
    let dir ← decodeDirArg hexDir
    let some total := totalStr.toNat?
      | throw (IO.userError "invalid worker arguments")
    runWorker dir total
  | ["observer"] =>
    runObserver
  | ["unlink-race", hexLockPath, itersStr] =>
    let lockPath ← decodeDirArg hexLockPath
    let some iters := itersStr.toNat?
      | throw (IO.userError "invalid unlink-race arguments")
    runInodeRace lockPath iters
  | ["unpriv-denied", hexDir] =>
    runUnprivDenied (← decodeDirArg hexDir)
  | _ =>
    IO.eprintln "usage: leanswe-slotpool-probe <hold|worker|observer|unlink-race|unpriv-denied> ..."
    pure 1
