import Fuzz.Common.Rng
import Fuzz.Common.Suite
import Fuzz.Fs.Sysctl
import LeanSwe.Io.Clock.Interface
import LeanSwe.Io.Fs.Interface
import LeanSwe.Io.SlotPool.Interface
import LeanSwe.Io.TempDir.Interface
import LeanSweProofs.Io.Fs.Model
import LeanSweProofs.Io.SlotPool.Model
import LeanSweProofs.World
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

namespace Fuzz.SlotPool

open Fuzz.Common LeanSwe.Io.Clock LeanSwe.Io.Fs LeanSwe.Io.SlotPool LeanSwe.Io.TempDir
open LeanSweProofs LeanSweProofs.World LeanSweProofs.Io.SlotPool.Model

@[extern "leanswe_fuzz_fs_mkfifo"]
private opaque rawMkfifo (path : @& ByteArray) (mode : UInt32) : IO Bool

@[extern "leanswe_fuzz_fs_mksock"]
private opaque rawMksock (path : @& ByteArray) (mode : UInt32) : IO Bool

@[extern "leanswe_fuzz_fs_get_creds"]
private opaque rawGetCreds : IO (UInt32 × UInt32 × Array UInt32)

@[extern "leanswe_fuzz_fs_lstat_meta"]
private opaque rawLstatMeta (path : @& ByteArray) : IO (Option (UInt32 × UInt32 × UInt32))

@[extern "leanswe_fuzz_fs_set_umask"]
private opaque rawSetUmask (mask : UInt32) : IO UInt32

private def tightSlackNs : Nat := 500_000_000
private def clampSlackNs : Nat := 300_000_000

private abbrev ProbeChild :=
  IO.Process.Child { stdin := .null, stdout := .piped, stderr := .inherit }

private structure Worker where
  stdin : IO.FS.Handle
  child : ProbeChild
  slot? : Option Nat := none

private structure Observer where
  stdin : IO.FS.Handle
  child : ProbeChild

private structure Harness where
  observer : Observer
  stateRef : IO.Ref State
  worldRootRef : IO.Ref ByteArray
  skipDirRef : IO.Ref (Option ByteArray)
  trackedPoolsRef : IO.Ref (Std.HashMap ByteArray Nat)
  protectedSymlinks : Bool
  protectedRegular : UInt8
  protectedFifos : UInt8

private structure FsSnap where
  nodes : Std.HashMap AbsPath Node := {}
  owners : Std.HashMap AbsPath (UInt32 × UInt32) := {}
  others : Std.HashMap AbsPath UInt32 := {}

private def b (s : String) : ByteArray := s.toUTF8

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def toHex (bs : ByteArray) : String := Id.run do
  let mut s := String.ofList []
  for byte in bs.data do
    let n := byte.toNat
    s := s.push (hexDigit (n / 16))
    s := s.push (hexDigit (n % 16))
  s

private def join (dir name : ByteArray) : ByteArray :=
  if dir == b "/" then dir ++ name else dir.push 0x2f ++ name

private def repByte (byte : UInt8) (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n byte)

private def segLensOk (p : ByteArray) : Bool :=
  if p.size <= 1 || p.get! 0 != 0x2f || p.get! (p.size - 1) == 0x2f then
    false
  else
    let rec go (i cur : Nat) : Bool :=
      if h : i < p.size then
        if p.data[i] == 0x2f then
          cur >= 1 && cur <= 255 && go (i + 1) 0
        else
          go (i + 1) (cur + 1)
      else
        cur >= 1 && cur <= 255
    go 1 0

private def setOfList (xs : List Nat) : Std.HashSet Nat :=
  xs.foldl (init := {}) (·.insert ·)

private def assertTrue (tag : String) (ok : Bool) : IO Unit := do
  if !ok then
    throw (IO.userError s!"slotpool fuzz failed ({tag})")

private def makeMultiSegPath (tag : String) (prefixDir : ByteArray) (targetLen : Nat) :
    IO ByteArray := do
  assertTrue s!"{tag}: targetLen too short" (targetLen >= prefixDir.size + 2)
  let mut out := prefixDir
  while out.size < targetLen do
    let rem := targetLen - out.size
    let segLen := if rem > 202 then 200 else if rem == 202 then 199 else rem - 1
    out := out.push 0x2f ++ repByte 0x61 segLen
  assertTrue s!"{tag}: invalid generated path" (out.size == targetLen && segLensOk out)
  pure out

private def mustFsOk (tag : String) (act : IO (Except FsError Unit)) : IO Unit := do
  match ← act with
  | .ok () => pure ()
  | .error e => throw (IO.userError s!"{tag}: fs op failed: {repr e}")

private def readUmask : IO UInt32 := do
  let cur ← rawSetUmask 0o022
  discard <| rawSetUmask cur
  pure (cur &&& 0o777)

private def recordEntry (tag : String) (raw : ByteArray) (ap : AbsPath) (snap : FsSnap) :
    IO FsSnap := do
  if snap.nodes.contains ap || snap.others.contains ap then
    return snap
  let some (md, u, g) ← rawLstatMeta raw
    | throw (IO.userError s!"{tag}: lstat meta failed")
  let mode := md &&& modeBitsMask
  let owners := snap.owners.insert ap (u, g)
  match ← lstat raw with
  | .ok (.file _ _) =>
    let .ok bs ← readFile raw
      | throw (IO.userError s!"{tag}: readFile failed")
    pure { snap with nodes := snap.nodes.insert ap (.file bs mode), owners }
  | .ok (.symlink _) =>
    let .ok tgt ← readLink raw
      | throw (IO.userError s!"{tag}: readLink failed")
    pure { snap with nodes := snap.nodes.insert ap (.symlink tgt), owners }
  | .ok (.other _) =>
    pure { snap with others := snap.others.insert ap mode, owners }
  | .ok (.dir _) =>
    pure { snap with nodes := snap.nodes.insert ap (.dir mode), owners }
  | .error e => throw (IO.userError s!"{tag}: lstat failed: {repr e}")

private def seedAncestors (tag : String) (ap : AbsPath) (snap0 : FsSnap) : IO FsSnap := do
  let mut snap ← recordEntry tag (b "/") .root snap0
  let mut segs : List ByteArray := []
  for seg in ap.segments.dropLast do
    segs := segs ++ [seg]
    let cur : AbsPath := ⟨segs⟩
    snap ← recordEntry tag (Io.Fs.Model.renderAbsPath cur) cur snap
  pure snap

private partial def collectNodes (tag : String) (skipDir? : Option ByteArray) (dir : ByteArray)
    (snap0 : FsSnap) : IO FsSnap := do
  let some ap := Io.Fs.Model.parseCanonical? dir
    | throw (IO.userError s!"{tag}: non-canonical snapshot path")
  let mut snap ← recordEntry tag dir ap snap0
  if !(snap.nodes.get? ap matches some (.dir _)) || skipDir? == some dir then
    return snap
  match ← listDir dir with
  | .ok names =>
    for name in names do
      let child := join dir name
      if child.size < 4096 then
        snap ← collectNodes tag skipDir? child snap
    pure snap
  | .error e => throw (IO.userError s!"{tag}: listDir failed: {repr e}")

private def resolveLinkRaw (parSegs : List ByteArray) (target : ByteArray) : Option ByteArray :=
  let (isAbs, segs, _) := Io.Fs.Model.parseTarget target
  let resolved := segs.foldl (init := if isAbs then [] else parSegs) fun acc seg =>
    if seg == b "." then acc
    else if seg == b ".." then acc.dropLast
    else acc ++ [seg]
  let raw := Io.Fs.Model.renderAbsPath ⟨resolved⟩
  if raw.size < 4096 then some raw else none

private partial def seedExistingChain (tag : String) (skipDir? : Option ByteArray)
    (raw : ByteArray) (snap0 : FsSnap) (fuel : Nat := 40) : IO FsSnap := do
  if fuel == 0 then
    return snap0
  let some ap := Io.Fs.Model.parseCanonical? raw
    | return snap0
  let mut snap ← recordEntry tag (b "/") .root snap0
  let mut segs : List ByteArray := []
  for seg in ap.segments do
    let parSegs := segs
    segs := segs ++ [seg]
    let cur : AbsPath := ⟨segs⟩
    let curRaw := Io.Fs.Model.renderAbsPath cur
    if (← rawLstatMeta curRaw).isNone then
      return snap
    snap ← recordEntry tag curRaw cur snap
    if let some (.symlink tgt) := snap.nodes.get? cur then
      if let some nextRaw := resolveLinkRaw parSegs tgt then
        snap ← seedExistingChain tag skipDir? nextRaw snap (fuel - 1)
  if (snap.nodes.get? ap matches some (.dir _)) && skipDir? != some raw then
    match ← listDir raw with
    | .ok names =>
      for name in names do
        let child := join raw name
        if child.size < 4096 then
          if let some childAp := Io.Fs.Model.parseCanonical? child then
            snap ← recordEntry tag child childAp snap
    | .error e => throw (IO.userError s!"{tag}: listDir failed: {repr e}")
  pure snap

private def snapshotRoot (tag : String) (h : Harness) (root : ByteArray)
    (extraPath? : Option ByteArray := none)
    (credsOverride? : Option (UInt32 × UInt32 × Array UInt32) := none) :
    IO (World × Io.Fs.Model.HostMeta) := do
  let skipDir? ← h.skipDirRef.get
  let some ap := Io.Fs.Model.parseCanonical? root
    | throw (IO.userError s!"{tag}: non-canonical root")
  let base ← seedAncestors tag ap {}
  let walked ← collectNodes tag skipDir? root base
  let snap ← match extraPath? with
    | some p => seedExistingChain tag skipDir? p walked
    | none => pure walked
  let (euid, egid, grpArr) ← match credsOverride? with
    | some creds => pure creds
    | none => rawGetCreds
  let groups := grpArr.foldl (init := ({} : Std.HashSet UInt32)) (·.insert ·)
  let umask ← readUmask
  let world : World := { fs := { nodes := snap.nodes }, procs := {} }
  let host : Io.Fs.Model.HostMeta := {
    umask
    euid
    egid
    groups
    owners := snap.owners
    others := snap.others
    protectedSymlinks := h.protectedSymlinks
    protectedRegular := h.protectedRegular
    protectedFifos := h.protectedFifos
  }
  pure (world, host)

private def snapshotState (tag : String) (h : Harness) (extraPath? : Option ByteArray := none)
    (credsOverride? : Option (UInt32 × UInt32 × Array UInt32) := none) :
    IO (World × Io.Fs.Model.HostMeta) := do
  snapshotRoot tag h (← h.worldRootRef.get) extraPath? credsOverride?

private def poolKeyIn (w : World) (m : Io.Fs.Model.HostMeta) (raw : ByteArray) : ByteArray :=
  match Io.Fs.Model.parseCanonical? raw with
  | none => raw
  | some ap =>
    match Io.Fs.Model.resolvePath w m ap .followFinal with
    | .found resolved _ _ => Io.Fs.Model.renderAbsPath resolved
    | _ => raw

private def statDevIno (tag : String) (path : ByteArray) : IO String := do
  let some p := String.fromUTF8? path
    | throw (IO.userError s!"{tag}: non-UTF-8 path")
  let out ← IO.Process.output { cmd := "stat", args := #["-c", "%d:%i", p] }
  assertTrue s!"{tag}: stat failed exit={out.exitCode}: {out.stderr}" (out.exitCode == 0)
  pure out.stdout.trimAscii.toString

private def killChildSafe (child : ProbeChild) : IO Unit := do
  if child.pid > 1 then
    try child.kill catch _ => pure ()
  try discard child.wait catch _ => pure ()

private def spawnProbe (probe : String) (args : Array String) : IO (IO.FS.Handle × ProbeChild) := do
  let raw ← IO.Process.spawn {
    cmd := probe
    args
    stdin := .piped
    stdout := .piped
    stderr := .inherit
  }
  raw.takeStdin

private def readLockedSlot (tag : String) (child : ProbeChild) : IO Nat := do
  let line := (← child.stdout.getLine).trimAscii.toString
  match line.splitOn " " with
  | ["LOCKED", idxStr] =>
    let some idx := idxStr.toNat?
      | throw (IO.userError s!"{tag}: bad slot index '{idxStr}'")
    pure idx
  | _ => throw (IO.userError s!"{tag}: expected LOCKED, got '{line}'")

private def startHolder (tag probe : String) (poolDir : ByteArray) (totalSlots holdMs : Nat) :
    IO (IO.FS.Handle × ProbeChild × Nat) := do
  let (stdin, child) ← spawnProbe probe #["hold", toHex poolDir, toString totalSlots, toString holdMs]
  try
    let slot ← readLockedSlot tag child
    pure (stdin, child, slot)
  catch e =>
    killChildSafe child
    throw e

private def signalHolder (stdin : IO.FS.Handle) (msg : String) : IO Unit := do
  stdin.putStrLn msg
  stdin.flush

private def waitExitZero (tag : String) (child : ProbeChild) : IO Unit := do
  let code ← child.wait
  assertTrue s!"{tag}: child exited with {code}" (code == 0)

private def stopHolder (tag : String) (stdin : IO.FS.Handle) (child : ProbeChild) : IO Unit := do
  signalHolder stdin "release"
  waitExitZero tag child

private def withHolder {α : Type} (tag probe : String) (poolDir : ByteArray)
    (totalSlots holdMs : Nat) (body : IO.FS.Handle → ProbeChild → Nat → IO α) : IO α := do
  let (stdin, child, slot) ← startHolder tag probe poolDir totalSlots holdMs
  try
    let v ← body stdin child slot
    if holdMs == 0 then
      stopHolder s!"{tag}.stop" stdin child
    else
      waitExitZero s!"{tag}.wait" child
    pure v
  catch e =>
    killChildSafe child
    throw e

private def startObserver (probe : String) : IO Observer := do
  let (stdin, child) ← spawnProbe probe #["observer"]
  pure { stdin, child }

private def stopObserver (tag : String) (obs : Observer) (checkExit : Bool) : IO Unit := do
  if checkExit then
    signalHolder obs.stdin "quit"
    waitExitZero tag obs.child
  else
    killChildSafe obs.child

private def observerLockedSlots (tag : String) (obs : Observer) (poolDir : ByteArray)
    (totalSlots : Nat) : IO (Std.HashSet Nat) := do
  signalHolder obs.stdin s!"probe {toHex poolDir} {totalSlots}"
  let line := (← obs.child.stdout.getLine).trimAscii.toString
  let freeTokens ←
    if line == "FREE" then
      pure []
    else if let some rest := line.dropPrefix? "FREE " then
      pure (rest.toString.splitOn " ")
    else
      throw (IO.userError s!"{tag}: unexpected observer reply '{line}'")
  let mut freeSet : Std.HashSet Nat := {}
  for tok in freeTokens do
    let some idx := tok.toNat?
      | throw (IO.userError s!"{tag}: bad observer slot '{tok}'")
    assertTrue s!"{tag}: out-of-range observer slot {idx}" (idx < totalSlots)
    assertTrue s!"{tag}: duplicate observer slot {idx}" (!freeSet.contains idx)
    freeSet := freeSet.insert idx
  let mut locked : Std.HashSet Nat := {}
  for i in [:totalSlots] do
    if !freeSet.contains i then
      locked := locked.insert i
  pure locked

private def startWorker (probe : String) (poolDir : ByteArray) (totalSlots : Nat) : IO Worker := do
  let (stdin, child) ← spawnProbe probe #["worker", toHex poolDir, toString totalSlots]
  pure { stdin, child, slot? := none }

private def workerAcquire (tag : String) (w : Worker) : IO (Worker × Option Nat) := do
  signalHolder w.stdin "acquire"
  let line := (← w.child.stdout.getLine).trimAscii.toString
  if line == "NOSLOT" then
    pure ({ w with slot? := none }, none)
  else
    match line.splitOn " " with
    | ["LOCKED", idxStr] =>
      let some idx := idxStr.toNat?
        | throw (IO.userError s!"{tag}: bad worker slot '{idxStr}'")
      pure ({ w with slot? := some idx }, some idx)
    | _ => throw (IO.userError s!"{tag}: unexpected worker acquire reply '{line}'")

private def workerRelease (tag : String) (w : Worker) : IO Worker := do
  signalHolder w.stdin "release"
  let line := (← w.child.stdout.getLine).trimAscii.toString
  assertTrue s!"{tag}: expected RELEASED, got '{line}'" (line == "RELEASED")
  pure { w with slot? := none }

private def workerBusySet (workers : Array Worker) : Std.HashSet Nat :=
  workers.foldl (init := {}) fun acc w =>
    match w.slot? with
    | some idx => acc.insert idx
    | none => acc

private def fmtOutcome {α : Type} [Repr α] : Outcome α String → String
  | .leased s v => s!"leased({s}, {repr v})"
  | .threw s e => s!"threw({s}, {repr e})"
  | .noSlot => "noSlot"
  | .err e => s!"err({repr e})"

private def parseErrTag : String → Option SlotPoolError
  | "invalidInput" => some .invalidInput
  | "notFound" => some .notFound
  | "permissionDenied" => some .permissionDenied
  | "notDir" => some .notDir
  | "symlinkLoop" => some .symlinkLoop
  | "unsupported" => some .unsupported
  | _ => none

private def observeHeld (tag : String) (h : Harness) (poolDir : ByteArray) (totalSlots : Nat)
    (externalBusy : Std.HashSet Nat) (fallback : Std.HashSet (ByteArray × Nat))
    (useObserver : Bool) : IO (Std.HashSet (ByteArray × Nat)) := do
  if !useObserver then
    return fallback
  let curTracked ← h.trackedPoolsRef.get
  let mergedCap := max (curTracked.getD poolDir 0) totalSlots
  let tracked := curTracked.insert poolDir mergedCap
  let mut observed : Std.HashSet (ByteArray × Nat) := fallback.fold (init := {}) fun acc kv =>
    if tracked.contains kv.1 then acc else acc.insert kv
  for (dir, cap) in tracked.toList do
    let locked ← observerLockedSlots tag h.observer dir cap
    let ext := if dir == poolDir then externalBusy else {}
    for busySlot in ext.toList do
      assertTrue s!"{tag}: external slot {busySlot} unexpectedly unlocked" (locked.contains busySlot)
    for slot in locked.toList do
      if !ext.contains slot then
        observed := observed.insert (dir, slot)
  pure observed

private def checkedWithSlot {α : Type} [BEq α] [Repr α] (tag : String) (h : Harness)
    (env : Env) (cfg : PoolConfig) (policy : WaitPolicy) (action : Nat → IO α)
    (allowObserver : Bool := true) : IO (Outcome α String × Nat) := do
  let prevState ← h.stateRef.get
  let (wBefore, mBefore) ← snapshotState s!"{tag}.wBefore" h (some cfg.poolDir)
  let sBefore : State := {
    prevState with
    world := wBefore
    host := mBefore
    poolArtifacts := pruneArtifacts prevState.poolArtifacts wBefore mBefore
  }
  let (poolRoot?, createdDirs) := poolArtifactScope cfg wBefore mBefore
  h.stateRef.set sBefore
  let canObserve := allowObserver && env.lockingSupported &&
    !mustRejectConfig cfg && !mayRejectConfig cfg && cfg.totalSlots <= 8
  let trackedKeyRef ← IO.mkRef (none : Option (ByteArray × Option Nat))
  let callsRef ← IO.mkRef 0
  let slotRef ← IO.mkRef (none : Option Nat)
  let preRef ← IO.mkRef (none : Option State)
  let tracePostRef ← IO.mkRef (none : Option State)
  let resRef ← IO.mkRef (none : Option (Except String α))
  let acqEndRef ← IO.mkRef (none : Option Nat)
  let tStart ← nowMono
  let out : Outcome α String ← try
    match ← withSlot cfg policy fun slotIdx => do
      let tEnter ← nowMono
      if (← acqEndRef.get).isNone then
        acqEndRef.set (some tEnter)
      callsRef.modify (· + 1)
      slotRef.set (some slotIdx)
      let (wIn, mIn) ← snapshotState s!"{tag}.wIn" h (some cfg.poolDir)
      let keyIn := poolKeyIn wIn mIn cfg.poolDir
      if canObserve && (← trackedKeyRef.get).isNone then
        let prevCap := (← h.trackedPoolsRef.get).get? keyIn
        trackedKeyRef.set (some (keyIn, prevCap))
        h.trackedPoolsRef.modify fun mp => mp.insert keyIn (max (mp.getD keyIn 0) cfg.totalSlots)
      let fallbackIn := sBefore.held.insert (keyIn, slotIdx)
      let heldIn ← observeHeld s!"{tag}.obsIn" h keyIn cfg.totalSlots env.alwaysBusy
        fallbackIn canObserve
      let preArts :=
        nextArtifacts poolRoot? createdDirs sBefore.poolArtifacts wBefore mBefore wIn mIn
      let preState : State := { world := wIn, host := mIn, held := heldIn, poolArtifacts := preArts }
      preRef.set (some preState)
      h.stateRef.set preState
      let actRes : Except IO.Error α ←
        try
          pure (.ok (← action slotIdx))
        catch e =>
          pure (.error e)
      match actRes with
      | .ok val =>
        resRef.set (some (.ok val))
        let curState ← h.stateRef.get
        let heldOut ← observeHeld s!"{tag}.obsBodyOk" h keyIn cfg.totalSlots env.alwaysBusy
          curState.held canObserve
        let (wBody, mBody) ← snapshotState s!"{tag}.wBodyOk" h (some cfg.poolDir)
        let bodyArts := pruneArtifacts curState.poolArtifacts wBody mBody
        tracePostRef.set (some {
          world := wBody
          host := mBody
          held := heldOut
          poolArtifacts := bodyArts
        })
        pure val
      | .error e =>
        resRef.set (some (.error e.toString))
        let curState ← h.stateRef.get
        let heldOut ← observeHeld s!"{tag}.obsBodyErr" h keyIn cfg.totalSlots env.alwaysBusy
          curState.held canObserve
        let (wBody, mBody) ← snapshotState s!"{tag}.wBodyErr" h (some cfg.poolDir)
        let bodyArts := pruneArtifacts curState.poolArtifacts wBody mBody
        tracePostRef.set (some {
          world := wBody
          host := mBody
          held := heldOut
          poolArtifacts := bodyArts
        })
        throw e with
    | .ok (.leased slotIdx val) => pure (.leased slotIdx val)
    | .ok .noSlot => pure .noSlot
    | .error e => pure (.err e)
  catch e =>
    let some slotIdx := ← slotRef.get | throw e
    if (← tracePostRef.get).isSome && ((← resRef.get) matches some (.error _)) then
      pure (.threw slotIdx e.toString)
    else
      if let some (keyIn, prevCap) ← trackedKeyRef.get then
        match prevCap with
        | some c => h.trackedPoolsRef.modify (·.insert keyIn c)
        | none => h.trackedPoolsRef.modify (·.erase keyIn)
      throw e
  let tEnd ← nowMono
  let acqEnd := (← acqEndRef.get).getD tEnd
  let acquireElapsedNs := acqEnd - tStart
  let (wAfter, mAfter) ← snapshotState s!"{tag}.wAfter" h (some cfg.poolDir)
  let keyAfter := poolKeyIn wAfter mAfter cfg.poolDir
  let heldAfter ← observeHeld s!"{tag}.obsAfter" h keyAfter cfg.totalSlots env.alwaysBusy
    sBefore.held (canObserve && !(out matches .err _))
  let tracePost? ← tracePostRef.get
  let postArts := match tracePost? with
    | some tp => nextArtifacts poolRoot? [] tp.poolArtifacts tp.world tp.host wAfter mAfter
    | none =>
      if mayRejectConfig cfg && (out matches .err .invalidInput) then
        sBefore.poolArtifacts
      else
        nextArtifacts poolRoot? createdDirs sBefore.poolArtifacts wBefore mBefore wAfter mAfter
  let postState : State := {
    world := wAfter
    host := mAfter
    held := heldAfter
    poolArtifacts := postArts
  }
  if let some (keyIn, prevCap) ← trackedKeyRef.get then
    let stillHeld := heldAfter.fold (init := false) fun acc (d, _) => acc || d == keyIn
    if !stillHeld then
      match prevCap with
      | some c => h.trackedPoolsRef.modify (·.insert keyIn c)
      | none => h.trackedPoolsRef.modify (·.erase keyIn)
  let trace : ActionTrace α String := {
    calls := ← callsRef.get
    slot? := ← slotRef.get
    pre? := ← preRef.get
    post := tracePost?.getD sBefore
    result? := ← resRef.get
  }
  let some sAfter := step env sBefore acquireElapsedNs cfg policy trace out postState
    | throw (IO.userError s!"{tag}: model rejected out={fmtOutcome out} elapsedNs={acquireElapsedNs} calls={trace.calls}")
  h.stateRef.set sAfter
  pure (out, acquireElapsedNs)

private def expectErr (tag : String) (h : Harness) (expected : SlotPoolError) (cfg : PoolConfig)
    (policy : WaitPolicy := .noWait) (alwaysBusy : Std.HashSet Nat := {}) : IO Nat := do
  let env : Env := { alwaysBusy, timeoutSlackNs := tightSlackNs }
  let (out, ns) ← checkedWithSlot tag h env cfg policy fun _ => pure ()
  assertTrue s!"{tag}: expected err({repr expected}), got {fmtOutcome out}" (out == .err expected)
  pure ns

private def checkUnprivDenied (tag probe : String) (h : Harness) (poolDir : ByteArray) : IO Unit := do
  let cfg : PoolConfig := { poolDir, totalSlots := 1, pollIntervalMs := 1 }
  let unpriv : Option (UInt32 × UInt32 × Array UInt32) := some (65534, 65534, #[])
  let prevState ← h.stateRef.get
  let (w0, m0) ← snapshotState s!"{tag}.w0" h (some poolDir) unpriv
  let sBefore : State := {
    prevState with
    world := w0
    host := m0
    poolArtifacts := pruneArtifacts prevState.poolArtifacts w0 m0
  }
  let (poolRoot?, createdDirs) := poolArtifactScope cfg w0 m0
  let res ← IO.Process.output { cmd := probe, args := #["unpriv-denied", toHex poolDir] }
  assertTrue s!"{tag}: probe exit={res.exitCode} stdout={res.stdout.trimAscii}" (res.exitCode == 0)
  let parts := res.stdout.trimAscii.toString.splitOn " "
  let (out, elapsedNs) : Outcome Unit String × Nat ← match parts with
    | ["ERR", name, nsStr] =>
      let (some e, some ns) := (parseErrTag name, nsStr.toNat?)
        | throw (IO.userError s!"{tag}: malformed output '{res.stdout}'")
      pure (.err e, ns)
    | ["NOSLOT", nsStr] =>
      let some ns := nsStr.toNat?
        | throw (IO.userError s!"{tag}: malformed output '{res.stdout}'")
      pure (.noSlot, ns)
    | ["LEASED", idxStr, nsStr] =>
      let (some idx, some ns) := (idxStr.toNat?, nsStr.toNat?)
        | throw (IO.userError s!"{tag}: malformed output '{res.stdout}'")
      pure (.leased idx (), ns)
    | _ => throw (IO.userError s!"{tag}: unexpected output '{res.stdout}'")
  let (w1, m1) ← snapshotState s!"{tag}.w1" h (some poolDir) unpriv
  let postArts := nextArtifacts poolRoot? createdDirs sBefore.poolArtifacts w0 m0 w1 m1
  let post : State := { sBefore with world := w1, host := m1, poolArtifacts := postArts }
  let trace : ActionTrace Unit String := {
    calls := 0
    slot? := none
    pre? := none
    post := sBefore
    result? := none
  }
  let env : Env := { timeoutSlackNs := tightSlackNs }
  let some _ := step env sBefore elapsedNs cfg .noWait trace out post
    | throw (IO.userError s!"{tag}: model rejected out={fmtOutcome out} elapsedNs={elapsedNs}")
  assertTrue s!"{tag}: expected permissionDenied, got {fmtOutcome out}" (out == .err .permissionDenied)

private def runDirected (probe : String) (h : Harness) (sandbox : ByteArray) : IO Unit := do
  let sibDir := join sandbox (b "sibling")
  let sibFile := join sibDir (b "keep.txt")
  mustFsOk "sib.dir" (mkdir sibDir)
  mustFsOk "sib.file" (writeFile sibFile (b "untouched-slotpool-sibling"))
  let (sibBefore, _) ← snapshotRoot "sib.w0" h sibDir
  let fastEnv : Env := { timeoutSlackNs := tightSlackNs }
  let badDir := join sandbox (b "never-created")
  let over4096 ← makeMultiSegPath "over4096" ByteArray.empty 4096
  let badPaths : Array ByteArray := #[
    b "",
    b "rel",
    b "rel/sub",
    sandbox.push 0x2f,
    sandbox ++ b "//a",
    join sandbox (b "."),
    join sandbox (b ".."),
    sandbox ++ ⟨#[0x2f, 0x61, 0x00, 0x62]⟩,
    join sandbox (repByte 0x71 256),
    over4096
  ]
  for hi : i in [0 : badPaths.size] do
    let cfg : PoolConfig := { poolDir := badPaths[i], totalSlots := 2, pollIntervalMs := 5 }
    discard <| expectErr s!"badPath[{i}]" h .invalidInput cfg
  let badConfigs : Array (String × PoolConfig) := #[
    ("zeroSlots", { poolDir := badDir, totalSlots := 0, pollIntervalMs := 5 }),
    ("hugeSlots", { poolDir := badDir, totalSlots := UInt64.size, pollIntervalMs := 5 }),
    ("zeroPoll", { poolDir := badDir, totalSlots := 2, pollIntervalMs := 0 })
  ]
  for (label, cfg) in badConfigs do
    discard <| expectErr label h .invalidInput cfg
  assertTrue "badDir created" ((← lstat badDir) matches .error .notFound)
  let nestedPool := join (join (join sandbox (b "a")) (b "b")) (b "c")
  let (nestedOut, _) ← checkedWithSlot "autocreate" h fastEnv
    { poolDir := nestedPool, totalSlots := 2, pollIntervalMs := 5 } .noWait fun _ => pure "payload-42"
  assertTrue s!"autocreate: got {fmtOutcome nestedOut}" (nestedOut == .leased 0 "payload-42")
  assertTrue "autocreate.isdir" ((← lstat nestedPool) matches .ok (.dir _))
  let nonUtf8Pool := join sandbox ⟨#[0x6e, 0x6f, 0x6e, 0x2d, 0xff, 0xfe]⟩
  let (nuOut, _) ← checkedWithSlot "pool.nonutf8" h fastEnv
    { poolDir := nonUtf8Pool, totalSlots := 1 } .noWait fun _ => pure (9 : Nat)
  assertTrue s!"pool.nonutf8: got {fmtOutcome nuOut}" (nuOut == .leased 0 9)
  let boundRoot4095 := join sandbox (b "p4095")
  let path4095 ← makeMultiSegPath "path4095" boundRoot4095 4095
  let boundaryPaths : Array (String × ByteArray) := #[
    ("bound.seg255", join sandbox (repByte 0x62 255)),
    ("bound.dots3", join sandbox (b "...")),
    ("bound.dotA", join sandbox (b ".a")),
    ("bound.aDot", join sandbox (b "a.")),
    ("bound.path4095", path4095)
  ]
  for (label, p) in boundaryPaths do
    let (out, _) ← checkedWithSlot label h fastEnv { poolDir := p, totalSlots := 1 } .noWait
      fun _ => pure true
    assertTrue s!"{label}: got {fmtOutcome out}" (out == .leased 0 true)
  mustFsOk "bound.path4095.rm" (removeTree boundRoot4095)
  let regFile := join sandbox (b "regular")
  mustFsOk "reg.write" (writeFile regFile (b "x"))
  discard <| expectErr "pool.file" h .notDir { poolDir := regFile, totalSlots := 1 }
  discard <| expectErr "pool.midfile" h .notDir { poolDir := join regFile (b "sub"), totalSlots := 1 }
  let danglingLink := join sandbox (b "dangling")
  mustFsOk "dangling.ln" (symlink (join sandbox (b "no-such-target")) danglingLink)
  discard <| expectErr "pool.dangling" h .notFound { poolDir := danglingLink, totalSlots := 1 }
  let loopA := join sandbox (b "loopA")
  let loopB := join sandbox (b "loopB")
  mustFsOk "loop.a" (symlink loopB loopA)
  mustFsOk "loop.b" (symlink loopA loopB)
  discard <| expectErr "pool.loop" h .symlinkLoop { poolDir := loopA, totalSlots := 1 }
  let symTarget := join sandbox (b "symtarget")
  let symDir := join sandbox (b "symdir")
  mustFsOk "sym.target" (mkdir symTarget)
  mustFsOk "sym.link" (symlink symTarget symDir)
  let (symOut, _) ← checkedWithSlot "pool.symdir" h fastEnv
    { poolDir := symDir, totalSlots := 1 } .noWait fun _ => pure (7 : Nat)
  assertTrue s!"pool.symdir: got {fmtOutcome symOut}" (symOut == .leased 0 7)
  let (aliasFullOut, _) ← checkedWithSlot "pool.symalias.outer1" h fastEnv
    { poolDir := symTarget, totalSlots := 1 } .noWait fun _ => do
      let (inner, _) ← checkedWithSlot "pool.symalias.inner1" h fastEnv
        { poolDir := symDir, totalSlots := 1 } .noWait fun _ => pure ()
      assertTrue s!"pool.symalias.inner1: got {fmtOutcome inner}" (inner == .noSlot)
      pure true
  assertTrue s!"pool.symalias.outer1: got {fmtOutcome aliasFullOut}" (aliasFullOut == .leased 0 true)
  let (aliasTwoOut, _) ← checkedWithSlot "pool.symalias.outer2" h fastEnv
    { poolDir := symTarget, totalSlots := 2 } .noWait fun s0 => do
      let (inner, _) ← checkedWithSlot "pool.symalias.inner2" h fastEnv
        { poolDir := symDir, totalSlots := 2 } .noWait fun s1 => do
          let (third, _) ← checkedWithSlot "pool.symalias.third2" h fastEnv
            { poolDir := symTarget, totalSlots := 2 } .noWait fun _ => pure ()
          assertTrue s!"pool.symalias.third2: got {fmtOutcome third}" (third == .noSlot)
          pure s1
      let .leased s1 _ := inner | throw (IO.userError s!"pool.symalias.inner2: {fmtOutcome inner}")
      assertTrue s!"pool.symalias.distinct: {s0} == {s1}" (s0 != s1)
      pure (s0, s1)
  assertTrue s!"pool.symalias.outer2: got {fmtOutcome aliasTwoOut}" (aliasTwoOut == .leased 0 (0, 1))
  let wxDir := join sandbox (b "wx300")
  mustFsOk "wx.mk" (mkdir wxDir)
  mustFsOk "wx.chmod" (chmod wxDir 0o300)
  h.skipDirRef.set (some wxDir)
  try
    let (wxOut, _) ← checkedWithSlot "pool.wx300" h fastEnv
      { poolDir := wxDir, totalSlots := 1 } .noWait fun _ => pure true
    assertTrue s!"pool.wx300: got {fmtOutcome wxOut}" (wxOut == .leased 0 true)
  finally
    h.skipDirRef.set none
    try discard (chmod wxDir 0o700) catch _ => pure ()
  let (euid, _, _) ← rawGetCreds
  let roDir := join sandbox (b "ro500")
  mustFsOk "ro.mk" (mkdir roDir)
  try
    if euid != 0 then
      mustFsOk "ro.chmod" (chmod roDir 0o500)
      discard <| expectErr "pool.ro500" h .permissionDenied { poolDir := roDir, totalSlots := 1 }
    else
      mustFsOk "ro.sandbox.chmod" (chmod sandbox 0o755)
      mustFsOk "ro.chmod.root" (chmod roDir 0o555)
      checkUnprivDenied "pool.ro500.unpriv" probe h roDir
  finally
    try discard (chmod roDir 0o700) catch _ => pure ()
    if euid == 0 then
      try discard (chmod sandbox 0o700) catch _ => pure ()
  let roSlotDir := join sandbox (b "roslot")
  let roSlotFile := join roSlotDir (b "slot-0.lock")
  mustFsOk "roslot.mk" (mkdir roSlotDir)
  mustFsOk "roslot.wf" (writeFile roSlotFile ByteArray.empty)
  try
    if euid != 0 then
      mustFsOk "roslot.chmod" (chmod roSlotFile 0o400)
      discard <| expectErr "slot.ro400" h .permissionDenied { poolDir := roSlotDir, totalSlots := 1 }
    else
      mustFsOk "roslot.sandbox.chmod" (chmod sandbox 0o755)
      mustFsOk "roslot.dir.chmod" (chmod roSlotDir 0o755)
      mustFsOk "roslot.chmod.root" (chmod roSlotFile 0o444)
      checkUnprivDenied "slot.ro400.unpriv" probe h roSlotDir
  finally
    try discard (chmod roSlotFile 0o600) catch _ => pure ()
    if euid == 0 then
      try discard (chmod sandbox 0o700) catch _ => pure ()
  let symSlotDir := join sandbox (b "symslot")
  mustFsOk "symslot.mk" (mkdir symSlotDir)
  mustFsOk "symslot.ln" (symlink (join sandbox (b "target-any")) (join symSlotDir (b "slot-0.lock")))
  discard <| expectErr "slot.symlink" h .invalidInput { poolDir := symSlotDir, totalSlots := 1 }
  let dirSlotDir := join sandbox (b "dirslot")
  mustFsOk "dirslot.mk" (mkdir dirSlotDir)
  mustFsOk "dirslot.sub" (mkdir (join dirSlotDir (b "slot-0.lock")))
  discard <| expectErr "slot.isdir" h .invalidInput { poolDir := dirSlotDir, totalSlots := 1 }
  let fifoSlotDir := join sandbox (b "fifoslot")
  mustFsOk "fifoslot.mk" (mkdir fifoSlotDir)
  assertTrue "fifoslot.fifo" (← rawMkfifo (join fifoSlotDir (b "slot-0.lock")) 0o600)
  discard <| expectErr "slot.fifo" h .invalidInput { poolDir := fifoSlotDir, totalSlots := 1 }
  let sockSlotDir := join sandbox (b "sockslot")
  mustFsOk "sockslot.mk" (mkdir sockSlotDir)
  assertTrue "sockslot.sock" (← rawMksock (join sockSlotDir (b "slot-0.lock")) 0o600)
  discard <| expectErr "slot.sock" h .invalidInput { poolDir := sockSlotDir, totalSlots := 1 }
  let busyBadDir := join sandbox (b "busybad")
  mustFsOk "busybad.mk" (mkdir busyBadDir)
  withHolder "busybad.h0" probe busyBadDir 1 0 fun _ _ hs0 => do
    assertTrue "busybad.slot0" (hs0 == 0)
    mustFsOk "busybad.sub1" (mkdir (join busyBadDir (b "slot-1.lock")))
    discard <| expectErr "slot.busyThenBad" h .invalidInput
      { poolDir := busyBadDir, totalSlots := 2 } .noWait (setOfList [hs0])
  let satPool := join sandbox (b "saturate")
  let satCfg : PoolConfig := {
    poolDir := satPool
    totalSlots := UInt64.size - 1
    pollIntervalMs := UInt64.size + 123
  }
  let (satOut, _) ← checkedWithSlot "sat.maxSlots" h fastEnv satCfg
    (.waitUpTo (UInt64.size + 456)) fun _ => pure "sat-ok"
  assertTrue s!"sat.maxSlots: got {fmtOutcome satOut}" (satOut == .leased 0 "sat-ok")
  let (satForOut, _) ← checkedWithSlot "sat.waitForeverFree" h fastEnv satCfg
    .waitForever fun _ => pure "sat-inf"
  assertTrue s!"sat.waitForeverFree: got {fmtOutcome satForOut}" (satForOut == .leased 0 "sat-inf")
  let basicPool := join sandbox (b "basic")
  let basicCfg : PoolConfig := { poolDir := basicPool, totalSlots := 1, pollIntervalMs := 5 }
  let (retOut, _) ← checkedWithSlot "ret.pass" h fastEnv basicCfg .noWait fun _ => pure "exact-value"
  assertTrue s!"ret.pass: got {fmtOutcome retOut}" (retOut == .leased 0 "exact-value")
  let lockFile := join basicPool (b "slot-0.lock")
  let ino1 ← statDevIno "ino.1" lockFile
  let (thrOut, _) ← checkedWithSlot (α := Unit) "throw.prop" h fastEnv basicCfg .noWait fun _ =>
    throw (IO.userError "slot-boom")
  assertTrue s!"throw.prop: got {fmtOutcome thrOut}" (thrOut == .threw 0 "slot-boom")
  let (reacqOut, _) ← checkedWithSlot "throw.reacq" h fastEnv basicCfg .noWait fun _ => pure "ok"
  assertTrue s!"throw.reacq: got {fmtOutcome reacqOut}" (reacqOut == .leased 0 "ok")
  let ino2 ← statDevIno "ino.2" lockFile
  assertTrue s!"lock inode changed ({ino1} != {ino2})" (ino1 == ino2)
  let nestCfg : PoolConfig := { poolDir := join sandbox (b "nested"), totalSlots := 3, pollIntervalMs := 5 }
  let (nOut, _) ← checkedWithSlot "nest.0" h fastEnv nestCfg .noWait fun s0 => do
    let (o1, _) ← checkedWithSlot "nest.1" h fastEnv nestCfg .noWait fun s1 => do
      let (o2, _) ← checkedWithSlot "nest.2" h fastEnv nestCfg .noWait fun s2 => do
        let (o3, _) ← checkedWithSlot "nest.3" h fastEnv nestCfg .noWait fun _ => pure ()
        assertTrue s!"nest.3: got {fmtOutcome o3}" (o3 == .noSlot)
        pure s2
      let .leased s2 _ := o2 | throw (IO.userError s!"nest.2: {fmtOutcome o2}")
      pure (s1, s2)
    let .leased s1 (_, s2) := o1 | throw (IO.userError s!"nest.1: {fmtOutcome o1}")
    pure (s0, s1, s2)
  assertTrue s!"nest.0: got {fmtOutcome nOut}" (nOut == .leased 0 (0, 1, 2))
  let innerThrowCfg : PoolConfig := { poolDir := join sandbox (b "innerThrow"), totalSlots := 2 }
  let (itOut, _) ← checkedWithSlot "nest.throw.outer" h fastEnv innerThrowCfg .noWait fun _ => do
    let (innerErr, _) ← checkedWithSlot (α := Unit) "nest.throw.inner" h fastEnv innerThrowCfg
      .noWait fun _ => throw (IO.userError "inner-boom")
    assertTrue s!"nest.throw.inner: got {fmtOutcome innerErr}" (innerErr == .threw 1 "inner-boom")
    let (reInner, _) ← checkedWithSlot "nest.throw.reacq" h fastEnv innerThrowCfg .noWait
      fun _ => pure "inner-ok"
    assertTrue s!"nest.throw.reacq: got {fmtOutcome reInner}" (reInner == .leased 1 "inner-ok")
    pure "outer-ok"
  assertTrue s!"nest.throw.outer: got {fmtOutcome itOut}" (itOut == .leased 0 "outer-ok")
  let distA : PoolConfig := { poolDir := join sandbox (b "distinctA"), totalSlots := 1 }
  let distB : PoolConfig := { poolDir := join sandbox (b "distinctB"), totalSlots := 1 }
  let (dOut, _) ← checkedWithSlot "nest.distA" h fastEnv distA .noWait fun sA => do
    let (bOut, _) ← checkedWithSlot "nest.distB" h fastEnv distB .noWait fun sB => pure sB
    let .leased sB _ := bOut | throw (IO.userError s!"nest.distB: {fmtOutcome bOut}")
    pure (sA, sB)
  assertTrue s!"nest.distA: got {fmtOutcome dOut}" (dOut == .leased 0 (0, 0))
  let ipcPool := join sandbox (b "ipc")
  let ipcCfg : PoolConfig := { poolDir := ipcPool, totalSlots := 2, pollIntervalMs := 10 }
  withHolder "ipc.h0" probe ipcPool 2 0 fun _ _ hs0 => do
    let oneBusy : Env := { alwaysBusy := setOfList [hs0], timeoutSlackNs := tightSlackNs }
    let (p1, _) ← checkedWithSlot "ipc.second" h oneBusy ipcCfg .noWait fun _ => pure ()
    assertTrue s!"ipc.second: got {fmtOutcome p1}" (p1 == .leased 1 ())
    let (pZeroFree, _) ← checkedWithSlot "ipc.wait0.free" h oneBusy ipcCfg (.waitUpTo 0)
      fun _ => pure ()
    assertTrue s!"ipc.wait0.free: got {fmtOutcome pZeroFree}" (pZeroFree == .leased 1 ())
    withHolder "ipc.h1" probe ipcPool 2 0 fun _ _ hs1 => do
      let bothFast : Env := { alwaysBusy := setOfList [hs0, hs1], timeoutSlackNs := tightSlackNs }
      let (pNo, _) ← checkedWithSlot "ipc.full.nowait" h bothFast ipcCfg .noWait fun _ => pure ()
      assertTrue s!"ipc.full.nowait: got {fmtOutcome pNo}" (pNo == .noSlot)
      let (pW0, _) ← checkedWithSlot "ipc.full.wait0" h bothFast ipcCfg (.waitUpTo 0)
        fun _ => pure ()
      assertTrue s!"ipc.full.wait0: got {fmtOutcome pW0}" (pW0 == .noSlot)
      let bothClamp : Env := { alwaysBusy := setOfList [hs0, hs1], timeoutSlackNs := clampSlackNs }
      let (pW40, _) ← checkedWithSlot "ipc.full.wait40" h bothClamp ipcCfg (.waitUpTo 40)
        fun _ => pure ()
      assertTrue s!"ipc.full.wait40: got {fmtOutcome pW40}" (pW40 == .noSlot)
      let clampCfg : PoolConfig := { poolDir := ipcPool, totalSlots := 2, pollIntervalMs := 500 }
      let (pClamp, _) ← checkedWithSlot "ipc.clamp" h bothClamp clampCfg (.waitUpTo 40)
        fun _ => pure ()
      assertTrue s!"ipc.clamp: got {fmtOutcome pClamp}" (pClamp == .noSlot)
      let satPollCfg : PoolConfig := {
        poolDir := ipcPool
        totalSlots := 2
        pollIntervalMs := UInt64.size + 99
      }
      let (pSatClamp, _) ← checkedWithSlot "ipc.clamp.satPoll" h bothClamp satPollCfg (.waitUpTo 40)
        fun _ => pure ()
      assertTrue s!"ipc.clamp.satPoll: got {fmtOutcome pSatClamp}" (pSatClamp == .noSlot)
    withHolder "ipc.delay1" probe ipcPool 2 80 fun inDelay1 _ hd1 => do
      signalHolder inDelay1 "go"
      let env1 : Env := {
        alwaysBusy := setOfList [hs0]
        sometimesBusy := setOfList [hd1]
        freeAtNs := some 80_000_000
        timeoutSlackNs := tightSlackNs
      }
      let (pRel1, _) ← checkedWithSlot "ipc.wait.release" h env1 ipcCfg (.waitUpTo 2000)
        fun _ => pure ()
      assertTrue s!"ipc.wait.release: got {fmtOutcome pRel1}" (pRel1 == .leased hd1 ())
  withHolder "ipc.delay0" probe ipcPool 2 80 fun inDelay0 _ hd0 => do
    withHolder "ipc.hold1" probe ipcPool 2 0 fun _ _ hh1 => do
      signalHolder inDelay0 "go"
      let envF : Env := {
        alwaysBusy := setOfList [hh1]
        sometimesBusy := setOfList [hd0]
        freeAtNs := some 80_000_000
        timeoutSlackNs := tightSlackNs
      }
      let (pFor, _) ← checkedWithSlot "ipc.waitForever" h envF ipcCfg .waitForever fun _ => pure ()
      assertTrue s!"ipc.waitForever: got {fmtOutcome pFor}" (pFor == .leased hd0 ())
  withHolder "ipc.k0" probe ipcPool 2 0 fun _ _ hk0 => do
    let (stdinK1, chK1, hk1) ← startHolder "ipc.k1" probe ipcPool 2 0
    let killCode ←
      try
        assertTrue "ipc.k1.pid" (chK1.pid > 1)
        chK1.kill
        chK1.wait
      catch e =>
        killChildSafe chK1
        throw e
    discard (try stdinK1.isTty catch _ => pure false)
    assertTrue s!"ipc.k1.killed: expected nonzero exit, got {killCode}" (killCode != 0)
    let (pReclaim, _) ← checkedWithSlot "ipc.sigkill" h
      { alwaysBusy := setOfList [hk0], timeoutSlackNs := tightSlackNs }
      ipcCfg .noWait fun _ => pure ()
    assertTrue s!"ipc.sigkill: got {fmtOutcome pReclaim}" (pReclaim == .leased hk1 ())
  let racePool := join sandbox (b "race")
  let raceLock := join racePool (b "slot-0.lock")
  mustFsOk "race.mk" (mkdir racePool)
  let (_, chRace) ← spawnProbe probe #["unlink-race", toHex raceLock, "200"]
  try
    let ready := (← chRace.stdout.getLine).trimAscii.toString
    assertTrue s!"race.ready: got '{ready}'" (ready == "READY")
    let prevSkip ← h.skipDirRef.get
    h.skipDirRef.set (some racePool)
    try
      let raceCfg : PoolConfig := { poolDir := racePool, totalSlots := 1, pollIntervalMs := 2 }
      discard <| checkedWithSlot "race.acquire" h { sometimesBusy := setOfList [0] }
        raceCfg (.waitUpTo 25) (fun _ => pure ()) false
    finally
      h.skipDirRef.set prevSkip
    waitExitZero "race.wait" chRace
  catch e =>
    killChildSafe chRace
    throw e
  let (sibAfter, _) ← snapshotRoot "sib.w1" h sibDir
  let sibSame := sibBefore.fs.nodes.size == sibAfter.fs.nodes.size &&
    sibBefore.fs.nodes.fold (init := true) fun acc k v => acc && sibAfter.fs.nodes.get? k == some v
  assertTrue "sib.afterDirected" sibSame

private def runRandom (probe : String) (h : Harness) (sandbox : ByteArray) (seed : UInt64)
    (steps : Nat) : IO Unit := do
  let sibDir := join sandbox (b "sibling")
  h.worldRootRef.set sibDir
  let poolDir := join sandbox (b "fuzzpool")
  let totalSlots := 3
  let mut workers : Array Worker := #[]
  let mut completed := false
  try
    for _ in [:3] do
      workers := workers.push (← startWorker probe poolDir totalSlots)
    let mut r := Rng.seed seed
    let badDirs : Array ByteArray := #[
      b "",
      b "rel",
      poolDir.push 0x2f,
      join poolDir (b ".."),
      poolDir ++ ⟨#[0x2f, 0x00]⟩
    ]
    for stepIdx in [:steps] do
      let (op, r1) := r.nextNat 10
      r := r1
      if op < 4 then
        let (wi, r2) := r.nextNat workers.size
        r := r2
        if hw : wi < workers.size then
          let w := workers[wi]
          let w' ← match w.slot? with
            | some _ => workerRelease s!"rand[{stepIdx}].rel[{wi}]" w
            | none =>
              let (wn, slot?) ← workerAcquire s!"rand[{stepIdx}].acq[{wi}]" w
              let busy := workerBusySet workers
              if let some slot := slot? then
                assertTrue s!"rand[{stepIdx}]: worker duplicate slot {slot}" (!busy.contains slot && slot < totalSlots)
              else
                assertTrue s!"rand[{stepIdx}]: worker unexpected NOSLOT" (busy.size == totalSlots)
              pure wn
          workers := workers.set wi w'
      else if op == 4 then
        let (kind, r2) := r.nextNat 4
        let (badDir, r3) := r2.choose badDirs (b "")
        r := r3
        let cfg : PoolConfig := match kind with
          | 0 => { poolDir := badDir, totalSlots, pollIntervalMs := 2 }
          | 1 => { poolDir, totalSlots := 0, pollIntervalMs := 2 }
          | 2 => { poolDir, totalSlots := UInt64.size, pollIntervalMs := 2 }
          | _ => { poolDir, totalSlots, pollIntervalMs := 0 }
        discard <| expectErr s!"rand[{stepIdx}].invalid" h .invalidInput cfg
      else
        let (useWait, r2) := r.nextBool
        let (timeoutMs, r3) := r2.nextRange 0 8
        let (pollMs, r4) := r3.nextRange 1 5
        let (mode, r5) := r4.nextNat 3
        r := r5
        let policy : WaitPolicy := if useWait then .waitUpTo timeoutMs else .noWait
        let cfg : PoolConfig := { poolDir, totalSlots, pollIntervalMs := pollMs }
        let env : Env := { alwaysBusy := workerBusySet workers, timeoutSlackNs := tightSlackNs }
        let okTok := s!"v-{stepIdx}"
        let errTok := s!"e-{stepIdx}"
        let (out, _) ← checkedWithSlot s!"rand[{stepIdx}].call" h env cfg policy fun _ => do
          if mode == 1 then
            throw (IO.userError errTok)
          else if mode == 2 then
            discard <| checkedWithSlot s!"rand[{stepIdx}].nested" h env cfg .noWait fun _ => pure ()
            pure okTok
          else
            pure okTok
        match out with
        | .leased _ got => assertTrue s!"rand[{stepIdx}].val" (mode != 1 && got == okTok)
        | .threw _ got => assertTrue s!"rand[{stepIdx}].err" (mode == 1 && got == errTok)
        | .noSlot => pure ()
        | .err e => throw (IO.userError s!"rand[{stepIdx}].unexpected err {repr e}")
    completed := true
  finally
    for hw : i in [0 : workers.size] do
      let w := workers[i]
      if completed then
        signalHolder w.stdin "quit"
        waitExitZero s!"worker.stop[{i}]" w.child
      else
        killChildSafe w.child

private def runSlotPool (seed : UInt64) (steps : Nat) : IO Unit := do
  let probe := ((← IO.appDir) / "leanswe-slotpool-probe").toString
  let realTmp ← IO.FS.realPath "/tmp"
  let res ← withTempDir (some realTmp.toString.toUTF8) (b "leanswe-slotpool-") fun sandbox => do
    let observer ← startObserver probe
    let mut completed := false
    try
      let protectedSymlinks := (← Fuzz.Fs.readSysctl "protected_symlinks" 1) == 1
      let protectedRegular ← Fuzz.Fs.readSysctl "protected_regular" 2
      let protectedFifos ← Fuzz.Fs.readSysctl "protected_fifos" 2
      let h : Harness := {
        observer
        stateRef := ← IO.mkRef ({} : State)
        worldRootRef := ← IO.mkRef sandbox
        skipDirRef := ← IO.mkRef none
        trackedPoolsRef := ← IO.mkRef {}
        protectedSymlinks
        protectedRegular
        protectedFifos
      }
      runDirected probe h sandbox
      runRandom probe h sandbox seed steps
      completed := true
    finally
      stopObserver "observer.stop" observer completed
  match res with
  | .ok () => pure ()
  | .error e => throw (IO.userError s!"slotpool fuzz failed to create sandbox: {repr e}")

def suite : FuzzSuite := { name := "slotpool", run := runSlotPool }

end Fuzz.SlotPool
