import LeanSwe.PostFork.Interface
import LeanSweProofs.PostFork.Model
import Fuzz.Common.Coverage
import Fuzz.Common.Rng
import Fuzz.Common.Shrink
import Fuzz.Common.Suite

namespace Fuzz.PostFork

open Fuzz.Common
open LeanSwe.LinuxSyscall
open LeanSwe.PostFork
open LeanSwe.PostFork.Model

local instance : Repr ByteArray where
  reprPrec b _ := s!"ByteArray({repr b.toList})"

@[extern "leanswe_fuzz_pf_mk_handle"]
private opaque mkHandleRaw (fd : UInt32) : BaseIO (Except Errno RawFd)

@[extern "leanswe_fuzz_pf_close_handle"]
private opaque closeHandleRaw (h : @& RawFd) : BaseIO UInt32

@[extern "leanswe_fuzz_pf_pipe"]
private opaque pipeRaw (cloexec : UInt8) : BaseIO (Except Errno (UInt32 × UInt32))

@[extern "leanswe_fuzz_pf_open_file"]
private opaque openFileRaw (path : @& String) (flags : UInt32) (mode : UInt32) :
    BaseIO (Except Errno UInt32)

@[extern "leanswe_fuzz_pf_dup"]
private opaque dupRaw (fd minFd : UInt32) (cloexec : UInt8) : BaseIO (Except Errno UInt32)

@[extern "leanswe_fuzz_pf_dup2"]
private opaque dup2Raw (src dst : UInt32) (cloexec : UInt8) : BaseIO (Except Errno Unit)

@[extern "leanswe_fuzz_pf_close_fd"]
private opaque closeFdRaw (fd : UInt32) : BaseIO UInt32

@[extern "leanswe_fuzz_pf_probe_fd"]
private opaque probeFdRaw (fd : UInt32) : BaseIO UInt32

@[extern "leanswe_fuzz_pf_set_cloexec"]
private opaque setCloexecRaw (fd : UInt32) (cloexec : UInt8) : BaseIO (Except Errno Unit)

@[extern "leanswe_fuzz_pf_find_closed_fd"]
private opaque findClosedFdRaw (startFd : UInt32) : BaseIO (Except Errno UInt32)

@[extern "leanswe_fuzz_pf_write_all"]
private opaque writeAllRaw (fd : UInt32) (data : @& ByteArray) (timeoutMs : UInt32) :
    BaseIO (Except Errno Unit)

@[extern "leanswe_fuzz_pf_read_fd"]
private opaque readFdRaw (fd maxBytes timeoutMs : UInt32) (waitEof : UInt8) :
    BaseIO (Except Errno ByteArray)

@[extern "leanswe_fuzz_pf_chmod"]
private opaque chmodRaw (path : @& String) (mode : UInt32) : BaseIO UInt32

@[extern "leanswe_fuzz_pf_symlink"]
private opaque symlinkRaw (target linkpath : @& String) : BaseIO UInt32

@[extern "leanswe_fuzz_pf_is_root"]
private opaque isRootRaw (unused : UInt32) : BaseIO UInt8

@[extern "leanswe_fuzz_pf_get_ids"]
private opaque getIdsRaw (unused : UInt32) : BaseIO (UInt32 × UInt32)

@[extern "leanswe_fuzz_pf_getpgid"]
private opaque getpgidRaw (pid : UInt32) : BaseIO (Except Errno UInt32)

@[extern "leanswe_fuzz_pf_getcwd"]
private opaque getcwdRaw (unused : UInt32) : BaseIO (Except Errno String)

@[extern "leanswe_fuzz_pf_realpath"]
private opaque realpathRaw (path : @& String) : BaseIO (Except Errno String)

@[extern "leanswe_fuzz_pf_readlink"]
private opaque readlinkRaw (path : @& String) : BaseIO (Except Errno String)

@[extern "leanswe_fuzz_pf_list_fds"]
private opaque listFdsRaw (pid : UInt32) : BaseIO (Except Errno (Array (UInt32 × UInt32)))

@[extern "leanswe_fuzz_pf_same_open_file"]
private opaque sameOpenFileRaw (pid1 fd1 pid2 fd2 : UInt32) : BaseIO UInt8

@[extern "leanswe_fuzz_pf_read_sig_masks"]
private opaque readSigMasksRaw (pid : UInt32) : BaseIO (Except Errno (UInt64 × UInt64))

@[extern "leanswe_fuzz_pf_sigchld_nocldwait"]
private opaque sigchldNoCldWaitRaw (unused : UInt32) : BaseIO (Except Errno UInt32)

@[extern "leanswe_fuzz_pf_sig_save_and_set"]
private opaque sigSaveAndSetRaw (pipeIgn pipeBlk usr1Ign usr1Blk chldMode : UInt8) :
    BaseIO (Except Errno Unit)

@[extern "leanswe_fuzz_pf_sig_restore"]
private opaque sigRestoreRaw (unused : UInt32) : BaseIO Unit

@[extern "leanswe_fuzz_pf_read_proc_nul_list"]
private opaque readProcNulListRaw (pid : UInt32) (kind : UInt8) :
    BaseIO (Except Errno (Array ByteArray))

@[extern "leanswe_fuzz_pf_wait_child_sleeping"]
private opaque waitChildSleepingRaw (pid timeoutMs : UInt32) : BaseIO UInt32

@[extern "leanswe_fuzz_pf_waitpid_nonblock"]
private opaque waitpidNonblockRaw (pid : UInt32) : BaseIO (UInt32 × UInt32)

@[extern "leanswe_fuzz_pf_waitpid_blocking"]
private opaque waitpidBlockingRaw (pid : UInt32) : BaseIO (Except Errno (UInt32 × UInt32))

@[extern "leanswe_fuzz_pf_kill_and_reap"]
private opaque killAndReapRaw (pid : UInt32) : BaseIO (Except Errno (UInt32 × UInt32))

@[extern "leanswe_fuzz_pf_check_no_unreaped"]
private opaque checkNoUnreapedRaw (unused : UInt32) : BaseIO (UInt32 × UInt32)

private def unwrapSys {α : Type} (ctx : String) (act : BaseIO (Except Errno α)) : IO α := do
  match ← act with
  | .ok v => return v
  | .error e => throw (IO.userError s!"POSTFORK_HARNESS_SYS_ERR {ctx}: {Errno.name e} ({e})")

private def boolU8 (b : Bool) : UInt8 := if b then 1 else 0

private structure ScratchEnv where
  root : String
  subDir : String
  subDirReal : String
  symDir : String
  emptyDir : String
  emptyDirReal : String
  missingPath : String
  fileNotDir : String
  sameFile : String
  nonExecFile : String
  badExecFile : String
  sleepExeReal : String
  catExeReal : String
  isRoot : Bool

private def initScratch (seedVal : UInt64) : IO ScratchEnv := do
  let (pid, _) ← getIdsRaw 0
  let root := s!"/tmp/leanswe-postfork-fuzz-{pid}-{seedVal}"
  let subDir := s!"{root}/sub"
  let symDir := s!"{root}/sub-link"
  let emptyDir := s!"{root}/empty"
  let missingPath := s!"{root}/does-not-exist"
  let fileNotDir := s!"{root}/regular-file"
  let sameFile := s!"{root}/same-inode"
  let nonExecFile := s!"{root}/non-exec"
  let badExecFile := s!"{root}/bad-exec"
  let relSleep := s!"{subDir}/local_sleep"
  IO.FS.createDirAll root
  IO.FS.createDirAll subDir
  IO.FS.createDirAll emptyDir
  IO.FS.writeFile fileNotDir "not a directory\n"
  IO.FS.writeFile sameFile "abcdef\n"
  IO.FS.writeFile nonExecFile "not executable\n"
  IO.FS.writeFile badExecFile "not an executable format\n"
  let rc1 ← chmodRaw nonExecFile 0o644
  if rc1 != 0 then throw (IO.userError s!"chmod nonExecFile failed: {rc1}")
  let rc2 ← chmodRaw badExecFile 0o755
  if rc2 != 0 then throw (IO.userError s!"chmod badExecFile failed: {rc2}")
  let rc3 ← symlinkRaw subDir symDir
  if rc3 != 0 then throw (IO.userError s!"symlink symDir failed: {rc3}")
  let rc4 ← symlinkRaw "/bin/sleep" relSleep
  if rc4 != 0 then throw (IO.userError s!"symlink relSleep failed: {rc4}")
  let subDirReal ← unwrapSys "realpath subDir" (realpathRaw subDir)
  let emptyDirReal ← unwrapSys "realpath emptyDir" (realpathRaw emptyDir)
  let sleepExeReal ← unwrapSys "realpath /bin/sleep" (realpathRaw "/bin/sleep")
  let catExeReal ← unwrapSys "realpath /bin/cat" (realpathRaw "/bin/cat")
  let isRoot := (← isRootRaw 0) != 0
  return {
    root, subDir, subDirReal, symDir, emptyDir, emptyDirReal, missingPath,
    fileNotDir, sameFile, nonExecFile, badExecFile, sleepExeReal, catExeReal, isRoot
  }

private def cleanupScratch (sc : ScratchEnv) : IO Unit := do
  try
    let p : System.FilePath := sc.root
    if ← p.pathExists then
      IO.FS.removeDirAll p
  catch _ =>
    pure ()

private inductive FdChoice where
  | pipeInR | pipeInW | pipeOutW | pipeErrW
  | sameFileA | sameFileB | dupPipeInR
  | slot0 | slot1 | slot2
  | closedHandle | closedRaw
  | negRaw (n : Int32)
  deriving Repr, BEq, Inhabited

private structure SymFdRef where
  choice : FdChoice
  useHandle : Bool := false
  cloexec : Bool := false
  deriving Repr, BEq, Inhabited

private inductive SymStdio where
  | inherit
  | redirect (sIn sOut sErr : SymFdRef)
  deriving Repr, BEq, Inhabited

private inductive StdinParentMode where
  | normal
  | cloexec
  | closed
  deriving Repr, BEq, Inhabited

private inductive CwdChoice where
  | none
  | subDir
  | symDir
  | dotRel
  | emptyDir
  | missing
  | emptyStr
  | fileNotDir
  | withNul
  deriving Repr, BEq, Inhabited

private inductive TargetChoice where
  | sleep
  | catIo (token : String)
  | shIo (outTok errTok inTok : String)
  | binTrue
  | binFalse
  | relSleep
  | emptyPath
  | pathWithNul
  | missingPath
  | nonExecFile
  | badExecFile
  | dirPath
  deriving Repr, BEq, Inhabited

private inductive SigchldMode where
  | saved
  | ignore
  | noCldWait
  deriving Repr, BEq, Inhabited

private def SigchldMode.toU8 : SigchldMode → UInt8
  | .saved => 0
  | .ignore => 1
  | .noCldWait => 2

private structure SigSetup where
  pipeIgn : Bool := false
  pipeBlk : Bool := false
  usr1Ign : Bool := false
  usr1Blk : Bool := false
  chldMode : SigchldMode := .saved
  deriving Repr, BEq, Inhabited

private structure FuzzAction where
  target : TargetChoice
  argv : Array String
  cwd : CwdChoice := .none
  env : Array (String × String) := #[]
  rawEnv : Array ByteArray := #[]
  stdio : SymStdio := .inherit
  stdinMode : StdinParentMode := .normal
  processGroup : ProcessGroupPolicy := .inherit
  sigpipe : SigpipePolicy := .resetDefault
  sigSetup : SigSetup := {}
  extraParentFds : Bool := true
  deriving Repr, BEq, Inhabited

private def symRef (choice : FdChoice) (useHandle : Bool := false) (cloexec : Bool := false) :
    SymFdRef :=
  { choice, useHandle, cloexec }

/-- Pinned `O_CLOEXEC` duplicates representing pre-call parent open file descriptions so post-call
    checks never self-compare a mutable parent descriptor slot against itself. -/
private structure PinTable where
  selfPid : UInt32
  pinsRef : IO.Ref (Array UInt32)
  extraRepsRef : IO.Ref (Array (UInt32 × UInt32))

private def PinTable.create (selfPid : UInt32) : IO PinTable := do
  return {
    selfPid
    pinsRef := ← IO.mkRef #[]
    extraRepsRef := ← IO.mkRef #[]
  }

private def PinTable.closeAll (pt : PinTable) : IO Unit := do
  let pins ← pt.pinsRef.get
  pt.pinsRef.set #[]
  for pfd in pins do
    let _ ← closeFdRaw pfd

private def PinTable.pinParentFd (pt : PinTable) (fd : UInt32) : IO OpenFileId := do
  let pins ← pt.pinsRef.get
  for h : i in [0 : pins.size] do
    if (← sameOpenFileRaw pt.selfPid pins[i] pt.selfPid fd) != 0 then
      return i
  let pfd ← unwrapSys "pin pre-call fd" (dupRaw fd 3 1)
  let idx := pins.size
  pt.pinsRef.set (pins.push pfd)
  return idx

private def PinTable.internPost (pt : PinTable) (pid fd : UInt32) : IO OpenFileId := do
  let pins ← pt.pinsRef.get
  for h : i in [0 : pins.size] do
    if (← sameOpenFileRaw pt.selfPid pins[i] pid fd) != 0 then
      return i
  let extras ← pt.extraRepsRef.get
  for h : j in [0 : extras.size] do
    let (rp, rfd) := extras[j]
    if (← sameOpenFileRaw rp rfd pid fd) != 0 then
      return pins.size + j
  let oid := pins.size + extras.size
  pt.extraRepsRef.set (extras.push (pid, fd))
  return oid

private def snapshotParentBefore (pt : PinTable) : IO ParentState := do
  let (pid, pgid) ← getIdsRaw 0
  let cwd ← unwrapSys "getcwd" (getcwdRaw 0)
  let raw ← unwrapSys "listFds(self-before)" (listFdsRaw 0)
  let mut out : Array FdEntry := Array.mkEmpty raw.size
  for (fd, clo) in raw do
    let oid ← pt.pinParentFd fd
    out := out.push { fd := fd.toNat, openFile := oid, cloexec := clo != 0 }
  let (ign, blk) ← unwrapSys "readSigMasks(self)" (readSigMasksRaw 0)
  let noCldWait ← unwrapSys "sigchldNoCldWait(self)" (sigchldNoCldWaitRaw 0)
  return {
    pid, pgid, cwd, fds := out.toList, signals := SignalState.ofMasks ign blk,
    sigchldNoCldWait := noCldWait != 0
  }

private def snapshotParentAfter (pt : PinTable) : IO (ParentState × Bool) := do
  let (pid, pgid) ← getIdsRaw 0
  let cwd ← unwrapSys "getcwd" (getcwdRaw 0)
  let pins ← pt.pinsRef.get
  let mut pinsIntact := true
  for pfd in pins do
    if (← probeFdRaw pfd) != 2 then
      pinsIntact := false
  let raw ← unwrapSys "listFds(self-after)" (listFdsRaw 0)
  let mut out : Array FdEntry := Array.mkEmpty raw.size
  for (fd, clo) in raw do
    if pins.contains fd then
      continue
    let oid ← pt.internPost pid fd
    out := out.push { fd := fd.toNat, openFile := oid, cloexec := clo != 0 }
  let (ign, blk) ← unwrapSys "readSigMasks(self)" (readSigMasksRaw 0)
  let noCldWait ← unwrapSys "sigchldNoCldWait(self)" (sigchldNoCldWaitRaw 0)
  let st : ParentState := {
    pid, pgid, cwd, fds := out.toList, signals := SignalState.ofMasks ign blk,
    sigchldNoCldWait := noCldWait != 0
  }
  return (st, pinsIntact)

private def snapshotChild (pt : PinTable) (pid : Pid) :
    IO (Except String ObservedChild) := do
  let pgid ← match ← getpgidRaw pid with
    | .ok g => pure g
    | .error e => return .error s!"getpgid({pid}) failed: {Errno.name e}"
  let exe ← match ← readlinkRaw s!"/proc/{pid}/exe" with
    | .ok p => pure p
    | .error e => return .error s!"readlink exe({pid}) failed: {Errno.name e}"
  let cwd ← match ← readlinkRaw s!"/proc/{pid}/cwd" with
    | .ok d => pure d
    | .error e => return .error s!"readlink cwd({pid}) failed: {Errno.name e}"
  let cmdBytes ← match ← readProcNulListRaw pid 0 with
    | .ok bs => pure bs
    | .error e => return .error s!"cmdline({pid}) failed: {Errno.name e}"
  let mut argv : Array String := Array.mkEmpty cmdBytes.size
  for b in cmdBytes do
    match String.fromUTF8? b with
    | some s => argv := argv.push s
    | none => return .error s!"cmdline({pid}) contained non-UTF8 bytes"
  let envp ← match ← readProcNulListRaw pid 1 with
    | .ok bs => pure bs
    | .error e => return .error s!"environ({pid}) failed: {Errno.name e}"
  let fds ← match ← listFdsRaw pid with
    | .ok raw =>
      let mut arr : Array FdEntry := Array.mkEmpty raw.size
      for (fd, clo) in raw do
        let oid ← pt.internPost pid fd
        arr := arr.push { fd := fd.toNat, openFile := oid, cloexec := clo != 0 }
      pure arr.toList
    | .error e => return .error s!"listFds({pid}) failed: {Errno.name e}"
  let (ign, blk) ← match ← readSigMasksRaw pid with
    | .ok m => pure m
    | .error e => return .error s!"readSigMasks({pid}) failed: {Errno.name e}"
  return .ok { pid, pgid, exe, cwd, argv, envp, fds, signals := SignalState.ofMasks ign blk }

private def assertNoUnreaped (ctx : String) : IO Unit := do
  let (tag, val) ← checkNoUnreapedRaw 0
  match tag.toNat with
  | 0 => pure ()
  | 1 => throw (IO.userError s!"POSTFORK_LIVE_CHILD_LEAKED ({ctx}): waitpid(-1, WNOHANG) returned 0")
  | 2 => throw (IO.userError s!"POSTFORK_ZOMBIE_LEAKED ({ctx}): reaped leaked pid={val}")
  | _ => throw (IO.userError s!"POSTFORK_WAIT_CHECK_ERR ({ctx}): errno={Errno.name val}")

private def checkUnreapedEmpty : IO (List Pid) := do
  let (tag, val) ← checkNoUnreapedRaw 0
  match tag.toNat with
  | 0 => return []
  | 1 => return [0]
  | 2 => return [val]
  | _ => return [0]

private structure FdPool where
  rawFdsRef : IO.Ref (Array UInt32)
  dupFdsRef : IO.Ref (Array UInt32)
  handlesRef : IO.Ref (Array (Nat × RawFd × Option UInt32))
  nextIdRef : IO.Ref Nat

private def FdPool.create : IO FdPool := do
  return {
    rawFdsRef := ← IO.mkRef #[]
    dupFdsRef := ← IO.mkRef #[]
    handlesRef := ← IO.mkRef #[]
    nextIdRef := ← IO.mkRef 0
  }

private def FdPool.trackRaw (p : FdPool) (fd : UInt32) : IO UInt32 := do
  p.rawFdsRef.modify (·.push fd)
  return fd

private def FdPool.trackDup (p : FdPool) (fd : UInt32) : IO UInt32 := do
  p.dupFdsRef.modify (·.push fd)
  return fd

private def relocateAbove2 (fd : UInt32) (cloexec : Bool) : IO UInt32 := do
  if fd ≥ 3 then
    return fd
  let nfd ← match ← dupRaw fd 3 (boolU8 cloexec) with
    | .ok n => pure n
    | .error e =>
      let _ ← closeFdRaw fd
      throw (IO.userError s!"relocateAbove2 failed: {Errno.name e}")
  let _ ← closeFdRaw fd
  return nfd

private def FdPool.openPipe (p : FdPool) (cloexec : Bool) : IO (UInt32 × UInt32) := do
  let (r0, w0) ← unwrapSys "pipe2" (pipeRaw (boolU8 cloexec))
  let r ← try relocateAbove2 r0 cloexec catch e => let _ ← closeFdRaw w0; throw e
  let _ ← p.trackRaw r
  let w ← relocateAbove2 w0 cloexec
  let _ ← p.trackRaw w
  return (r, w)

private def FdPool.openFileAbove2 (p : FdPool) (path : String) (flags mode : UInt32) : IO UInt32 := do
  let fd0 ← unwrapSys s!"open {path}" (openFileRaw path flags mode)
  let fd ← relocateAbove2 fd0 ((flags &&& 16) != 0)
  p.trackRaw fd

private def FdPool.wrapNewHandle (p : FdPool) (fd : UInt32) (cloexec : Bool) : IO (Nat × RawFd) := do
  let dupFd ← unwrapSys "dup for handle" (dupRaw fd 3 (boolU8 cloexec))
  -- `mkHandleRaw` takes ownership of `dupFd` and closes it on `ENOMEM`.
  let h ← unwrapSys "mkHandle" (mkHandleRaw dupFd)
  let hid ← p.nextIdRef.modifyGet fun n => (n, n + 1)
  p.handlesRef.modify (·.push (hid, h, some dupFd))
  return (hid, h)

private def FdPool.mkClosedHandle (p : FdPool) : IO (Nat × RawFd) := do
  let (r0, w0) ← unwrapSys "pipe for closed handle" (pipeRaw 1)
  let _ ← closeFdRaw w0
  let r ← relocateAbove2 r0 true
  -- `mkHandleRaw` takes ownership of `r` and closes it on `ENOMEM`.
  let h ← unwrapSys "mkHandle(closed)" (mkHandleRaw r)
  let rc ← closeHandleRaw h
  if rc != 0 then
    throw (IO.userError s!"closeHandle failed: {Errno.name rc}")
  let hid ← p.nextIdRef.modifyGet fun n => (n, n + 1)
  p.handlesRef.modify (·.push (hid, h, none))
  return (hid, h)

private def FdPool.closeRaw (p : FdPool) (fd : UInt32) : IO Unit := do
  p.rawFdsRef.modify fun arr => arr.filter (· != fd)
  let _ ← closeFdRaw fd

private def FdPool.closeStdioCopies (p : FdPool) : IO Unit := do
  let hs ← p.handlesRef.get
  p.handlesRef.set #[]
  for (_, h, fd?) in hs do
    if fd?.isSome then
      let _ ← closeHandleRaw h
  let dups ← p.dupFdsRef.get
  p.dupFdsRef.set #[]
  for fd in dups do
    let _ ← closeFdRaw fd

private def FdPool.closeAll (p : FdPool) : IO Unit := do
  p.closeStdioCopies
  let fds ← p.rawFdsRef.get
  p.rawFdsRef.set #[]
  for fd in fds do
    let _ ← closeFdRaw fd

private def FdPool.buildHandleEntries (p : FdPool) (parentFds : List FdEntry) : IO (List HandleEntry) := do
  let hs ← p.handlesRef.get
  let mut out : Array HandleEntry := Array.mkEmpty hs.size
  for (hid, _, fd?) in hs do
    let of? := fd?.bind fun f => (parentFds.find? (·.fd == f.toNat)).map (·.openFile)
    out := out.push { id := hid, openFile? := of? }
  return out.toList

private def withStdio0Ready {α : Type} (mode : StdinParentMode) (needSlots012 : Bool)
    (act : IO α) : IO α := do
  let savedRef : IO.Ref (Option (UInt32 × UInt32 × Bool)) ← IO.mkRef none
  let openedSlotsRef : IO.Ref (Array UInt32) ← IO.mkRef #[]
  let origClo0Ref : IO.Ref (Option Bool) ← IO.mkRef none
  try
    if needSlots012 then
      for slot in (#[0, 1, 2] : Array UInt32) do
        if (← probeFdRaw slot) == 0 then
          let dn ← unwrapSys "open /dev/null" (openFileRaw "/dev/null" 2 0)
          if dn != slot then
            try
              unwrapSys "dup2 /dev/null" (dup2Raw dn slot 0)
            finally
              let _ ← closeFdRaw dn
          openedSlotsRef.modify (·.push slot)
    match mode with
    | .normal => pure ()
    | .cloexec =>
      let st ← probeFdRaw 0
      if st == 0 then
        let dn ← unwrapSys "open /dev/null cloexec" (openFileRaw "/dev/null" 18 0)
        if dn != 0 then
          try
            unwrapSys "dup2 /dev/null cloexec" (dup2Raw dn 0 1)
          finally
            let _ ← closeFdRaw dn
        openedSlotsRef.modify (·.push 0)
      else
        origClo0Ref.set (some (st == 2))
        unwrapSys "set cloexec on 0" (setCloexecRaw 0 1)
    | .closed =>
      let st ← probeFdRaw 0
      if st != 0 then
        let dup0 ← unwrapSys "save fd 0" (dupRaw 0 3 1)
        savedRef.set (some (0, dup0, st == 2))
        let _ ← closeFdRaw 0
    act
  finally
    if let some (slot, dupFd, wasClo) ← savedRef.get then
      let _ ← dup2Raw dupFd slot (boolU8 wasClo)
      let _ ← closeFdRaw dupFd
    if let some wasClo ← origClo0Ref.get then
      let _ ← setCloexecRaw 0 (boolU8 wasClo)
    for slot in (← openedSlotsRef.get) do
      let _ ← closeFdRaw slot

private def withSigSetup {α : Type} (s : SigSetup) (force : Bool) (act : IO α) : IO α := do
  if !force && !s.pipeIgn && !s.pipeBlk && !s.usr1Ign && !s.usr1Blk && s.chldMode == .saved then
    act
  else
    unwrapSys "sigSaveAndSet" (sigSaveAndSetRaw
      (boolU8 s.pipeIgn) (boolU8 s.pipeBlk) (boolU8 s.usr1Ign) (boolU8 s.usr1Blk) s.chldMode.toU8)
    try
      act
    finally
      sigRestoreRaw 0

private def resolveCwd (sc : ScratchEnv) (parentCwd : String) :
    CwdChoice → Option String × FsStepOutcome × Option String
  | .none => (none, .ok, none)
  | .subDir => (some sc.subDir, .ok, some sc.subDirReal)
  | .symDir => (some sc.symDir, .ok, some sc.subDirReal)
  | .dotRel => (some ".", .ok, some parentCwd)
  | .emptyDir => (some sc.emptyDir, .ok, some sc.emptyDirReal)
  | .missing => (some sc.missingPath, .err [Errno.ENOENT], none)
  | .emptyStr => (some "", .err [Errno.ENOENT], none)
  | .fileNotDir => (some sc.fileNotDir, .err [Errno.ENOTDIR], none)
  | .withNul => (some (sc.subDir ++ "\x00bad"), .ok, none)

private def resolveTarget (sc : ScratchEnv) (cwdChoice : CwdChoice) :
    TargetChoice → String × FsStepOutcome × Option String
  | .sleep => ("/bin/sleep", .ok, some sc.sleepExeReal)
  | .catIo _ => ("/bin/cat", .ok, some sc.catExeReal)
  | .shIo _ _ _ => ("/bin/sh", .ok, none)
  | .binTrue => ("/bin/true", .ok, none)
  | .binFalse => ("/bin/false", .ok, none)
  | .relSleep =>
    match cwdChoice with
    | .subDir | .symDir => ("./local_sleep", .ok, some sc.sleepExeReal)
    | _ => ("./local_sleep", .err [Errno.ENOENT], none)
  | .emptyPath => ("", .ok, none)
  | .pathWithNul => ("/bin/sl\x00eep", .ok, none)
  | .missingPath => (sc.missingPath, .err [Errno.ENOENT], none)
  | .nonExecFile =>
    let errs := if sc.isRoot then [Errno.EACCES, Errno.ENOEXEC] else [Errno.EACCES]
    (sc.nonExecFile, .err errs, none)
  | .badExecFile => (sc.badExecFile, .err [Errno.ENOEXEC], none)
  | .dirPath => (sc.subDir, .err [Errno.EACCES], none)

private def usesSlot012 : SymStdio → Bool
  | .inherit => false
  | .redirect a b c =>
    [a.choice, b.choice, c.choice].any fun
      | .slot0 | .slot1 | .slot2 => true
      | _ => false

private structure ExecFailure where
  tag : String
  detail : String
  deriving Repr, BEq

private def logSpawnErr (res : Except PostForkError SpawnedChild) : IO Unit := do
  match res with
  | .ok _ => pure ()
  | .error e =>
    let ctor := match e.kind with
      | .invalidInput => "invalidInput"
      | .sysError =>
        match e.errno with
        | some c => s!"sysError.{Errno.name c}"
        | none => "sysError"
      | .childFailed =>
        match e.childFailure with
        | some cf => s!"childFailed.{reprStr cf.stage}.{Errno.name cf.errno}"
        | none => "childFailed"
    logErrHit "LeanSwe.PostFork.spawn" ctor "real"

private def isPermOrDup : SymStdio → Bool × Bool
  | .inherit => (false, false)
  | .redirect a b c =>
    let cs := [a.choice, b.choice, c.choice]
    let hasDup := a.choice == b.choice || a.choice == c.choice || b.choice == c.choice
    let isPerm := cs.any (fun x => x == .slot0 || x == .slot1 || x == .slot2) &&
      !(a.choice == .slot0 && b.choice == .slot1 && c.choice == .slot2) && !hasDup
    (isPerm, hasDup)

private def observedStdinState (fds : List FdEntry) : Nat :=
  match fds.find? (·.fd == 0) with
  | none => 0
  | some e => if e.cloexec then 2 else 1

private def recordBuckets (cov : CoverageTracker) (act : FuzzAction) (stdinState : Nat)
    (res : Except PostForkError SpawnedChild) : CoverageTracker := Id.run do
  let mut c := cov
  match res with
  | .ok _ =>
    match act.target with
    | .sleep | .relSleep =>
      if act.target == .relSleep then
        c := c.record "spawn" "ok.rel_path_in_cwd"
      match act.stdio with
      | .inherit =>
        c := c.record "spawn" "ok.sleep.inherit_stdio"
        if stdinState == 2 then
          c := c.record "spawn" "ok.sleep.inherit_cloexec_stdin"
        else if stdinState == 0 then
          c := c.record "spawn" "ok.sleep.inherit_closed_stdin"
      | .redirect a b d =>
        let refs := [a, b, d]
        if refs.any (·.useHandle) then
          c := c.record "spawn" "ok.sleep.redirect_handle"
        if refs.any (!·.useHandle) then
          c := c.record "spawn" "ok.sleep.redirect_raw"
        let (isPerm, hasDup) := isPermOrDup act.stdio
        if isPerm then c := c.record "spawn" "ok.sleep.redirect_perm"
        if hasDup then c := c.record "spawn" "ok.sleep.redirect_dup"
        if refs.any (·.choice == .sameFileA) && refs.any (·.choice == .sameFileB) then
          c := c.record "spawn" "ok.sleep.redirect_same_inode"
      c := c.record "spawn" (match act.processGroup with
        | .inherit => "ok.sleep.pgid_inherit"
        | .newGroup => "ok.sleep.pgid_new_group")
      c := c.record "spawn" (match act.sigpipe with
        | .resetDefault => "ok.sleep.sigpipe_reset"
        | .inherit => "ok.sleep.sigpipe_inherit")
      if act.sigSetup.usr1Ign && act.sigSetup.usr1Blk then
        c := c.record "spawn" "ok.sleep.other_sig_preserved"
      if act.cwd != .none then
        c := c.record "spawn" "ok.sleep.cwd_set"
      if !act.rawEnv.isEmpty && !act.env.isEmpty then
        c := c.record "spawn" "ok.sleep.env_override"
    | .catIo _ => c := c.record "spawn" "ok.cat.pipe_io"
    | .shIo _ _ _ => c := c.record "spawn" "ok.sh.stdio_io"
    | .binTrue => c := c.record "spawn" "ok.true"
    | .binFalse => c := c.record "spawn" "ok.false"
    | _ => pure ()
  | .error e =>
    match e.kind with
    | .invalidInput =>
      if act.target == .emptyPath || act.target == .pathWithNul then
        c := c.record "spawn" "err.invalidInput.path"
      else if act.argv.isEmpty || act.argv.any hasEmbeddedNulStr then
        c := c.record "spawn" "err.invalidInput.argv"
      else if act.cwd == .withNul then
        c := c.record "spawn" "err.invalidInput.cwd"
      else if act.env.any (fun kv => !isValidEnvBinding kv) then
        c := c.record "spawn" "err.invalidInput.env"
      else if act.rawEnv.any hasEmbeddedNul then
        c := c.record "spawn" "err.invalidInput.rawEnv"
      else
        c := c.record "spawn" "err.invalidInput.stdio"
    | .sysError | .childFailed =>
      let hasClosedH := match act.stdio with
        | .redirect a b d => [a, b, d].any (·.choice == .closedHandle)
        | .inherit => false
      let hasClosedR := match act.stdio with
        | .redirect a b d => [a, b, d].any (·.choice == .closedRaw)
        | .inherit => false
      let badCwd := act.cwd == .missing || act.cwd == .emptyStr || act.cwd == .fileNotDir
      if (hasClosedH || hasClosedR) && badCwd then
        c := c.record "spawn" "err.stdioMissing_and_chdir"
      else if hasClosedH then
        c := c.record "spawn" "err.stdioMissing.closedHandle"
      else if hasClosedR then
        c := c.record "spawn" "err.stdioMissing.closedRaw"
      else if let some cf := e.childFailure then
        if act.sigSetup.chldMode == .ignore && cf.waitStatus.isNone then
          c := c.record "spawn" "err.childFailed.sigchld_ign"
        else if act.sigSetup.chldMode == .noCldWait && cf.waitStatus.isNone then
          c := c.record "spawn" "err.childFailed.sa_nocldwait"
        match cf.stage with
        | .chdir => c := c.record "spawn" s!"err.childFailed.chdir.{Errno.name cf.errno}"
        | .execve => c := c.record "spawn" s!"err.childFailed.execve.{Errno.name cf.errno}"
        | _ => c := c.record "spawn" s!"err.childFailed.{reprStr cf.stage}.{Errno.name cf.errno}"
  return c

private def execAction (sc : ScratchEnv) (act : FuzzAction) (logCov : Bool) :
    IO (Except PostForkError SpawnedChild × Nat × Option ExecFailure) := do
  let need012 := usesSlot012 act.stdio
  let forceSig := act.target == .sleep || act.target == .relSleep
  withSigSetup act.sigSetup forceSig do
    let pool ← FdPool.create
    let (selfPid, _) ← getIdsRaw 0
    let pinTable ← PinTable.create selfPid
    let childPidRef : IO.Ref (Option Pid) ← IO.mkRef none
    try
      -- Allocate pool descriptors above 2 before `withStdio0Ready` so `stdinMode == .closed` stays closed.
      if act.extraParentFds then
        let _ ← pool.openPipe false
        let _ ← pool.openPipe true
      let (inR, inW) ← pool.openPipe false
      let (outR, outW) ← pool.openPipe false
      let (errR, errW) ← pool.openPipe false
      let sameA ← pool.openFileAbove2 sc.sameFile 0 0
      let sameB ← pool.openFileAbove2 sc.sameFile 0 0
      -- Advance `sameB` offset by 1 byte so even a non-kcmp fallback distinguishes the two opens.
      let _ ← unwrapSys "read sameFile B" (readFdRaw sameB 1 1000 0)
      let dupInR ← pool.trackRaw (← unwrapSys "dup inR" (dupRaw inR 3 0))
      withStdio0Ready act.stdinMode need012 do
        -- Return `none` for `.closedRaw` so it is picked after `snapshotParentBefore` allocates pin dups.
        let materializeRef (sr : SymFdRef) : IO (Option (FdRef × SpecFdRef)) := do
          let baseFd? : Option UInt32 := match sr.choice with
            | .pipeInR => some inR
            | .pipeInW => some inW
            | .pipeOutW => some outW
            | .pipeErrW => some errW
            | .sameFileA => some sameA
            | .sameFileB => some sameB
            | .dupPipeInR => some dupInR
            | .slot0 => some 0
            | .slot1 => some 1
            | .slot2 => some 2
            | _ => none
          match sr.choice, baseFd? with
          | .closedHandle, _ =>
            let (hid, h) ← pool.mkClosedHandle
            return some (.handle h, .handle hid)
          | .closedRaw, _ =>
            return none
          | .negRaw n, _ =>
            return some (.raw n, .raw n)
          | _, some bfd =>
            if sr.useHandle then
              let (hid, h) ← pool.wrapNewHandle bfd sr.cloexec
              return some (.handle h, .handle hid)
            else if sr.cloexec && bfd ≥ 3 then
              let dfd ← pool.trackDup (← unwrapSys "dup cloexec" (dupRaw bfd 3 1))
              let i32 := Int32.ofInt (Int.ofNat dfd.toNat)
              return some (.raw i32, .raw i32)
            else
              let i32 := Int32.ofInt (Int.ofNat bfd.toNat)
              return some (.raw i32, .raw i32)
          | _, none =>
            throw (IO.userError "unreachable materializeRef branch")

        let pendingStdio ← match act.target, act.stdio with
          | .catIo _, .inherit | .shIo _ _ _, .inherit =>
            let p0 ← materializeRef (symRef .pipeInR false true)
            let p1 ← materializeRef (symRef .pipeOutW true true)
            let p2 ← materializeRef (symRef .pipeErrW false false)
            pure (some (p0, p1, p2))
          | _, .inherit => pure none
          | _, .redirect a b c =>
            let p0 ← materializeRef a
            let p1 ← materializeRef b
            let p2 ← materializeRef c
            pure (some (p0, p1, p2))

        let parentBefore ← snapshotParentBefore pinTable
        let stdinState := observedStdinState parentBefore.fds
        if act.stdinMode == .closed && stdinState != 0 then
          throw (IO.userError "POSTFORK_HARNESS_INVARIANT: expected fd 0 closed under stdinMode=.closed")
        if act.stdinMode == .cloexec && stdinState != 2 then
          throw (IO.userError "POSTFORK_HARNESS_INVARIANT: expected fd 0 FD_CLOEXEC under stdinMode=.cloexec")

        let finishRef : Option (FdRef × SpecFdRef) → IO (FdRef × SpecFdRef)
          | some pair => pure pair
          | none => do
            let cfd ← unwrapSys "findClosedFd" (findClosedFdRaw 128)
            let i32 := Int32.ofInt (Int.ofNat cfd.toNat)
            return (.raw i32, .raw i32)

        let (stdioReal, stdioView) ← match pendingStdio with
          | none => pure (.inherit, .inherit)
          | some (p0, p1, p2) =>
            let (r0, v0) ← finishRef p0
            let (r1, v1) ← finishRef p1
            let (r2, v2) ← finishRef p2
            pure (.redirect r0 r1 r2, .redirect v0 v1 v2)

        let handles ← pool.buildHandleEntries parentBefore.fds
        let (cwdOpt, chdirOut, resolvedCwd?) := resolveCwd sc parentBefore.cwd act.cwd
        let (path, execOut, resolvedExe?) := resolveTarget sc act.cwd act.target
        let spec : ChildSpec := {
          path
          argv := act.argv
          cwd := cwdOpt
          env := act.env
          rawEnv := act.rawEnv
          stdio := stdioReal
          processGroup := act.processGroup
          sigpipe := act.sigpipe
        }
        let specView : SpecView := {
          path
          argv := act.argv
          cwd := cwdOpt
          env := act.env
          rawEnv := act.rawEnv
          stdio := stdioView
          processGroup := act.processGroup
          sigpipe := act.sigpipe
        }
        let host : HostState := {
          parent := parentBefore
          handles
          closeUnkeptOutcome := .ok
          chdirOutcome := chdirOut
          execOutcome := execOut
          resolvedCwd?
          resolvedExe?
          envFault := .healthy
          allowExternalSignal := false
        }
        let res ← LeanSwe.PostFork.spawn spec
        if logCov then logSpawnErr res
        match res with
        | .error _ =>
          let (parentAfter, pinsIntact) ← snapshotParentAfter pinTable
          if !pinsIntact then
            return (res, stdinState, some { tag := "err.pins", detail := "pinned pre-call fd modified" })
          let unreaped ← checkUnreapedEmpty
          let out : SpawnOutcome := {
            result := res
            child := .notSpawned
            parentAfter
            unreapedChildren := unreaped
            nonBlockingReturn := true
          }
          if spawnAllowed host specView out then
            return (res, stdinState, none)
          else
            return (res, stdinState, some {
              tag := s!"err.{reprStr act.target}"
              detail := s!"spawnAllowed=false spec={repr specView} host.chdir={repr chdirOut} host.exec={repr execOut} out={repr out}"
            })
        | .ok ch =>
          childPidRef.set (some ch.pid)
          match act.target with
          | .catIo tok =>
            let payload := tok.toUTF8
            let (nbTag, nbVal) ← waitpidNonblockRaw ch.pid
            if nbTag == 1 || nbTag == 2 || (nbTag == 3 && nbVal == Errno.ECHILD) then
              childPidRef.set none
              return (res, stdinState, some { tag := "cat.early_exit", detail := s!"cat terminated early tag={nbTag} val={nbVal}" })
            unwrapSys "write cat token" (writeAllRaw inW payload 2000)
            let got ← unwrapSys "read cat token" (readFdRaw outR (UInt32.ofNat payload.size) 2000 0)
            if got != payload then
              return (res, stdinState, some { tag := "cat.payload", detail := s!"expected {repr payload.toList}, got {repr got.toList}" })
            let obs ← match ← snapshotChild pinTable ch.pid with
              | .ok o => pure o
              | .error msg => return (res, stdinState, some { tag := "cat.snap", detail := msg })
            let (parentAfter, pinsIntact) ← snapshotParentAfter pinTable
            if !pinsIntact then
              return (res, stdinState, some { tag := "cat.pins", detail := "pinned pre-call fd modified" })
            let out : SpawnOutcome := {
              result := res
              child := .execed obs
              parentAfter
              unreapedChildren := [ch.pid]
              nonBlockingReturn := nbTag == 0
            }
            if !spawnAllowed host specView out then
              return (res, stdinState, some { tag := "cat.model", detail := s!"spawnAllowed=false spec={repr specView} out={repr out}" })
            -- Release pinned pre-call duplicates and stdio copies before closing write ends for EOF.
            pinTable.closeAll
            pool.closeStdioCopies
            pool.closeRaw inW
            if parentBefore.autoReapsChildren then
              match ← waitpidBlockingRaw ch.pid with
              | .error e =>
                childPidRef.set none
                if e != Errno.ECHILD then
                  return (res, stdinState, some { tag := "cat.exit", detail := s!"expected ECHILD under auto-reap, got {Errno.name e}" })
              | .ok (wTag, wCode) =>
                childPidRef.set none
                return (res, stdinState, some { tag := "cat.exit", detail := s!"expected ECHILD under auto-reap, got ({wTag},{wCode})" })
              let unreapedAfter ← checkUnreapedEmpty
              if !spawnAllowed host specView { out with unreapedChildren := unreapedAfter } then
                return (res, stdinState, some { tag := "cat.model_autoreap", detail := s!"spawnAllowed=false after auto-reap unreaped={repr unreapedAfter}" })
            else
              let (wTag, wCode) ← unwrapSys "wait cat" (waitpidBlockingRaw ch.pid)
              childPidRef.set none
              if wTag != 0 || wCode != 0 then
                return (res, stdinState, some { tag := "cat.exit", detail := s!"cat status tag={wTag} code={wCode}" })
            pool.closeRaw errW
            let errBytes ← unwrapSys "read cat stderr" (readFdRaw errR 64 2000 1)
            if !errBytes.isEmpty then
              return (res, stdinState, some { tag := "cat.stderr", detail := s!"unexpected stderr: {repr errBytes.toList}" })
            assertNoUnreaped "catIo"
            return (res, stdinState, none)
          | .shIo outTok errTok inTok =>
            let (parentAfter, pinsIntact) ← snapshotParentAfter pinTable
            if !pinsIntact || !parentUnchanged parentBefore parentAfter then
              return (res, stdinState, some { tag := "sh.parent", detail := "parent state changed" })
            if !validSpawnedChild act.processGroup parentBefore.pid ch then
              return (res, stdinState, some { tag := "sh.child", detail := s!"invalid spawned child {repr ch}" })
            unwrapSys "write sh stdin" (writeAllRaw inW (inTok ++ "\n").toUTF8 2000)
            pinTable.closeAll
            pool.closeStdioCopies
            pool.closeRaw inW
            pool.closeRaw outW
            pool.closeRaw errW
            let gotOut ← unwrapSys "read sh stdout" (readFdRaw outR 4096 2000 1)
            let gotErr ← unwrapSys "read sh stderr" (readFdRaw errR 4096 2000 1)
            let exitOk ←
              if parentBefore.autoReapsChildren then
                match ← waitpidBlockingRaw ch.pid with
                | .error e =>
                  childPidRef.set none
                  pure (e == Errno.ECHILD)
                | .ok _ =>
                  childPidRef.set none
                  pure false
              else
                let (wTag, wCode) ← unwrapSys "wait sh" (waitpidBlockingRaw ch.pid)
                childPidRef.set none
                pure (wTag == 0 && wCode == 0)
            let expOut := (outTok ++ ":" ++ inTok).toUTF8
            let expErr := errTok.toUTF8
            if !exitOk || gotOut != expOut || gotErr != expErr then
              return (res, stdinState, some {
                tag := "sh.io"
                detail := s!"exitOk={exitOk} autoReap={parentBefore.autoReapsChildren} out={repr gotOut.toList} expOut={repr expOut.toList} err={repr gotErr.toList} expErr={repr expErr.toList}"
              })
            assertNoUnreaped "shIo"
            return (res, stdinState, none)
          | .binTrue | .binFalse =>
            let (parentAfter, pinsIntact) ← snapshotParentAfter pinTable
            if !pinsIntact || !parentUnchanged parentBefore parentAfter then
              return (res, stdinState, some { tag := "tf.parent", detail := "parent state changed" })
            if !validSpawnedChild act.processGroup parentBefore.pid ch then
              return (res, stdinState, some { tag := "tf.child", detail := s!"invalid spawned child {repr ch}" })
            if parentBefore.autoReapsChildren then
              match ← waitpidBlockingRaw ch.pid with
              | .error e =>
                childPidRef.set none
                if e != Errno.ECHILD then
                  return (res, stdinState, some { tag := "tf.exit", detail := s!"expected ECHILD under auto-reap, got {Errno.name e}" })
              | .ok (wTag, wCode) =>
                childPidRef.set none
                return (res, stdinState, some { tag := "tf.exit", detail := s!"expected ECHILD under auto-reap, got ({wTag},{wCode})" })
              let unreaped ← checkUnreapedEmpty
              if !validOkUnreaped parentBefore ch.pid unreaped then
                return (res, stdinState, some { tag := "tf.unreaped", detail := s!"unexpected unreaped={repr unreaped}" })
            else
              let (wTag, wCode) ← unwrapSys "wait true/false" (waitpidBlockingRaw ch.pid)
              childPidRef.set none
              let expCode : UInt32 := if act.target == .binTrue then 0 else 1
              if wTag != 0 || wCode != expCode then
                return (res, stdinState, some { tag := "tf.exit", detail := s!"expected exit {expCode}, got ({wTag},{wCode})" })
            assertNoUnreaped "true/false"
            return (res, stdinState, none)
          | _ =>
            let (nbTag, nbVal) ← waitpidNonblockRaw ch.pid
            if nbTag == 1 || nbTag == 2 || (nbTag == 3 && nbVal == Errno.ECHILD) then
              childPidRef.set none
              let (parentAfter, _) ← snapshotParentAfter pinTable
              let ev : ChildEvent := if nbTag == 2 then .killedPreExec nbVal.toNat else .notSpawned
              let unreaped := if nbTag == 3 then [] else [ch.pid]
              let out : SpawnOutcome := {
                result := res, child := ev, parentAfter,
                unreapedChildren := unreaped, nonBlockingReturn := false
              }
              if spawnAllowed host specView out then
                return (res, stdinState, none)
              else
                return (res, stdinState, some { tag := "sleep.early", detail := s!"child ended early tag={nbTag} val={nbVal}" })
            let ws ← waitChildSleepingRaw ch.pid 2000
            let hi := ws >>> 16
            let lo := ws &&& 0xFFFF
            if hi == 1 || hi == 2 || (hi == 3 && lo == Errno.ECHILD) then
              childPidRef.set none
              let (parentAfter, _) ← snapshotParentAfter pinTable
              let ev : ChildEvent := if hi == 2 then .killedPreExec lo.toNat else .notSpawned
              let unreaped := if hi == 3 then [] else [ch.pid]
              let out : SpawnOutcome := {
                result := res, child := ev, parentAfter,
                unreapedChildren := unreaped, nonBlockingReturn := nbTag == 0
              }
              if spawnAllowed host specView out then
                return (res, stdinState, none)
              else
                return (res, stdinState, some { tag := "sleep.died", detail := s!"child exited/signaled before sleep hi={hi} lo={lo}" })
            if ws != 0 then
              return (res, stdinState, some { tag := "sleep.wait", detail := s!"waitChildSleeping returned {ws}" })
            let obs ← match ← snapshotChild pinTable ch.pid with
              | .ok o => pure o
              | .error msg => return (res, stdinState, some { tag := "sleep.snap", detail := msg })
            let (parentAfter, pinsIntact) ← snapshotParentAfter pinTable
            if !pinsIntact then
              return (res, stdinState, some { tag := "sleep.pins", detail := "pinned pre-call fd modified" })
            let out : SpawnOutcome := {
              result := res
              child := .execed obs
              parentAfter
              unreapedChildren := [ch.pid]
              nonBlockingReturn := nbTag == 0
            }
            if parentBefore.autoReapsChildren then
              match ← killAndReapRaw ch.pid with
              | .error e =>
                childPidRef.set none
                if e != Errno.ECHILD then
                  throw (IO.userError s!"kill sleep (auto-reap) failed: {Errno.name e}")
              | .ok (wTag, wCode) =>
                childPidRef.set none
                return (res, stdinState, some { tag := "sleep.autoreap", detail := s!"expected ECHILD under auto-reap, got ({wTag},{wCode})" })
            else
              let _ ← unwrapSys "kill sleep" (killAndReapRaw ch.pid)
              childPidRef.set none
            assertNoUnreaped "sleep"
            if spawnAllowed host specView out then
              return (res, stdinState, none)
            else
              return (res, stdinState, some {
                tag := "sleep.model"
                detail := s!"spawnAllowed=false spec={repr specView} parent={repr parentBefore} out={repr out}"
              })
    finally
      if let some pid ← childPidRef.get then
        let _ ← killAndReapRaw pid
        childPidRef.set none
      pinTable.closeAll
      pool.closeAll

private def mkShArgv (outTok errTok : String) : Array String :=
  #["custom-sh", "-c",
    "printf '%s' \"$1\"; printf '%s' \"$2\" >&2; IFS= read -r ln; printf ':%s' \"$ln\"",
    "sh0", outTok, errTok]

private def rawBytes (s : String) : ByteArray := s.toUTF8

private def nonUtf8RawEntry : ByteArray :=
  ByteArray.mk #[0x52, 0x41, 0x57, 0x3D, 0xFF, 0xFE, 0x41]

private def smokeCorpus : Array FuzzAction := #[
  -- Valid sleep: inherit stdio, default pgid, reset SIGPIPE with ignored+blocked parent SIGPIPE & SIGUSR1
  { target := .sleep, argv := #["sleep", "10"], stdio := .inherit,
    processGroup := .inherit, sigpipe := .resetDefault,
    sigSetup := { pipeIgn := true, pipeBlk := true, usr1Ign := true, usr1Blk := true } },
  -- Valid sleep: inherit SIGPIPE + new process group + cwd subDir
  { target := .sleep, argv := #["custom-argv0", "10", "0"], cwd := .subDir,
    processGroup := .newGroup, sigpipe := .inherit,
    sigSetup := { pipeIgn := true, pipeBlk := true, usr1Ign := true, usr1Blk := false } },
  -- Valid sleep: inherit stdio with FD_CLOEXEC on parent stdin
  { target := .sleep, argv := #["sleep", "10"], stdio := .inherit, stdinMode := .cloexec },
  -- Valid sleep: inherit stdio with closed parent stdin
  { target := .sleep, argv := #["sleep", "10"], stdio := .inherit, stdinMode := .closed },
  -- Valid sleep: redirect mixed raw & managed handles with CLOEXEC + rawEnv override + non-UTF8 bytes
  { target := .sleep, argv := #["my sleep", "10"], cwd := .symDir,
    env := #[("OVR", "new"), ("EMPTY", ""), ("DUP", "1"), ("DUP", "2")],
    rawEnv := #[rawBytes "OVR=old", rawBytes "OVRX=keep", rawBytes "KEEP=yes", rawBytes "NOEQ", nonUtf8RawEntry],
    stdio := .redirect (symRef .pipeInR true true) (symRef .pipeOutW false true) (symRef .pipeErrW true false),
    processGroup := .newGroup, sigpipe := .resetDefault,
    sigSetup := { pipeIgn := false, pipeBlk := true, usr1Ign := true, usr1Blk := true } },
  -- Valid sleep: 3-cycle stdio permutation (1, 2, 0)
  { target := .sleep, argv := #["sleep", "10"], cwd := .dotRel,
    stdio := .redirect (symRef .slot1) (symRef .slot2) (symRef .slot0) },
  -- Valid sleep: 3-cycle stdio permutation (2, 0, 1)
  { target := .sleep, argv := #["sleep", "10"],
    stdio := .redirect (symRef .slot2) (symRef .slot0) (symRef .slot1) },
  -- Valid sleep: swap (1, 0, 2)
  { target := .sleep, argv := #["sleep", "10"],
    stdio := .redirect (symRef .slot1) (symRef .slot0) (symRef .slot2) },
  -- Valid sleep: duplicate stdio slots (0, 0, 0) and (pipeInR, dupPipeInR, pipeInW)
  { target := .sleep, argv := #["sleep", "10"],
    stdio := .redirect (symRef .slot0) (symRef .slot0) (symRef .slot0) },
  { target := .sleep, argv := #["sleep", "10"],
    stdio := .redirect (symRef .pipeInR) (symRef .dupPipeInR) (symRef .pipeInW) },
  -- Valid sleep: two separate open(2) calls to same inode (distinct OpenFileIds)
  { target := .sleep, argv := #["sleep", "10"],
    stdio := .redirect (symRef .sameFileA false true) (symRef .sameFileB true true) (symRef .pipeErrW) },
  -- Valid relative path resolved under cwd
  { target := .relSleep, argv := #["./local_sleep", "10"], cwd := .subDir },
  -- Live pipe round-trip via /bin/cat + full /proc model inspection
  { target := .catIo "ping-cat-42", argv := #["cat"],
    env := #[("CAT", "ok")],
    stdio := .redirect (symRef .pipeInR true true) (symRef .pipeOutW false true) (symRef .pipeErrW true true),
    processGroup := .newGroup, sigpipe := .resetDefault,
    sigSetup := { pipeIgn := true, pipeBlk := true, usr1Ign := true, usr1Blk := true } },
  -- Live stdout/stderr/stdin separation + special-character argv via /bin/sh
  { target := .shIo "out 'a b'" "err=λ" "in line", argv := mkShArgv "out 'a b'" "err=λ",
    stdio := .redirect (symRef .pipeInR false true) (symRef .pipeOutW true false) (symRef .pipeErrW true true) },
  -- /bin/true and /bin/false exit status
  { target := .binTrue, argv := #["true"], processGroup := .inherit },
  { target := .binFalse, argv := #["false"], processGroup := .newGroup },
  -- Invalid input matrix
  { target := .emptyPath, argv := #["x"] },
  { target := .pathWithNul, argv := #["x"] },
  { target := .sleep, argv := #[] },
  { target := .sleep, argv := #["sleep", "1\x000"] },
  { target := .sleep, argv := #["sleep", "10"], cwd := .withNul },
  { target := .sleep, argv := #["sleep", "10"], env := #[("", "v")] },
  { target := .sleep, argv := #["sleep", "10"], env := #[("A=B", "v")] },
  { target := .sleep, argv := #["sleep", "10"], env := #[("A\x00B", "v")] },
  { target := .sleep, argv := #["sleep", "10"], env := #[("A", "v\x00")] },
  { target := .sleep, argv := #["sleep", "10"], rawEnv := #[ByteArray.mk #[0x41, 0x3D, 0x00, 0x42]] },
  { target := .sleep, argv := #["sleep", "10"],
    stdio := .redirect (symRef (.negRaw (-1))) (symRef .slot1) (symRef .slot2) },
  { target := .sleep, argv := #["sleep", "10"],
    stdio := .redirect (symRef .slot0) (symRef (.negRaw Int32.minValue)) (symRef .slot2) },
  -- Closed managed handle & verified-closed raw FD
  { target := .sleep, argv := #["sleep", "10"],
    stdio := .redirect (symRef .closedHandle) (symRef .slot1) (symRef .slot2) },
  { target := .sleep, argv := #["sleep", "10"],
    stdio := .redirect (symRef .slot0) (symRef .slot1) (symRef .closedRaw) },
  -- Combined missing stdio + failing chdir (order-independent)
  { target := .sleep, argv := #["sleep", "10"], cwd := .missing,
    stdio := .redirect (symRef .slot0) (symRef .closedRaw) (symRef .slot2) },
  -- chdir failures
  { target := .sleep, argv := #["sleep", "10"], cwd := .missing },
  { target := .sleep, argv := #["sleep", "10"], cwd := .emptyStr },
  { target := .sleep, argv := #["sleep", "10"], cwd := .fileNotDir },
  -- execve failures
  { target := .missingPath, argv := #["missing"] },
  { target := .relSleep, argv := #["./local_sleep", "10"], cwd := .emptyDir },
  { target := .nonExecFile, argv := #["nonexec"] },
  { target := .dirPath, argv := #["dir"] },
  { target := .badExecFile, argv := #["badexec"] },
  -- Post-fork failures and live/auto-reaped successes under SIGCHLD = SIG_IGN and SA_NOCLDWAIT
  { target := .missingPath, argv := #["missing"], sigSetup := { chldMode := .ignore } },
  { target := .sleep, argv := #["sleep", "10"], cwd := .missing, sigSetup := { chldMode := .ignore } },
  { target := .missingPath, argv := #["missing"], sigSetup := { chldMode := .noCldWait } },
  { target := .sleep, argv := #["sleep", "10"], cwd := .missing, sigSetup := { chldMode := .noCldWait } },
  { target := .sleep, argv := #["sleep", "10"], sigSetup := { chldMode := .ignore } },
  { target := .sleep, argv := #["sleep", "10"], sigSetup := { chldMode := .noCldWait } },
  { target := .catIo "autoreap-ign", argv := #["cat"],
    stdio := .redirect (symRef .pipeInR false true) (symRef .pipeOutW true true) (symRef .pipeErrW false true),
    sigSetup := { chldMode := .ignore } },
  { target := .catIo "autoreap-ncw", argv := #["cat"],
    stdio := .redirect (symRef .pipeInR true true) (symRef .pipeOutW false true) (symRef .pipeErrW true true),
    sigSetup := { chldMode := .noCldWait } },
  { target := .binTrue, argv := #["true"], sigSetup := { chldMode := .ignore } },
  { target := .binTrue, argv := #["true"], sigSetup := { chldMode := .noCldWait } }
]

private def genSigSetup (rng : Rng) : SigSetup × Rng :=
  let (b1, r1) := rng.nextBool
  let (b2, r2) := r1.nextBool
  let (b3, r3) := r2.nextBool
  let (b4, r4) := r3.nextBool
  let (cm, r5) := r4.nextNat 8
  let chldMode := match cm with
    | 0 => SigchldMode.ignore
    | 1 => .noCldWait
    | _ => .saved
  ({ pipeIgn := b1, pipeBlk := b2, usr1Ign := b3, usr1Blk := b4, chldMode }, r5)

private def validFdChoices : Array FdChoice := #[
  .pipeInR, .pipeInW, .pipeOutW, .pipeErrW,
  .sameFileA, .sameFileB, .dupPipeInR,
  .slot0, .slot1, .slot2
]

private def genValidSymRef (rng : Rng) : SymFdRef × Rng :=
  let (ch, r1) := rng.choose validFdChoices .pipeInR
  let (useH, r2) := r1.nextBool
  let (clo, r3) := r2.nextBool
  ({ choice := ch, useHandle := useH, cloexec := clo }, r3)

private def genValidStdio (rng : Rng) : SymStdio × StdinParentMode × Rng :=
  let (pick, r1) := rng.nextNat 10
  if pick < 3 then
    let (mp, r2) := r1.nextNat 5
    let mode := if mp == 0 then .cloexec else if mp == 1 then .closed else .normal
    (.inherit, mode, r2)
  else if pick < 5 then
    let perms : Array (FdChoice × FdChoice × FdChoice) := #[
      (.slot0, .slot1, .slot2), (.slot1, .slot0, .slot2), (.slot2, .slot1, .slot0),
      (.slot1, .slot2, .slot0), (.slot2, .slot0, .slot1), (.slot0, .slot0, .slot0),
      (.slot2, .slot0, .slot0), (.slot1, .slot1, .slot1), (.slot2, .slot2, .slot1)
    ]
    let ((a, b, c), r2) := r1.choose perms (.slot1, .slot0, .slot2)
    let (h0, r3) := r2.nextBool
    let (h1, r4) := r3.nextBool
    let (h2, r5) := r4.nextBool
    (.redirect (symRef a h0 false) (symRef b h1 false) (symRef c h2 false), .normal, r5)
  else
    let (a, r2) := genValidSymRef r1
    let (b, r3) := genValidSymRef r2
    let (c, r4) := genValidSymRef r3
    (.redirect a b c, .normal, r4)

private def genEnvPair (rng : Rng) : Array ByteArray × Array (String × String) × Rng := Id.run do
  let keys := #["ALPHA", "BETA", "GAMMA", "K", "KEY", "EMPTY"]
  let vals := #["", "1", "a=b", "hello world", "λ-utf8", "x:y"]
  let (nRaw, r1) := rng.nextNat 5
  let mut r := r1
  let mut rawEnv : Array ByteArray := #[]
  for _ in [:nRaw] do
    let (kind, r') := r.nextNat 6
    r := r'
    if kind == 0 then
      rawEnv := rawEnv.push nonUtf8RawEntry
    else if kind == 1 then
      rawEnv := rawEnv.push (rawBytes "BARE_KEY")
    else
      let (k, r2) := r.choose keys "ALPHA"
      let (v, r3) := r2.choose vals "1"
      r := r3
      rawEnv := rawEnv.push (rawBytes s!"{k}={v}")
  let (nEnv, r4) := r.nextNat 5
  r := r4
  let mut env : Array (String × String) := #[]
  for _ in [:nEnv] do
    let (k, r2) := r.choose keys "ALPHA"
    let (v, r3) := r2.choose vals "1"
    r := r3
    env := env.push (k, v)
  return (rawEnv, env, r)

private def genToken (rng : Rng) : String × Rng :=
  let toks := #["alpha", "a b c", "x=y", "'quoted'", "λ-ok", "42"]
  let (base, r1) := rng.choose toks "alpha"
  let (n, r2) := r1.nextNat 1000
  (s!"{base}-{n}", r2)

private def genAction (rng : Rng) : FuzzAction × Rng :=
  let (pgBool, r1) := rng.nextBool
  let pg := if pgBool then ProcessGroupPolicy.newGroup else ProcessGroupPolicy.inherit
  let (spBool, r2) := r1.nextBool
  let sp := if spBool then SigpipePolicy.resetDefault else SigpipePolicy.inherit
  let (sigSetup, r3) := genSigSetup r2
  let (rawEnv, env, r4) := genEnvPair r3
  let (extraFds, r5) := r4.chance 4 5
  let (cat, r6) := r5.nextNat 100
  if cat < 46 then
    -- Full randomized live ChildSpec inspected against Model.spawnAllowed via /bin/sleep
    let (stdio, sMode, r7) := genValidStdio r6
    let (cwd, r8) := r7.choose #[CwdChoice.none, .subDir, .symDir, .dotRel, .emptyDir] .none
    let (a0, r9) := r8.choose #["sleep", "", "arg 0", "k=v", "λ-prog", "/custom/bin"] "sleep"
    let (extraZeros, r10) := r9.nextNat 3
    let argv := #[a0, "10"] ++ Array.replicate extraZeros "0"
    let (useRel, r11) := r10.chance 1 8
    let target := if useRel && (cwd == .subDir || cwd == .symDir) then TargetChoice.relSleep else .sleep
    ({ target, argv, cwd, env, rawEnv, stdio, stdinMode := sMode,
       processGroup := pg, sigpipe := sp, sigSetup, extraParentFds := extraFds }, r11)
  else if cat < 56 then
    -- Randomized live pipe I/O + /proc inspection via /bin/cat
    let (tok, r7) := genToken r6
    let (h0, r8) := r7.nextBool
    let (h1, r9) := r8.nextBool
    let (h2, r10) := r9.nextBool
    let (c0, r11) := r10.nextBool
    let (c1, r12) := r11.nextBool
    let (c2, r13) := r12.nextBool
    let (cwd, r14) := r13.choose #[CwdChoice.none, .subDir, .symDir] .none
    let stdio := SymStdio.redirect (symRef .pipeInR h0 c0) (symRef .pipeOutW h1 c1) (symRef .pipeErrW h2 c2)
    ({ target := .catIo tok, argv := #["cat"], cwd, env, rawEnv, stdio,
       processGroup := pg, sigpipe := sp, sigSetup, extraParentFds := extraFds }, r14)
  else if cat < 64 then
    -- Randomized stdout/stderr/stdin pipe separation + special-char argv via /bin/sh
    let (tOut, r7) := genToken r6
    let (tErr, r8) := genToken r7
    let (tIn, r9) := genToken r8
    let (h0, r10) := r9.nextBool
    let (h1, r11) := r10.nextBool
    let (h2, r12) := r11.nextBool
    let stdio := SymStdio.redirect (symRef .pipeInR h0 true) (symRef .pipeOutW h1 false) (symRef .pipeErrW h2 true)
    ({ target := .shIo tOut tErr tIn, argv := mkShArgv tOut tErr, env, rawEnv, stdio,
       processGroup := pg, sigpipe := sp, extraParentFds := extraFds }, r12)
  else if cat < 70 then
    let (isT, r7) := r6.nextBool
    let target := if isT then TargetChoice.binTrue else .binFalse
    ({ target, argv := #[if isT then "true" else "false"], env, rawEnv,
       processGroup := pg, sigpipe := sp, sigSetup, extraParentFds := extraFds }, r7)
  else if cat < 82 then
    -- Randomized invalid ChildSpec variants combined with random valid fields
    let (kind, r7) := r6.nextNat 9
    let base : FuzzAction := {
      target := .sleep, argv := #["sleep", "10"], env, rawEnv,
      processGroup := pg, sigpipe := sp, extraParentFds := extraFds
    }
    let act := match kind with
      | 0 => { base with target := .emptyPath }
      | 1 => { base with target := .pathWithNul }
      | 2 => { base with argv := #[] }
      | 3 => { base with argv := #["sleep", "bad\x00arg"] }
      | 4 => { base with cwd := .withNul }
      | 5 => { base with env := env.push ("", "v") }
      | 6 => { base with env := env.push ("BAD=KEY", "v") }
      | 7 => { base with rawEnv := rawEnv.push (ByteArray.mk #[0x4B, 0x3D, 0x00]) }
      | _ => { base with stdio := .redirect (symRef (.negRaw (-1))) (symRef .slot1) (symRef .slot2) }
    (act, r7)
  else if cat < 90 then
    -- Closed managed handle / verified-closed raw fd, optionally combined with failing chdir
    let (isHandle, r7) := r6.nextBool
    let (slot, r8) := r7.nextNat 3
    let (badCwd, r9) := r8.chance 1 3
    let badRef := symRef (if isHandle then .closedHandle else .closedRaw)
    let stdio := match slot with
      | 0 => SymStdio.redirect badRef (symRef .slot1) (symRef .slot2)
      | 1 => SymStdio.redirect (symRef .slot0) badRef (symRef .slot2)
      | _ => SymStdio.redirect (symRef .slot0) (symRef .slot1) badRef
    let cwd := if badCwd then CwdChoice.missing else .none
    ({ target := .sleep, argv := #["sleep", "10"], cwd, env, rawEnv, stdio,
       processGroup := pg, sigpipe := sp, extraParentFds := extraFds }, r9)
  else
    -- chdir or execve failure variants (including SIGCHLD = SIG_IGN / SA_NOCLDWAIT auto-reap)
    let (kind, r7) := r6.nextNat 7
    let (stdio, _, r8) := genValidStdio r7
    let (cm, r9) := r8.nextNat 6
    let chldMode := match cm with
      | 0 => SigchldMode.ignore
      | 1 => .noCldWait
      | _ => sigSetup.chldMode
    let failSig := { sigSetup with chldMode }
    let base : FuzzAction := {
      target := .sleep, argv := #["sleep", "10"], env, rawEnv, stdio,
      processGroup := pg, sigpipe := sp, sigSetup := failSig, extraParentFds := extraFds
    }
    let act := match kind with
      | 0 => { base with cwd := .missing }
      | 1 => { base with cwd := .emptyStr }
      | 2 => { base with cwd := .fileNotDir }
      | 3 => { base with target := .missingPath }
      | 4 => { base with target := .nonExecFile }
      | 5 => { base with target := .badExecFile }
      | _ => { base with target := .dirPath }
    (act, r9)

private def requiredBuckets (isRoot : Bool) : Array CoverageBucket :=
  let base : Array CoverageBucket := #[
    bucket "spawn" "ok.sleep.inherit_stdio",
    bucket "spawn" "ok.sleep.inherit_cloexec_stdin",
    bucket "spawn" "ok.sleep.inherit_closed_stdin",
    bucket "spawn" "ok.sleep.redirect_raw",
    bucket "spawn" "ok.sleep.redirect_handle",
    bucket "spawn" "ok.sleep.redirect_perm",
    bucket "spawn" "ok.sleep.redirect_dup",
    bucket "spawn" "ok.sleep.redirect_same_inode",
    bucket "spawn" "ok.sleep.pgid_inherit",
    bucket "spawn" "ok.sleep.pgid_new_group",
    bucket "spawn" "ok.sleep.sigpipe_reset",
    bucket "spawn" "ok.sleep.sigpipe_inherit",
    bucket "spawn" "ok.sleep.other_sig_preserved",
    bucket "spawn" "ok.sleep.cwd_set",
    bucket "spawn" "ok.sleep.env_override",
    bucket "spawn" "ok.rel_path_in_cwd",
    bucket "spawn" "ok.cat.pipe_io",
    bucket "spawn" "ok.sh.stdio_io",
    bucket "spawn" "ok.true",
    bucket "spawn" "ok.false",
    bucket "spawn" "err.invalidInput.path",
    bucket "spawn" "err.invalidInput.argv",
    bucket "spawn" "err.invalidInput.cwd",
    bucket "spawn" "err.invalidInput.env",
    bucket "spawn" "err.invalidInput.rawEnv",
    bucket "spawn" "err.invalidInput.stdio",
    bucket "spawn" "err.stdioMissing.closedHandle",
    bucket "spawn" "err.stdioMissing.closedRaw",
    bucket "spawn" "err.stdioMissing_and_chdir",
    bucket "spawn" "err.childFailed.chdir.ENOENT",
    bucket "spawn" "err.childFailed.chdir.ENOTDIR",
    bucket "spawn" "err.childFailed.execve.ENOENT",
    bucket "spawn" "err.childFailed.execve.ENOEXEC",
    bucket "spawn" "err.childFailed.sigchld_ign",
    bucket "spawn" "err.childFailed.sa_nocldwait"
  ]
  if isRoot then base else base.push (bucket "spawn" "err.childFailed.execve.EACCES")

private def actionCandidates (a : FuzzAction) : List FuzzAction := Id.run do
  let mut out : Array FuzzAction := #[]
  let push (cand : FuzzAction) (arr : Array FuzzAction) : Array FuzzAction :=
    if cand == a then arr else arr.push cand
  if a.extraParentFds then
    out := push { a with extraParentFds := false } out
  if a.processGroup != .inherit then
    out := push { a with processGroup := .inherit } out
  if a.sigpipe != .resetDefault then
    out := push { a with sigpipe := .resetDefault } out
  if a.sigSetup != {} then
    out := push { a with sigSetup := {} } out
    if a.sigSetup.pipeIgn then out := push { a with sigSetup := { a.sigSetup with pipeIgn := false } } out
    if a.sigSetup.pipeBlk then out := push { a with sigSetup := { a.sigSetup with pipeBlk := false } } out
    if a.sigSetup.usr1Ign then out := push { a with sigSetup := { a.sigSetup with usr1Ign := false } } out
    if a.sigSetup.usr1Blk then out := push { a with sigSetup := { a.sigSetup with usr1Blk := false } } out
    if a.sigSetup.chldMode != .saved then
      out := push { a with sigSetup := { a.sigSetup with chldMode := .saved } } out
  if a.stdinMode != .normal then
    out := push { a with stdinMode := .normal } out
  if a.stdio != .inherit then
    out := push { a with stdio := .inherit } out
  if a.cwd != .none then
    out := push { a with cwd := .none } out
  if !a.env.isEmpty then
    out := push { a with env := #[] } out
    if a.env.size > 1 then
      out := push { a with env := a.env.pop } out
  if !a.rawEnv.isEmpty then
    out := push { a with rawEnv := #[] } out
    if a.rawEnv.size > 1 then
      out := push { a with rawEnv := a.rawEnv.pop } out
  let minArgv := match a.target with
    | .sleep | .relSleep => 2
    | .shIo _ _ _ => 6
    | _ => 1
  if a.argv.size > minArgv then
    out := push { a with argv := a.argv.pop } out
  return out.toList

private def shrinkReplayTrace (fails : Array FuzzAction → IO Bool)
    (trace : Array FuzzAction) : IO (Array FuzzAction) := do
  unless ← fails trace do
    return trace
  let sub ← shrinkTrace fails trace
  shrinkElements actionCandidates fails sub

private def replayFirstFailureTag (sc : ScratchEnv) (trace : Array FuzzAction) :
    IO (Option String) := do
  for act in trace do
    let (_, _, err?) ← execAction sc act false
    if let some f := err? then
      return some f.tag
  return none

private def runSteps (seedVal : UInt64) (totalSteps : Nat) (smokeMode : Bool) : IO Unit := do
  let t0 ← IO.monoMsNow
  let fdsBefore ← unwrapSys "initial listFds" (listFdsRaw 0)
  let sc ← initScratch seedVal
  try
    let mut rng := Rng.seed seedVal
    let mut cov := CoverageTracker.empty
    let mut executed : Nat := 0
    let mut trace : Array FuzzAction := #[]
    let runWarmup := smokeMode || totalSteps ≥ smokeCorpus.size
    if runWarmup then
      for act in smokeCorpus do
        trace := trace.push act
        let (res, stdinState, err?) ← execAction sc act true
        cov := recordBuckets cov act stdinState res
        executed := executed + 1
        if let some f := err? then
          let shrunk ← shrinkReplayTrace
            (fun cand => return (← replayFirstFailureTag sc cand) == some f.tag) trace
          throw (IO.userError
            s!"POSTFORK_MODEL_VIOLATION seed={seedVal} step={executed} tag={f.tag} detail={f.detail} shrunk={repr shrunk}")
    let randCount :=
      if smokeMode then min totalSteps 60
      else if runWarmup then totalSteps - smokeCorpus.size
      else totalSteps
    trace := #[]
    for _ in [:randCount] do
      let (act, r') := genAction rng
      rng := r'
      trace := trace.push act
      if trace.size > 32 then
        trace := trace.extract (trace.size - 32) trace.size
      let (res, stdinState, err?) ← execAction sc act true
      cov := recordBuckets cov act stdinState res
      executed := executed + 1
      if let some f := err? then
        let shrunk ← shrinkReplayTrace
          (fun cand => return (← replayFirstFailureTag sc cand) == some f.tag) trace
        throw (IO.userError
          s!"POSTFORK_MODEL_VIOLATION seed={seedVal} step={executed} tag={f.tag} detail={f.detail} shrunk={repr shrunk}")

    assertNoUnreaped "suite_end"
    let fdsAfter ← unwrapSys "final listFds" (listFdsRaw 0)
    if fdsAfter != fdsBefore then
      throw (IO.userError
        s!"POSTFORK_FD_LEAK before={fdsBefore.size} after={fdsAfter.size} diff_before={repr fdsBefore} diff_after={repr fdsAfter}")

    let req := requiredBuckets sc.isRoot
    recordSuiteSteps executed
    if runWarmup then
      assertCoverage "postfork" cov req
    else
      let missing := checkCoverage cov req
      recordSuiteBuckets (req.size - missing.size) req.size
    let elapsedMs := max 1 ((← IO.monoMsNow) - t0)
    IO.println (cov.formatReport "postfork")
    IO.println s!"FUZZ_SUMMARY suite=postfork steps={executed} seed={seedVal} elapsed_ms={elapsedMs}"
  finally
    cleanupScratch sc

private def runSelfTestShrink (seedVal : UInt64) : IO Unit := do
  let sc ← initScratch (seedVal ^^^ 0x9e3779b97f4a7c15)
  try
    let mut rng := Rng.seed (seedVal ^^^ 0x517cc1b727220a95)
    let mut trace1 : Array FuzzAction := Array.mkEmpty 12
    for _ in [:12] do
      let (a, r') := genAction rng
      rng := r'
      trace1 := trace1.push (if a.target == .emptyPath then { a with target := .binTrue } else a)
    let (badIdx, r1) := rng.nextNat trace1.size
    trace1 := trace1.set! badIdx { target := .emptyPath, argv := #["x"] }
    let shrunk1 ← match ← verifyShrinker (fun xs => return xs.any (·.target == .emptyPath)) trace1 1 with
      | .ok s => pure s
      | .error msg => throw (IO.userError s!"POSTFORK_SHRINK_SINGLE_FAILED: {msg}")

    let markA : FuzzAction := { target := .binTrue, argv := #["markA"] }
    let markB : FuzzAction := { target := .binFalse, argv := #["markB"] }
    let mut rng2 := r1
    let mut trace2 : Array FuzzAction := Array.mkEmpty 12
    for _ in [:12] do
      let (a, r') := genAction rng2
      rng2 := r'
      trace2 := trace2.push (if a == markA || a == markB then { target := .binTrue, argv := #["true"] } else a)
    let (idxA, rA) := rng2.nextNat 6
    let (idxBOff, _) := rA.nextNat 6
    trace2 := (trace2.set! idxA markA).set! (6 + idxBOff) markB
    let isPair (xs : Array FuzzAction) : IO Bool := do
      let mut sawA := false
      for x in xs do
        if x == markA then sawA := true
        else if x == markB && sawA then return true
      return false
    let shrunk2 ← match ← verifyShrinker isPair trace2 2 with
      | .ok s => pure s
      | .error msg => throw (IO.userError s!"POSTFORK_SHRINK_PAIR_FAILED: {msg}")

    -- Non-reproducing trace must exit immediately without modifying trace.
    let noRepro := #[markA, markB]
    let unchanged ← shrinkReplayTrace (fun _ => pure false) noRepro
    unless unchanged == noRepro do
      throw (IO.userError s!"POSTFORK_SHRINK_NOREPRO_FAILED: got {repr unchanged}")

    -- Real-OS injected failure with payload shrinking and clean reaping.
    let okAct : FuzzAction := { target := .binTrue, argv := #["true"] }
    let failAct : FuzzAction := {
      target := .missingPath
      argv := #["missing", "d1", "d2"]
      env := #[("K1", "V1"), ("K2", "V2")]
      rawEnv := #[rawBytes "R=1"]
      processGroup := .newGroup
      sigpipe := .inherit
      sigSetup := { pipeIgn := true, usr1Blk := true }
      extraParentFds := true
    }
    let realTrace := #[okAct, okAct, failAct, okAct]
    let evalInjected (cand : Array FuzzAction) : IO Bool := do
      let mut hit := false
      for act in cand do
        let (res, _, err?) ← execAction sc act false
        if let some f := err? then
          throw (IO.userError s!"POSTFORK_SHRINK_REAL_MODEL_FAILED: {f.detail}")
        if let .error e := res then
          if e.kind == .childFailed && e.childFailure.map (·.stage) == some .execve then
            hit := true
      return hit
    let shrunkReal ← shrinkReplayTrace evalInjected realTrace
    let expectedMin : FuzzAction := {
      target := .missingPath
      argv := #["missing"]
      env := #[]
      rawEnv := #[]
      processGroup := .inherit
      sigpipe := .resetDefault
      sigSetup := {}
      extraParentFds := false
    }
    unless shrunkReal == #[expectedMin] do
      throw (IO.userError s!"POSTFORK_SHRINK_REAL_FAILED: got {repr shrunkReal}")
    assertNoUnreaped "selfTestShrink"
    IO.println s!"SELF_TEST_SHRINK suite=postfork shrunk1={shrunk1.size} shrunk2={shrunk2.size} real_payload={shrunkReal.size}"
  finally
    cleanupScratch sc

/-- Differential fuzz suite for `LeanSwe.PostFork.spawn`. -/
def suite : FuzzSuite := {
  name := "postfork"
  description := "Real-OS differential fuzzer for LeanSwe.PostFork.spawn against PostFork.Model"
  runSmoke := fun cfg => runSteps cfg.seed cfg.steps true
  runFuzz := fun cfg => runSteps cfg.seed cfg.steps false
  selfTestShrink := runSelfTestShrink
}

end Fuzz.PostFork
