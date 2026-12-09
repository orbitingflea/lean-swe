import Fuzz.Common.Rng
import Fuzz.Common.SigPump
import Fuzz.Common.Suite
import LeanSwe.Io.Clock.Interface
import LeanSwe.Io.EnvVars.Interface
import LeanSwe.Io.Fs.Interface
import LeanSwe.Io.Process.Interface
import LeanSweProofs.Io.Clock.Model
import LeanSweProofs.Io.Fs.Model
import LeanSweProofs.Io.Process.Model
import LeanSweProofs.Io.Stdio.Model

namespace Fuzz.Process

open Fuzz.Common LeanSwe.Io.Process LeanSweProofs LeanSweProofs.World LeanSweProofs.Io
open LeanSweProofs.Io.Process.Model

@[extern "leanswe_fuzz_fs_get_creds"]
private opaque rawGetCreds : IO (UInt32 × UInt32 × Array UInt32)

@[extern "leanswe_fuzz_fs_lstat_meta"]
private opaque rawLstatMeta (path : @& ByteArray) : IO (Option (UInt32 × UInt32 × UInt32))

@[extern "leanswe_fuzz_fs_mkfifo"]
private opaque rawMkfifo (path : @& ByteArray) (mode : UInt32) : IO Bool

@[extern "leanswe_fuzz_fs_chdir"]
private opaque rawChdir (path : @& ByteArray) : IO Bool

@[extern "leanswe_fuzz_fs_open_fifo"]
private opaque rawOpenFifo (path : @& ByteArray) (rdwr : Bool) : IO UInt32

@[extern "leanswe_fuzz_fs_read_eof"]
private opaque rawReadEof (fd : UInt32) : IO Bool

@[extern "leanswe_fuzz_fs_close_fd"]
private opaque rawCloseFd (fd : UInt32) : IO Unit

@[extern "leanswe_fuzz_process_get_rlim_stack"]
private opaque rawGetRlimStack : IO (Option UInt64 × Option UInt64)

@[extern "leanswe_fuzz_process_set_rlim_stack_soft"]
private opaque rawSetRlimStackSoft (soft : @& Option UInt64) : IO Bool

@[extern "leanswe_fuzz_process_set_rlim_core_zero"]
private opaque rawSetRlimCoreZero : IO Bool

@[extern "leanswe_fuzz_process_get_ids"]
private opaque rawGetIds : IO (UInt64 × UInt64)

@[extern "leanswe_fuzz_process_child_state"]
private opaque rawChildState (pid : UInt64) : IO UInt8

@[extern "leanswe_fuzz_process_fifo_no_writer"]
private opaque rawFifoNoWriter (fd : UInt32) : IO Bool

@[extern "leanswe_fuzz_exec_env"]
private opaque rawExecEnv (exe seed idx : @& String) (envp : @& Array ByteArray) : IO UInt32

@[extern "leanswe_fuzz_process_set_sig"]
private opaque rawSetSig (sigKind disp blocked pending : UInt32) : IO Unit

@[extern "leanswe_fuzz_process_get_sig"]
private opaque rawGetSig (sigKind : UInt32) : IO (Prod UInt32 UInt32)

@[extern "leanswe_fuzz_process_start_epipe_trap"]
private opaque rawStartEpipeTrap : IO Unit

@[extern "leanswe_fuzz_process_stop_epipe_trap"]
private opaque rawStopEpipeTrap : IO UInt32

private abbrev Gen := StateM Rng
private abbrev Env := World × ExecMeta

private def u64Max : UInt64 := 0xffffffffffffffff

private def b (s : String) : ByteArray := s.toUTF8
private def joinPath (dir name : ByteArray) : ByteArray := dir.push 0x2f ++ name
private def repByte (byte : UInt8) (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n byte)
private def repPat (pat : ByteArray) (n : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn fun (i : Fin n) => pat.get! (i.val % pat.size))

private def hasPfx (bs pfx : ByteArray) : Bool :=
  bs.size >= pfx.size && bs.extract 0 pfx.size == pfx

private def hasShebangWs (bs : ByteArray) : Bool :=
  bs.data.any fun c => c == 0x20 || c == 0x09 || c == 0x0a || c == 0x0d

private def mkElfWithInterp (emLo emHi : UInt8) (pOff pFilesz : UInt64) (tail : ByteArray) :
    ByteArray :=
  let putU64 (buf : Array UInt8) (off : Nat) (v : UInt64) : Array UInt8 := Id.run do
    let mut out := buf
    for i in [:8] do
      out := out.set! (off + i) (v >>> (i * 8).toUInt64).toUInt8
    return out
  let hdr := Array.replicate 120 (0 : UInt8)
    |>.set! 0 0x7f |>.set! 1 0x45 |>.set! 2 0x4c |>.set! 3 0x46
    |>.set! 4 0x02 |>.set! 5 0x01 |>.set! 6 0x01
    |>.set! 16 2 |>.set! 18 emLo |>.set! 19 emHi |>.set! 20 1
    |>.set! 32 64 |>.set! 52 64 |>.set! 54 56 |>.set! 56 1
    |>.set! 64 3
  ByteArray.mk (putU64 (putU64 hdr 72 pOff) 96 pFilesz) ++ tail

private def assertTrue (tag : String) (ok : Bool) : IO Unit := do
  if !ok then throw (IO.userError s!"process fuzz failed ({tag})")

private def waitUntil (check : IO Bool) : IO Bool := do
  for _ in [:500] do
    if ← check then return true
    IO.sleep 10
  return false

private def waitFifoEof (fd : UInt32) : IO Bool :=
  waitUntil (rawReadEof fd)

private def waitFifoNoWriter (fd : UInt32) : IO Bool :=
  waitUntil (rawFifoNoWriter fd)

private def fsOk {α : Type} (tag : String) (act : IO (Except LeanSwe.Io.Fs.FsError α)) : IO α := do
  match ← act with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"process fuzz fs error ({tag}): {repr e}")

private def checkValid (tag : String) (env : Env) : IO Unit := do
  assertTrue s!"{tag}: world invalid" env.1.isValid
  assertTrue s!"{tag}: meta invalid" (env.2.isValid env.1)

private def setNode (env : Env) (p : AbsPath) (node : Node) (owner : UInt32 × UInt32) : Env :=
  let w := env.1
  let em := env.2
  ({ w with fs := { w.fs with nodes := w.fs.nodes.insert p node } },
   { em with fs := { em.fs with owners := em.fs.owners.insert p owner } })

private def ensurePureDirs (env : Env) (p : AbsPath) (mode : UInt32 := 0o755)
    (owner : UInt32 × UInt32 := (0, 0)) : Env := Id.run do
  let mut curEnv := env
  let mut pref : List ByteArray := []
  for seg in p.segments do
    pref := pref ++ [seg]
    let cur : AbsPath := ⟨pref⟩
    if !curEnv.1.fs.nodes.contains cur then
      curEnv := setNode curEnv cur (.dir mode) owner
  return curEnv

private def requireLstatMeta (tag : String) (path : ByteArray) : IO (UInt32 × UInt32 × UInt32) := do
  match ← rawLstatMeta path with
  | some md => pure md
  | none => throw (IO.userError s!"cannot lstat ({tag})")

private def requireCanonical (tag : String) (path : ByteArray) : IO AbsPath := do
  match Fs.Model.parseCanonical? path with
  | some p => pure p
  | none => throw (IO.userError s!"path not canonical ({tag})")

private def recordDirChain (env : Env) (p : AbsPath) : IO Env := do
  let (rm, rUid, rGid) ← requireLstatMeta "/" (b "/")
  let mut curEnv := setNode env .root (.dir rm) (rUid, rGid)
  let mut pref : List ByteArray := []
  for seg in p.segments do
    pref := pref ++ [seg]
    let cur : AbsPath := ⟨pref⟩
    let (pm, pUid, pGid) ← requireLstatMeta "dir ancestor" (Fs.Model.renderAbsPath cur)
    curEnv := setNode curEnv cur (.dir pm) (pUid, pGid)
  return curEnv

private def recordPathWithSymlinks (env : Env) (raw : ByteArray) : IO (Env × AbsPath) := do
  let startAbs ← requireCanonical "symlink walk" raw
  let (rm, rUid, rGid) ← requireLstatMeta "/" (b "/")
  let env0 := setNode env .root (.dir rm) (rUid, rGid)
  go 40 .root startAbs.segments env0
where
  go (fuel : Nat) (cur : AbsPath) (segs : List ByteArray) (curEnv : Env) : IO (Env × AbsPath) := do
    match segs with
    | [] => pure (curEnv, cur)
    | seg :: rest =>
      if seg == ⟨#[0x2e]⟩ then
        go fuel cur rest curEnv
      else if seg == ⟨#[0x2e, 0x2e]⟩ then
        go fuel (cur.parent?.getD .root) rest curEnv
      else
        if seg.isEmpty || seg.size > 255 || seg.data.contains 0 then
          throw (IO.userError "invalid path segment during symlink walk")
        let child : AbsPath := ⟨cur.segments ++ [seg]⟩
        let childBytes := Fs.Model.renderAbsPath child
        let entry ← fsOk "lstat symlink walk" (LeanSwe.Io.Fs.lstat childBytes)
        let (md, uid, gid) ← requireLstatMeta "symlink walk" childBytes
        match entry with
        | .dir _ =>
          go fuel child rest (setNode curEnv child (.dir md) (uid, gid))
        | .symlink _ =>
          match fuel with
          | 0 => throw (IO.userError "symlink loop resolving path")
          | fuel' + 1 =>
            let target ← fsOk "readLink symlink walk" (LeanSwe.Io.Fs.readLink childBytes)
            if target.isEmpty || target.data.contains 0 then
              throw (IO.userError "invalid symlink target during walk")
            let env' := setNode curEnv child (.symlink target) (uid, gid)
            let (isAbs, tSegs, _) := Fs.Model.parseTarget target
            go fuel' (if isAbs then .root else cur) (tSegs ++ rest) env'
        | _ =>
          throw (IO.userError "non-directory component during symlink walk")
  termination_by (fuel, segs.length)

private def trackMkdir (tag : String) (env : Env) (path : ByteArray) : IO Env := do
  let p ← requireCanonical tag path
  fsOk tag <| LeanSwe.Io.Fs.mkdir path
  let (md, uid, gid) ← requireLstatMeta tag path
  let env' := setNode env p (.dir md) (uid, gid)
  checkValid tag env'
  pure env'

private def trackWriteFile (tag : String) (env : Env) (path data : ByteArray) : IO Env := do
  let p ← requireCanonical tag path
  fsOk tag <| LeanSwe.Io.Fs.writeFile path data
  let (md, uid, gid) ← requireLstatMeta tag path
  let env' := setNode env p (.file data md) (uid, gid)
  checkValid tag env'
  pure env'

private def trackSymlink (tag : String) (env : Env) (target linkPath : ByteArray) : IO Env := do
  let p ← requireCanonical tag linkPath
  fsOk tag <| LeanSwe.Io.Fs.symlink target linkPath
  let (_, uid, gid) ← requireLstatMeta tag linkPath
  let env' := setNode env p (.symlink target) (uid, gid)
  checkValid tag env'
  pure env'

private def trackChmod (tag : String) (env : Env) (path : ByteArray) (mode : UInt32) : IO Env := do
  let p ← requireCanonical tag path
  let node ← match env.1.fs.nodes.get? p with
    | some (.symlink _) => throw (IO.userError s!"trackChmod rejects symlink ({tag})")
    | some n => pure n
    | none => throw (IO.userError s!"trackChmod missing node ({tag})")
  fsOk tag <| LeanSwe.Io.Fs.chmod path mode
  let (md, uid, gid) ← requireLstatMeta tag path
  let node' := match node with
    | .dir _ => .dir md
    | .file data _ => .file data md
    | .symlink t => .symlink t
  let env' := setNode env p node' (uid, gid)
  checkValid tag env'
  pure env'

private def trackUnlink (tag : String) (env : Env) (path : ByteArray) : IO Env := do
  let some (w', fsMeta') := Fs.Model.step env.1 env.2.fs (.unlink path) .unit
    | throw (IO.userError s!"trackUnlink model mismatch ({tag})")
  fsOk tag <| LeanSwe.Io.Fs.unlink path
  let env' : Env := (w', { env.2 with fs := fsMeta' })
  checkValid tag env'
  pure env'

private def trackMkfifo (tag : String) (env : Env) (path : ByteArray) (mode : UInt32) : IO Env := do
  let p ← requireCanonical tag path
  let want := mode &&& 0o777
  assertTrue s!"mkfifo ({tag})" (← rawMkfifo path want)
  fsOk tag <| LeanSwe.Io.Fs.chmod path want
  let (actual, uid, gid) ← requireLstatMeta tag path
  assertTrue s!"mkfifo mode ({tag})" (actual == want)
  let em := env.2
  let env' : Env := (env.1, {
    em with
    fs := {
      em.fs with
      others := em.fs.others.insert p actual
      owners := em.fs.owners.insert p (uid, gid)
    }
  })
  checkValid tag env'
  pure env'

private def trackRmdir (tag : String) (env : Env) (path : ByteArray) : IO Env := do
  let some (w', fsMeta') := Fs.Model.step env.1 env.2.fs (.rmdir path) .unit
    | throw (IO.userError s!"trackRmdir model mismatch ({tag})")
  fsOk tag <| LeanSwe.Io.Fs.rmdir path
  let env' : Env := (w', { env.2 with fs := fsMeta' })
  checkValid tag env'
  pure env'

private def trackChdir (tag : String) (env : Env) (path : ByteArray) : IO Env := do
  let p ← requireCanonical tag path
  let some proc := env.1.procs.selfProc?
    | throw (IO.userError s!"trackChdir missing selfProc ({tag})")
  assertTrue s!"chdir ({tag})" (← rawChdir path)
  let w' : World := {
    env.1 with
    procs := { env.1.procs with table := env.1.procs.table.insert env.1.procs.self { proc with cwd := p } }
  }
  let env' : Env := (w', { env.2 with fs := { env.2.fs with deadCwds := env.2.fs.deadCwds.erase env.1.procs.self } })
  checkValid tag env'
  pure env'

private def renderEnvEntries (es : Array EnvEntry) : ByteArray :=
  es.foldl (init := ByteArray.empty) fun acc e =>
    (acc ++ e.key).push 0x3d ++ e.value |>.push 0

private def renderNullArgs (xs : Array ByteArray) : ByteArray :=
  xs.foldl (init := ByteArray.empty) fun acc a => (acc ++ a).push 0

private def allByte (bs : ByteArray) (v : UInt8) : Bool := Id.run do
  for i in [:bs.size] do
    if bs.get! i != v then return false
  return true

private def checkDualPattern (bs : ByteArray) (wantLen shift : Nat) : Bool := Id.run do
  if bs.size != wantLen then return false
  let mut cur := shift % 251
  for i in [:wantLen] do
    if bs.get! i != cur.toUInt8 then return false
    cur := cur + 1
    if cur == 251 then cur := 0
  return true

private def parseHexU64? (s : String) : Option UInt64 :=
  let trimmed := s.trimAscii.toString
  if trimmed.isEmpty then none
  else trimmed.toList.foldlM (init := 0) (fun acc c => do
    let d ←
      if '0' <= c && c <= '9' then some (c.toNat - '0'.toNat)
      else if 'a' <= c && c <= 'f' then some (10 + c.toNat - 'a'.toNat)
      else if 'A' <= c && c <= 'F' then some (10 + c.toNat - 'A'.toNat)
      else none
    if acc * 16 + d < UInt64.size then some (acc * 16 + d) else none)
    |>.map Nat.toUInt64

private def parseDecNat? (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.toList.foldlM (init := 0) fun acc c =>
    if '0' <= c && c <= '9' then some (acc * 10 + (c.toNat - '0'.toNat))
    else none

private def readProcStatusHex (path field : String) : IO UInt64 := do
  let raw ← IO.FS.readFile path
  let pfx := s!"{field}:"
  for line in raw.splitOn "\n" do
    if line.startsWith pfx then
      let rest := (line.drop pfx.length).toString
      match parseHexU64? rest with
      | some v => return v
      | none => throw (IO.userError s!"malformed {field} line: {line}")
  throw (IO.userError s!"missing {field} in {path}")

private def readCapEff : IO UInt64 :=
  readProcStatusHex "/proc/self/status" "CapEff"

private def readThreadSigBlk : IO UInt64 :=
  readProcStatusHex "/proc/thread-self/status" "SigBlk"

private def readU64LE (bs : ByteArray) (off : Nat) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for k in [:8] do
    v := v ||| ((bs.get! (off + k)).toUInt64 <<< (k * 8).toUInt64)
  return v

private def readPageSize : IO Nat := do
  let raw ← IO.FS.readBinFile "/proc/self/auxv"
  let mut i := 0
  while i + 16 <= raw.size do
    let aType := readU64LE raw i
    let aVal := readU64LE raw (i + 8)
    if aType == 0 then break
    if aType == 6 then
      let ps := aVal.toNat
      if ps == 4096 || ps == 16384 || ps == 65536 then return ps
      throw (IO.userError s!"unsupported AT_PAGESZ: {ps}")
    i := i + 16
  throw (IO.userError "missing AT_PAGESZ in /proc/self/auxv")

private def makeTempDir (env : Env) (realTmpAbs : AbsPath) (seed : UInt64) :
    IO (Env × ByteArray) := do
  let pid ← IO.Process.getPID
  for attempt in [:128] do
    let nameStr := s!"leanswe-proc-{pid}-{seed}-{attempt}"
    let name := b nameStr
    let p := joinPath (b "/tmp") name
    let realAbs : AbsPath := ⟨realTmpAbs.segments ++ [name]⟩
    let realBytes := Fs.Model.renderAbsPath realAbs
    if !validateAbsPath realBytes || realBytes.size > 3838 then
      throw (IO.userError s!"resolved temp dir path invalid or too long (len={realBytes.size})")
    match ← LeanSwe.Io.Fs.mkdir p with
    | .ok () =>
      try
        let (md, uid, gid) ← requireLstatMeta "temp dir" realBytes
        let env' := setNode env realAbs (.dir md) (uid, gid)
        checkValid "makeTempDir" env'
        return (env', realBytes)
      catch e =>
        try discard <| LeanSwe.Io.Fs.rmdir p catch _ => pure ()
        throw e
    | .error .alreadyExists => continue
    | .error e => throw (IO.userError s!"mkdir /tmp/{nameStr} failed: {repr e}")
  throw (IO.userError "failed to allocate temp dir under /tmp")

private partial def rmtreeBestEffort (path : ByteArray) : IO Unit := do
  match ← LeanSwe.Io.Fs.lstat path with
  | .error _ => pure ()
  | .ok (.dir _) =>
    discard <| LeanSwe.Io.Fs.chmod path 0o700
    match ← LeanSwe.Io.Fs.listDir path with
    | .ok names =>
      for name in names do
        rmtreeBestEffort (joinPath path name)
    | .error _ => pure ()
    discard <| LeanSwe.Io.Fs.rmdir path
  | .ok _ =>
    discard <| LeanSwe.Io.Fs.unlink path

private def makeExactLenPath (base : ByteArray) (targetLen : Nat) : IO ByteArray := do
  if base.size < 2 || base.size + 2 > targetLen then
    throw (IO.userError s!"invalid makeExactLenPath args: base={base.size} target={targetLen}")
  let mut cur := base
  while cur.size < targetLen do
    let rem := targetLen - cur.size - 1
    let segLen := if rem > 200 then (if rem == 201 then 199 else 200) else rem
    cur := cur.push 0x2f ++ repByte 0x61 segLen
  return cur

private def observeSelfProcs (w : World) : IO World := do
  let (obsPid, obsPgid) ← rawGetIds
  let pid := obsPid.toNat
  let pgid := obsPgid.toNat
  let table :=
    if pid == w.procs.self then
      match w.procs.table.get? pid with
      | some p => w.procs.table.insert pid { p with pgid }
      | none => w.procs.table
    else
      w.procs.table
  pure { w with procs := { w.procs with self := pid, table } }

private def observeChildProc (w : World) (realChildPid : Pid) : IO World := do
  if realChildPid == 0 || realChildPid > 2147483647 then
    throw (IO.userError s!"invalid realChildPid for observation: {realChildPid}")
  let w1 ← observeSelfProcs w
  match ← rawChildState realChildPid.toUInt64 with
  | 0 => pure w1
  | 1 => pure { w1 with procs := { w1.procs with table := w1.procs.table.insert realChildPid {} } }
  | 2 =>
    pure {
      w1 with
      procs := { w1.procs with table := w1.procs.table.insert realChildPid { zombie := true } }
    }
  | s => throw (IO.userError s!"unexpected child state {s} for pid {realChildPid}")

private def runTimed (sp : RunSpec) : IO (Except ProcessError RunResult × Nat) := do
  let t0 ← LeanSwe.Io.Clock.nowMono
  let out ← run sp
  let t1 ← LeanSwe.Io.Clock.nowMono
  pure (out, t1 - t0)

private def runMaybeTimed (sp : RunSpec) : IO (Except ProcessError RunResult × Option Nat) := do
  if sp.timeoutMs.isSome then
    let (out, dt) ← runTimed sp
    pure (out, some dt)
  else
    pure (← run sp, none)

private def expectStep (tag : String) (oracle : ChildOracle) (env : Env) (spec : RunSpec)
    (out : Except ProcessError RunResult) (w' : World := env.1)
    (childPid : Pid := env.1.procs.nextFreshPid) (probeChild : Bool := false)
    (elapsedNs : Option Nat := none) : IO Unit := do
  let wObs ← if probeChild then observeChildProc w' childPid else observeSelfProcs w'
  if !step oracle env.1 env.2 spec out wObs childPid elapsedNs then
    let desc := match out with
      | .error e => s!".error {repr e}"
      | .ok r => s!".ok status={repr r.status} out={r.stdout.size} err={r.stderr.size}"
    throw (IO.userError s!"process model mismatch ({tag}): {desc}")

private def rejectOracle : ChildOracle :=
  fun _ => .exec fun _ _ => false

private def emptyOk : RunResult :=
  { status := .exited 0, stdout := ByteArray.empty, stderr := ByteArray.empty }

private def exitTwo : RunResult :=
  { status := .exited 2, stdout := ByteArray.empty, stderr := ByteArray.empty }

private def exitThree : RunResult :=
  { emptyOk with status := .exited 3 }

private def assertEmptyOk (tag : String) (out : Except ProcessError RunResult) : IO Unit := do
  match out with
  | .ok r =>
    if r != emptyOk then
      throw (IO.userError
        s!"process fuzz unexpected result ({tag}): status={repr r.status} out={r.stdout.size} err={r.stderr.size}")
  | .error e =>
    throw (IO.userError s!"process fuzz unexpected error ({tag}): {repr e}")

private def parseU64Bytes? (bs : ByteArray) : Option Nat := Id.run do
  if bs.isEmpty then return none
  let mut acc : Nat := 0
  for i in [:bs.size] do
    let c := bs.get! i
    if c < 0x30 || c > 0x39 then return none
    let d := (c - 0x30).toNat
    if acc * 10 + d >= UInt64.size then return none
    acc := acc * 10 + d
  return some acc

private def withGcProc (w : World) (childPid : Pid) : World :=
  let gcPid := max (childPid + 1) w.procs.nextFreshPid
  { w with procs := { w.procs with table := w.procs.table.insert gcPid { pgid := childPid } } }

private def isTrackedFifo (call : ExecCall) (raw : ByteArray) : Bool :=
  match Fs.Model.parseCanonical? raw with
  | none => false
  | some p =>
    match Fs.Model.resolvePath { fs := call.fs } call.host.fs p .followFinal with
    | .found target false _ => call.host.fs.others.contains target
    | _ => false

private def parseFirstDec? (bs : ByteArray) : Option Nat := Id.run do
  for i in [:bs.size] do
    if bs.get! i == 0x20 then
      return parseU64Bytes? (bs.extract 0 i)
  return none

private def runGcFloodCase (tag : String) (probe : ByteArray) (oracle : ChildOracle) (env : Env)
    (fifo : ByteArray) (pe : String) (cap : UInt64)
    (timeoutMs : Option UInt64 := none) : IO Unit := do
  let rfd ← rawOpenFifo fifo false
  try
    assertTrue s!"{tag} pre eof false" (!(← rawReadEof rfd))
    let sp : RunSpec := {
      program := probe
      args := #[b "gc_flood_fifo", fifo, b "30000", b pe]
      maxOutputBytes := some cap
      timeoutMs
    }
    let (out, dt) ← runTimed sp
    assertTrue s!"{tag} outputTooLarge" (out matches .error .outputTooLarge)
    let eof ← waitFifoEof rfd
    let childPid := env.1.procs.nextFreshPid
    let w' := if eof then env.1 else withGcProc env.1 childPid
    expectStep tag oracle env sp out w' childPid (elapsedNs := some dt)
    assertTrue s!"{tag} fifo eof" eof
  finally
    rawCloseFd rfd

private def runGcBgCase (tag : String) (probe : ByteArray) (oracle : ChildOracle) (env : Env)
    (aliveFifo stopFifo marker : ByteArray) (cap : Option UInt64 := none)
    (timeoutMs : Option UInt64 := none) : IO Unit := do
  let aliveFd ← rawOpenFifo aliveFifo false
  try
    assertTrue s!"{tag} pre eof false" (!(← rawReadEof aliveFd))
    let sp : RunSpec := {
      program := probe
      args := #[b "gc_bg_fifo", aliveFifo, stopFifo, marker, b "30000"]
      maxOutputBytes := cap
      timeoutMs
    }
    let (out, dt) ← do
      let stopFd ← rawOpenFifo stopFifo true
      try
        let (res, elapsed) ← runTimed sp
        assertEmptyOk tag res
        pure (res, elapsed)
      finally
        rawCloseFd stopFd
    assertTrue s!"{tag} alive fifo eof" (← waitFifoEof aliveFd)
    let markerOk := (← LeanSwe.Io.Fs.lstat marker) matches .ok (.file 0 _)
    let childPid := env.1.procs.nextFreshPid
    let w' := if markerOk then withGcProc env.1 childPid else env.1
    expectStep tag oracle env sp out w' childPid (elapsedNs := some dt)
    assertTrue s!"{tag} marker empty file" markerOk
    fsOk s!"unlink {tag} marker" (LeanSwe.Io.Fs.unlink marker)
  finally
    rawCloseFd aliveFd

private def runSelfEscapeFloodCase (tag : String) (probe : ByteArray) (oracle : ChildOracle)
    (env : Env) (pidFile fifo : ByteArray) (cap : UInt64)
    (timeoutMs : Option UInt64 := none) : IO Unit := do
  let pidAbs ← requireCanonical s!"{tag} pidFile" pidFile
  let rfd ← rawOpenFifo fifo false
  try
    assertTrue s!"{tag} pre eof false" (!(← rawReadEof rfd))
    let sp : RunSpec := {
      program := probe
      args := #[b "self_escape_flood", pidFile, fifo, b "30000"]
      maxOutputBytes := some cap
      timeoutMs
    }
    let (out, dt) ← runTimed sp
    assertTrue s!"{tag} outputTooLarge" (out matches .error .outputTooLarge)
    assertTrue s!"{tag} fast abort" (dt < 15_000_000_000)
    let eof ← waitFifoEof rfd
    let pidData ← fsOk s!"{tag} read pidFile" (LeanSwe.Io.Fs.readFile pidFile)
    let (pmd, puid, pgid) ← requireLstatMeta s!"{tag} pidFile" pidFile
    assertTrue s!"{tag} lstat pidFile"
      ((← fsOk s!"{tag} lstat pidFile" (LeanSwe.Io.Fs.lstat pidFile)) == .file pidData.size pmd)
    let some realChildPid := parseU64Bytes? pidData
      | throw (IO.userError s!"{tag}: invalid pid file bytes")
    let envPid := setNode env pidAbs (.file pidData pmd) (puid, pgid)
    checkValid s!"{tag} envPid" envPid
    let w' :=
      if eof then envPid.1
      else {
        envPid.1 with
        procs := { envPid.1.procs with table := envPid.1.procs.table.insert realChildPid {} }
      }
    expectStep tag oracle env sp out w' realChildPid (probeChild := true) (elapsedNs := some dt)
    assertTrue s!"{tag} fifo eof" eof
    fsOk s!"unlink {tag} pidFile" (LeanSwe.Io.Fs.unlink pidFile)
  finally
    rawCloseFd rfd
    discard <| LeanSwe.Io.Fs.unlink pidFile

private inductive PidFileObs where
  | absent (nextPid : Pid)
  | partial_ (world : World) (candPid : Pid)
  | complete (world : World) (realPid : Pid) (md uid gid : UInt32)

private def freshPidWithPrefix (tag : String) (ps : ProcsState) (pfx : ByteArray) : IO Pid := do
  if pfx.isEmpty then
    return ps.nextFreshPid
  if pfx.get! 0 == 0x30 then
    throw (IO.userError s!"{tag}: pid file prefix has leading zero")
  let some base := parseU64Bytes? pfx
    | throw (IO.userError s!"{tag}: invalid pid file prefix bytes")
  let mut cand : Pid := base
  for _ in [:2 * ps.table.size + 3] do
    if ps.isFreshGroup cand then
      return cand
    cand := cand * 10
  throw (IO.userError s!"{tag}: failed to find fresh pid with prefix")

private def observePidFile (tag : String) (env : Env) (pidFile : ByteArray) (pidAbs : AbsPath)
    (expectNl : Bool) : IO PidFileObs := do
  match ← LeanSwe.Io.Fs.lstat pidFile with
  | .error .notFound => pure (.absent env.1.procs.nextFreshPid)
  | .ok (.file sz md) =>
    let data ← fsOk s!"{tag} read pidFile" (LeanSwe.Io.Fs.readFile pidFile)
    assertTrue s!"{tag} pidFile size match" (data.size == sz)
    let (md', uid, gid) ← requireLstatMeta s!"{tag} pidFile" pidFile
    assertTrue s!"{tag} pidFile mode match" (md' == md)
    let envP := setNode env pidAbs (.file data md) (uid, gid)
    checkValid s!"{tag} pidFile" envP
    if expectNl && data.size >= 2 && data.get! (data.size - 1) == 0x0a then
      let body := data.extract 0 (data.size - 1)
      assertTrue s!"{tag} pidFile no leading zero" (body.get! 0 != 0x30)
      let some p := parseU64Bytes? body
        | throw (IO.userError s!"{tag}: invalid pid file bytes")
      assertTrue s!"{tag} pidFile range" (p > 1 && p <= 2147483647)
      pure (.complete envP.1 p md uid gid)
    else
      let cand ← freshPidWithPrefix tag env.1.procs data
      pure (.partial_ envP.1 cand)
  | other =>
    throw (IO.userError s!"{tag}: unexpected lstat {repr other}")

private def withOpenFifo {α : Type} (fifo : ByteArray) (k : UInt32 → IO α) : IO α := do
  let rfd ← rawOpenFifo fifo false
  try k rfd finally rawCloseFd rfd

private def withTempFifo {α : Type} (tag : String) (env : Env) (fifo : ByteArray)
    (k : Env → UInt32 → IO α) : IO α := do
  assertTrue s!"{tag} fifo pre absent"
    ((← LeanSwe.Io.Fs.lstat fifo) matches .error .notFound)
  try
    let envF ← trackMkfifo tag env fifo 0o600
    let res ← withOpenFifo fifo fun rfd => do
      assertTrue s!"{tag} pre eof false" (!(← rawReadEof rfd))
      k envF rfd
    discard <| trackUnlink s!"unlink {tag}" envF fifo
    pure res
  finally
    discard <| LeanSwe.Io.Fs.unlink fifo

private def tmoRetryBudgets : Array UInt64 := #[200, 600, 1500, 4000]

private def runPidSleepTimeoutAttempt (tag : String) (probe : ByteArray) (oracle : ChildOracle)
    (env : Env) (pidFile : ByteArray) (args : Array ByteArray) (rfd : UInt32)
    (timeoutMs : UInt64) (escaped checkPollHup checkFakeWrongPid : Bool)
    (expectNl : Bool := true) : IO Bool := do
  let pidAbs ← requireCanonical s!"{tag} pidFile" pidFile
  assertTrue s!"{tag} pre absent" ((← LeanSwe.Io.Fs.lstat pidFile) matches .error .notFound)
  try
    let sp : RunSpec := {
      program := probe
      args
      timeoutMs := some timeoutMs
    }
    let (out, dt) ← runTimed sp
    assertTrue s!"{tag} timedOut" (out matches .error .timedOut)
    let noWriter ← waitFifoNoWriter rfd
    let pollHup ← if checkPollHup then rawReadEof rfd else pure false
    let obs ← observePidFile tag env pidFile pidAbs expectNl
    let (wFs, cpid, isComplete, existed) := match obs with
      | .absent nextPid => (env.1, nextPid, false, false)
      | .partial_ w candPid => (w, candPid, false, true)
      | .complete w realPid _ _ _ => (w, realPid, true, true)
    let w' :=
      if noWriter then wFs
      else if escaped then
        { wFs with procs := { wFs.procs with table := wFs.procs.table.insert cpid {} } }
      else
        withGcProc wFs cpid
    expectStep tag oracle env sp out w' cpid (probeChild := isComplete) (elapsedNs := some dt)
    if checkFakeWrongPid then
      match obs with
      | .complete _ p md uid gid =>
        let envFake := setNode env pidAbs (.file (b s!"{p + 1}\n") md) (uid, gid)
        checkValid s!"{tag} fake" envFake
        assertTrue s!"{tag} rejects wrong pid"
          (!step oracle env.1 env.2 sp out envFake.1 p (elapsedNs := some dt))
      | _ => pure ()
    if existed then
      fsOk s!"unlink {tag} pidFile" (LeanSwe.Io.Fs.unlink pidFile)
    assertTrue s!"{tag} fifo no writer" noWriter
    pure (pollHup && isComplete)
  finally
    discard <| LeanSwe.Io.Fs.unlink pidFile

private def runPidSleepOkCase (tag : String) (probe : ByteArray) (oracle : ChildOracle)
    (env : Env) (fifo pidFile : ByteArray) (args : Array ByteArray) (escaped : Bool) : IO Unit := do
  let pidAbs ← requireCanonical s!"{tag} pidFile" pidFile
  assertTrue s!"{tag} pre absent" ((← LeanSwe.Io.Fs.lstat pidFile) matches .error .notFound)
  withTempFifo s!"{tag} fifo" env fifo fun envF rfd => do
    try
      let sp : RunSpec := { program := probe, args, timeoutMs := some 15000 }
      let (out, dt) ← runTimed sp
      assertEmptyOk tag out
      let gone ← waitFifoNoWriter rfd
      let obs ← observePidFile tag envF pidFile pidAbs true
      match obs with
      | .complete obsWorld cpid _ _ _ =>
        let w' :=
          if gone then obsWorld
          else if escaped then
            { obsWorld with procs := { obsWorld.procs with table := obsWorld.procs.table.insert cpid {} } }
          else
            withGcProc obsWorld cpid
        expectStep tag oracle envF sp out w' cpid (probeChild := true) (elapsedNs := some dt)
        assertTrue s!"{tag} fifo gone" gone
        assertTrue s!"{tag} fifo eof" (← rawReadEof rfd)
        fsOk s!"unlink {tag} pidFile" (LeanSwe.Io.Fs.unlink pidFile)
      | _ =>
        throw (IO.userError s!"{tag}: expected complete pid file")
    finally
      discard <| LeanSwe.Io.Fs.unlink pidFile

private def runPidExclSentinelCase (tag : String) (probe : ByteArray) (env0 : Env)
    (fifo sentinel : ByteArray) (args : Array ByteArray) : IO Env := do
  let mut env := env0
  for (lbl, wantMode) in #[("0400", (0o400 : UInt32)), ("0600", (0o600 : UInt32))] do
    env ← trackWriteFile s!"write {tag} {lbl}" env sentinel (b "keep")
    env ← trackChmod s!"chmod {tag} {lbl}" env sentinel wantMode
    withTempFifo s!"{tag} {lbl} fifo" env fifo fun envF rfd => do
      let sp : RunSpec := {
        program := probe
        args
        maxOutputBytes := some 0
        timeoutMs := some 15000
      }
      let (out, dt) ← runTimed sp
      assertTrue s!"{tag} excl {lbl} exit 3"
        (match out with | .ok r => r == exitThree | .error _ => false)
      expectStep s!"{tag} excl {lbl}" (fun _ => ExecPlan.exact exitThree) envF sp out
        (elapsedNs := some dt)
      assertTrue s!"{tag} excl {lbl} fifo eof" (← waitFifoEof rfd)
    let (actualMode, _, _) ← requireLstatMeta s!"{tag} {lbl}" sentinel
    assertTrue s!"{tag} excl {lbl} mode" (actualMode == wantMode)
    assertTrue s!"{tag} excl {lbl} lstat"
      ((← fsOk s!"lstat {tag} {lbl}" (LeanSwe.Io.Fs.lstat sentinel)) == .file 4 actualMode)
    assertTrue s!"{tag} excl {lbl} contents"
      ((← fsOk s!"read {tag} {lbl}" (LeanSwe.Io.Fs.readFile sentinel)) == b "keep")
    env ← trackUnlink s!"unlink {tag} {lbl}" env sentinel
  pure env

private def runObservedFastTimeoutCase (tag : String) (probe : ByteArray) (oracle : ChildOracle)
    (env : Env) (path : ByteArray) (args : Array ByteArray) (stdin : ByteArray)
    (timeoutMs : UInt64) : IO Unit := do
  let abs ← requireCanonical tag path
  assertTrue s!"{tag} pre absent" ((← LeanSwe.Io.Fs.lstat path) matches .error .notFound)
  try
    let sp : RunSpec := { program := probe, args, stdin, timeoutMs := some timeoutMs }
    let (out, dt) ← runTimed sp
    assertTrue s!"{tag} ok or timedOut"
      ((out matches .ok _) || (out matches .error .timedOut))
    match ← LeanSwe.Io.Fs.lstat path with
    | .error .notFound =>
      expectStep tag oracle env sp out env.1 (elapsedNs := some dt)
    | .ok (.file sz md) =>
      let data ← fsOk s!"{tag} read" (LeanSwe.Io.Fs.readFile path)
      assertTrue s!"{tag} size match" (data.size == sz)
      let (md', uid, gid) ← requireLstatMeta tag path
      assertTrue s!"{tag} mode match" (md' == md)
      let envT := setNode env abs (.file data md) (uid, gid)
      checkValid tag envT
      expectStep tag oracle env sp out envT.1 (elapsedNs := some dt)
      fsOk s!"unlink {tag}" (LeanSwe.Io.Fs.unlink path)
    | other =>
      throw (IO.userError s!"{tag}: unexpected lstat {repr other}")
  finally
    discard <| LeanSwe.Io.Fs.unlink path

private def runTouchSleepTimeoutCase (tag : String) (probe : ByteArray) (oracle : ChildOracle)
    (env : Env) (path stdin : ByteArray) (timeoutMs : UInt64)
    (checkFakeNonEmpty : Bool := false) : IO Bool := do
  let abs ← requireCanonical tag path
  assertTrue s!"{tag} pre absent" ((← LeanSwe.Io.Fs.lstat path) matches .error .notFound)
  try
    let sp : RunSpec := {
      program := probe
      args := #[b "touch_sleep", path, b "30000"]
      stdin
      timeoutMs := some timeoutMs
    }
    let (out, dt) ← runTimed sp
    assertTrue s!"{tag} timedOut" (out matches .error .timedOut)
    match ← LeanSwe.Io.Fs.lstat path with
    | .ok (.file 0 md) =>
      let (md', uid, gid) ← requireLstatMeta tag path
      assertTrue s!"{tag} mode match" (md' == md)
      let envT := setNode env abs (.file ByteArray.empty md) (uid, gid)
      checkValid tag envT
      expectStep tag oracle env sp out envT.1 (elapsedNs := some dt)
      if checkFakeNonEmpty then
        let envFake := setNode env abs (.file (b "x") md) (uid, gid)
        checkValid s!"{tag} fake" envFake
        assertTrue s!"{tag} rejects non-empty"
          (!step oracle env.1 env.2 sp out envFake.1 (elapsedNs := some dt))
      fsOk s!"unlink {tag}" (LeanSwe.Io.Fs.unlink path)
      pure true
    | .error .notFound =>
      expectStep tag oracle env sp out env.1 (elapsedNs := some dt)
      pure false
    | other =>
      throw (IO.userError s!"{tag}: unexpected lstat {repr other}")
  finally
    discard <| LeanSwe.Io.Fs.unlink path

private def hasFileBytes (w : World) (p : AbsPath) (want : ByteArray) : Bool :=
  match w.fs.nodes.get? p with
  | some (.file d _) => d == want
  | _ => false

private def hasEmptyFile (w : World) (p : AbsPath) : Bool :=
  hasFileBytes w p ByteArray.empty

private def freshCreateTarget? (call : ExecCall) (raw : ByteArray) : Option AbsPath := do
  let tp ← Fs.Model.parseCanonical? raw
  let base :: revPar := tp.segments.reverse | none
  let w : World := { fs := call.fs }
  match Fs.Model.resolveParent w call.host.fs revPar.reverse base with
  | .ok par parMode base' false =>
    let resolved : AbsPath := ⟨par.segments ++ [base']⟩
    if !Fs.Model.permDenied call.host.fs par parMode 3 &&
        !Fs.Model.existsAt w call.host.fs resolved then
      some resolved
    else none
  | _ => none

private def execCallValid (call : ExecCall) : Bool :=
  let wCall : World := { fs := call.fs, procs := call.procs }
  let wChild : World := { fs := call.fs, procs := { call.procs with self := call.childPid } }
  let wantChild : Proc :=
    { cwd := call.childCwd, env := call.env, pgid := call.childPgid,
      stdin := { unread := call.stdin, eof := true } }
  call.childPgid == call.childPid && call.childPid != call.procs.self &&
    call.procs.table.get? call.childPid == some wantChild &&
    wCall.isValid && call.host.isValid wCall && wChild.isValid && call.host.isValid wChild

private def sleepMinNs (ms : Nat) : Nat :=
  min (ms * 1000000) Clock.sleepNanosLimit

private def isSigDispTok (bs : ByteArray) : Bool :=
  bs == b "dfl" || bs == b "ign" || bs == b "oth"

private def isBitByte (c : UInt8) : Bool :=
  c == 0x30 || c == 0x31

private def isSigStateOut (bs : ByteArray) : Bool :=
  bs.size == 25 &&
    bs.extract 0 5 == b "pipe=" &&
    isSigDispTok (bs.extract 5 8) &&
    bs.get! 8 == 0x2c &&
    isBitByte (bs.get! 9) &&
    bs.get! 10 == 0x2c &&
    isBitByte (bs.get! 11) &&
    bs.extract 12 18 == b " usr1=" &&
    isSigDispTok (bs.extract 18 21) &&
    bs.get! 21 == 0x2c &&
    isBitByte (bs.get! 22) &&
    bs.get! 23 == 0x2c &&
    isBitByte (bs.get! 24)

private def probeOracle (probeBytes : ByteArray) : ChildOracle := fun call =>
  if !execCallValid call then
    .exec fun _ _ => false
  else if call.programData != probeBytes then
    .loadErr [.notExecutable]
  else if call.args.isEmpty then
    ExecPlan.exact exitTwo
  else
    let cmd := call.args[0]!
    if cmd == b "echo" then
      .exec (fun r _ => r == { emptyOk with stdout := call.stdin }) []
        (fun cap _ => call.stdin.size > cap)
        (fun _ => true)
        (fun cap? => if call.stdin.size <= 2097152 || cap?.any (· <= 1048576) then some 0 else none)
    else if cmd == b "dup_stdin" then
      if call.args.size == 2 then
        match parseU64Bytes? call.args[1]! with
        | some chunk =>
          if 0 < chunk && chunk <= 8192 then
            .exec (fun r _ => r == { emptyOk with stdout := call.stdin }) []
              (fun cap _ => call.stdin.size > cap)
              (fun _ => true)
              (fun cap? =>
                if (call.stdin.size <= 65536 || chunk >= 256) &&
                    (call.stdin.size <= 2097152 || cap?.any (· <= 1048576)) then
                  some 0
                else none)
          else
            ExecPlan.exact exitTwo
        | none => ExecPlan.exact exitTwo
      else
        ExecPlan.exact exitTwo
    else if cmd == b "fork_stdin" then
      if call.args.size == 3 then
        match parseU64Bytes? call.args[1]!, parseU64Bytes? call.args[2]! with
        | some pfx, some ms =>
          if pfx < USize.size then
            .exec (fun r _ => r == { emptyOk with stdout := call.stdin }) []
              (fun cap _ => call.stdin.size > cap)
              (fun _ => true)
              (fun cap? =>
                if call.stdin.size <= 2097152 || cap?.any (· <= 1048576) then
                  some (ms * 1000000)
                else none)
              (fun _ => sleepMinNs ms)
          else
            ExecPlan.exact exitTwo
        | _, _ => ExecPlan.exact exitTwo
      else
        ExecPlan.exact exitTwo
    else if cmd == b "argv0" then
      ExecPlan.exact { emptyOk with stdout := call.argv0 }
    else if cmd == b "args" then
      let rendered := renderNullArgs (call.args.extract 1 call.args.size)
      ExecPlan.exact { emptyOk with stdout := rendered }
        (if rendered.size <= 2097152 && call.args.size <= 4096 then some 0 else none)
    else if cmd == b "pwd" then
      let rendered := Fs.Model.renderAbsPath call.childCwd
      if !call.host.fs.deadCwds.contains call.childPid && rendered.size < 4096 then
        ExecPlan.exact { emptyOk with stdout := rendered }
      else
        .exec fun _ _ => false
    else if cmd == b "env" then
      let rendered := renderEnvEntries call.env
      ExecPlan.exact { emptyOk with stdout := rendered }
        (if rendered.size <= 2097152 && call.env.size <= 4096 then some 0 else none)
    else if cmd == b "dual" then
      if call.args.size == 3 then
        match parseU64Bytes? call.args[1]!, parseU64Bytes? call.args[2]! with
        | some no, some ne =>
          if no < USize.size && ne < USize.size then
            .exec
              (fun r _ =>
                r.status == .exited 0 &&
                  checkDualPattern r.stdout no 0 &&
                  checkDualPattern r.stderr ne 127)
              []
              (fun cap _ => no + ne > cap)
              (fun _ => true)
              (fun cap? => if no + ne <= 4194304 || cap?.any (· <= 1048576) then some 0 else none)
          else
            ExecPlan.exact exitTwo
        | _, _ => ExecPlan.exact exitTwo
      else
        ExecPlan.exact exitTwo
    else if cmd == b "exit" then
      if call.args.size == 2 then
        match parseU64Bytes? call.args[1]! with
        | some c =>
          if c <= 255 then ExecPlan.exact { emptyOk with status := .exited c.toUInt8 }
          else ExecPlan.exact exitTwo
        | none => ExecPlan.exact exitTwo
      else
        ExecPlan.exact exitTwo
    else if cmd == b "sig" then
      if call.args.size == 2 then
        match parseU64Bytes? call.args[1]! with
        | some s =>
          if s == 0 || s > 64 then ExecPlan.exact exitTwo
          else if s == 10 || s == 15 then
            ExecPlan.exact { emptyOk with status := .signaled s.toUInt32 }
          else
            .exec fun _ _ => false
        | none => ExecPlan.exact exitTwo
      else
        ExecPlan.exact exitTwo
    else if cmd == b "sigstate" then
      if call.args.size == 1 then
        .exec
          (fun r _ => r.status == .exited 0 && r.stderr.isEmpty && isSigStateOut r.stdout)
          []
          (acceptTooLarge := fun cap _ => cap < 25)
          (acceptTimedOut := fun _ => true)
      else
        ExecPlan.exact exitTwo
    else if cmd == b "close_stdin_sleep" then
      if call.args.size == 2 then
        match parseU64Bytes? call.args[1]! with
        | some ms => ExecPlan.exact emptyOk (some (ms * 1000000)) (sleepMinNs ms)
        | none => ExecPlan.exact exitTwo
      else
        ExecPlan.exact exitTwo
    else if cmd == b "close_io_sleep" then
      if call.args.size == 2 then
        match parseU64Bytes? call.args[1]! with
        | some ms => ExecPlan.exact emptyOk (some (ms * 1000000)) (sleepMinNs ms)
        | none => ExecPlan.exact exitTwo
      else
        ExecPlan.exact exitTwo
    else if cmd == b "close_out_read_stdin" then
      if call.args.size == 2 then
        match freshCreateTarget? call call.args[1]! with
        | some sp =>
          .exec
            (fun r w' =>
              r == emptyOk && match w'.fs.nodes.get? sp with
                | some (.file d _) => d == call.stdin
                | _ => false)
            []
            (fun _ _ => false)
            (fun w' =>
              match w'.fs.nodes.get? sp with
              | none => true
              | some (.file d _) => hasPfx call.stdin d
              | _ => false)
            (fun _ => if call.stdin.size <= 2097152 then some 0 else none)
        | none => .exec fun _ _ => false
      else
        ExecPlan.exact exitTwo
    else if cmd == b "flood_while_stdin" then
      .exec
        (fun r _ =>
          r.status == .exited 0 &&
            r.stderr == b (toString call.stdin.size) &&
            allByte r.stdout 0x46)
        []
        (fun _ _ => true)
        (fun _ => true)
        (fun cap? => if call.stdin.size <= 2097152 && cap?.any (· <= 1048576) then some 0 else none)
    else if cmd == b "flood_out" then
      if call.args.size == 1 then
        .exec (fun _ _ => false) [] (fun _ _ => true) (fun _ => true)
          (fun cap? => if cap?.any (· <= 1048576) then some 0 else none)
      else
        ExecPlan.exact exitTwo
    else if cmd == b "touch" then
      if call.args.size == 2 then
        match freshCreateTarget? call call.args[1]! with
        | some tp =>
          .exec (fun r w' => r == emptyOk && hasEmptyFile w' tp) [] (fun _ _ => false)
            (fun w' => w'.fs.nodes.get? tp == none || hasEmptyFile w' tp)
        | none => .exec fun _ _ => false
      else
        ExecPlan.exact exitTwo
    else if cmd == b "touch_dual" then
      if call.args.size == 4 then
        match parseU64Bytes? call.args[2]!, parseU64Bytes? call.args[3]! with
        | some no, some ne =>
          if no < USize.size && ne < USize.size then
            match freshCreateTarget? call call.args[1]! with
            | some tp =>
              .exec
                (fun r w' =>
                  r.status == .exited 0 &&
                    checkDualPattern r.stdout no 0 &&
                    checkDualPattern r.stderr ne 127 &&
                    hasEmptyFile w' tp)
                []
                (fun cap w' => no + ne > cap && hasEmptyFile w' tp)
                (fun w' => w'.fs.nodes.get? tp == none || hasEmptyFile w' tp)
                (fun cap? => if no + ne <= 4194304 || cap?.any (· <= 1048576) then some 0 else none)
            | none => .exec fun _ _ => false
          else
            ExecPlan.exact exitTwo
        | _, _ => ExecPlan.exact exitTwo
      else
        ExecPlan.exact exitTwo
    else if cmd == b "touch_sleep" then
      if call.args.size == 3 then
        match parseU64Bytes? call.args[2]! with
        | some ms =>
          match freshCreateTarget? call call.args[1]! with
          | some tp =>
            .exec (fun r w' => r == emptyOk && hasEmptyFile w' tp) [] (fun _ _ => false)
              (fun w' => w'.fs.nodes.get? tp == none || hasEmptyFile w' tp)
              (fun _ => some (ms * 1000000))
              (fun _ => sleepMinNs ms)
          | none => .exec fun _ _ => false
        | none => ExecPlan.exact exitTwo
      else
        ExecPlan.exact exitTwo
    else if cmd == b "pgid" then
      if call.args.size == 1 then
        ExecPlan.exact { emptyOk with stdout := b s!"{call.childPid} {call.childPgid}" }
      else
        ExecPlan.exact exitTwo
    else if cmd == b "gc_flood_fifo" then
      if call.args.size == 4 && (parseU64Bytes? call.args[2]!).isSome &&
          (call.args[3]! == b "0" || call.args[3]! == b "1") then
        .exec (fun r w' => r == exitThree && !w'.procs.hasLivePgid call.childPgid) []
          (fun _ _ => true) (fun _ => true)
          (fun cap? => if cap?.any (· <= 1048576) then some 0 else none)
      else
        ExecPlan.exact exitTwo
    else if cmd == b "gc_bg_fifo" then
      if call.args.size == 5 then
        match parseU64Bytes? call.args[4]! with
        | some ms =>
          if ms <= 2147483647 then
            let stopIsFifo := isTrackedFifo call call.args[2]!
            .exec
              (fun r w' =>
                (r == emptyOk && (!stopIsFifo || ms == 0 || w'.procs.hasLivePgid call.childPgid)) ||
                  (r == exitThree && !w'.procs.hasLivePgid call.childPgid))
              []
              (fun _ _ => false)
              (fun _ => true)
          else
            ExecPlan.exact exitTwo
        | none => ExecPlan.exact exitTwo
      else
        ExecPlan.exact exitTwo
    else if cmd == b "gc_sleep_fifo" then
      if call.args.size == 5 && (call.args[4]! == b "0" || call.args[4]! == b "1") then
        match parseU64Bytes? call.args[3]! with
        | some ms =>
          match freshCreateTarget? call call.args[1]! with
          | some tp =>
            let pidLine := b s!"{call.childPid}\n"
            let pe := call.args[4]!
            .exec
              (fun r w' =>
                (r == emptyOk && (pe == b "1" || !w'.procs.hasLivePgid call.childPgid) &&
                    hasFileBytes w' tp pidLine) ||
                  (r == exitThree && !w'.procs.hasLivePgid call.childPgid &&
                    w'.fs.nodes.get? tp == none))
              []
              (fun _ _ => false)
              (fun w' =>
                match w'.fs.nodes.get? tp with
                | none => true
                | some (.file d _) => hasPfx pidLine d
                | _ => false)
              (fun _ => some (ms * 1000000))
              (fun r => if r == emptyOk then sleepMinNs ms else 0)
          | none => .exec fun _ _ => false
        | none => ExecPlan.exact exitTwo
      else
        ExecPlan.exact exitTwo
    else if cmd == b "self_escape_sleep" then
      if call.args.size == 4 then
        match parseU64Bytes? call.args[3]! with
        | some ms =>
          match freshCreateTarget? call call.args[1]! with
          | some tp =>
            let pidLine := b s!"{call.childPid}\n"
            .exec
              (fun r w' =>
                (r == emptyOk && !w'.procs.hasLivePgid call.childPgid &&
                    hasFileBytes w' tp pidLine) ||
                  (r == exitThree && !w'.procs.hasLivePgid call.childPgid &&
                    w'.fs.nodes.get? tp == none))
              []
              (fun _ _ => false)
              (fun w' =>
                match w'.fs.nodes.get? tp with
                | none => true
                | some (.file d _) => hasPfx pidLine d
                | _ => false)
              (fun _ => some (ms * 1000000))
              (fun r => if r == emptyOk then sleepMinNs ms else 0)
          | none => .exec fun _ _ => false
        | none => ExecPlan.exact exitTwo
      else
        ExecPlan.exact exitTwo
    else if cmd == b "self_escape_flood" then
      if call.args.size == 4 && (parseU64Bytes? call.args[3]!).isSome then
        match freshCreateTarget? call call.args[1]! with
        | some tp =>
          .exec
            (fun r w' =>
              r == exitThree && !w'.procs.hasLivePgid call.childPgid &&
                w'.fs.nodes.get? tp == none)
            []
            (fun _ w' =>
              match w'.fs.nodes.get? tp with
              | some (.file d _) => d == b (toString call.childPid)
              | _ => false)
            (fun w' =>
              match w'.fs.nodes.get? tp with
              | none => true
              | some (.file d _) => hasPfx (b (toString call.childPid)) d
              | _ => false)
            (fun cap? => if cap?.any (· <= 1048576) then some 0 else none)
        | none => .exec fun _ _ => false
      else
        ExecPlan.exact exitTwo
    else
      ExecPlan.exact exitTwo

private structure RandFixtures where
  tmpDir : ByteArray
  subDir : ByteArray
  noPermDir : ByteArray
  noPermProg : ByteArray
  noPermSub : ByteArray
  regFile : ByteArray
  fifoFile : ByteArray
  symFifoSlash : ByteArray
  noExecFile : ByteArray
  probe001 : ByteArray
  probe010 : ByteArray
  probe100 : ByteArray
  emptyExecFile : ByteArray
  corruptElfFile : ByteArray
  zero64File : ByteArray
  badInterpElfFile : ByteArray
  loopA : ByteArray
  probeLink : ByteArray
  symRegSlash : ByteArray
  symDirSlash : ByteArray
  symLongSeg : ByteArray
  symMissing : ByteArray
  pgidAliveFifo : ByteArray
  pgidStopFifo : ByteArray
  tmoAliveFifo : ByteArray

private def checkPureModelTimeoutProbes (pOracle : ChildOracle)
    (wFake wTouchOk wTouchNonEmpty wTouchDir wTouchSym wColl wGc wZombieGc wZombieChild : World)
    (emFake : ExecMeta) (cpid : Pid) : IO Unit := do
  for (lbl, args) in #[
    ("touch_sleep root bad ms", #[b "touch_sleep", b "/", b "bad"]),
    ("touch_sleep bad ms", #[b "touch_sleep", b "/tmp/d/new", b "bad"]),
    ("touch_sleep overflow ms", #[b "touch_sleep", b "/tmp/d/new", b "18446744073709551616"]),
    ("touch_sleep short arity", #[b "touch_sleep", b "/tmp/d/new"]),
    ("touch_sleep extra arity", #[b "touch_sleep", b "/tmp/d/new", b "10", b "x"]),
    ("gc_sleep_fifo root bad ms", #[b "gc_sleep_fifo", b "/", b "/tmp/d/f", b "bad", b "0"]),
    ("gc_sleep_fifo root bad pe", #[b "gc_sleep_fifo", b "/", b "/tmp/d/f", b "10", b "2"]),
    ("gc_sleep_fifo bad ms", #[b "gc_sleep_fifo", b "/tmp/d/new", b "/tmp/d/f", b "bad", b "0"]),
    ("gc_sleep_fifo overflow ms",
      #[b "gc_sleep_fifo", b "/tmp/d/new", b "/tmp/d/f", b "18446744073709551616", b "0"]),
    ("gc_sleep_fifo bad pe", #[b "gc_sleep_fifo", b "/tmp/d/new", b "/tmp/d/f", b "10", b "2"]),
    ("gc_sleep_fifo short arity", #[b "gc_sleep_fifo", b "/tmp/d/new", b "/tmp/d/f", b "10"]),
    ("gc_sleep_fifo extra arity",
      #[b "gc_sleep_fifo", b "/tmp/d/new", b "/tmp/d/f", b "10", b "0", b "x"])
  ] do
    assertTrue s!"pure probeOracle {lbl} accepts exit 2" <|
      step pOracle wFake emFake { program := b "/bin/p", args } (.ok exitTwo) wFake

  let tsNonFresh : RunSpec := { program := b "/bin/p", args := #[b "touch_sleep", b "/", b "10"] }
  assertTrue "pure touch_sleep non-fresh rejects ok" <|
    !step pOracle wFake emFake tsNonFresh (.ok emptyOk) wFake (elapsedNs := some 10_000_000)
  assertTrue "pure touch_sleep non-fresh rejects outputTooLarge" <|
    !step pOracle wFake emFake { tsNonFresh with maxOutputBytes := some 0 }
      (.error .outputTooLarge) wFake
  assertTrue "pure touch_sleep non-fresh rejects timedOut" <|
    !step pOracle wFake emFake { tsNonFresh with timeoutMs := some 0 }
      (.error .timedOut) wFake (elapsedNs := some 0)

  let tsPureSpec : RunSpec := {
    program := b "/bin/p"
    args := #[b "touch_sleep", b "/tmp/d/new", b "10"]
    timeoutMs := some 0
  }
  assertTrue "pure touch_sleep ok accepts empty file" <|
    step pOracle wFake emFake tsPureSpec (.ok emptyOk) wTouchOk (elapsedNs := some 10_000_000)
  assertTrue "pure touch_sleep ok rejects absent" <|
    !step pOracle wFake emFake tsPureSpec (.ok emptyOk) wFake (elapsedNs := some 10_000_000)
  assertTrue "pure touch_sleep ok rejects non-empty file" <|
    !step pOracle wFake emFake tsPureSpec (.ok emptyOk) wTouchNonEmpty (elapsedNs := some 10_000_000)
  assertTrue "pure touch_sleep timedOut accepts absent" <|
    step pOracle wFake emFake tsPureSpec (.error .timedOut) wFake (elapsedNs := some 0)
  assertTrue "pure touch_sleep timedOut accepts empty file" <|
    step pOracle wFake emFake tsPureSpec (.error .timedOut) wTouchOk (elapsedNs := some 0)
  assertTrue "pure touch_sleep timedOut rejects non-empty file" <|
    !step pOracle wFake emFake tsPureSpec (.error .timedOut) wTouchNonEmpty (elapsedNs := some 0)
  assertTrue "pure touch_sleep timedOut rejects dir" <|
    !step pOracle wFake emFake tsPureSpec (.error .timedOut) wTouchDir (elapsedNs := some 0)
  assertTrue "pure touch_sleep timedOut rejects symlink" <|
    !step pOracle wFake emFake tsPureSpec (.error .timedOut) wTouchSym (elapsedNs := some 0)

  let tp : AbsPath := ⟨[b "tmp", b "d", b "new"]⟩
  let mkNode (w : World) (n : Node) : World :=
    { w with fs := { w.fs with nodes := w.fs.nodes.insert tp n } }
  let pidBytes := b (toString cpid)
  let pidLine := b s!"{cpid}\n"
  let pidWrong := b s!"{cpid + 1}\n"
  let wPidOk := mkNode wColl (.file pidLine 0o600)
  let wPidNoNl := mkNode wColl (.file pidBytes 0o600)
  let wPidWrong := mkNode wColl (.file pidWrong 0o600)
  let wPidEmpty := mkNode wColl (.file ByteArray.empty 0o600)
  let wPidPfx1 := mkNode wColl (.file (pidBytes.extract 0 1) 0o600)
  let wPidLong := mkNode wColl (.file (pidLine.push 0x30) 0o600)
  let wPidDir := mkNode wColl (.dir 0o755)
  let wPidSym := mkNode wColl (.symlink (b "target"))
  let wPidZombieGc : World := { wPidOk with procs := wZombieGc.procs }
  let wPidLiveGc : World := { wPidOk with procs := wGc.procs }
  let gcSleep0 : RunSpec := {
    program := b "/bin/p"
    args := #[b "gc_sleep_fifo", b "/tmp/d/new", b "/tmp/d/f", b "10", b "0"]
    timeoutMs := some 0
  }
  let gcSleep1 : RunSpec := {
    program := b "/bin/p"
    args := #[b "gc_sleep_fifo", b "/tmp/d/new", b "/tmp/d/f", b "10", b "1"]
    timeoutMs := some 0
  }
  assertTrue "pure gc_sleep_fifo pe=0 ok accepts clean pid line" <|
    step pOracle wColl emFake gcSleep0 (.ok emptyOk) wPidOk cpid (some 10_000_000)
  assertTrue "pure gc_sleep_fifo pe=0 ok accepts zombie gc with pid line" <|
    step pOracle wColl emFake gcSleep0 (.ok emptyOk) wPidZombieGc cpid (some 10_000_000)
  assertTrue "pure gc_sleep_fifo pe=0 ok rejects live gc" <|
    !step pOracle wColl emFake gcSleep0 (.ok emptyOk) wPidLiveGc cpid (some 10_000_000)
  assertTrue "pure gc_sleep_fifo pe=1 ok accepts live gc with pid line" <|
    step pOracle wColl emFake gcSleep1 (.ok emptyOk) wPidLiveGc cpid (some 10_000_000)
  for (peLbl, sp) in #[("0", gcSleep0), ("1", gcSleep1)] do
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} ok rejects absent pid file" <|
      !step pOracle wColl emFake sp (.ok emptyOk) wColl cpid (some 10_000_000)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} ok rejects pid without newline" <|
      !step pOracle wColl emFake sp (.ok emptyOk) wPidNoNl cpid (some 10_000_000)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} ok rejects wrong pid" <|
      !step pOracle wColl emFake sp (.ok emptyOk) wPidWrong cpid (some 10_000_000)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} exit 3 accepts clean" <|
      step pOracle wColl emFake sp (.ok exitThree) wColl cpid (some 0)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} exit 3 accepts zombie gc" <|
      step pOracle wColl emFake sp (.ok exitThree) wZombieGc cpid (some 0)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} exit 3 rejects live gc" <|
      !step pOracle wColl emFake sp (.ok exitThree) wGc cpid (some 0)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} exit 3 rejects created file" <|
      !step pOracle wColl emFake sp (.ok exitThree) wPidOk cpid (some 0)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} rejects outputTooLarge" <|
      !step pOracle wColl emFake { sp with maxOutputBytes := some 0 }
        (.error .outputTooLarge) wPidOk cpid (some 0)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} timedOut accepts absent" <|
      step pOracle wColl emFake sp (.error .timedOut) wColl cpid (some 0)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} timedOut accepts empty file" <|
      step pOracle wColl emFake sp (.error .timedOut) wPidEmpty cpid (some 0)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} timedOut accepts one-byte prefix" <|
      step pOracle wColl emFake sp (.error .timedOut) wPidPfx1 cpid (some 0)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} timedOut accepts pid without newline" <|
      step pOracle wColl emFake sp (.error .timedOut) wPidNoNl cpid (some 0)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} timedOut accepts full pid line" <|
      step pOracle wColl emFake sp (.error .timedOut) wPidOk cpid (some 0)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} timedOut rejects wrong pid" <|
      !step pOracle wColl emFake sp (.error .timedOut) wPidWrong cpid (some 0)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} timedOut rejects longer pid line" <|
      !step pOracle wColl emFake sp (.error .timedOut) wPidLong cpid (some 0)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} timedOut rejects dir" <|
      !step pOracle wColl emFake sp (.error .timedOut) wPidDir cpid (some 0)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} timedOut rejects symlink" <|
      !step pOracle wColl emFake sp (.error .timedOut) wPidSym cpid (some 0)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} timedOut accepts zombie gc" <|
      step pOracle wColl emFake sp (.error .timedOut) wZombieGc cpid (some 0)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} timedOut rejects live gc" <|
      !step pOracle wColl emFake sp (.error .timedOut) wGc cpid (some 0)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} timedOut rejects zombie child" <|
      !step pOracle wColl emFake sp (.error .timedOut) wZombieChild cpid (some 0)
    let gcNonFresh : RunSpec := {
      program := b "/bin/p"
      args := #[b "gc_sleep_fifo", b "/", b "/tmp/d/f", b "10", b peLbl]
    }
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} non-fresh rejects ok" <|
      !step pOracle wColl emFake gcNonFresh (.ok emptyOk) wColl cpid (some 10_000_000)
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} non-fresh rejects exit 3" <|
      !step pOracle wColl emFake gcNonFresh (.ok exitThree) wColl cpid
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} non-fresh rejects outputTooLarge" <|
      !step pOracle wColl emFake { gcNonFresh with maxOutputBytes := some 0 }
        (.error .outputTooLarge) wColl cpid
    assertTrue s!"pure gc_sleep_fifo pe={peLbl} non-fresh rejects timedOut" <|
      !step pOracle wColl emFake { gcNonFresh with timeoutMs := some 0 }
        (.error .timedOut) wColl cpid (some 0)

private def assertFreshPidThrows (tag : String) (ps : ProcsState) (pfx : ByteArray) : IO Unit := do
  let threw ← try
    discard <| freshPidWithPrefix tag ps pfx
    pure false
  catch _ =>
    pure true
  assertTrue s!"pure freshPidWithPrefix rejects {tag}" threw

private def checkPureModelTimeoutLive (pOracle : ChildOracle)
    (wFake wColl wGc wZombieGc wZombieChild : World) (emFake : ExecMeta) (cpid : Pid) : IO Unit := do
  for (lbl, args) in #[
    ("self_escape_sleep root bad ms", #[b "self_escape_sleep", b "/", b "/tmp/d/f", b "bad"]),
    ("self_escape_sleep bad ms", #[b "self_escape_sleep", b "/tmp/d/new", b "/tmp/d/f", b "bad"]),
    ("self_escape_sleep overflow ms",
      #[b "self_escape_sleep", b "/tmp/d/new", b "/tmp/d/f", b "18446744073709551616"]),
    ("self_escape_sleep short arity", #[b "self_escape_sleep", b "/tmp/d/new", b "/tmp/d/f"]),
    ("self_escape_sleep extra arity",
      #[b "self_escape_sleep", b "/tmp/d/new", b "/tmp/d/f", b "10", b "x"])
  ] do
    assertTrue s!"pure probeOracle {lbl} accepts exit 2" <|
      step pOracle wFake emFake { program := b "/bin/p", args } (.ok exitTwo) wFake

  let tp : AbsPath := ⟨[b "tmp", b "d", b "new"]⟩
  let mkNode (w : World) (n : Node) : World :=
    { w with fs := { w.fs with nodes := w.fs.nodes.insert tp n } }
  let pidBytes := b (toString cpid)
  let pidLine := b s!"{cpid}\n"
  let pidWrong := b s!"{cpid + 1}\n"
  let wPidOk := mkNode wColl (.file pidLine 0o600)
  let wPidNoNl := mkNode wColl (.file pidBytes 0o600)
  let wPidWrong := mkNode wColl (.file pidWrong 0o600)
  let wPidEmpty := mkNode wColl (.file ByteArray.empty 0o600)
  let wPidPfx1 := mkNode wColl (.file (pidBytes.extract 0 1) 0o600)
  let wPidLong := mkNode wColl (.file (pidLine.push 0x30) 0o600)
  let wPidDir := mkNode wColl (.dir 0o755)
  let wPidSym := mkNode wColl (.symlink (b "target"))
  let wPidZombieGc : World := { wPidOk with procs := wZombieGc.procs }
  let wPidLiveGc : World := { wPidOk with procs := wGc.procs }
  let wPidZombieChild : World := { wPidOk with procs := wZombieChild.procs }
  let escSleep : RunSpec := {
    program := b "/bin/p"
    args := #[b "self_escape_sleep", b "/tmp/d/new", b "/tmp/d/f", b "10"]
    timeoutMs := some 0
  }
  assertTrue "pure self_escape_sleep ok accepts clean pid line" <|
    step pOracle wColl emFake escSleep (.ok emptyOk) wPidOk cpid (some 10_000_000)
  assertTrue "pure self_escape_sleep ok accepts zombie gc with pid line" <|
    step pOracle wColl emFake escSleep (.ok emptyOk) wPidZombieGc cpid (some 10_000_000)
  assertTrue "pure self_escape_sleep ok rejects live gc" <|
    !step pOracle wColl emFake escSleep (.ok emptyOk) wPidLiveGc cpid (some 10_000_000)
  assertTrue "pure self_escape_sleep ok rejects zombie child" <|
    !step pOracle wColl emFake escSleep (.ok emptyOk) wPidZombieChild cpid (some 10_000_000)
  assertTrue "pure self_escape_sleep ok rejects absent pid file" <|
    !step pOracle wColl emFake escSleep (.ok emptyOk) wColl cpid (some 10_000_000)
  assertTrue "pure self_escape_sleep ok rejects pid without newline" <|
    !step pOracle wColl emFake escSleep (.ok emptyOk) wPidNoNl cpid (some 10_000_000)
  assertTrue "pure self_escape_sleep ok rejects wrong pid" <|
    !step pOracle wColl emFake escSleep (.ok emptyOk) wPidWrong cpid (some 10_000_000)
  assertTrue "pure self_escape_sleep exit 3 accepts clean" <|
    step pOracle wColl emFake escSleep (.ok exitThree) wColl cpid (some 0)
  assertTrue "pure self_escape_sleep exit 3 accepts zombie gc" <|
    step pOracle wColl emFake escSleep (.ok exitThree) wZombieGc cpid (some 0)
  assertTrue "pure self_escape_sleep exit 3 rejects live gc" <|
    !step pOracle wColl emFake escSleep (.ok exitThree) wGc cpid (some 0)
  assertTrue "pure self_escape_sleep exit 3 rejects created file" <|
    !step pOracle wColl emFake escSleep (.ok exitThree) wPidOk cpid (some 0)
  assertTrue "pure self_escape_sleep rejects outputTooLarge" <|
    !step pOracle wColl emFake { escSleep with maxOutputBytes := some 0 }
      (.error .outputTooLarge) wPidOk cpid (some 0)
  assertTrue "pure self_escape_sleep timedOut accepts absent" <|
    step pOracle wColl emFake escSleep (.error .timedOut) wColl cpid (some 0)
  assertTrue "pure self_escape_sleep timedOut accepts empty file" <|
    step pOracle wColl emFake escSleep (.error .timedOut) wPidEmpty cpid (some 0)
  assertTrue "pure self_escape_sleep timedOut accepts one-byte prefix" <|
    step pOracle wColl emFake escSleep (.error .timedOut) wPidPfx1 cpid (some 0)
  assertTrue "pure self_escape_sleep timedOut accepts pid without newline" <|
    step pOracle wColl emFake escSleep (.error .timedOut) wPidNoNl cpid (some 0)
  assertTrue "pure self_escape_sleep timedOut accepts full pid line" <|
    step pOracle wColl emFake escSleep (.error .timedOut) wPidOk cpid (some 0)
  assertTrue "pure self_escape_sleep timedOut rejects wrong pid" <|
    !step pOracle wColl emFake escSleep (.error .timedOut) wPidWrong cpid (some 0)
  assertTrue "pure self_escape_sleep timedOut rejects longer pid line" <|
    !step pOracle wColl emFake escSleep (.error .timedOut) wPidLong cpid (some 0)
  assertTrue "pure self_escape_sleep timedOut rejects dir" <|
    !step pOracle wColl emFake escSleep (.error .timedOut) wPidDir cpid (some 0)
  assertTrue "pure self_escape_sleep timedOut rejects symlink" <|
    !step pOracle wColl emFake escSleep (.error .timedOut) wPidSym cpid (some 0)
  assertTrue "pure self_escape_sleep timedOut accepts zombie gc" <|
    step pOracle wColl emFake escSleep (.error .timedOut) wZombieGc cpid (some 0)
  assertTrue "pure self_escape_sleep timedOut rejects live gc" <|
    !step pOracle wColl emFake escSleep (.error .timedOut) wGc cpid (some 0)
  assertTrue "pure self_escape_sleep timedOut rejects zombie child" <|
    !step pOracle wColl emFake escSleep (.error .timedOut) wZombieChild cpid (some 0)

  let escNonFresh : RunSpec := {
    program := b "/bin/p"
    args := #[b "self_escape_sleep", b "/", b "/tmp/d/f", b "10"]
  }
  assertTrue "pure self_escape_sleep non-fresh rejects ok" <|
    !step pOracle wColl emFake escNonFresh (.ok emptyOk) wColl cpid (some 10_000_000)
  assertTrue "pure self_escape_sleep non-fresh rejects exit 3" <|
    !step pOracle wColl emFake escNonFresh (.ok exitThree) wColl cpid
  assertTrue "pure self_escape_sleep non-fresh rejects outputTooLarge" <|
    !step pOracle wColl emFake { escNonFresh with maxOutputBytes := some 0 }
      (.error .outputTooLarge) wColl cpid
  assertTrue "pure self_escape_sleep non-fresh rejects timedOut" <|
    !step pOracle wColl emFake { escNonFresh with timeoutMs := some 0 }
      (.error .timedOut) wColl cpid (some 0)

  let psColl := wColl.procs
  assertTrue "pure freshPidWithPrefix empty returns nextFreshPid"
    ((← freshPidWithPrefix "pure empty" psColl ByteArray.empty) == psColl.nextFreshPid)
  assertTrue "pure freshPidWithPrefix skips self"
    ((← freshPidWithPrefix "pure self" psColl (b "5")) == 50)
  assertTrue "pure freshPidWithPrefix skips self pgid"
    ((← freshPidWithPrefix "pure self pgid" psColl (b "9")) == 90)
  assertTrue "pure freshPidWithPrefix skips pid and pgid 7"
    ((← freshPidWithPrefix "pure pid 7" psColl (b "7")) == 70)
  assertTrue "pure freshPidWithPrefix skips 1 and pid 10"
    ((← freshPidWithPrefix "pure pid 10" psColl (b "1")) == 100)
  assertTrue "pure freshPidWithPrefix skips pgid 20"
    ((← freshPidWithPrefix "pure pgid 20" psColl (b "20")) == 200)
  assertTrue "pure freshPidWithPrefix keeps fresh 2"
    ((← freshPidWithPrefix "pure fresh 2" psColl (b "2")) == 2)

  let tightTable : Std.HashMap Pid Proc :=
    (({} : Std.HashMap Pid Proc).insert 100 { pgid := 1000 })
      |>.insert 10000 { pgid := 100000 }
  let psTight : ProcsState := { self := 10, table := tightTable }
  let gotTight ← freshPidWithPrefix "pure tight" psTight (b "1")
  assertTrue "pure freshPidWithPrefix hits power 2*size+2"
    (psTight.table.size == 2 && gotTight == 1000000 && psTight.isFreshGroup gotTight)

  let validTightTable : Std.HashMap Pid Proc :=
    (({} : Std.HashMap Pid Proc).insert 10 { pgid := 100 })
      |>.insert 1000 { pgid := 10000 }
  let psValidTight : ProcsState := { self := 10, table := validTightTable }
  let gotValidTight ← freshPidWithPrefix "pure valid tight" psValidTight (b "1")
  assertTrue "pure freshPidWithPrefix hits power 2*size+1 on valid state"
    (psValidTight.isValid && gotValidTight == 100000 && psValidTight.isFreshGroup gotValidTight)

  assertFreshPidThrows "zero" psColl (b "0")
  assertFreshPidThrows "leading zero" psColl (b "01")
  assertFreshPidThrows "non-digit" psColl (b "1a")

private def checkPureModelMinOk (pOracle : ChildOracle) (okRes : RunResult)
    (wNoPerm wFake : World) (emNoPerm emFake : ExecMeta) : IO Unit := do
  let defaultMinOracle : ChildOracle := fun _ => .exec (fun r _ => r == okRes)
  assertTrue "pure default minOkNs accepts ok with none elapsed" <|
    step defaultMinOracle wNoPerm emNoPerm { program := b "/bin/p" } (.ok okRes) wNoPerm
  assertTrue "pure default minOkNs accepts ok with some 0 under timeout 0" <|
    step defaultMinOracle wNoPerm emNoPerm { program := b "/bin/p", timeoutMs := some 0 }
      (.ok okRes) wNoPerm (elapsedNs := some 0)

  let fastRes : RunResult := exitThree
  let slowRes : RunResult := emptyOk
  let twoResOracle : ChildOracle := fun _ =>
    .exec (fun r _ => r == fastRes || r == slowRes) [] (fun _ _ => false) (fun _ => true)
      (fun _ => some 5_000_000) (fun r => if r == slowRes then 5_000_000 else 0)
  let twoSpec : RunSpec := { program := b "/bin/p", timeoutMs := none }
  assertTrue "pure per-result minOkNs accepts fast with none" <|
    step twoResOracle wNoPerm emNoPerm twoSpec (.ok fastRes) wNoPerm (elapsedNs := none)
  assertTrue "pure per-result minOkNs accepts fast with some 0" <|
    step twoResOracle wNoPerm emNoPerm twoSpec (.ok fastRes) wNoPerm (elapsedNs := some 0)
  assertTrue "pure per-result minOkNs rejects slow with none" <|
    !step twoResOracle wNoPerm emNoPerm twoSpec (.ok slowRes) wNoPerm (elapsedNs := none)
  assertTrue "pure per-result minOkNs rejects slow with some 0" <|
    !step twoResOracle wNoPerm emNoPerm twoSpec (.ok slowRes) wNoPerm (elapsedNs := some 0)
  assertTrue "pure per-result minOkNs rejects slow with 5ms-1" <|
    !step twoResOracle wNoPerm emNoPerm twoSpec (.ok slowRes) wNoPerm (elapsedNs := some 4_999_999)
  assertTrue "pure per-result minOkNs accepts fast with 5ms" <|
    step twoResOracle wNoPerm emNoPerm twoSpec (.ok fastRes) wNoPerm (elapsedNs := some 5_000_000)
  assertTrue "pure per-result minOkNs accepts slow with 5ms" <|
    step twoResOracle wNoPerm emNoPerm twoSpec (.ok slowRes) wNoPerm (elapsedNs := some 5_000_000)

  let emZeroSlack : ExecMeta := { emNoPerm with timeoutSlackNs := 0 }
  let exact5Oracle : ChildOracle := fun _ => ExecPlan.exact okRes (some 5_000_000) 5_000_000
  let sp4 : RunSpec := { program := b "/bin/p", timeoutMs := some 4 }
  let sp5 : RunSpec := { program := b "/bin/p", timeoutMs := some 5 }
  let sp6 : RunSpec := { program := b "/bin/p", timeoutMs := some 6 }
  let spNone : RunSpec := { program := b "/bin/p", timeoutMs := none }
  for dt in #[none, some 0, some 4_000_000, some 4_999_999, some 5_000_000] do
    assertTrue s!"pure exact5 ms=4 rejects ok at {repr dt}" <|
      !step exact5Oracle wNoPerm emZeroSlack sp4 (.ok okRes) wNoPerm (elapsedNs := dt)
  assertTrue "pure exact5 ms=4 accepts timedOut at 4ms" <|
    step exact5Oracle wNoPerm emZeroSlack sp4 (.error .timedOut) wNoPerm (elapsedNs := some 4_000_000)
  for dt in #[none, some 4_999_999, some 5_000_001] do
    assertTrue s!"pure exact5 ms=5 rejects ok at {repr dt}" <|
      !step exact5Oracle wNoPerm emZeroSlack sp5 (.ok okRes) wNoPerm (elapsedNs := dt)
  assertTrue "pure exact5 ms=5 accepts ok at 5ms" <|
    step exact5Oracle wNoPerm emZeroSlack sp5 (.ok okRes) wNoPerm (elapsedNs := some 5_000_000)
  for dt in #[some 4_999_999, some 6_000_001] do
    assertTrue s!"pure exact5 ms=6 rejects ok at {repr dt}" <|
      !step exact5Oracle wNoPerm emZeroSlack sp6 (.ok okRes) wNoPerm (elapsedNs := dt)
  for dt in #[some 5_000_000, some 6_000_000] do
    assertTrue s!"pure exact5 ms=6 accepts ok at {repr dt}" <|
      step exact5Oracle wNoPerm emZeroSlack sp6 (.ok okRes) wNoPerm (elapsedNs := dt)
  for dt in #[none, some 4_999_999] do
    assertTrue s!"pure exact5 timeout none rejects ok at {repr dt}" <|
      !step exact5Oracle wNoPerm emZeroSlack spNone (.ok okRes) wNoPerm (elapsedNs := dt)
  for dt in #[some 5_000_000, some 100_000_000] do
    assertTrue s!"pure exact5 timeout none accepts ok at {repr dt}" <|
      step exact5Oracle wNoPerm emZeroSlack spNone (.ok okRes) wNoPerm (elapsedNs := dt)

  let cpid := wFake.procs.nextFreshPid
  let tp : AbsPath := ⟨[b "tmp", b "d", b "new"]⟩
  let mkNode (w : World) (n : Node) : World :=
    { w with fs := { w.fs with nodes := w.fs.nodes.insert tp n } }
  let wTouchOk := mkNode wFake (.file ByteArray.empty 0o600)
  let wPidOk := mkNode wFake (.file (b s!"{cpid}\n") 0o600)
  let wPidLiveGc := withGcProc wPidOk cpid
  let variants : Array (String × (String → Array ByteArray) × World × World) := #[
    ("close_stdin_sleep", fun ms => #[b "close_stdin_sleep", b ms], wFake, wFake),
    ("close_io_sleep", fun ms => #[b "close_io_sleep", b ms], wFake, wFake),
    ("touch_sleep", fun ms => #[b "touch_sleep", b "/tmp/d/new", b ms], wTouchOk, wTouchOk),
    ("gc_sleep_fifo pe=0",
      fun ms => #[b "gc_sleep_fifo", b "/tmp/d/new", b "/tmp/d/f", b ms, b "0"], wPidOk, wPidOk),
    ("gc_sleep_fifo pe=1",
      fun ms => #[b "gc_sleep_fifo", b "/tmp/d/new", b "/tmp/d/f", b ms, b "1"], wPidLiveGc, wPidOk),
    ("self_escape_sleep",
      fun ms => #[b "self_escape_sleep", b "/tmp/d/new", b "/tmp/d/f", b ms], wPidOk, wPidOk)
  ]
  for (lbl, mkArgs, wOk, wTmo) in variants do
    let spForge : RunSpec := { program := b "/bin/p", args := mkArgs "30000", timeoutMs := some 50 }
    for dt in #[none, some 0, some 50_000_000, some 10_050_000_000, some 30_000_000_000] do
      assertTrue s!"pure minOk {lbl} forged ok rejected at {repr dt}" <|
        !step pOracle wFake emFake spForge (.ok emptyOk) wOk cpid dt
    assertTrue s!"pure minOk {lbl} timedOut accepted at 50ms" <|
      step pOracle wFake emFake spForge (.error .timedOut) wTmo cpid (some 50_000_000)
    for tmo in #[none, some 0] do
      let sp10 : RunSpec := { program := b "/bin/p", args := mkArgs "10", timeoutMs := tmo }
      assertTrue s!"pure minOk {lbl} 10ms tmo={repr tmo} rejects none" <|
        !step pOracle wFake emFake sp10 (.ok emptyOk) wOk cpid none
      assertTrue s!"pure minOk {lbl} 10ms tmo={repr tmo} rejects 10ms-1" <|
        !step pOracle wFake emFake sp10 (.ok emptyOk) wOk cpid (some 9_999_999)
      assertTrue s!"pure minOk {lbl} 10ms tmo={repr tmo} accepts 10ms" <|
        step pOracle wFake emFake sp10 (.ok emptyOk) wOk cpid (some 10_000_000)
    let sp0None : RunSpec := { program := b "/bin/p", args := mkArgs "0", timeoutMs := none }
    let sp0Zero : RunSpec := { program := b "/bin/p", args := mkArgs "0", timeoutMs := some 0 }
    assertTrue s!"pure minOk {lbl} 0ms none accepts none" <|
      step pOracle wFake emFake sp0None (.ok emptyOk) wOk cpid none
    assertTrue s!"pure minOk {lbl} 0ms timeout 0 accepts some 0" <|
      step pOracle wFake emFake sp0Zero (.ok emptyOk) wOk cpid (some 0)

  for (lbl, args) in #[
    ("gc_sleep_fifo pe=0", #[b "gc_sleep_fifo", b "/tmp/d/new", b "/tmp/d/f", b "30000", b "0"]),
    ("gc_sleep_fifo pe=1", #[b "gc_sleep_fifo", b "/tmp/d/new", b "/tmp/d/f", b "30000", b "1"]),
    ("self_escape_sleep", #[b "self_escape_sleep", b "/tmp/d/new", b "/tmp/d/f", b "30000"])
  ] do
    assertTrue s!"pure minOk {lbl} exit 3 accepts none" <|
      step pOracle wFake emFake { program := b "/bin/p", args, timeoutMs := none }
        (.ok exitThree) wFake cpid none
    assertTrue s!"pure minOk {lbl} exit 3 accepts some 0 under timeout 0" <|
      step pOracle wFake emFake { program := b "/bin/p", args, timeoutMs := some 0 }
        (.ok exitThree) wFake cpid (some 0)

  let belowLimitNs : Nat := 4_611_686_018_427_000_000
  let clampCases : Array (String × String × Nat) := #[
    ("below 2^62", "4611686018427", belowLimitNs),
    ("above 2^62", "4611686018428", Clock.sleepNanosLimit),
    ("u64 max", "18446744073709551615", Clock.sleepNanosLimit)
  ]
  for (lbl, mkArgs, wOk, _) in variants do
    for (cLbl, msStr, wantNs) in clampCases do
      let spC : RunSpec := { program := b "/bin/p", args := mkArgs msStr, timeoutMs := none }
      assertTrue s!"pure minOk clamp {lbl} {cLbl} rejects none" <|
        !step pOracle wFake emFake spC (.ok emptyOk) wOk cpid none
      assertTrue s!"pure minOk clamp {lbl} {cLbl} rejects bound-1" <|
        !step pOracle wFake emFake spC (.ok emptyOk) wOk cpid (some (wantNs - 1))
      assertTrue s!"pure minOk clamp {lbl} {cLbl} accepts bound" <|
        step pOracle wFake emFake spC (.ok emptyOk) wOk cpid (some wantNs)

  assertTrue "pure minOk echo accepts none" <|
    step pOracle wFake emFake { program := b "/bin/p", args := #[b "echo"], stdin := b "hi" }
      (.ok { emptyOk with stdout := b "hi" }) wFake cpid none
  assertTrue "pure minOk gc_bg_fifo 30000 accepts none" <|
    step pOracle wFake emFake
      { program := b "/bin/p",
        args := #[b "gc_bg_fifo", b "/tmp/d/f", b "/tmp/d/s", b "/tmp/d/m", b "30000"] }
      (.ok emptyOk) (withGcProc wFake cpid) cpid none

private def checkPureModelTimeoutBounds (pOracle okOracle loadNotExec alwaysTimedOutOracle : ChildOracle)
    (okRes : RunResult) (wNoPerm wFake : World) (emNoPerm emFake : ExecMeta) : IO Unit := do
  let mayLoadNotExec : ChildOracle :=
    fun _ => .exec (fun r _ => r == okRes) [.notExecutable]
  let bound50 := 50_000_000 + emNoPerm.timeoutSlackNs
  let boundCases : Array (String × ChildOracle × RunSpec × Except ProcessError RunResult) := #[
    ("ok", okOracle, { program := b "/bin/p", timeoutMs := some 50 }, .ok okRes),
    ("outputTooLarge", okOracle,
      { program := b "/bin/p", maxOutputBytes := some 1, timeoutMs := some 50 },
      .error .outputTooLarge),
    ("pre-exec notFound", rejectOracle,
      { program := b "/bin/missing", timeoutMs := some 50 }, .error .notFound),
    ("loadErr", loadNotExec,
      { program := b "/bin/p", timeoutMs := some 50 }, .error .notExecutable),
    ("mayLoadErr", mayLoadNotExec,
      { program := b "/bin/p", timeoutMs := some 50 }, .error .notExecutable),
    ("pre-validation invalidInput", rejectOracle,
      { program := b "relative", timeoutMs := some 50 }, .error .invalidInput),
    ("timedOut", okOracle,
      { program := b "/bin/p", timeoutMs := some 50 }, .error .timedOut)
  ]
  for (lbl, orc, sp, out) in boundCases do
    assertTrue s!"pure timeout bound {lbl} rejects none elapsed" <|
      !step orc wNoPerm emNoPerm sp out wNoPerm (elapsedNs := none)
    assertTrue s!"pure timeout bound {lbl} accepts exact upper bound" <|
      step orc wNoPerm emNoPerm sp out wNoPerm (elapsedNs := some bound50)
    assertTrue s!"pure timeout bound {lbl} rejects upper bound + 1" <|
      !step orc wNoPerm emNoPerm sp out wNoPerm (elapsedNs := some (bound50 + 1))

  for (lbl, orc, prog) in #[
    ("pre-exec", rejectOracle, b "/bin/missing"),
    ("loadErr", loadNotExec, b "/bin/p")
  ] do
    assertTrue s!"pure {lbl} timedOut accepts some 10000" <|
      step orc wNoPerm emNoPerm { program := prog, timeoutMs := some 10000 }
        (.error .timedOut) wNoPerm (elapsedNs := some 10_000_000_000)
    assertTrue s!"pure {lbl} timedOut rejects some 10001" <|
      !step orc wNoPerm emNoPerm { program := prog, timeoutMs := some 10001 }
        (.error .timedOut) wNoPerm (elapsedNs := some 10_001_000_000)

  let defaultWorkOracle : ChildOracle :=
    fun _ => .exec (fun _ _ => false) [] (fun _ _ => false) (fun _ => true)
  assertTrue "pure default maxWorkNs accepts timedOut within slack" <|
    step defaultWorkOracle wNoPerm emNoPerm { program := b "/bin/p", timeoutMs := some 10000 }
      (.error .timedOut) wNoPerm (elapsedNs := some 10_000_000_000)
  assertTrue "pure default maxWorkNs rejects timedOut past slack" <|
    !step defaultWorkOracle wNoPerm emNoPerm { program := b "/bin/p", timeoutMs := some 15000 }
      (.error .timedOut) wNoPerm (elapsedNs := some 15_000_000_000)

  let emZeroSlack : ExecMeta := { emNoPerm with timeoutSlackNs := 0 }
  checkValid "pure emZeroSlack" (wNoPerm, emZeroSlack)
  let work5Oracle : ChildOracle := fun _ => ExecPlan.exact okRes (some 5_000_000)
  let sp5 : RunSpec := { program := b "/bin/p", timeoutMs := some 5 }
  let sp6 : RunSpec := { program := b "/bin/p", timeoutMs := some 6 }
  assertTrue "pure zero-slack work5 ms=5 accepts timedOut at 5ms" <|
    step work5Oracle wNoPerm emZeroSlack sp5 (.error .timedOut) wNoPerm (elapsedNs := some 5_000_000)
  assertTrue "pure zero-slack work5 ms=5 accepts ok at 5ms" <|
    step work5Oracle wNoPerm emZeroSlack sp5 (.ok okRes) wNoPerm (elapsedNs := some 5_000_000)
  assertTrue "pure zero-slack work5 ms=5 rejects timedOut at 5ms-1" <|
    !step work5Oracle wNoPerm emZeroSlack sp5 (.error .timedOut) wNoPerm (elapsedNs := some 4_999_999)
  assertTrue "pure zero-slack work5 ms=5 rejects timedOut at 5ms+1" <|
    !step work5Oracle wNoPerm emZeroSlack sp5 (.error .timedOut) wNoPerm (elapsedNs := some 5_000_001)
  assertTrue "pure zero-slack work5 ms=5 rejects ok at 5ms+1" <|
    !step work5Oracle wNoPerm emZeroSlack sp5 (.ok okRes) wNoPerm (elapsedNs := some 5_000_001)
  assertTrue "pure zero-slack work5 ms=6 rejects timedOut at 6ms" <|
    !step work5Oracle wNoPerm emZeroSlack sp6 (.error .timedOut) wNoPerm (elapsedNs := some 6_000_000)
  assertTrue "pure zero-slack work5 ms=6 accepts ok at 6ms" <|
    step work5Oracle wNoPerm emZeroSlack sp6 (.ok okRes) wNoPerm (elapsedNs := some 6_000_000)

  assertTrue "pure ignore-timeout witness rejected" <|
    !step pOracle wFake emFake
      { program := b "/bin/p", args := #[b "close_stdin_sleep", b "30000"], timeoutMs := some 50 }
      (.ok emptyOk) wFake (elapsedNs := some 30_000_000_000)

  let t15 := some 15_000_000_000
  let alwaysTmoCases : Array (String × ChildOracle × RunSpec) := #[
    ("echo small", pOracle,
      { program := b "/bin/p", args := #[b "echo"], stdin := b "hi", timeoutMs := some 15000 }),
    ("close_stdin_sleep 5", pOracle,
      { program := b "/bin/p", args := #[b "close_stdin_sleep", b "5"], timeoutMs := some 15000 }),
    ("close_io_sleep 5", pOracle,
      { program := b "/bin/p", args := #[b "close_io_sleep", b "5"], timeoutMs := some 15000 }),
    ("touch_sleep 5", pOracle,
      { program := b "/bin/p", args := #[b "touch_sleep", b "/tmp/d/new", b "5"],
        timeoutMs := some 15000 }),
    ("gc_sleep_fifo 5", pOracle,
      { program := b "/bin/p", args := #[b "gc_sleep_fifo", b "/tmp/d/new", b "/tmp/d/f", b "5", b "0"],
        timeoutMs := some 15000 }),
    ("self_escape_sleep 5", pOracle,
      { program := b "/bin/p", args := #[b "self_escape_sleep", b "/tmp/d/new", b "/tmp/d/f", b "5"],
        timeoutMs := some 15000 }),
    ("flood_out cap 16", pOracle,
      { program := b "/bin/p", args := #[b "flood_out"], maxOutputBytes := some 16,
        timeoutMs := some 15000 }),
    ("missing", rejectOracle,
      { program := b "/bin/missing", timeoutMs := some 15000 })
  ]
  for (lbl, orc, sp) in alwaysTmoCases do
    assertTrue s!"pure always-timeout witness {lbl} rejected" <|
      !step orc wFake emFake sp (.error .timedOut) wFake (elapsedNs := t15)

  for (lbl, args) in #[
    ("close_stdin_sleep 5000", #[b "close_stdin_sleep", b "5000"]),
    ("close_io_sleep 5000", #[b "close_io_sleep", b "5000"]),
    ("touch_sleep 5000", #[b "touch_sleep", b "/tmp/d/new", b "5000"]),
    ("gc_sleep_fifo 5000", #[b "gc_sleep_fifo", b "/tmp/d/new", b "/tmp/d/f", b "5000", b "0"]),
    ("self_escape_sleep 5000", #[b "self_escape_sleep", b "/tmp/d/new", b "/tmp/d/f", b "5000"])
  ] do
    assertTrue s!"pure {lbl} timedOut accepts some 15000" <|
      step pOracle wFake emFake { program := b "/bin/p", args, timeoutMs := some 15000 }
        (.error .timedOut) wFake (elapsedNs := t15)
    assertTrue s!"pure {lbl} timedOut rejects some 15001" <|
      !step pOracle wFake emFake { program := b "/bin/p", args, timeoutMs := some 15001 }
        (.error .timedOut) wFake (elapsedNs := some 15_001_000_000)

  let floodUncapped : RunSpec :=
    { program := b "/bin/p", args := #[b "flood_out"], maxOutputBytes := none,
      timeoutMs := some 15000 }
  assertTrue "pure flood_out uncapped accepts 15s" <|
    step pOracle wFake emFake floodUncapped (.error .timedOut) wFake (elapsedNs := t15)
  assertTrue "pure flood_out uncapped accepts 25s" <|
    step pOracle wFake emFake floodUncapped (.error .timedOut) wFake
      (elapsedNs := some 25_000_000_000)
  assertTrue "pure flood_out uncapped rejects 15s-1" <|
    !step pOracle wFake emFake floodUncapped (.error .timedOut) wFake
      (elapsedNs := some 14_999_999_999)
  assertTrue "pure flood_out uncapped rejects 25s+1" <|
    !step pOracle wFake emFake floodUncapped (.error .timedOut) wFake
      (elapsedNs := some 25_000_000_001)
  assertTrue "pure flood_out uncapped rejects none" <|
    !step pOracle wFake emFake floodUncapped (.error .timedOut) wFake (elapsedNs := none)
  assertTrue "pure flood_out cap 1MiB rejects timedOut" <|
    !step pOracle wFake emFake { floodUncapped with maxOutputBytes := some 1048576 }
      (.error .timedOut) wFake (elapsedNs := t15)
  assertTrue "pure flood_out cap 1MiB+1 accepts timedOut" <|
    step pOracle wFake emFake { floodUncapped with maxOutputBytes := some 1048577 }
      (.error .timedOut) wFake (elapsedNs := t15)

  let smallMaxStdin := repByte 0x61 2097152
  let bigStdin := repByte 0x61 2097153
  let fwsBase : RunSpec :=
    { program := b "/bin/p", args := #[b "flood_while_stdin"], timeoutMs := some 15000 }
  assertTrue "pure flood_while_stdin uncapped accepts timedOut" <|
    step pOracle wFake emFake { fwsBase with stdin := b "x", maxOutputBytes := none }
      (.error .timedOut) wFake (elapsedNs := t15)
  assertTrue "pure flood_while_stdin big stdin cap 16 accepts timedOut" <|
    step pOracle wFake emFake { fwsBase with stdin := bigStdin, maxOutputBytes := some 16 }
      (.error .timedOut) wFake (elapsedNs := t15)
  assertTrue "pure flood_while_stdin small stdin cap 1MiB+1 accepts timedOut" <|
    step pOracle wFake emFake { fwsBase with stdin := b "x", maxOutputBytes := some 1048577 }
      (.error .timedOut) wFake (elapsedNs := t15)
  assertTrue "pure flood_while_stdin small stdin cap 16 rejects timedOut" <|
    !step pOracle wFake emFake { fwsBase with stdin := b "x", maxOutputBytes := some 16 }
      (.error .timedOut) wFake (elapsedNs := t15)
  assertTrue "pure flood_while_stdin 2MiB stdin cap 1MiB rejects timedOut" <|
    !step pOracle wFake emFake { fwsBase with stdin := smallMaxStdin, maxOutputBytes := some 1048576 }
      (.error .timedOut) wFake (elapsedNs := t15)

  let echoBase : RunSpec := { program := b "/bin/p", args := #[b "echo"], timeoutMs := some 15000 }
  assertTrue "pure echo big stdin uncapped accepts timedOut" <|
    step pOracle wFake emFake { echoBase with stdin := bigStdin, maxOutputBytes := none }
      (.error .timedOut) wFake (elapsedNs := t15)
  assertTrue "pure echo big stdin cap 1MiB+1 accepts timedOut" <|
    step pOracle wFake emFake { echoBase with stdin := bigStdin, maxOutputBytes := some 1048577 }
      (.error .timedOut) wFake (elapsedNs := t15)
  assertTrue "pure echo big stdin cap 16 rejects timedOut" <|
    !step pOracle wFake emFake { echoBase with stdin := bigStdin, maxOutputBytes := some 16 }
      (.error .timedOut) wFake (elapsedNs := t15)
  assertTrue "pure echo big stdin cap 1MiB rejects timedOut" <|
    !step pOracle wFake emFake { echoBase with stdin := bigStdin, maxOutputBytes := some 1048576 }
      (.error .timedOut) wFake (elapsedNs := t15)
  assertTrue "pure echo 2MiB stdin uncapped rejects timedOut" <|
    !step pOracle wFake emFake { echoBase with stdin := smallMaxStdin, maxOutputBytes := none }
      (.error .timedOut) wFake (elapsedNs := t15)

  assertTrue "pure args 4096 elems rejects timedOut" <|
    !step pOracle wFake emFake
      { program := b "/bin/p", args := #[b "args"] ++ Array.replicate 4095 (b ""),
        timeoutMs := some 15000 }
      (.error .timedOut) wFake (elapsedNs := t15)
  assertTrue "pure args 4097 elems cap 16 accepts timedOut" <|
    step pOracle wFake emFake
      { program := b "/bin/p", args := #[b "args"] ++ Array.replicate 4096 (b ""),
        maxOutputBytes := some 16, timeoutMs := some 15000 }
      (.error .timedOut) wFake (elapsedNs := t15)
  assertTrue "pure args 2MiB rendered rejects timedOut" <|
    !step pOracle wFake emFake
      { program := b "/bin/p", args := #[b "args", repByte 0x61 2097151], timeoutMs := some 15000 }
      (.error .timedOut) wFake (elapsedNs := t15)
  assertTrue "pure args 2MiB+1 rendered cap 16 accepts timedOut" <|
    step pOracle wFake emFake
      { program := b "/bin/p", args := #[b "args", smallMaxStdin],
        maxOutputBytes := some 16, timeoutMs := some 15000 }
      (.error .timedOut) wFake (elapsedNs := t15)

  assertTrue "pure env 4096 pairs rejects timedOut" <|
    !step pOracle wFake emFake
      { program := b "/bin/p", args := #[b "env"],
        env := some (Array.replicate 4096 (b "K", b "")), timeoutMs := some 15000 }
      (.error .timedOut) wFake (elapsedNs := t15)
  assertTrue "pure env 4097 pairs cap 16 accepts timedOut" <|
    step pOracle wFake emFake
      { program := b "/bin/p", args := #[b "env"],
        env := some (Array.replicate 4097 (b "K", b "")),
        maxOutputBytes := some 16, timeoutMs := some 15000 }
      (.error .timedOut) wFake (elapsedNs := t15)
  assertTrue "pure env 2MiB rendered rejects timedOut" <|
    !step pOracle wFake emFake
      { program := b "/bin/p", args := #[b "env"],
        env := some #[(b "K", repByte 0x61 2097149)], timeoutMs := some 15000 }
      (.error .timedOut) wFake (elapsedNs := t15)
  assertTrue "pure env 2MiB+1 rendered cap 16 accepts timedOut" <|
    step pOracle wFake emFake
      { program := b "/bin/p", args := #[b "env"],
        env := some #[(b "K", repByte 0x61 2097150)],
        maxOutputBytes := some 16, timeoutMs := some 15000 }
      (.error .timedOut) wFake (elapsedNs := t15)

  let corsBase : RunSpec :=
    { program := b "/bin/p", args := #[b "close_out_read_stdin", b "/tmp/d/new"],
      timeoutMs := some 15000 }
  assertTrue "pure close_out_read_stdin big stdin cap 16 accepts timedOut" <|
    step pOracle wFake emFake { corsBase with stdin := bigStdin, maxOutputBytes := some 16 }
      (.error .timedOut) wFake (elapsedNs := t15)
  assertTrue "pure close_out_read_stdin 2MiB stdin rejects timedOut" <|
    !step pOracle wFake emFake { corsBase with stdin := smallMaxStdin, maxOutputBytes := none }
      (.error .timedOut) wFake (elapsedNs := t15)
  assertTrue "pure close_out_read_stdin small stdin rejects timedOut" <|
    !step pOracle wFake emFake { corsBase with stdin := b "x", maxOutputBytes := none }
      (.error .timedOut) wFake (elapsedNs := t15)

  assertTrue "pure timeoutMs none ok accepts elapsedNs none" <|
    step okOracle wNoPerm emNoPerm { program := b "/bin/p", timeoutMs := none }
      (.ok okRes) wNoPerm (elapsedNs := none)
  assertTrue "pure timeoutMs none err accepts elapsedNs none" <|
    step rejectOracle wNoPerm emNoPerm { program := b "/bin/missing", timeoutMs := none }
      (.error .notFound) wNoPerm (elapsedNs := none)
  assertTrue "pure timeoutMs none rejects timedOut even with elapsedNs some 0" <|
    !step alwaysTimedOutOracle wNoPerm emNoPerm { program := b "/bin/p", timeoutMs := none }
      (.error .timedOut) wNoPerm (elapsedNs := some 0)

  for (lbl, mkArgs) in #[
    ("dual", (fun a c => #[b "dual", b a, b c] : String → String → Array ByteArray)),
    ("touch_dual", fun a c => #[b "touch_dual", b "/tmp/d/new", b a, b c])
  ] do
    assertTrue s!"pure {lbl} 4MiB uncapped rejects timedOut" <|
      !step pOracle wFake emFake
        { program := b "/bin/p", args := mkArgs "2097152" "2097152", timeoutMs := some 15000 }
        (.error .timedOut) wFake (elapsedNs := t15)
    assertTrue s!"pure {lbl} 4MiB+1 uncapped accepts timedOut" <|
      step pOracle wFake emFake
        { program := b "/bin/p", args := mkArgs "2097152" "2097153", timeoutMs := some 15000 }
        (.error .timedOut) wFake (elapsedNs := t15)
    assertTrue s!"pure {lbl} 4MiB+1 cap 1MiB rejects timedOut" <|
      !step pOracle wFake emFake
        { program := b "/bin/p", args := mkArgs "2097152" "2097153",
          maxOutputBytes := some 1048576, timeoutMs := some 15000 }
        (.error .timedOut) wFake (elapsedNs := t15)
    assertTrue s!"pure {lbl} 4MiB+1 cap 1MiB+1 accepts timedOut" <|
      step pOracle wFake emFake
        { program := b "/bin/p", args := mkArgs "2097152" "2097153",
          maxOutputBytes := some 1048577, timeoutMs := some 15000 }
        (.error .timedOut) wFake (elapsedNs := t15)

  assertTrue "pure gc_bg_fifo rejects timedOut at 15s" <|
    !step pOracle wFake emFake
      { program := b "/bin/p",
        args := #[b "gc_bg_fifo", b "/tmp/d/f", b "/tmp/d/s", b "/tmp/d/m", b "30000"],
        timeoutMs := some 15000 }
      (.error .timedOut) wFake (elapsedNs := t15)
  for (lbl, args) in #[
    ("gc_flood_fifo", #[b "gc_flood_fifo", b "/tmp/d/f", b "30000", b "0"]),
    ("self_escape_flood", #[b "self_escape_flood", b "/tmp/d/new", b "/tmp/d/f", b "30000"])
  ] do
    assertTrue s!"pure {lbl} uncapped accepts timedOut" <|
      step pOracle wFake emFake { program := b "/bin/p", args, timeoutMs := some 15000 }
        (.error .timedOut) wFake (elapsedNs := t15)
    assertTrue s!"pure {lbl} cap 1MiB rejects timedOut" <|
      !step pOracle wFake emFake
        { program := b "/bin/p", args, maxOutputBytes := some 1048576, timeoutMs := some 15000 }
        (.error .timedOut) wFake (elapsedNs := t15)
    assertTrue s!"pure {lbl} cap 1MiB+1 accepts timedOut" <|
      step pOracle wFake emFake
        { program := b "/bin/p", args, maxOutputBytes := some 1048577, timeoutMs := some 15000 }
        (.error .timedOut) wFake (elapsedNs := t15)
  checkPureModelMinOk pOracle okRes wNoPerm wFake emNoPerm emFake

private def checkPureExecCallStdin (wNoPerm : World) (emNoPerm : ExecMeta)
    (okRes : RunResult) : IO Unit := do
  let parentIn : InStream := { unread := b "parent-in", eof := false, closed := true }
  let parentOut : OutStream := { written := b "parent-out", closed := true }
  let parentErr : OutStream := { written := b "parent-err", closed := false }
  let wParent : World :=
    match wNoPerm.procs.selfProc? with
    | some p =>
      let p' : Proc := { p with stdin := parentIn, stdout := parentOut, stderr := parentErr }
      let tbl := wNoPerm.procs.table.insert wNoPerm.procs.self p'
      { wNoPerm with procs := { wNoPerm.procs with table := tbl } }
    | none => wNoPerm
  checkValid "pure execCall stdin parent world" (wParent, emNoPerm)
  let mkChild (call : ExecCall) : World :=
    { fs := call.fs, procs := { call.procs with self := call.childPid } }
  let withChildStdin (call : ExecCall) (s : InStream) : ExecCall :=
    match call.procs.table.get? call.childPid with
    | some p =>
      let tbl := call.procs.table.insert call.childPid { p with stdin := s }
      { call with procs := { call.procs with table := tbl } }
    | none => call
  let runCheck (stdin : ByteArray) (pred : ExecCall → Bool) : Bool :=
    let o : ChildOracle := fun call =>
      if execCallValid call && pred call then ExecPlan.exact okRes
      else .exec fun _ _ => false
    step o wParent emNoPerm { program := b "/bin/p", stdin } (.ok okRes) wParent
  assertTrue "pure empty stdin reads eof and rejects nonempty or closed" <|
    runCheck ByteArray.empty fun call =>
      let wChild := mkChild call
      (Stdio.Model.step wChild (.readStdin 0) (.read ByteArray.empty)).isSome &&
        (Stdio.Model.step wChild (.readStdin 16) (.read ByteArray.empty)).isSome &&
        (Stdio.Model.step wChild (.readStdin 0) (.read (b "a"))).isNone &&
        (Stdio.Model.step wChild (.readStdin 16) (.read (b "a"))).isNone &&
        (Stdio.Model.step wChild (.readStdin 0) .closed).isNone &&
        (Stdio.Model.step wChild (.readStdin 16) .closed).isNone
  assertTrue "pure nonempty stdin steps chunks then eof and rejects bad reads" <|
    runCheck (b "abcdef") fun call =>
      let wChild := mkChild call
      let badStart :=
        (Stdio.Model.step wChild (.readStdin 2) (.read (b "ac"))).isNone &&
          (Stdio.Model.step wChild (.readStdin 4) (.read ByteArray.empty)).isNone &&
          (Stdio.Model.step wChild (.readStdin 4) .closed).isNone
      match Stdio.Model.step wChild (.readStdin 2) (.read (b "ab")) with
      | none => false
      | some w1 =>
        let badMid :=
          (Stdio.Model.step w1 (.readStdin 4) (.read (b "cdex"))).isNone &&
            (Stdio.Model.step w1 (.readStdin 4) (.read ByteArray.empty)).isNone
        let remOk :=
          w1.isValid &&
            w1.procs.selfProc?.map (·.stdin) == some { unread := b "cdef", eof := true }
        match Stdio.Model.step w1 (.readStdin 10) (.read (b "cdef")) with
        | none => false
        | some w2 =>
          badStart && badMid && remOk &&
            (Stdio.Model.step w2 (.readStdin 4) (.read ByteArray.empty)).isSome &&
            (Stdio.Model.step w2 (.readStdin 4) (.read (b "x"))).isNone
  assertTrue "pure child stdout and stderr accept writes" <|
    runCheck (b "abcdef") fun call =>
      let wChild := mkChild call
      match Stdio.Model.step wChild (.writeStdout (b "out")) .written with
      | none => false
      | some w1 =>
        match Stdio.Model.step w1 (.writeStderr (b "err")) .written with
        | none => false
        | some w2 =>
          w2.isValid &&
            w2.procs.selfProc?.map (fun p => (p.stdout, p.stderr)) ==
              some ({ written := b "out", closed := false },
                { written := b "err", closed := false })
  assertTrue "pure execCall preserves non-default parent streams" <|
    runCheck (b "abcdef") fun call =>
      match call.procs.selfProc? with
      | some p => p.stdin == parentIn && p.stdout == parentOut && p.stderr == parentErr
      | none => false
  assertTrue "pure execCallValid rejects eof false and mismatched stdin unread" <|
    runCheck ByteArray.empty (fun call =>
      !execCallValid (withChildStdin call { unread := ByteArray.empty, eof := false }) &&
        !execCallValid (withChildStdin call { unread := b "x", eof := true })) &&
      runCheck (b "abcdef") (fun call =>
        !execCallValid (withChildStdin call { unread := call.stdin, eof := false }) &&
          !execCallValid (withChildStdin call { unread := b "abc", eof := true }))
  assertTrue "pure externalStep stdin truncation allows eof after prefix read" <|
    runCheck (b "abcdef") fun call =>
      let wChild := mkChild call
      match Stdio.Model.step wChild (.readStdin 2) (.read (b "ab")) with
      | none => false
      | some w1 =>
        match w1.procs.selfProc? with
        | none => false
        | some p =>
          let pTrunc : Proc :=
            { p with stdin := { p.stdin with unread := ByteArray.empty, eof := true } }
          let tbl := w1.procs.table.insert w1.procs.self pTrunc
          let wTrunc : World := { w1 with procs := { w1.procs with table := tbl } }
          World.externalStep w1 wTrunc &&
            (Stdio.Model.step wTrunc (.readStdin 4) (.read ByteArray.empty)).isSome &&
            (Stdio.Model.step wTrunc (.readStdin 4) (.read (b "c"))).isNone

private def checkPureExecCallDeadCwds (dPath : AbsPath) (wNoPerm : World) (emNoPerm : ExecMeta)
    (envRecreated : Env) (emDead : ExecMeta) (okRes : RunResult) (okOracle : ChildOracle) :
    IO Unit := do
  let cwdStateOracle (wantCwd : AbsPath) (wantParentDead wantChildDead : Bool) : ChildOracle :=
    fun call =>
      let wChild : World := { fs := call.fs, procs := { call.procs with self := call.childPid } }
      let expected : Fs.Model.Outcome :=
        if wantChildDead then .err .notFound else .bytes (Fs.Model.renderAbsPath wantCwd)
      if execCallValid call && call.childCwd == wantCwd &&
          call.host.fs.deadCwds.contains call.procs.self == wantParentDead &&
          call.host.fs.deadCwds.contains call.childPid == wantChildDead &&
          (Fs.Model.step wChild call.host.fs .cwd expected).isSome then
        ExecPlan.exact okRes
      else .exec fun _ _ => false
  let assertCwdCase (tag : String) (w : World) (em : ExecMeta) (cwd : Option ByteArray)
      (wantCwd : AbsPath) (wantParentDead wantChildDead : Bool) : IO Unit := do
    let sp : RunSpec := { program := b "/bin/p", cwd }
    assertTrue s!"{tag} accepts" <|
      step (cwdStateOracle wantCwd wantParentDead wantChildDead) w em sp (.ok okRes) w
    assertTrue s!"{tag} rejects flipped parent" <|
      !step (cwdStateOracle wantCwd (!wantParentDead) wantChildDead) w em sp (.ok okRes) w
    assertTrue s!"{tag} rejects flipped child" <|
      !step (cwdStateOracle wantCwd wantParentDead (!wantChildDead)) w em sp (.ok okRes) w
  let tmpPath : AbsPath := ⟨[b "tmp"]⟩
  let wAbsent : World := {
    envRecreated.1 with
    fs := { envRecreated.1.fs with nodes := envRecreated.1.fs.nodes.erase dPath }
  }
  let emAbsent : ExecMeta := {
    emDead with
    fs := { emDead.fs with owners := emDead.fs.owners.erase dPath }
  }
  checkValid "pure absent dead cwd" (wAbsent, emAbsent)
  assertCwdCase "pure live cwd=none" wNoPerm emNoPerm none dPath false false
  assertCwdCase "pure recreated dead cwd=none" envRecreated.1 emDead none dPath true true
  assertCwdCase "pure recreated dead cwd=some" envRecreated.1 emDead (some (b "/tmp/d")) dPath true false
  assertCwdCase "pure absent dead cwd=none" wAbsent emAbsent none dPath true true
  assertCwdCase "pure absent dead cwd=some" wAbsent emAbsent (some (b "/tmp")) tmpPath true false
  let envSplitOracle : ChildOracle := fun call =>
    if execCallValid call &&
        call.procs.selfProc?.map (·.env) == some #[⟨b "K", b "V"⟩] &&
        (call.procs.table.get? call.childPid).map (·.env) == some #[⟨b "X", b "1"⟩] then
      ExecPlan.exact okRes
    else .exec fun _ _ => false
  assertTrue "pure env=some updates child preserves parent" <|
    step envSplitOracle wNoPerm emNoPerm
      { program := b "/bin/p", env := some #[(b "X", b "1")] } (.ok okRes) wNoPerm
  assertTrue "pure env=none keeps parent env for child" <|
    !step envSplitOracle wNoPerm emNoPerm
      { program := b "/bin/p", env := none } (.ok okRes) wNoPerm
  let wGap : World := {
    wAbsent with
    procs := { wAbsent.procs with table := wAbsent.procs.table.insert 5 { cwd := dPath, pgid := 5 } }
  }
  let emGap : ExecMeta := {
    emAbsent with
    fs := { emAbsent.fs with deadCwds := emAbsent.fs.deadCwds.insert 5 }
  }
  checkValid "pure gap childPid world" (wGap, emGap)
  assertTrue "pure gap nextFreshPid is 6" (wGap.procs.nextFreshPid == 6)
  let gapOracle (wantChildDead : Bool) : ChildOracle := fun call =>
    if execCallValid call && call.childPid == 2 &&
        call.procs.table.get? 5 == some { cwd := dPath, pgid := 5 } &&
        call.host.fs.deadCwds.contains 0 &&
        call.host.fs.deadCwds.contains 5 &&
        call.host.fs.deadCwds.contains 2 == wantChildDead then
      ExecPlan.exact okRes
    else .exec fun _ _ => false
  assertTrue "pure gap childPid 2 cwd=some preserves parent and peer" <|
    step (gapOracle false) wGap emGap
      { program := b "/bin/p", cwd := some (b "/tmp") } (.ok okRes) wGap 2
  assertTrue "pure gap childPid 2 cwd=none marks child dead" <|
    step (gapOracle true) wGap emGap
      { program := b "/bin/p", cwd := none } (.ok okRes) wGap 2
  assertTrue "pure gap childPid 5 rejected" <|
    !step okOracle wGap emGap
      { program := b "/bin/p", cwd := some (b "/tmp") } (.ok okRes) wGap 5
  checkPureExecCallStdin wNoPerm emNoPerm okRes

private def checkPureSharedLocks (dPath : AbsPath) (wNoPerm : World) (emNoPerm : ExecMeta)
    (badSpec : RunSpec) : IO Unit := do
  let mkShared (owners : List LockOwner) : World :=
    let s := owners.foldl (init := ({} : Std.HashSet LockOwner)) fun acc o => acc.insert o
    { wNoPerm with fs := { wNoPerm.fs with locks := wNoPerm.fs.locks.insert dPath (.shared s) } }
  let wShared12 := mkShared [1, 2]
  let wShared21 := mkShared [2, 1]
  let wShared1 := mkShared [1]
  let wShared13 := mkShared [1, 3]
  checkValid "pure shared 12" (wShared12, emNoPerm)
  checkValid "pure shared 21" (wShared21, emNoPerm)
  checkValid "pure shared 1" (wShared1, emNoPerm)
  checkValid "pure shared 13" (wShared13, emNoPerm)
  assertTrue "pure shared {1,2}=={2,1}" <|
    step rejectOracle wShared12 emNoPerm badSpec (.error .invalidInput) wShared21
  assertTrue "pure shared {1,2}!={1}" <|
    !step rejectOracle wShared12 emNoPerm badSpec (.error .invalidInput) wShared1
  assertTrue "pure shared {1}!={1,2}" <|
    !step rejectOracle wShared1 emNoPerm badSpec (.error .invalidInput) wShared12
  assertTrue "pure shared {1,2}!={1,3}" <|
    !step rejectOracle wShared12 emNoPerm badSpec (.error .invalidInput) wShared13

private def checkPureAbsentPwd (dPath : AbsPath) (pOracle : ChildOracle) (wFake : World)
    (emFakeDead : ExecMeta) (pwdRes : RunResult) : IO Unit := do
  let wFakeAbsent : World := {
    wFake with
    fs := { wFake.fs with nodes := wFake.fs.nodes.erase dPath }
  }
  let emFakeAbsent : ExecMeta := {
    emFakeDead with
    fs := { emFakeDead.fs with owners := emFakeDead.fs.owners.erase dPath }
  }
  checkValid "pure fake absent dead cwd" (wFakeAbsent, emFakeAbsent)
  let tmpPwdRes : RunResult := { emptyOk with stdout := b "/tmp" }
  assertTrue "pure probeOracle pwd accepts absent parent chdir to alive" <|
    step pOracle wFakeAbsent emFakeAbsent
      { program := b "/bin/p", args := #[b "pwd"], cwd := some (b "/tmp") }
      (.ok tmpPwdRes) wFakeAbsent
  assertTrue "pure probeOracle pwd rejects absent dead cwd" <|
    !step pOracle wFakeAbsent emFakeAbsent
      { program := b "/bin/p", args := #[b "pwd"], cwd := none }
      (.ok pwdRes) wFakeAbsent

private def checkPureModel : IO Unit := do
  let dPath : AbsPath := ⟨[b "tmp", b "d"]⟩
  let binPath : AbsPath := ⟨[b "bin"]⟩
  let progP : AbsPath := ⟨[b "bin", b "p"]⟩
  let progSwap : AbsPath := ⟨[b "bin", b "swap"]⟩
  let progF : AbsPath := ⟨[b "bin", b "f"]⟩
  let progNoExec : AbsPath := ⟨[b "bin", b "noexec"]⟩
  let progOwnerExec : AbsPath := ⟨[b "bin", b "ownerx"]⟩
  let progEmpty : AbsPath := ⟨[b "bin", b "empty"]⟩
  let baseEmpty : Env := ({ procs := ProcsState.single 0 { cwd := dPath, env := #[⟨b "K", b "V"⟩] } }, {})
  let envNoPerm0 := ensurePureDirs (ensurePureDirs baseEmpty ⟨[b "tmp"]⟩) binPath
  let envNoPerm :=
    setNode
      (setNode
        (setNode
          (setNode (setNode envNoPerm0 dPath (.dir 0o000) (1000, 1000))
            progP (.file (b "x") 0o755) (0, 0))
          progNoExec (.file (b "x") 0o644) (1000, 1000))
        progOwnerExec (.file (b "x") 0o100) (2000, 2000))
      progEmpty (.file ByteArray.empty 0o755) (0, 0)
  let (wNoPerm, emNoPerm) := envNoPerm
  checkValid "pure wNoPerm" envNoPerm
  let emRoot : ExecMeta := { emNoPerm with fs := { emNoPerm.fs with euid := 0, egid := 0 } }
  checkValid "pure emRoot" (wNoPerm, emRoot)

  assertTrue "pure bad pageSize rejected" <|
    !({ emNoPerm with pageSize := 8192 }).isValid wNoPerm
  assertTrue "pure pageSize 16384 valid" <|
    ({ emNoPerm with pageSize := 16384 }).isValid wNoPerm
  assertTrue "pure pageSize 65536 valid" <|
    ({ emNoPerm with pageSize := 65536 }).isValid wNoPerm

  let okRes : RunResult := { status := .exited 0, stdout := b "ok", stderr := ByteArray.empty }
  let okOracle : ChildOracle := fun _ => ExecPlan.exact okRes
  let cwdOracle : ChildOracle := fun call =>
    if execCallValid call && call.childCwd == dPath &&
        !call.host.fs.deadCwds.contains call.procs.self &&
        !call.host.fs.deadCwds.contains call.childPid then
      ExecPlan.exact okRes
    else .loadErr [.invalidInput]
  assertTrue "pure cwd=none ok" <|
    step cwdOracle wNoPerm emNoPerm { program := b "/bin/p", cwd := none } (.ok okRes) wNoPerm
  assertTrue "pure cwd=some denied" <|
    step rejectOracle wNoPerm emNoPerm { program := b "/bin/p", cwd := some (b "/tmp/d") }
      (.error .permissionDenied) wNoPerm
  assertTrue "pure cwd=some rejects ok" <|
    !step cwdOracle wNoPerm emNoPerm { program := b "/bin/p", cwd := some (b "/tmp/d") }
      (.ok okRes) wNoPerm
  assertTrue "pure cwd=some 0000 root ok" <|
    step cwdOracle wNoPerm emRoot { program := b "/bin/p", cwd := some (b "/tmp/d") }
      (.ok okRes) wNoPerm
  assertTrue "pure cwd=some 0000 root rejects denied" <|
    !step cwdOracle wNoPerm emRoot { program := b "/bin/p", cwd := some (b "/tmp/d") }
      (.error .permissionDenied) wNoPerm

  let envRecreated := setNode envNoPerm dPath (.dir 0o755) (1000, 1000)
  let deadCwds : Std.HashSet Pid := ({} : Std.HashSet Pid).insert envRecreated.1.procs.self
  let emDead : ExecMeta := { envRecreated.2 with fs := { envRecreated.2.fs with deadCwds } }
  checkValid "pure recreated dead cwd" (envRecreated.1, emDead)
  checkPureExecCallDeadCwds dPath wNoPerm emNoPerm envRecreated emDead okRes okOracle

  assertTrue "pure exec 0644 unpriv denied" <|
    step rejectOracle wNoPerm emNoPerm { program := b "/bin/noexec" }
      (.error .permissionDenied) wNoPerm
  assertTrue "pure exec 0644 unpriv rejects ok" <|
    !step okOracle wNoPerm emNoPerm { program := b "/bin/noexec" } (.ok okRes) wNoPerm
  assertTrue "pure exec 0644 root denied" <|
    step rejectOracle wNoPerm emRoot { program := b "/bin/noexec" }
      (.error .permissionDenied) wNoPerm
  assertTrue "pure exec 0644 root rejects ok" <|
    !step okOracle wNoPerm emRoot { program := b "/bin/noexec" } (.ok okRes) wNoPerm
  assertTrue "pure exec 0100 root ok" <|
    step okOracle wNoPerm emRoot { program := b "/bin/ownerx" } (.ok okRes) wNoPerm
  assertTrue "pure exec 0100 non-owner denied" <|
    step rejectOracle wNoPerm emNoPerm { program := b "/bin/ownerx" }
      (.error .permissionDenied) wNoPerm
  assertTrue "pure exec empty notExecutable" <|
    step rejectOracle wNoPerm emRoot { program := b "/bin/empty" }
      (.error .notExecutable) wNoPerm
  assertTrue "pure exec default ExecPlan rejects err" <|
    !step (fun _ => default) wNoPerm emNoPerm { program := b "/bin/p" }
      (.error .notExecutable) wNoPerm
  assertTrue "pure exec default ExecPlan rejects ok" <|
    !step (fun _ => default) wNoPerm emNoPerm { program := b "/bin/p" } (.ok okRes) wNoPerm

  let anyOkOracle : ChildOracle := fun _ => .exec fun _ _ => true
  let mkSig (s : UInt32) : RunResult :=
    { status := .signaled s, stdout := ByteArray.empty, stderr := ByteArray.empty }
  assertTrue "pure signaled 0 rejected" <|
    !step anyOkOracle wNoPerm emNoPerm { program := b "/bin/p" } (.ok (mkSig 0)) wNoPerm
  assertTrue "pure signaled 65 rejected" <|
    !step anyOkOracle wNoPerm emNoPerm { program := b "/bin/p" } (.ok (mkSig 65)) wNoPerm
  assertTrue "pure signaled 1 accepted" <|
    step anyOkOracle wNoPerm emNoPerm { program := b "/bin/p" } (.ok (mkSig 1)) wNoPerm
  assertTrue "pure signaled 64 accepted" <|
    step anyOkOracle wNoPerm emNoPerm { program := b "/bin/p" } (.ok (mkSig 64)) wNoPerm

  let chdirBeforeSpec : RunSpec := {
    program := b "/bin/missing"
    args := #[repByte 0x41 4194304]
    cwd := some (b "/bin/p")
  }
  assertTrue "pure chdir before execve returns notDir" <|
    step rejectOracle wNoPerm emNoPerm chdirBeforeSpec (.error .notDir) wNoPerm
  assertTrue "pure chdir before execve rejects notFound" <|
    !step rejectOracle wNoPerm emNoPerm chdirBeforeSpec (.error .notFound) wNoPerm
  assertTrue "pure chdir before execve rejects invalidInput" <|
    !step rejectOracle wNoPerm emNoPerm chdirBeforeSpec (.error .invalidInput) wNoPerm

  let stickyDir : AbsPath := ⟨[b "tmp", b "sticky"]⟩
  let stickyProgLink : AbsPath := ⟨[b "tmp", b "sticky", b "lp"]⟩
  let stickyBinLink : AbsPath := ⟨[b "tmp", b "sticky", b "lb"]⟩
  let stickyDirLink : AbsPath := ⟨[b "tmp", b "sticky", b "ld"]⟩
  let fileSlashLink : AbsPath := ⟨[b "tmp", b "d", b "pslash"]⟩
  let subUnderD : AbsPath := ⟨[b "tmp", b "d", b "sub"]⟩
  let fifoPath : AbsPath := ⟨[b "tmp", b "fifo"]⟩
  let fifoSlashLink : AbsPath := ⟨[b "tmp", b "fslash"]⟩
  let envProt0 :=
    setNode
      (setNode
        (setNode
          (setNode
            (setNode
              (setNode
                (setNode envRecreated stickyDir (.dir 0o1777) (0, 0))
                stickyProgLink (.symlink (b "/bin/p")) (2000, 2000))
              stickyBinLink (.symlink (b "/bin")) (2000, 2000))
            stickyDirLink (.symlink (b "/tmp/d")) (2000, 2000))
          fileSlashLink (.symlink (b "/bin/p/")) (1000, 1000))
        subUnderD (.dir 0o755) (1000, 1000))
      fifoSlashLink (.symlink (b "/tmp/fifo/")) (1000, 1000)
  let emProt : ExecMeta := {
    envProt0.2 with
    fs := {
      envProt0.2.fs with
      protectedSymlinks := true
      others := envProt0.2.fs.others.insert fifoPath 0o755
      owners := envProt0.2.fs.owners.insert fifoPath (1000, 1000)
    }
  }
  let emNoProt : ExecMeta := { emProt with fs := { emProt.fs with protectedSymlinks := false } }
  let wProt := envProt0.1
  checkValid "pure protected symlinks" (wProt, emProt)
  assertTrue "pure trailing protected symlink denied" <|
    step rejectOracle wProt emProt { program := b "/tmp/sticky/lp" }
      (.error .permissionDenied) wProt
  assertTrue "pure trailing protected symlink rejects ok" <|
    !step okOracle wProt emProt { program := b "/tmp/sticky/lp" } (.ok okRes) wProt
  assertTrue "pure trailing symlink ok when unprotected" <|
    step okOracle wProt emNoProt { program := b "/tmp/sticky/lp" } (.ok okRes) wProt
  assertTrue "pure non-trailing protected symlink allows ok" <|
    step okOracle wProt emProt { program := b "/tmp/sticky/lb/p" } (.ok okRes) wProt
  assertTrue "pure non-trailing protected symlink allows denied" <|
    step okOracle wProt emProt { program := b "/tmp/sticky/lb/p" }
      (.error .permissionDenied) wProt
  assertTrue "pure non-trailing protected symlink + trail allows notDir" <|
    step rejectOracle wProt emProt { program := b "/tmp/sticky/ld/pslash" }
      (.error .notDir) wProt
  assertTrue "pure non-trailing protected symlink + trail allows denied" <|
    step rejectOracle wProt emProt { program := b "/tmp/sticky/ld/pslash" }
      (.error .permissionDenied) wProt
  assertTrue "pure non-trailing protected symlink + trail rejects ok" <|
    !step okOracle wProt emProt { program := b "/tmp/sticky/ld/pslash" }
      (.ok okRes) wProt
  assertTrue "pure non-trailing protected cwd allows denied on exec" <|
    step okOracle wProt emProt
      { program := b "/bin/p", cwd := some (b "/tmp/sticky/ld/sub") }
      (.error .permissionDenied) wProt
  assertTrue "pure non-trailing protected cwd allows ok on exec" <|
    step okOracle wProt emProt
      { program := b "/bin/p", cwd := some (b "/tmp/sticky/ld/sub") }
      (.ok okRes) wProt
  assertTrue "pure fifo program permissionDenied" <|
    step rejectOracle wProt emProt { program := b "/tmp/fifo" }
      (.error .permissionDenied) wProt
  assertTrue "pure fifo program rejects notDir" <|
    !step rejectOracle wProt emProt { program := b "/tmp/fifo" } (.error .notDir) wProt
  assertTrue "pure fifo trailing slash notDir" <|
    step rejectOracle wProt emProt { program := b "/tmp/fslash" } (.error .notDir) wProt
  assertTrue "pure fifo trailing slash rejects permissionDenied" <|
    !step rejectOracle wProt emProt { program := b "/tmp/fslash" }
      (.error .permissionDenied) wProt

  let checkBound (tag : String) (em : ExecMeta) (okSpec bigSpec : RunSpec)
      (effEnv : Array EnvEntry) (bigEnv : Array EnvEntry := effEnv) : IO Unit := do
    assertTrue s!"pure mayBeTooBig {tag} at budget false" (!mayBeTooBig em okSpec effEnv)
    assertTrue s!"pure mayBeTooBig {tag} over budget true" (mayBeTooBig em bigSpec bigEnv)
    assertTrue s!"pure step {tag} at budget accepts ok" <|
      step okOracle wNoPerm em okSpec (.ok okRes) wNoPerm
    assertTrue s!"pure step {tag} at budget rejects invalidInput" <|
      !step okOracle wNoPerm em okSpec (.error .invalidInput) wNoPerm
    assertTrue s!"pure step {tag} over budget accepts ok" <|
      step okOracle wNoPerm em bigSpec (.ok okRes) wNoPerm
    assertTrue s!"pure step {tag} over budget accepts invalidInput" <|
      step okOracle wNoPerm em bigSpec (.error .invalidInput) wNoPerm

  let mkArgSpec (len : Nat) : RunSpec :=
    { program := b "/bin/p", args := #[repByte 0x61 len], env := some #[] }
  let minSpec : RunSpec := { program := b "/bin/p", env := some #[] }
  for r in #[0, 4096, 8191] do
    let emOnePage : ExecMeta := { emNoPerm with rlimStack := some r }
    assertTrue s!"pure mayBeTooBig tiny {r} true" (mayBeTooBig emOnePage minSpec #[])
    assertTrue s!"pure step tiny {r} accepts ok" <|
      step okOracle wNoPerm emOnePage minSpec (.ok okRes) wNoPerm
    assertTrue s!"pure step tiny {r} accepts invalidInput" <|
      step okOracle wNoPerm emOnePage minSpec (.error .invalidInput) wNoPerm

  assertTrue "pure mayBeTooBig pageSize 0 true" <|
    mayBeTooBig { emNoPerm with pageSize := 0, rlimStack := some 0 } minSpec #[]

  let emStack8k : ExecMeta := { emNoPerm with rlimStack := some 8192 }
  assertTrue "pure mayBeTooBig 8k min false" (!mayBeTooBig emStack8k minSpec #[])
  checkBound "twoPage 8k" emStack8k (mkArgSpec 3992) (mkArgSpec 3993) #[]

  let emPage16k0 : ExecMeta := { emNoPerm with pageSize := 16384, rlimStack := some 0 }
  let emPage64k0 : ExecMeta := { emNoPerm with pageSize := 65536, rlimStack := some 0 }
  checkBound "onePage 16k r=0" emPage16k0 (mkArgSpec 12184) (mkArgSpec 12185) #[]
  checkBound "onePage 64k r=0" emPage64k0 (mkArgSpec 61320) (mkArgSpec 61321) #[]

  let emStack16k : ExecMeta := { emNoPerm with rlimStack := some 16384 }
  checkBound "16k" emStack16k (mkArgSpec 12184) (mkArgSpec 12185) #[]

  let envPairs : Array (ByteArray × ByteArray) := #[(b "AB", b "CD"), (b "E", b "")]
  let envEntries : Array EnvEntry := envPairs.map fun (k, v) => ⟨k, v⟩
  let specEnvOk : RunSpec :=
    { program := b "/bin/p", args := #[b "", repByte 0x61 12174], env := some envPairs }
  let specEnvBig : RunSpec :=
    { program := b "/bin/p", args := #[b "", repByte 0x61 12175], env := some envPairs }
  checkBound "explicit env" emStack16k specEnvOk specEnvBig envEntries

  let selfEnv : Array EnvEntry := #[⟨b "K", b "V"⟩]
  let specInhOk : RunSpec := { program := b "/bin/p", args := #[repByte 0x61 12180], env := none }
  let specInhBig : RunSpec := { program := b "/bin/p", args := #[repByte 0x61 12181], env := none }
  checkBound "inherit env" emStack16k specInhOk specInhBig selfEnv
  assertTrue "pure step empty env at inherit boundary rejects invalidInput" <|
    !step okOracle wNoPerm emStack16k { specInhBig with env := some #[] }
      (.error .invalidInput) wNoPerm

  for r in #[262144, 524288] do
    checkBound s!"argLimit {r}" { emNoPerm with rlimStack := some r }
      (mkArgSpec 122760) (mkArgSpec 122761) #[]

  let chunk100k := repByte 0x61 100000
  let mkChunkedSpec (k tail : Nat) : RunSpec :=
    { program := b "/bin/p", args := (Array.replicate k chunk100k).push (repByte 0x61 tail), env := some #[] }
  checkBound "argLimit 8m" emNoPerm (mkChunkedSpec 20 88660) (mkChunkedSpec 20 88661) #[]
  let emStack24m : ExecMeta := { emNoPerm with rlimStack := some 25165824 }
  let emStackInf : ExecMeta := { emNoPerm with rlimStack := none }
  checkBound "argLimit 24m" emStack24m (mkChunkedSpec 62 82586) (mkChunkedSpec 62 82587) #[]
  checkBound "argLimit inf" emStackInf (mkChunkedSpec 62 82586) (mkChunkedSpec 62 82587) #[]

  for (lbl, ps) in #[("4k", 4096), ("16k", 16384), ("64k", 65536)] do
    let emPsInf : ExecMeta := { emStackInf with pageSize := ps }
    checkBound s!"maxArgStrlen {lbl}" emPsInf
      (mkArgSpec (32 * ps - 1)) (mkArgSpec (32 * ps)) #[]
  let okStrEnvPairs : Array (ByteArray × ByteArray) := #[(b "K", repByte 0x61 131069)]
  let bigStrEnvPairs : Array (ByteArray × ByteArray) := #[(b "K", repByte 0x61 131070)]
  let okStrEnvEff : Array EnvEntry := okStrEnvPairs.map fun (k, v) => ⟨k, v⟩
  let bigStrEnvEff : Array EnvEntry := bigStrEnvPairs.map fun (k, v) => ⟨k, v⟩
  checkBound "maxArgStrlen env 4k" emStackInf
    { program := b "/bin/p", env := some okStrEnvPairs }
    { program := b "/bin/p", env := some bigStrEnvPairs }
    okStrEnvEff bigStrEnvEff

  let specOverStr : RunSpec := mkArgSpec 131072
  let emptySmallSpec : RunSpec := { program := b "/bin/empty", env := some #[] }
  let emptyBigSpec : RunSpec :=
    { program := b "/bin/empty", args := #[repByte 0x61 131072], env := some #[] }
  assertTrue "pure empty big accepts notExecutable" <|
    step rejectOracle wNoPerm emRoot emptyBigSpec (.error .notExecutable) wNoPerm
  assertTrue "pure empty big accepts invalidInput" <|
    step rejectOracle wNoPerm emRoot emptyBigSpec (.error .invalidInput) wNoPerm
  assertTrue "pure empty big rejects ok" <|
    !step okOracle wNoPerm emRoot emptyBigSpec (.ok okRes) wNoPerm
  assertTrue "pure empty small rejects invalidInput" <|
    !step rejectOracle wNoPerm emRoot emptySmallSpec (.error .invalidInput) wNoPerm

  let loadErrOracle : ChildOracle := fun _ => .loadErr [.notExecutable]
  assertTrue "pure loadErr big accepts notExecutable" <|
    step loadErrOracle wNoPerm emNoPerm specOverStr (.error .notExecutable) wNoPerm
  assertTrue "pure loadErr big accepts invalidInput" <|
    step loadErrOracle wNoPerm emNoPerm specOverStr (.error .invalidInput) wNoPerm
  assertTrue "pure loadErr big rejects ok" <|
    !step loadErrOracle wNoPerm emNoPerm specOverStr (.ok okRes) wNoPerm
  assertTrue "pure loadErr small rejects invalidInput" <|
    !step loadErrOracle wNoPerm emNoPerm minSpec (.error .invalidInput) wNoPerm

  let protBigSpec : RunSpec :=
    { program := b "/tmp/sticky/lb/p", args := #[repByte 0x61 131072], env := some #[] }
  assertTrue "pure mayProt big accepts permissionDenied" <|
    step okOracle wProt emProt protBigSpec (.error .permissionDenied) wProt
  assertTrue "pure mayProt big accepts invalidInput" <|
    step okOracle wProt emProt protBigSpec (.error .invalidInput) wProt
  assertTrue "pure mayProt big accepts ok" <|
    step okOracle wProt emProt protBigSpec (.ok okRes) wProt
  assertTrue "pure step over budget rejects mutated world on invalidInput" <|
    !step okOracle wNoPerm emNoPerm specOverStr (.error .invalidInput) envRecreated.1

  let interpOracle : ChildOracle := fun _ => .exec (fun r _ => r == okRes) [.invalidInput]
  assertTrue "pure minSpec not too big" (!mayBeTooBig emNoPerm minSpec #[])
  assertTrue "pure mayLoadErr accepts invalidInput" <|
    step interpOracle wNoPerm emNoPerm minSpec (.error .invalidInput) wNoPerm
  assertTrue "pure mayLoadErr accepts ok" <|
    step interpOracle wNoPerm emNoPerm minSpec (.ok okRes) wNoPerm
  assertTrue "pure mayLoadErr rejects unmentioned err" <|
    !step interpOracle wNoPerm emNoPerm minSpec (.error .notFound) wNoPerm
  assertTrue "pure mayLoadErr rejects mutated world" <|
    !step interpOracle wNoPerm emNoPerm minSpec (.error .invalidInput) envRecreated.1

  let missBigSpec : RunSpec := { program := b "/bin/missing", args := #[repByte 0x41 4194304] }
  assertTrue "pure missing+4MiB allows notFound" <|
    step rejectOracle wNoPerm emNoPerm missBigSpec (.error .notFound) wNoPerm
  assertTrue "pure missing+4MiB allows invalidInput" <|
    step rejectOracle wNoPerm emNoPerm missBigSpec (.error .invalidInput) wNoPerm
  assertTrue "pure missing+4MiB rejects permissionDenied" <|
    !step rejectOracle wNoPerm emNoPerm missBigSpec (.error .permissionDenied) wNoPerm
  assertTrue "pure missing small rejects invalidInput" <|
    !step rejectOracle wNoPerm emNoPerm { program := b "/bin/missing" } (.error .invalidInput) wNoPerm

  let wExplicitUnlocked : World := {
    wNoPerm with fs := { wNoPerm.fs with locks := wNoPerm.fs.locks.insert dPath .unlocked }
  }
  let wLocked : World := {
    wNoPerm with fs := { wNoPerm.fs with locks := wNoPerm.fs.locks.insert dPath (.exclusive 1) }
  }
  let badSpec : RunSpec := { program := b "relative" }
  assertTrue "pure explicit unlocked invalid" (!wExplicitUnlocked.fs.isValid)
  assertTrue "pure unlocked!=absent fwd" <|
    !step rejectOracle wNoPerm emNoPerm badSpec (.error .invalidInput) wExplicitUnlocked
  assertTrue "pure unlocked!=absent rev" <|
    !step rejectOracle wExplicitUnlocked emNoPerm badSpec (.error .invalidInput) wNoPerm
  assertTrue "pure unlocked!=absent preExec" <|
    !step rejectOracle wNoPerm emNoPerm { program := b "/bin/missing" }
      (.error .notFound) wExplicitUnlocked
  assertTrue "pure exclusive!=absent" <|
    !step rejectOracle wNoPerm emNoPerm badSpec (.error .invalidInput) wLocked
  assertTrue "pure absent!=exclusive" <|
    !step rejectOracle wLocked emNoPerm badSpec (.error .invalidInput) wNoPerm
  checkPureSharedLocks dPath wNoPerm emNoPerm badSpec

  let dirA : AbsPath := ⟨[b "tmp", b "a"]⟩
  let dirB : AbsPath := ⟨[b "tmp", b "b"]⟩
  let envA0 := ensurePureDirs (ensurePureDirs ({ procs := ProcsState.single 0 { cwd := dirA, env := #[⟨b "A", b "1"⟩] } }, {}) ⟨[b "tmp"]⟩) binPath
  let envA :=
    setNode
      (setNode
        (setNode (setNode envA0 dirA (.dir 0o755) (0, 0)) dirB (.dir 0o755) (0, 0))
        progSwap (.file (b "x") 0o755) (0, 0))
      progF (.file (b "x") 0o755) (0, 0)
  let (wA, emA) := envA
  checkValid "pure wA" envA
  let wB : World := { wA with procs := ProcsState.single 0 { cwd := dirB, env := #[⟨b "A", b "1"⟩] } }
  let wBadEnv : World := { wB with procs := ProcsState.single 0 { cwd := dirB, env := #[⟨b "A", b "2"⟩] } }
  assertTrue "pure dir swap passes externalStep" (World.externalStep wA wB)
  assertTrue "pure dir swap passes model" <|
    step okOracle wA emA { program := b "/bin/swap" } (.ok okRes) wB
  assertTrue "pure env mutation rejected" <|
    !step okOracle wA emA { program := b "/bin/swap" } (.ok okRes) wBadEnv

  let flagPath : AbsPath := ⟨[b "tmp", b "flag"]⟩
  let fsOracle : ChildOracle := fun call =>
    if call.fs.nodes.contains flagPath then ExecPlan.exact okRes else .loadErr [.notFound]
  let envWithFlag := setNode envA flagPath (.file ByteArray.empty 0o600) (1000, 1000)
  let (wWithFlag, emWithFlag) := envWithFlag
  checkValid "pure wWithFlag" envWithFlag
  assertTrue "pure multi-step before flag" <|
    step fsOracle wA emA { program := b "/bin/f" } (.error .notFound) wA
  assertTrue "pure multi-step before flag rejects ok" <|
    !step fsOracle wA emA { program := b "/bin/f" } (.ok okRes) wA
  assertTrue "pure multi-step after flag" <|
    step fsOracle wWithFlag emWithFlag { program := b "/bin/f" } (.ok okRes) wWithFlag
  assertTrue "pure multi-step after flag rejects err" <|
    !step fsOracle wWithFlag emWithFlag { program := b "/bin/f" } (.error .notFound) wWithFlag

  let fakeProbe := b "FAKE_PROBE"
  let pOracle := probeOracle fakeProbe
  let envFake := setNode envRecreated progP (.file fakeProbe 0o755) (0, 0)
  let (wFake, emFake) := envFake
  checkValid "pure wFake" envFake

  let emFakeDead : ExecMeta := { emFake with fs := { emFake.fs with deadCwds } }
  checkValid "pure fake dead cwd" (wFake, emFakeDead)
  let pwdRes : RunResult := { emptyOk with stdout := b "/tmp/d" }
  assertTrue "pure probeOracle pwd rejects dead cwd" <|
    !step pOracle wFake emFakeDead { program := b "/bin/p", args := #[b "pwd"], cwd := none }
      (.ok pwdRes) wFake
  assertTrue "pure probeOracle pwd accepts chdir to alive" <|
    step pOracle wFake emFakeDead
      { program := b "/bin/p", args := #[b "pwd"], cwd := some (b "/tmp/d") }
      (.ok pwdRes) wFake
  checkPureAbsentPwd dPath pOracle wFake emFakeDead pwdRes

  let tp : AbsPath := ⟨[b "tmp", b "d", b "new"]⟩
  let touchNewSpec : RunSpec := { program := b "/bin/p", args := #[b "touch", b "/tmp/d/new"] }
  let envTouchOk := setNode envFake tp (.file ByteArray.empty 0o600) (1000, 1000)
  let envTouchDir := setNode envFake tp (.dir 0o755) (1000, 1000)
  let envTouchSym := setNode envFake tp (.symlink (b "target")) (1000, 1000)
  let envTouchNonEmpty := setNode envFake tp (.file (b "abc") 0o600) (1000, 1000)
  checkValid "pure touch ok" envTouchOk
  checkValid "pure touch dir" envTouchDir
  checkValid "pure touch sym" envTouchSym
  checkValid "pure touch nonempty" envTouchNonEmpty
  assertTrue "pure probeOracle touch accepts empty file" <|
    step pOracle wFake emFake touchNewSpec (.ok emptyOk) envTouchOk.1
  assertTrue "pure probeOracle touch rejects dir" <|
    !step pOracle wFake emFake touchNewSpec (.ok emptyOk) envTouchDir.1
  assertTrue "pure probeOracle touch rejects symlink" <|
    !step pOracle wFake emFake touchNewSpec (.ok emptyOk) envTouchSym.1
  assertTrue "pure probeOracle touch rejects non-empty file" <|
    !step pOracle wFake emFake touchNewSpec (.ok emptyOk) envTouchNonEmpty.1

  let createCmds : Array (String × ByteArray) :=
    #[("touch", b "touch"), ("close_out_read_stdin", b "close_out_read_stdin")]
  let gpA : AbsPath := ⟨[b "a"]⟩
  let gpB : AbsPath := ⟨[b "a", b "b"]⟩
  let gpFile : AbsPath := ⟨[b "a", b "b", b "f"]⟩
  let envGp := setNode (setNode envFake gpA (.dir 0o000) (1000, 1000)) gpB (.dir 0o755) (1000, 1000)
  let envGpAfter := setNode envGp gpFile (.file ByteArray.empty 0o600) (1000, 1000)
  checkValid "pure gp" envGp
  checkValid "pure gp after" envGpAfter
  let wProtFake : World :=
    { wProt with fs := { wProt.fs with nodes := wProt.fs.nodes.insert progP (.file fakeProbe 0o755) } }
  let wProtFakeAfter : World :=
    { wProtFake with fs := { wProtFake.fs with nodes := wProtFake.fs.nodes.insert tp (.file ByteArray.empty 0o600) } }
  let emProtAfter : ExecMeta :=
    { emProt with fs := { emProt.fs with owners := emProt.fs.owners.insert tp (1000, 1000) } }
  checkValid "pure prot fake" (wProtFake, emProt)
  checkValid "pure prot fake after" (wProtFakeAfter, emProtAfter)
  for (lbl, cmd) in createCmds do
    let spGp : RunSpec := { program := b "/bin/p", args := #[cmd, b "/a/b/f"] }
    assertTrue s!"pure probeOracle {lbl} rejects 0000 grandparent" <|
      !step pOracle envGp.1 envGp.2 spGp (.ok emptyOk) envGpAfter.1
    let spExists : RunSpec := { program := b "/bin/p", args := #[cmd, b "/tmp/d/new"] }
    assertTrue s!"pure probeOracle {lbl} rejects existing target" <|
      !step pOracle envTouchOk.1 envTouchOk.2 spExists (.ok emptyOk) envTouchOk.1
    let spRel : RunSpec := { program := b "/bin/p", args := #[cmd, b "new"] }
    assertTrue s!"pure probeOracle {lbl} rejects relative path" <|
      !step pOracle wFake emFake spRel (.ok emptyOk) envTouchOk.1
    let spRoot : RunSpec := { program := b "/bin/p", args := #[cmd, b "/"] }
    assertTrue s!"pure probeOracle {lbl} rejects root path" <|
      !step pOracle wFake emFake spRoot (.ok emptyOk) wFake
    let spProt : RunSpec := { program := b "/bin/p", args := #[cmd, b "/tmp/sticky/ld/new"] }
    assertTrue s!"pure probeOracle {lbl} rejects mayProt" <|
      !step pOracle wProtFake emProt spProt (.ok emptyOk) wProtFakeAfter
    assertTrue s!"pure probeOracle {lbl} accepts unprotected symlink parent" <|
      step pOracle wProtFake emNoProt spProt (.ok emptyOk) wProtFakeAfter

  let sig1Spec : RunSpec := { program := b "/bin/p", args := #[b "sig", b "1"] }
  assertTrue "pure probeOracle sig 1 rejects signaled 1" <|
    !step pOracle wFake emFake sig1Spec (.ok (mkSig 1)) wFake
  assertTrue "pure probeOracle sig 1 rejects exit 2" <|
    !step pOracle wFake emFake sig1Spec (.ok exitTwo) wFake
  for (lbl, args) in #[
    ("sig 0", #[b "sig", b "0"]),
    ("sig 65", #[b "sig", b "65"]),
    ("empty args", #[]),
    ("exit wrong arity", #[b "exit"]),
    ("dual wrong arity", #[b "dual", b "1"]),
    ("touch wrong arity", #[b "touch"]),
    ("close_out wrong arity", #[b "close_out_read_stdin"]),
    ("close_stdin wrong arity", #[b "close_stdin_sleep"]),
    ("close_stdin u64 overflow", #[b "close_stdin_sleep", b "18446744073709551616"]),
    ("dup_stdin wrong arity", #[b "dup_stdin"]),
    ("dup_stdin zero chunk", #[b "dup_stdin", b "0"]),
    ("dup_stdin over chunk", #[b "dup_stdin", b "8193"]),
    ("dup_stdin non-numeric", #[b "dup_stdin", b "x"]),
    ("fork_stdin wrong arity", #[b "fork_stdin", b "1"]),
    ("fork_stdin prefix overflow", #[b "fork_stdin", b "18446744073709551616", b "0"]),
    ("fork_stdin pause overflow", #[b "fork_stdin", b "0", b "18446744073709551616"]),
    ("sig wrong arity", #[b "sig"]),
    ("unknown cmd", #[b "unknown_cmd"])
  ] do
    assertTrue s!"pure probeOracle {lbl} accepts exit 2" <|
      step pOracle wFake emFake { program := b "/bin/p", args } (.ok exitTwo) wFake
  assertTrue "pure probeOracle close_stdin u64 max enforces clamped minOkNs" <|
    let sp : RunSpec :=
      { program := b "/bin/p", args := #[b "close_stdin_sleep", b "18446744073709551615"] }
    !step pOracle wFake emFake sp (.ok emptyOk) wFake &&
      !step pOracle wFake emFake sp (.ok emptyOk) wFake
        (elapsedNs := some (Clock.sleepNanosLimit - 1)) &&
      step pOracle wFake emFake sp (.ok emptyOk) wFake (elapsedNs := some Clock.sleepNanosLimit)
  assertTrue "pure probeOracle exit leading zeros accepts ok" <|
    step pOracle wFake emFake
      { program := b "/bin/p", args := #[b "exit", b "007"] }
      (.ok { emptyOk with status := .exited 7 }) wFake

  assertTrue "pure probeOracle non-probe returns notExecutable" <|
    step pOracle envRecreated.1 envRecreated.2 { program := b "/bin/p" }
      (.error .notExecutable) envRecreated.1
  assertTrue "pure probeOracle non-probe rejects ok" <|
    !step pOracle envRecreated.1 envRecreated.2 { program := b "/bin/p" }
      (.ok exitTwo) envRecreated.1
  assertTrue "pure probeOracle non-probe rejects permissionDenied" <|
    !step pOracle envRecreated.1 envRecreated.2 { program := b "/bin/p" }
      (.error .permissionDenied) envRecreated.1

  let bigArg := repByte 0x61 131072
  let bigArgsSpec : RunSpec :=
    { program := b "/bin/p", args := #[b "args", bigArg], env := some #[] }
  assertTrue "pure probeOracle big args mayBeTooBig" (mayBeTooBig emFake bigArgsSpec #[])
  assertTrue "pure probeOracle big args accepts full output" <|
    step pOracle wFake emFake bigArgsSpec (.ok { emptyOk with stdout := bigArg.push 0 }) wFake
  assertTrue "pure probeOracle big args rejects truncated output" <|
    !step pOracle wFake emFake bigArgsSpec
      (.ok { emptyOk with stdout := (repByte 0x61 131071).push 0 }) wFake
  assertTrue "pure probeOracle big args accepts invalidInput" <|
    step pOracle wFake emFake bigArgsSpec (.error .invalidInput) wFake

  let splitRes : RunResult := { status := .exited 0, stdout := b "ab", stderr := b "cde" }
  let splitOracle : ChildOracle := fun _ => ExecPlan.exact splitRes
  let emptyOracle : ChildOracle := fun _ => ExecPlan.exact emptyOk
  let loadTooLargeOracle : ChildOracle := fun _ => .loadErr [.outputTooLarge]
  let mayLoadTooLargeOracle : ChildOracle := fun _ => .exec (fun r _ => r == okRes) [.outputTooLarge]
  let alwaysTooLargeOracle : ChildOracle := fun _ => .exec (fun _ _ => false) [] (fun _ _ => true)
  assertTrue "pure maxOutput none rejects outputTooLarge" <|
    !step alwaysTooLargeOracle wNoPerm emNoPerm { program := b "/bin/p", maxOutputBytes := none }
      (.error .outputTooLarge) wNoPerm
  assertTrue "pure loadErr rejects outputTooLarge when none" <|
    !step loadTooLargeOracle wNoPerm emNoPerm { program := b "/bin/p", maxOutputBytes := none }
      (.error .outputTooLarge) wNoPerm
  assertTrue "pure loadErr rejects outputTooLarge when some 0" <|
    !step loadTooLargeOracle wNoPerm emNoPerm { program := b "/bin/p", maxOutputBytes := some 0 }
      (.error .outputTooLarge) wNoPerm
  assertTrue "pure mayLoadErr rejects outputTooLarge when none" <|
    !step mayLoadTooLargeOracle wNoPerm emNoPerm { program := b "/bin/p", maxOutputBytes := none }
      (.error .outputTooLarge) wNoPerm
  assertTrue "pure mayLoadErr rejects outputTooLarge when some 0" <|
    !step mayLoadTooLargeOracle wNoPerm emNoPerm { program := b "/bin/p", maxOutputBytes := some 0 }
      (.error .outputTooLarge) wNoPerm
  assertTrue "pure maxOutput exact boundary accepts ok" <|
    step splitOracle wNoPerm emNoPerm { program := b "/bin/p", maxOutputBytes := some 5 }
      (.ok splitRes) wNoPerm
  assertTrue "pure maxOutput exact boundary rejects outputTooLarge" <|
    !step splitOracle wNoPerm emNoPerm { program := b "/bin/p", maxOutputBytes := some 5 }
      (.error .outputTooLarge) wNoPerm
  assertTrue "pure maxOutput over boundary rejects ok" <|
    !step splitOracle wNoPerm emNoPerm { program := b "/bin/p", maxOutputBytes := some 4 }
      (.ok splitRes) wNoPerm
  assertTrue "pure maxOutput over boundary accepts outputTooLarge" <|
    step splitOracle wNoPerm emNoPerm { program := b "/bin/p", maxOutputBytes := some 4 }
      (.error .outputTooLarge) wNoPerm
  assertTrue "pure maxOutput u64Max accepts ok" <|
    step splitOracle wNoPerm emNoPerm { program := b "/bin/p", maxOutputBytes := some u64Max }
      (.ok splitRes) wNoPerm
  assertTrue "pure maxOutput u64Max rejects outputTooLarge" <|
    !step splitOracle wNoPerm emNoPerm { program := b "/bin/p", maxOutputBytes := some u64Max }
      (.error .outputTooLarge) wNoPerm
  assertTrue "pure maxOutput 0 accepts empty ok" <|
    step emptyOracle wNoPerm emNoPerm { program := b "/bin/p", maxOutputBytes := some 0 }
      (.ok emptyOk) wNoPerm
  assertTrue "pure maxOutput 0 rejects empty outputTooLarge" <|
    !step emptyOracle wNoPerm emNoPerm { program := b "/bin/p", maxOutputBytes := some 0 }
      (.error .outputTooLarge) wNoPerm
  assertTrue "pure maxOutput 0 rejects non-empty ok" <|
    !step okOracle wNoPerm emNoPerm { program := b "/bin/p", maxOutputBytes := some 0 }
      (.ok okRes) wNoPerm
  assertTrue "pure maxOutput 0 accepts non-empty outputTooLarge" <|
    step okOracle wNoPerm emNoPerm { program := b "/bin/p", maxOutputBytes := some 0 }
      (.error .outputTooLarge) wNoPerm
  assertTrue "pure outputTooLarge permits externalStep fs change" <|
    step okOracle wNoPerm emNoPerm { program := b "/bin/p", maxOutputBytes := some 0 }
      (.error .outputTooLarge) envRecreated.1
  assertTrue "pure outputTooLarge rejects parent env change" <|
    !step okOracle wA emA { program := b "/bin/swap", maxOutputBytes := some 0 }
      (.error .outputTooLarge) wBadEnv
  assertTrue "pure pre-validation rejects outputTooLarge" <|
    !step alwaysTooLargeOracle wNoPerm emNoPerm { program := b "relative", maxOutputBytes := some 0 }
      (.error .outputTooLarge) wNoPerm
  assertTrue "pure pre-exec missing rejects outputTooLarge" <|
    !step alwaysTooLargeOracle wNoPerm emNoPerm { program := b "/bin/missing", maxOutputBytes := some 0 }
      (.error .outputTooLarge) wNoPerm
  assertTrue "pure pre-exec missing rejects mutated world with cap" <|
    !step rejectOracle wNoPerm emNoPerm { program := b "/bin/missing", maxOutputBytes := some 0 }
      (.error .notFound) envRecreated.1
  assertTrue "pure pre-exec noexec rejects outputTooLarge" <|
    !step alwaysTooLargeOracle wNoPerm emNoPerm { program := b "/bin/noexec", maxOutputBytes := some 0 }
      (.error .outputTooLarge) wNoPerm
  assertTrue "pure probeOracle flood_out accepts outputTooLarge with cap" <|
    step pOracle wFake emFake { program := b "/bin/p", args := #[b "flood_out"], maxOutputBytes := some 0 }
      (.error .outputTooLarge) wFake
  assertTrue "pure probeOracle flood_out rejects outputTooLarge when none" <|
    !step pOracle wFake emFake { program := b "/bin/p", args := #[b "flood_out"], maxOutputBytes := none }
      (.error .outputTooLarge) wFake
  assertTrue "pure probeOracle flood_out rejects ok" <|
    !step pOracle wFake emFake { program := b "/bin/p", args := #[b "flood_out"], maxOutputBytes := some 10 }
      (.ok emptyOk) wFake
  for (lbl, args) in #[
    ("flood_out wrong arity", #[b "flood_out", b "x"]),
    ("touch_dual wrong arity", #[b "touch_dual", b "/tmp/d/new", b "1"]),
    ("touch_dual bad count", #[b "touch_dual", b "/tmp/d/new", b "abc", b "1"]),
    ("touch_dual u64 overflow", #[b "touch_dual", b "/tmp/d/new", b "18446744073709551616", b "0"])
  ] do
    assertTrue s!"pure probeOracle {lbl} accepts exit 2" <|
      step pOracle wFake emFake { program := b "/bin/p", args, maxOutputBytes := some 0 }
        (.ok exitTwo) wFake
  let tdPureSpec : RunSpec := {
    program := b "/bin/p"
    args := #[b "touch_dual", b "/tmp/d/new", b "3", b "4"]
    maxOutputBytes := some 6
  }
  assertTrue "pure probeOracle touch_dual accepts empty file on outputTooLarge" <|
    step pOracle wFake emFake tdPureSpec (.error .outputTooLarge) envTouchOk.1
  assertTrue "pure probeOracle touch_dual rejects stale world on outputTooLarge" <|
    !step pOracle wFake emFake tdPureSpec (.error .outputTooLarge) wFake
  assertTrue "pure probeOracle touch_dual rejects non-empty file on outputTooLarge" <|
    !step pOracle wFake emFake tdPureSpec (.error .outputTooLarge) envTouchNonEmpty.1
  assertTrue "pure probeOracle touch_dual rejects outputTooLarge within cap" <|
    !step pOracle wFake emFake { tdPureSpec with maxOutputBytes := some 7 }
      (.error .outputTooLarge) envTouchOk.1

  assertTrue "pure parseFirstDec space" (parseFirstDec? (b "42 42") == some 42)
  assertTrue "pure parseFirstDec missing space" (parseFirstDec? (b "42") == none)
  assertTrue "pure parseFirstDec leading space" (parseFirstDec? (b " 42") == none)
  assertTrue "pure parseFirstDec empty" (parseFirstDec? (b "") == none)
  assertTrue "pure parseFirstDec non-digit" (parseFirstDec? (b "abc 42") == none)

  let emptySelf5 : ProcsState := { self := 5, table := {} }
  assertTrue "pure isFreshGroup rejects self on empty table" (!emptySelf5.isFreshGroup 5)
  let selfProc5 : Proc := { cwd := dPath, env := #[⟨b "K", b "V"⟩], pgid := 9 }
  let collTable : Std.HashMap Pid Proc :=
    (({} : Std.HashMap Pid Proc).insert 5 selfProc5)
      |>.insert 7 { pgid := 7 }
      |>.insert 10 { pgid := 20 }
  let psColl : ProcsState := { self := 5, table := collTable }
  let cpid := psColl.nextFreshPid
  assertTrue "pure nextFreshPid exceeds keys and pgids" (cpid == 21 && psColl.isFreshGroup cpid)
  let wColl : World := { wFake with procs := psColl }
  checkValid "pure wColl" (wColl, emFake)
  let loadNotExec : ChildOracle := fun _ => .loadErr [.notExecutable]
  for badPid in #[0, 1, 5, 7, 9, 10, 20] do
    assertTrue s!"pure bad childPid {badPid} rejected on pre-validation" <|
      !step rejectOracle wColl emFake { program := b "relative" } (.error .invalidInput) wColl badPid
    assertTrue s!"pure bad childPid {badPid} rejected on pre-exec missing" <|
      !step rejectOracle wColl emFake { program := b "/bin/missing" } (.error .notFound) wColl badPid
    assertTrue s!"pure bad childPid {badPid} rejected on loadErr" <|
      !step loadNotExec wColl emFake { program := b "/bin/p" } (.error .notExecutable) wColl badPid
    assertTrue s!"pure bad childPid {badPid} rejected on exec ok" <|
      !step okOracle wColl emFake { program := b "/bin/p" } (.ok okRes) wColl badPid
    assertTrue s!"pure bad childPid {badPid} rejected on exec outputTooLarge" <|
      !step alwaysTooLargeOracle wColl emFake { program := b "/bin/p", maxOutputBytes := some 0 }
        (.error .outputTooLarge) wColl badPid
  assertTrue "pure fresh childPid accepted on pre-validation" <|
    step rejectOracle wColl emFake { program := b "relative" } (.error .invalidInput) wColl cpid
  assertTrue "pure fresh childPid accepted on pre-exec missing" <|
    step rejectOracle wColl emFake { program := b "/bin/missing" } (.error .notFound) wColl cpid
  assertTrue "pure fresh childPid accepted on loadErr" <|
    step loadNotExec wColl emFake { program := b "/bin/p" } (.error .notExecutable) wColl cpid
  assertTrue "pure fresh childPid preserves preexisting proc 7 on outputTooLarge" <|
    step alwaysTooLargeOracle wColl emFake { program := b "/bin/p", maxOutputBytes := some 0 }
      (.error .outputTooLarge) wColl cpid

  let wBadPgid : World := {
    wColl with
    procs := { psColl with table := psColl.table.insert 5 { selfProc5 with pgid := 11 } }
  }
  assertTrue "pure externalStep rejects self.pgid change" (!World.externalStep wColl wBadPgid)
  for (lbl, closedProc) in #[
    ("stdin", { selfProc5 with stdin := { selfProc5.stdin with closed := true } }),
    ("stdout", { selfProc5 with stdout := { selfProc5.stdout with closed := true } }),
    ("stderr", { selfProc5 with stderr := { selfProc5.stderr with closed := true } })
  ] do
    let wClosed : World := { wColl with procs := { psColl with table := psColl.table.insert 5 closedProc } }
    assertTrue s!"pure externalStep accepts closing {lbl}" (World.externalStep wColl wClosed)
    assertTrue s!"pure externalStep rejects reopening {lbl}" (!World.externalStep wClosed wColl)
  assertTrue "pure ok rejects self.pgid change" <|
    !step okOracle wColl emFake { program := b "/bin/p" } (.ok okRes) wBadPgid cpid
  assertTrue "pure outputTooLarge rejects self.pgid change" <|
    !step alwaysTooLargeOracle wColl emFake { program := b "/bin/p", maxOutputBytes := some 0 }
      (.error .outputTooLarge) wBadPgid cpid

  let wUnreaped : World := {
    wColl with
    procs := { psColl with table := psColl.table.insert cpid { pgid := cpid } }
  }
  let wUnreapedEsc : World := {
    wColl with
    procs := { psColl with table := psColl.table.insert cpid { pgid := cpid + 5 } }
  }
  assertTrue "pure unreaped direct child rejected on ok" <|
    !step okOracle wColl emFake { program := b "/bin/p" } (.ok okRes) wUnreaped cpid
  assertTrue "pure unreaped escaped direct child rejected on ok" <|
    !step okOracle wColl emFake { program := b "/bin/p" } (.ok okRes) wUnreapedEsc cpid
  assertTrue "pure unreaped direct child rejected on outputTooLarge" <|
    !step alwaysTooLargeOracle wColl emFake { program := b "/bin/p", maxOutputBytes := some 0 }
      (.error .outputTooLarge) wUnreaped cpid
  assertTrue "pure unreaped escaped direct child rejected on outputTooLarge" <|
    !step alwaysTooLargeOracle wColl emFake { program := b "/bin/p", maxOutputBytes := some 0 }
      (.error .outputTooLarge) wUnreapedEsc cpid

  let wGc := withGcProc wColl cpid
  let wEscaped : World := {
    wColl with
    procs := { psColl with table := psColl.table.insert (cpid + 1) { pgid := cpid + 1 } }
  }
  assertTrue "pure surviving child pgid accepted on ok" <|
    step okOracle wColl emFake { program := b "/bin/p" } (.ok okRes) wGc cpid
  assertTrue "pure surviving child pgid rejected on outputTooLarge" <|
    !step alwaysTooLargeOracle wColl emFake { program := b "/bin/p", maxOutputBytes := some 0 }
      (.error .outputTooLarge) wGc cpid
  assertTrue "pure escaped pgid accepted on outputTooLarge" <|
    step alwaysTooLargeOracle wColl emFake { program := b "/bin/p", maxOutputBytes := some 0 }
      (.error .outputTooLarge) wEscaped cpid

  let parentPgidOracle : ChildOracle := fun call =>
    if call.procs.selfProc?.map (·.pgid) == some 9 &&
        call.childPgid == call.childPid && call.childPgid != 9 then
      ExecPlan.exact okRes
    else
      .exec fun _ _ => false
  assertTrue "pure oracle observes parent pgid distinct from childPgid" <|
    step parentPgidOracle wColl emFake { program := b "/bin/p" } (.ok okRes) wColl cpid

  let pgidPureSpec : RunSpec := { program := b "/bin/p", args := #[b "pgid"] }
  assertTrue "pure pgid oracle accepts cpid cpid" <|
    step pOracle wColl emFake pgidPureSpec
      (.ok { emptyOk with stdout := b s!"{cpid} {cpid}" }) wColl cpid
  assertTrue "pure pgid oracle rejects cpid parentPgid" <|
    !step pOracle wColl emFake pgidPureSpec
      (.ok { emptyOk with stdout := b s!"{cpid} 9" }) wColl cpid
  assertTrue "pure pgid oracle extra arg exit 2" <|
    step pOracle wColl emFake { program := b "/bin/p", args := #[b "pgid", b "extra"] }
      (.ok exitTwo) wColl cpid

  let floodPureSpec : RunSpec := {
    program := b "/bin/p"
    args := #[b "gc_flood_fifo", b "/tmp/d/f", b "30000", b "0"]
  }
  assertTrue "pure gc_flood_fifo exit 3 accepts clean procs" <|
    step pOracle wColl emFake floodPureSpec (.ok exitThree) wColl cpid
  assertTrue "pure gc_flood_fifo exit 3 rejects surviving pgid" <|
    !step pOracle wColl emFake floodPureSpec (.ok exitThree) wGc cpid

  let fifoStopPath : AbsPath := ⟨[b "tmp", b "d", b "stop_fifo"]⟩
  let regStopPath : AbsPath := ⟨[b "tmp", b "d", b "stop_reg"]⟩
  let emWithFifo : ExecMeta := {
    emFake with
    fs := {
      emFake.fs with
      others := emFake.fs.others.insert fifoStopPath 0o600
      owners := emFake.fs.owners.insert fifoStopPath (1000, 1000)
    }
  }
  let (wBg, emBg) := setNode (wColl, emWithFifo) regStopPath (.file ByteArray.empty 0o600) (1000, 1000)
  checkValid "pure wBg" (wBg, emBg)
  let wBgGc := withGcProc wBg cpid
  let bgTrackedSpec : RunSpec := {
    program := b "/bin/p"
    args := #[b "gc_bg_fifo", b "/tmp/d/a", b "/tmp/d/stop_fifo", b "/tmp/d/m", b "30000"]
  }
  assertTrue "pure gc_bg_fifo tracked ok accepts surviving pgid" <|
    step pOracle wBg emBg bgTrackedSpec (.ok emptyOk) wBgGc cpid
  assertTrue "pure gc_bg_fifo tracked ok rejects missing pgid" <|
    !step pOracle wBg emBg bgTrackedSpec (.ok emptyOk) wBg cpid
  assertTrue "pure gc_bg_fifo tracked exit 3 accepts missing pgid" <|
    step pOracle wBg emBg bgTrackedSpec (.ok exitThree) wBg cpid
  assertTrue "pure gc_bg_fifo tracked exit 3 rejects surviving pgid" <|
    !step pOracle wBg emBg bgTrackedSpec (.ok exitThree) wBgGc cpid
  let bgZeroSpec : RunSpec := {
    program := b "/bin/p"
    args := #[b "gc_bg_fifo", b "/tmp/d/a", b "/tmp/d/stop_fifo", b "/tmp/d/m", b "0"]
  }
  assertTrue "pure gc_bg_fifo ms=0 allows missing pgid" <|
    step pOracle wBg emBg bgZeroSpec (.ok emptyOk) wBg cpid
  let bgRegSpec : RunSpec := {
    program := b "/bin/p"
    args := #[b "gc_bg_fifo", b "/tmp/d/a", b "/tmp/d/stop_reg", b "/tmp/d/m", b "30000"]
  }
  assertTrue "pure gc_bg_fifo regular stop file allows missing pgid" <|
    step pOracle wBg emBg bgRegSpec (.ok emptyOk) wBg cpid

  let psZombieSelf : ProcsState := {
    psColl with table := psColl.table.insert 5 { selfProc5 with zombie := true }
  }
  assertTrue "pure ProcsState.isValid rejects zombie self" (!psZombieSelf.isValid)
  let wZombieSelf : World := { wColl with procs := psZombieSelf }
  assertTrue "pure step rejects zombie self in w" <|
    !step okOracle wZombieSelf emFake { program := b "/bin/p" } (.ok okRes) wColl cpid
  assertTrue "pure step rejects zombie self in w'" <|
    !step okOracle wColl emFake { program := b "/bin/p" } (.ok okRes) wZombieSelf cpid

  let psZombieEntry : ProcsState := {
    psColl with table := psColl.table.insert 30 { pgid := 40, zombie := true }
  }
  assertTrue "pure ProcsState.isValid accepts zombie non-self" psZombieEntry.isValid
  assertTrue "pure isFreshGroup rejects zombie pid" (!psZombieEntry.isFreshGroup 30)
  assertTrue "pure isFreshGroup rejects zombie pgid" (!psZombieEntry.isFreshGroup 40)
  assertTrue "pure hasLivePgid ignores zombie pgid" (!psZombieEntry.hasLivePgid 40)
  assertTrue "pure nextFreshPid exceeds zombie pid and pgid" <|
    psZombieEntry.nextFreshPid == 41 && psZombieEntry.isFreshGroup 41

  let wLiveChild : World := {
    wColl with procs := { psColl with table := psColl.table.insert cpid { pgid := cpid, zombie := false } }
  }
  let wZombieChild : World := {
    wColl with procs := { psColl with table := psColl.table.insert cpid { pgid := cpid, zombie := true } }
  }
  let wZombieEscChild : World := {
    wColl with procs := { psColl with table := psColl.table.insert cpid { pgid := cpid + 5, zombie := true } }
  }
  for (lbl, wBad) in #[
    ("live child", wLiveChild),
    ("zombie child", wZombieChild),
    ("zombie escaped child", wZombieEscChild)
  ] do
    assertTrue s!"pure {lbl} rejected on ok" <|
      !step okOracle wColl emFake { program := b "/bin/p" } (.ok okRes) wBad cpid
    assertTrue s!"pure {lbl} rejected on outputTooLarge" <|
      !step alwaysTooLargeOracle wColl emFake { program := b "/bin/p", maxOutputBytes := some 0 }
        (.error .outputTooLarge) wBad cpid

  let gcPid := max (cpid + 1) psColl.nextFreshPid
  let wLiveGc : World := {
    wColl with procs := { psColl with table := psColl.table.insert gcPid { pgid := cpid, zombie := false } }
  }
  let wZombieGc : World := {
    wColl with procs := { psColl with table := psColl.table.insert gcPid { pgid := cpid, zombie := true } }
  }
  let wBgLiveGc : World := {
    wBg with procs := { wBg.procs with table := wBg.procs.table.insert gcPid { pgid := cpid, zombie := false } }
  }
  let wBgZombieGc : World := {
    wBg with procs := { wBg.procs with table := wBg.procs.table.insert gcPid { pgid := cpid, zombie := true } }
  }
  assertTrue "pure zombie gc accepted on outputTooLarge" <|
    step alwaysTooLargeOracle wColl emFake { program := b "/bin/p", maxOutputBytes := some 0 }
      (.error .outputTooLarge) wZombieGc cpid
  assertTrue "pure live gc rejected on outputTooLarge" <|
    !step alwaysTooLargeOracle wColl emFake { program := b "/bin/p", maxOutputBytes := some 0 }
      (.error .outputTooLarge) wLiveGc cpid
  assertTrue "pure gc_bg_fifo ok rejects zombie gc" <|
    !step pOracle wBg emBg bgTrackedSpec (.ok emptyOk) wBgZombieGc cpid
  assertTrue "pure gc_bg_fifo ok accepts live gc" <|
    step pOracle wBg emBg bgTrackedSpec (.ok emptyOk) wBgLiveGc cpid
  assertTrue "pure gc_bg_fifo exit 3 accepts zombie gc" <|
    step pOracle wBg emBg bgTrackedSpec (.ok exitThree) wBgZombieGc cpid
  assertTrue "pure gc_flood_fifo exit 3 accepts zombie gc" <|
    step pOracle wColl emFake floodPureSpec (.ok exitThree) wZombieGc cpid

  for (lbl, args) in #[
    ("self_escape_flood root bad ms", #[b "self_escape_flood", b "/", b "f", b "bad"]),
    ("self_escape_flood overflow ms", #[b "self_escape_flood", b "/tmp/d/new", b "f", b "18446744073709551616"]),
    ("self_escape_flood short arity", #[b "self_escape_flood", b "/tmp/d/new", b "f"]),
    ("self_escape_flood extra arity", #[b "self_escape_flood", b "/tmp/d/new", b "f", b "10", b "x"])
  ] do
    assertTrue s!"pure {lbl} accepts exit 2" <|
      step pOracle wColl emFake { program := b "/bin/p", args, maxOutputBytes := some 0 }
        (.ok exitTwo) wColl cpid
  let escPureSpec : RunSpec := {
    program := b "/bin/p"
    args := #[b "self_escape_flood", b "/tmp/d/new", b "/tmp/d/f", b "30000"]
    maxOutputBytes := some 0
  }
  let wEscMatch : World := {
    wColl with fs := { wColl.fs with nodes := wColl.fs.nodes.insert tp (.file (b (toString cpid)) 0o600) }
  }
  let wEscWrong : World := {
    wColl with fs := { wColl.fs with nodes := wColl.fs.nodes.insert tp (.file (b (toString (cpid + 1))) 0o600) }
  }
  let wEscZombieGc : World := { wEscMatch with procs := wZombieGc.procs }
  let wEscZombieChild : World := { wEscMatch with procs := wZombieChild.procs }
  assertTrue "pure self_escape_flood exit 3 accepts clean" <|
    step pOracle wColl emFake escPureSpec (.ok exitThree) wColl cpid
  assertTrue "pure self_escape_flood exit 3 accepts zombie gc" <|
    step pOracle wColl emFake escPureSpec (.ok exitThree) wZombieGc cpid
  assertTrue "pure self_escape_flood exit 3 rejects live pgid" <|
    !step pOracle wColl emFake escPureSpec (.ok exitThree) wGc cpid
  assertTrue "pure self_escape_flood exit 3 rejects stray file" <|
    !step pOracle wColl emFake escPureSpec (.ok exitThree) wEscMatch cpid
  assertTrue "pure self_escape_flood outputTooLarge accepts matching pid" <|
    step pOracle wColl emFake escPureSpec (.error .outputTooLarge) wEscMatch cpid
  assertTrue "pure self_escape_flood outputTooLarge accepts zombie gc with matching pid" <|
    step pOracle wColl emFake escPureSpec (.error .outputTooLarge) wEscZombieGc cpid
  assertTrue "pure self_escape_flood outputTooLarge rejects zombie direct child" <|
    !step pOracle wColl emFake escPureSpec (.error .outputTooLarge) wEscZombieChild cpid
  assertTrue "pure self_escape_flood outputTooLarge rejects wrong pid bytes" <|
    !step pOracle wColl emFake escPureSpec (.error .outputTooLarge) wEscWrong cpid
  assertTrue "pure self_escape_flood outputTooLarge rejects absent file" <|
    !step pOracle wColl emFake escPureSpec (.error .outputTooLarge) wColl cpid
  let escNonFreshSpec : RunSpec := {
    program := b "/bin/p"
    args := #[b "self_escape_flood", b "/", b "/tmp/d/f", b "10"]
    maxOutputBytes := some 0
  }
  assertTrue "pure self_escape_flood non-fresh rejects exit 3" <|
    !step pOracle wColl emFake escNonFreshSpec (.ok exitThree) wColl cpid
  assertTrue "pure self_escape_flood non-fresh rejects exit 2" <|
    !step pOracle wColl emFake escNonFreshSpec (.ok exitTwo) wColl cpid
  assertTrue "pure self_escape_flood non-fresh rejects outputTooLarge" <|
    !step pOracle wColl emFake escNonFreshSpec (.error .outputTooLarge) wColl cpid

  let loadTimedOutOracle : ChildOracle := fun _ => .loadErr [.timedOut]
  let mayLoadTimedOutOracle : ChildOracle := fun _ => .exec (fun r _ => r == okRes) [.timedOut]
  let alwaysTimedOutOracle : ChildOracle :=
    fun _ => .exec (fun _ _ => false) [] (fun _ _ => false) (fun _ => true) (fun _ => none)
  let rejectTimedOutOracle : ChildOracle :=
    fun _ => .exec (fun _ _ => true) [] (fun _ _ => true) (fun _ => false)
  assertTrue "pure timeout none rejects exec timedOut" <|
    !step alwaysTimedOutOracle wNoPerm emNoPerm { program := b "/bin/p", timeoutMs := none }
      (.error .timedOut) wNoPerm
  assertTrue "pure timeout none rejects loadErr timedOut" <|
    !step loadTimedOutOracle wNoPerm emNoPerm { program := b "/bin/p", timeoutMs := none }
      (.error .timedOut) wNoPerm
  assertTrue "pure timeout none rejects mayLoadErr timedOut" <|
    !step mayLoadTimedOutOracle wNoPerm emNoPerm { program := b "/bin/p", timeoutMs := none }
      (.error .timedOut) wNoPerm
  assertTrue "pure timeout none rejects pre-exec timedOut" <|
    !step rejectOracle wNoPerm emNoPerm { program := b "/bin/missing", timeoutMs := none }
      (.error .timedOut) wNoPerm
  assertTrue "pure invalid spec rejects timedOut with some 0" <|
    !step alwaysTimedOutOracle wNoPerm emNoPerm { program := b "relative", timeoutMs := some 0 }
      (.error .timedOut) wNoPerm (elapsedNs := some 0)
  assertTrue "pure rejectOracle rejects timedOut on /bin/p" <|
    !step rejectOracle wNoPerm emNoPerm { program := b "/bin/p", timeoutMs := some 0 }
      (.error .timedOut) wNoPerm (elapsedNs := some 0)
  assertTrue "pure default ExecPlan rejects timedOut on /bin/p" <|
    !step (fun _ => default) wNoPerm emNoPerm { program := b "/bin/p", timeoutMs := some 0 }
      (.error .timedOut) wNoPerm (elapsedNs := some 0)
  assertTrue "pure mayLoadErr timedOut still fails closed on acceptTimedOut" <|
    !step mayLoadTimedOutOracle wNoPerm emNoPerm { program := b "/bin/p", timeoutMs := some 0 }
      (.error .timedOut) wNoPerm (elapsedNs := some 0)
  assertTrue "pure unmodeled pwd dead cwd rejects timedOut" <|
    !step pOracle wFake emFakeDead
      { program := b "/bin/p", args := #[b "pwd"], cwd := none, timeoutMs := some 0 }
      (.error .timedOut) wFake (elapsedNs := some 0)
  for (lbl, args) in #[
    ("sig 1", #[b "sig", b "1"]),
    ("touch /", #[b "touch", b "/"]),
    ("close_out /", #[b "close_out_read_stdin", b "/"]),
    ("touch_dual /", #[b "touch_dual", b "/", b "1", b "1"]),
    ("self_escape_flood /", #[b "self_escape_flood", b "/", b "/tmp/d/f", b "10"])
  ] do
    assertTrue s!"pure unmodeled {lbl} rejects timedOut" <|
      !step pOracle wFake emFake { program := b "/bin/p", args, timeoutMs := some 0 }
        (.error .timedOut) wFake (elapsedNs := some 0)

  let preExecTmoCases : Array (String × ChildOracle × ExecMeta × RunSpec) := #[
    ("chdir", rejectOracle, emNoPerm,
      { program := b "/bin/p", cwd := some (b "/tmp/d"), timeoutMs := some 50 }),
    ("missing", rejectOracle, emNoPerm, { program := b "/bin/missing", timeoutMs := some 50 }),
    ("dir", rejectOracle, emNoPerm, { program := b "/bin", timeoutMs := some 50 }),
    ("noexec", rejectOracle, emNoPerm, { program := b "/bin/noexec", timeoutMs := some 50 }),
    ("empty", rejectOracle, emRoot, { program := b "/bin/empty", timeoutMs := some 50 }),
    ("loadErr", loadNotExec, emNoPerm, { program := b "/bin/p", timeoutMs := some 50 }),
    ("loadErr timedOut", loadTimedOutOracle, emNoPerm, { program := b "/bin/p", timeoutMs := some 50 })
  ]
  for (lbl, orc, emCase, sp) in preExecTmoCases do
    assertTrue s!"pure pre-exec {lbl} timedOut none elapsed rejected" <|
      !step orc wNoPerm emCase sp (.error .timedOut) wNoPerm (elapsedNs := none)
    assertTrue s!"pure pre-exec {lbl} timedOut exact elapsed" <|
      step orc wNoPerm emCase sp (.error .timedOut) wNoPerm (elapsedNs := some 50_000_000)
    assertTrue s!"pure pre-exec {lbl} timedOut premature elapsed rejected" <|
      !step orc wNoPerm emCase sp (.error .timedOut) wNoPerm (elapsedNs := some 49_999_999)
    let sp0 := { sp with timeoutMs := some 0 }
    assertTrue s!"pure pre-exec {lbl} some 0 rejects explicit unlocked" <|
      !step orc wNoPerm emCase sp0 (.error .timedOut) wExplicitUnlocked (elapsedNs := some 0)
    assertTrue s!"pure pre-exec {lbl} some 0 rejects mutated fs" <|
      !step orc wNoPerm emCase sp0 (.error .timedOut) envRecreated.1 (elapsedNs := some 0)
    assertTrue s!"pure pre-exec {lbl} some 0 rejects mutated lock" <|
      !step orc wNoPerm emCase sp0 (.error .timedOut) wLocked (elapsedNs := some 0)

  let execTmo50 : RunSpec := { program := b "/bin/p", timeoutMs := some 50 }
  assertTrue "pure exec timedOut none elapsed rejected" <|
    !step okOracle wNoPerm emNoPerm execTmo50 (.error .timedOut) wNoPerm (elapsedNs := none)
  assertTrue "pure exec timedOut exact elapsed" <|
    step okOracle wNoPerm emNoPerm execTmo50 (.error .timedOut) wNoPerm (elapsedNs := some 50_000_000)
  assertTrue "pure exec timedOut premature elapsed rejected" <|
    !step okOracle wNoPerm emNoPerm execTmo50 (.error .timedOut) wNoPerm (elapsedNs := some 49_999_999)
  let u64DeadlineNs := u64Max.toNat * 1_000_000
  let emHugeSlack : ExecMeta := { emNoPerm with timeoutSlackNs := u64DeadlineNs }
  assertTrue "pure exec timedOut u64Max rejects 1ms" <|
    !step alwaysTimedOutOracle wNoPerm emNoPerm { program := b "/bin/p", timeoutMs := some u64Max }
      (.error .timedOut) wNoPerm (elapsedNs := some 1_000_000)
  assertTrue "pure pre-exec timedOut u64Max rejects 1ms" <|
    !step rejectOracle wNoPerm emHugeSlack { program := b "/bin/missing", timeoutMs := some u64Max }
      (.error .timedOut) wNoPerm (elapsedNs := some 1_000_000)
  assertTrue "pure exec okOracle timedOut u64Max rejects exact bound" <|
    !step okOracle wNoPerm emNoPerm { program := b "/bin/p", timeoutMs := some u64Max }
      (.error .timedOut) wNoPerm (elapsedNs := some u64DeadlineNs)
  assertTrue "pure exec alwaysTimedOut timedOut u64Max accepts exact bound" <|
    step alwaysTimedOutOracle wNoPerm emNoPerm { program := b "/bin/p", timeoutMs := some u64Max }
      (.error .timedOut) wNoPerm (elapsedNs := some u64DeadlineNs)
  assertTrue "pure exec alwaysTimedOut timedOut u64Max accepts exact upper bound" <|
    step alwaysTimedOutOracle wNoPerm emNoPerm { program := b "/bin/p", timeoutMs := some u64Max }
      (.error .timedOut) wNoPerm (elapsedNs := some (u64DeadlineNs + emNoPerm.timeoutSlackNs))
  assertTrue "pure exec alwaysTimedOut timedOut u64Max rejects bound - 1" <|
    !step alwaysTimedOutOracle wNoPerm emNoPerm { program := b "/bin/p", timeoutMs := some u64Max }
      (.error .timedOut) wNoPerm (elapsedNs := some (u64DeadlineNs - 1))
  assertTrue "pure exec alwaysTimedOut timedOut u64Max rejects upper bound + 1" <|
    !step alwaysTimedOutOracle wNoPerm emNoPerm { program := b "/bin/p", timeoutMs := some u64Max }
      (.error .timedOut) wNoPerm (elapsedNs := some (u64DeadlineNs + emNoPerm.timeoutSlackNs + 1))
  assertTrue "pure exec alwaysTimedOut timedOut u64Max rejects none" <|
    !step alwaysTimedOutOracle wNoPerm emNoPerm { program := b "/bin/p", timeoutMs := some u64Max }
      (.error .timedOut) wNoPerm (elapsedNs := none)

  let execTmo0 : RunSpec := { program := b "/bin/p", timeoutMs := some 0 }
  for badPid in #[0, 1, 5, 7, 9, 10, 20] do
    assertTrue s!"pure bad childPid {badPid} rejected on exec timedOut" <|
      !step alwaysTimedOutOracle wColl emFake execTmo0 (.error .timedOut) wColl badPid (some 0)
    assertTrue s!"pure bad childPid {badPid} rejected on pre-exec timedOut" <|
      !step rejectOracle wColl emFake { program := b "/bin/missing", timeoutMs := some 0 }
        (.error .timedOut) wColl badPid (some 0)
  for (lbl, wBad) in #[
    ("live child", wLiveChild),
    ("zombie child", wZombieChild),
    ("escaped live child", wUnreapedEsc),
    ("escaped zombie child", wZombieEscChild),
    ("live gc pgid", wLiveGc),
    ("mutated self pgid", wBadPgid)
  ] do
    assertTrue s!"pure {lbl} rejected on timedOut" <|
      !step alwaysTimedOutOracle wColl emFake execTmo0 (.error .timedOut) wBad cpid (some 0)
  assertTrue "pure acceptTimedOut false rejected" <|
    !step rejectTimedOutOracle wColl emFake execTmo0 (.error .timedOut) wColl cpid (some 0)
  assertTrue "pure timedOut rejects parent env change" <|
    !step okOracle wA emA { program := b "/bin/swap", timeoutMs := some 0 }
      (.error .timedOut) wBadEnv (elapsedNs := some 0)
  assertTrue "pure zombie gc accepted on timedOut" <|
    step alwaysTimedOutOracle wColl emFake execTmo0 (.error .timedOut) wZombieGc cpid (some 0)
  assertTrue "pure escaped live pgid accepted on timedOut" <|
    step alwaysTimedOutOracle wColl emFake execTmo0 (.error .timedOut) wEscaped cpid (some 0)
  assertTrue "pure preexisting proc 7 accepted on timedOut" <|
    step alwaysTimedOutOracle wColl emFake execTmo0 (.error .timedOut) wColl cpid (some 0)

  let touchTmoSpec : RunSpec := { touchNewSpec with timeoutMs := some 0 }
  assertTrue "pure touch timedOut accepts absent" <|
    step pOracle wFake emFake touchTmoSpec (.error .timedOut) wFake (elapsedNs := some 0)
  assertTrue "pure touch timedOut accepts empty file" <|
    step pOracle wFake emFake touchTmoSpec (.error .timedOut) envTouchOk.1 (elapsedNs := some 0)
  assertTrue "pure touch timedOut rejects dir" <|
    !step pOracle wFake emFake touchTmoSpec (.error .timedOut) envTouchDir.1 (elapsedNs := some 0)
  assertTrue "pure touch timedOut rejects symlink" <|
    !step pOracle wFake emFake touchTmoSpec (.error .timedOut) envTouchSym.1 (elapsedNs := some 0)
  assertTrue "pure touch timedOut rejects non-empty file" <|
    !step pOracle wFake emFake touchTmoSpec (.error .timedOut) envTouchNonEmpty.1 (elapsedNs := some 0)

  let tdTmoSpec : RunSpec := { tdPureSpec with maxOutputBytes := some 7, timeoutMs := some 0 }
  assertTrue "pure touch_dual timedOut accepts absent" <|
    step pOracle wFake emFake tdTmoSpec (.error .timedOut) wFake (elapsedNs := some 0)
  assertTrue "pure touch_dual timedOut accepts empty file" <|
    step pOracle wFake emFake tdTmoSpec (.error .timedOut) envTouchOk.1 (elapsedNs := some 0)
  assertTrue "pure touch_dual timedOut rejects non-empty file" <|
    !step pOracle wFake emFake tdTmoSpec (.error .timedOut) envTouchNonEmpty.1 (elapsedNs := some 0)

  let sinkTmoSpec : RunSpec := {
    program := b "/bin/p"
    args := #[b "close_out_read_stdin", b "/tmp/d/new"]
    stdin := b "abcd"
    timeoutMs := some 0
  }
  let mkFakeFile (d : ByteArray) : World := (setNode envFake tp (.file d 0o600) (1000, 1000)).1
  assertTrue "pure close_out timedOut accepts absent" <|
    step pOracle wFake emFake sinkTmoSpec (.error .timedOut) wFake (elapsedNs := some 0)
  for (lbl, d, want) in #[
    ("empty", b "", true), ("prefix", b "ab", true), ("full", b "abcd", true),
    ("mismatch", b "ax", false), ("longer", b "abcde", false)
  ] do
    assertTrue s!"pure close_out timedOut {lbl}" <|
      step pOracle wFake emFake sinkTmoSpec (.error .timedOut) (mkFakeFile d) (elapsedNs := some 0) == want
  assertTrue "pure close_out timedOut rejects dir" <|
    !step pOracle wFake emFake sinkTmoSpec (.error .timedOut) envTouchDir.1 (elapsedNs := some 0)
  assertTrue "pure close_out timedOut rejects symlink" <|
    !step pOracle wFake emFake sinkTmoSpec (.error .timedOut) envTouchSym.1 (elapsedNs := some 0)

  let escTmoSpec : RunSpec := { escPureSpec with timeoutMs := some 0 }
  let pidBytes := b (toString cpid)
  let mkEscFile (d : ByteArray) : World :=
    { wColl with fs := { wColl.fs with nodes := wColl.fs.nodes.insert tp (.file d 0o600) } }
  assertTrue "pure self_escape_flood timedOut accepts absent" <|
    step pOracle wColl emFake escTmoSpec (.error .timedOut) wColl cpid (some 0)
  assertTrue "pure self_escape_flood timedOut accepts empty" <|
    step pOracle wColl emFake escTmoSpec (.error .timedOut) (mkEscFile ByteArray.empty) cpid (some 0)
  assertTrue "pure self_escape_flood timedOut accepts prefix" <|
    step pOracle wColl emFake escTmoSpec (.error .timedOut) (mkEscFile (pidBytes.extract 0 1)) cpid (some 0)
  assertTrue "pure self_escape_flood timedOut accepts full pid" <|
    step pOracle wColl emFake escTmoSpec (.error .timedOut) wEscMatch cpid (some 0)
  assertTrue "pure self_escape_flood timedOut accepts zombie gc" <|
    step pOracle wColl emFake escTmoSpec (.error .timedOut) wEscZombieGc cpid (some 0)
  assertTrue "pure self_escape_flood timedOut rejects zombie child" <|
    !step pOracle wColl emFake escTmoSpec (.error .timedOut) wEscZombieChild cpid (some 0)
  assertTrue "pure self_escape_flood timedOut rejects live gc" <|
    !step pOracle wColl emFake escTmoSpec (.error .timedOut) wGc cpid (some 0)
  assertTrue "pure self_escape_flood timedOut rejects wrong pid" <|
    !step pOracle wColl emFake escTmoSpec (.error .timedOut) wEscWrong cpid (some 0)
  assertTrue "pure self_escape_flood timedOut rejects longer pid" <|
    !step pOracle wColl emFake escTmoSpec (.error .timedOut) (mkEscFile (pidBytes.push 0x30)) cpid (some 0)
  assertTrue "pure close_io_sleep enforces clamped minOkNs and accepts timedOut" <|
    let sp : RunSpec :=
      { program := b "/bin/p", args := #[b "close_io_sleep", b "18446744073709551615"],
        timeoutMs := some 0 }
    !step pOracle wFake emFake sp (.ok emptyOk) wFake (elapsedNs := some 0) &&
      !step pOracle wFake emFake sp (.ok emptyOk) wFake (elapsedNs := some Clock.sleepNanosLimit) &&
      step pOracle wFake emFake { sp with timeoutMs := none } (.ok emptyOk) wFake
        (elapsedNs := some Clock.sleepNanosLimit) &&
      step pOracle wFake emFake sp (.error .timedOut) wFake (elapsedNs := some 0)
  for (lbl, args) in #[
    ("close_io bad", #[b "close_io_sleep", b "bad"]),
    ("close_io overflow", #[b "close_io_sleep", b "18446744073709551616"]),
    ("close_io short arity", #[b "close_io_sleep"]),
    ("close_io extra arity", #[b "close_io_sleep", b "1", b "2"])
  ] do
    assertTrue s!"pure probeOracle {lbl} accepts exit 2" <|
      step pOracle wFake emFake { program := b "/bin/p", args } (.ok exitTwo) wFake
  checkPureModelTimeoutProbes pOracle wFake envTouchOk.1 envTouchNonEmpty.1
    envTouchDir.1 envTouchSym.1 wColl wGc wZombieGc wZombieChild emFake cpid
  checkPureModelTimeoutLive pOracle wFake wColl wGc wZombieGc wZombieChild emFake cpid
  checkPureModelTimeoutBounds pOracle okOracle loadNotExec alwaysTimedOutOracle
    okRes wNoPerm wFake emNoPerm emFake

private def packSizes (tag : String) (chunkSz overhead rem : Nat) : IO (Array Nat) := do
  let step := chunkSz + overhead
  assertTrue s!"{tag}: rem >= overhead" (rem >= overhead)
  if rem < step then
    return #[rem - overhead]
  let k := rem / step
  let left := rem % step
  if left == 0 then
    pure (Array.replicate k chunkSz)
  else if left < overhead then
    pure ((Array.replicate (k - 1) chunkSz).push (chunkSz + left))
  else
    pure ((Array.replicate k chunkSz).push (left - overhead))

private def mkPackedEnv (sizes : Array Nat) : Array (ByteArray × ByteArray) × Array EnvEntry :=
  let pairs := #[(b "EMPTY", b "")] ++ sizes.map fun n => (b "B", repByte 0x62 n)
  (pairs, pairs.map fun (k, v) => ⟨k, v⟩)

private def checkDirectedMaxOutput (probe : ByteArray) (oracle : ChildOracle)
    (tmpDir noExecFile pat arg4m : ByteArray) (env0 : Env) : IO Env := do
  let mut env := env0
  let expectTooLarge (tag : String) (sp : RunSpec) : IO Unit := do
    let out ← run sp
    assertTrue s!"{tag} outputTooLarge" (out matches .error .outputTooLarge)
    expectStep tag oracle env sp out

  let expectOkStep (tag : String) (sp : RunSpec) : IO Unit := do
    let out ← run sp
    assertTrue s!"{tag} ok" (out matches .ok _)
    expectStep tag oracle env sp out

  let mkDualCap (no ne : Nat) (cap : UInt64) : RunSpec := {
    program := probe
    args := #[b "dual", b (toString no), b (toString ne)]
    maxOutputBytes := some cap
  }
  expectOkStep "cap 0 dual 0+0" (mkDualCap 0 0 0)
  expectTooLarge "cap 0 dual 1+0" (mkDualCap 1 0 0)
  expectTooLarge "cap 0 dual 0+1" (mkDualCap 0 1 0)
  for (no, ne, ok) in #[
    (60, 40, true), (60, 41, false), (41, 60, false),
    (100, 0, true), (0, 100, true), (101, 0, false), (0, 101, false)
  ] do
    let sp := mkDualCap no ne 100
    if ok then expectOkStep s!"cap 100 dual {no}+{ne}" sp
    else expectTooLarge s!"cap 100 dual {no}+{ne}" sp
  expectOkStep "cap 65536 dual 32768+32768" (mkDualCap 32768 32768 65536)
  expectTooLarge "cap 65536 dual 32768+32769" (mkDualCap 32768 32769 65536)
  expectOkStep "cap u64Max dual 100+100" (mkDualCap 100 100 u64Max)

  let preExecCases : Array (String × RunSpec × ProcessError) := #[
    ("cap 0 notFound", { program := joinPath tmpDir (b "missing"), maxOutputBytes := some 0 }, .notFound),
    ("cap 0 noexec", { program := noExecFile, maxOutputBytes := some 0 }, .permissionDenied),
    ("cap 0 invalid path", { program := b "relative", maxOutputBytes := some 0 }, .invalidInput),
    ("cap 0 e2big", { program := probe, args := #[b "echo", arg4m], maxOutputBytes := some 0 }, .invalidInput)
  ]
  for (lbl, sp, want) in preExecCases do
    let out ← run sp
    assertTrue s!"{lbl} exact err" (match out with | .error e => e == want | .ok _ => false)
    expectStep lbl rejectOracle env sp out

  let sigBlkBefore ← readThreadSigBlk
  let echoCapSpec : RunSpec := {
    program := probe
    args := #[b "echo"]
    stdin := repPat pat 262144
    maxOutputBytes := some 16
  }
  expectTooLarge "cap 16 echo 256KiB stdin" echoCapSpec
  let sigBlkAfter ← readThreadSigBlk
  assertTrue "cap 16 echo preserves thread SigBlk" (sigBlkAfter == sigBlkBefore)

  for cap in #[0, 4096, 100000] do
    expectTooLarge s!"cap {cap} flood_out" {
      program := probe
      args := #[b "flood_out"]
      maxOutputBytes := some cap.toUInt64
    }
  let floodExtraSpec : RunSpec := {
    program := probe
    args := #[b "flood_out", b "extra"]
    maxOutputBytes := some 0
  }
  expectOkStep "flood_out wrong arity" floodExtraSpec

  let tdBadFile := joinPath tmpDir (b "touch_dual_bad")
  for (lbl, outS, errS) in #[
    ("non-numeric", b "abc", b "1"),
    ("u64 overflow", b "18446744073709551616", b "0")
  ] do
    let sp : RunSpec := {
      program := probe
      args := #[b "touch_dual", tdBadFile, outS, errS]
      maxOutputBytes := some 0
    }
    let out ← run sp
    assertTrue s!"touch_dual bad count {lbl} exit 2"
      (match out with | .ok r => r == exitTwo | .error _ => false)
    expectStep s!"touch_dual bad count {lbl}" oracle env sp out
    assertTrue s!"touch_dual bad count {lbl} no file created"
      ((← LeanSwe.Io.Fs.lstat tdBadFile) matches .error .notFound)

  let tdFile := joinPath tmpDir (b "touch_dual_out")
  let tdAbs ← requireCanonical "tdFile" tdFile
  let tdOverSpec : RunSpec := {
    program := probe
    args := #[b "touch_dual", tdFile, b "60", b "41"]
    maxOutputBytes := some 100
  }
  let tdOverOut ← run tdOverSpec
  assertTrue "touch_dual over cap outputTooLarge" (tdOverOut matches .error .outputTooLarge)
  let (tdmd, tduid, tdgid) ← requireLstatMeta "touch_dual over" tdFile
  assertTrue "lstat touch_dual over empty regular"
    ((← fsOk "lstat touch_dual over" (LeanSwe.Io.Fs.lstat tdFile)) == .file 0 tdmd)
  let envTdOver := setNode env tdAbs (.file ByteArray.empty tdmd) (tduid, tdgid)
  checkValid "touch_dual over" envTdOver
  expectStep "touch_dual over accepts mutated world" oracle env tdOverSpec tdOverOut envTdOver.1
  assertTrue "touch_dual over rejects stale world"
    (!step oracle env.1 env.2 tdOverSpec tdOverOut env.1)
  env ← trackUnlink "unlink touch_dual over" envTdOver tdFile

  let tdOkSpec : RunSpec := {
    program := probe
    args := #[b "touch_dual", tdFile, b "30", b "20"]
    maxOutputBytes := some 50
  }
  let tdOkOut ← run tdOkSpec
  assertTrue "touch_dual exact cap ok" (tdOkOut matches .ok _)
  let (tdmd2, tduid2, tdgid2) ← requireLstatMeta "touch_dual ok" tdFile
  assertTrue "lstat touch_dual ok empty regular"
    ((← fsOk "lstat touch_dual ok" (LeanSwe.Io.Fs.lstat tdFile)) == .file 0 tdmd2)
  let envTdOk := setNode env tdAbs (.file ByteArray.empty tdmd2) (tduid2, tdgid2)
  checkValid "touch_dual ok" envTdOk
  expectStep "touch_dual exact cap" oracle env tdOkSpec tdOkOut envTdOk.1
  env ← trackUnlink "unlink touch_dual ok" envTdOk tdFile
  pure env

private def checkDirectedPgid (probe : ByteArray) (oracle : ChildOracle) (tmpDir : ByteArray)
    (env0 : Env) : IO (Env × ByteArray × ByteArray) := do
  let mut env := env0
  let aliveFifo := joinPath tmpDir (b "pgid_alive_fifo")
  let stopFifo := joinPath tmpDir (b "pgid_stop_fifo")
  let marker := joinPath tmpDir (b "pgid_bg_marker")
  env ← trackMkfifo "mkfifo pgid alive" env aliveFifo 0o600
  env ← trackMkfifo "mkfifo pgid stop" env stopFifo 0o600

  let pgidSpec : RunSpec := { program := probe, args := #[b "pgid"] }
  let pgidOut ← run pgidSpec
  assertTrue "pgid ok" (pgidOut matches .ok _)
  let (pgidCpid, pgidProbe) := match pgidOut with
    | .ok r =>
      match parseFirstDec? r.stdout with
      | some p => (p, true)
      | none => (env.1.procs.nextFreshPid, false)
    | .error _ => (env.1.procs.nextFreshPid, false)
  assertTrue "pgid parsed pid" pgidProbe
  expectStep "pgid" oracle env pgidSpec pgidOut env.1 pgidCpid (probeChild := true)
  let pgidExtraSpec : RunSpec := { program := probe, args := #[b "pgid", b "extra"] }
  let pgidExtraOut ← run pgidExtraSpec
  assertTrue "pgid extra exit 2"
    (match pgidExtraOut with | .ok r => r == exitTwo | .error _ => false)
  expectStep "pgid extra" oracle env pgidExtraSpec pgidExtraOut

  for lbl in #["0", "1"] do
    runGcFloodCase s!"gc_flood_fifo pe={lbl}" probe oracle env aliveFifo lbl 16

  runGcBgCase "gc_bg_fifo" probe oracle env aliveFifo stopFifo marker none

  let regStop := joinPath tmpDir (b "pgid_reg")
  let regMarker := joinPath tmpDir (b "pgid_reg_marker")
  env ← trackWriteFile "write pgid_reg" env regStop ByteArray.empty
  env ← trackChmod "chmod pgid_reg" env regStop 0o600
  let regAliveFd ← rawOpenFifo aliveFifo false
  try
    assertTrue "gc_bg_fifo reg pre eof false" (!(← rawReadEof regAliveFd))
    let regSpec : RunSpec := {
      program := probe
      args := #[b "gc_bg_fifo", aliveFifo, regStop, regMarker, b "30000"]
      maxOutputBytes := none
    }
    let regOut ← run regSpec
    assertEmptyOk "gc_bg_fifo reg" regOut
    expectStep "gc_bg_fifo reg" oracle env regSpec regOut env.1
    assertTrue "gc_bg_fifo reg alive fifo eof" (← waitFifoEof regAliveFd)
    assertTrue "gc_bg_fifo reg no marker"
      ((← LeanSwe.Io.Fs.lstat regMarker) matches .error .notFound)
  finally
    rawCloseFd regAliveFd
  env ← trackUnlink "unlink pgid_reg" env regStop

  let missing := joinPath tmpDir (b "pgid_missing_fifo")
  let unopenMarker := joinPath tmpDir (b "pgid_unopen_marker")
  let unopenCases : Array (String × Array ByteArray) := #[
    ("gc_flood_fifo missing pe=0", #[b "gc_flood_fifo", missing, b "10", b "0"]),
    ("gc_flood_fifo missing pe=1", #[b "gc_flood_fifo", missing, b "10", b "1"]),
    ("gc_bg_fifo missing", #[b "gc_bg_fifo", missing, missing, unopenMarker, b "10"])
  ]
  for (lbl, args) in unopenCases do
    let sp : RunSpec := { program := probe, args }
    let out ← run sp
    assertTrue s!"{lbl} exit 3" (match out with | .ok r => r == exitThree | .error _ => false)
    expectStep lbl oracle env sp out
  assertTrue "gc_bg_fifo missing no marker"
    ((← LeanSwe.Io.Fs.lstat unopenMarker) matches .error .notFound)

  let fresh := joinPath tmpDir (b "pgid_bad_fresh")
  let badCases : Array (String × Array ByteArray) := #[
    ("gc_flood_fifo bad ms", #[b "gc_flood_fifo", fresh, b "bad", b "0"]),
    ("gc_flood_fifo bad pe", #[b "gc_flood_fifo", fresh, b "10", b "2"]),
    ("gc_flood_fifo short arity", #[b "gc_flood_fifo", fresh, b "10"]),
    ("gc_flood_fifo u64 overflow", #[b "gc_flood_fifo", fresh, b "18446744073709551616", b "0"]),
    ("gc_bg_fifo bad ms", #[b "gc_bg_fifo", fresh, fresh, fresh, b "bad"]),
    ("gc_bg_fifo ms over int_max", #[b "gc_bg_fifo", fresh, fresh, fresh, b "2147483648"]),
    ("gc_bg_fifo short arity", #[b "gc_bg_fifo", fresh])
  ]
  for (lbl, args) in badCases do
    let sp : RunSpec := { program := probe, args }
    let out ← run sp
    assertTrue s!"{lbl} exit 2" (match out with | .ok r => r == exitTwo | .error _ => false)
    expectStep lbl oracle env sp out
    assertTrue s!"{lbl} no fresh file"
      ((← LeanSwe.Io.Fs.lstat fresh) matches .error .notFound)

  let escPid := joinPath tmpDir (b "pgid_esc_pid")
  for cap in (#[0, 16] : Array UInt64) do
    runSelfEscapeFloodCase s!"self_escape_flood cap={cap}" probe oracle env escPid aliveFifo cap

  let escMissingSpec : RunSpec := {
    program := probe
    args := #[b "self_escape_flood", escPid, missing, b "10"]
    maxOutputBytes := some 0
  }
  let escMissingOut ← run escMissingSpec
  assertTrue "self_escape_flood missing exit 3"
    (match escMissingOut with | .ok r => r == exitThree | .error _ => false)
  expectStep "self_escape_flood missing" oracle env escMissingSpec escMissingOut
  assertTrue "self_escape_flood missing no pid file"
    ((← LeanSwe.Io.Fs.lstat escPid) matches .error .notFound)

  let escExcl := joinPath tmpDir (b "pgid_esc_excl")
  for (lbl, wantMode) in #[("0400", (0o400 : UInt32)), ("0600", (0o600 : UInt32))] do
    env ← trackWriteFile s!"write esc_excl {lbl}" env escExcl (b "keep")
    env ← trackChmod s!"chmod esc_excl {lbl}" env escExcl wantMode
    let exclFd ← rawOpenFifo aliveFifo false
    try
      assertTrue s!"self_escape_flood excl {lbl} pre eof false" (!(← rawReadEof exclFd))
      let sp : RunSpec := {
        program := probe
        args := #[b "self_escape_flood", escExcl, aliveFifo, b "10"]
        maxOutputBytes := some 0
      }
      let out ← run sp
      assertTrue s!"self_escape_flood excl {lbl} exit 3"
        (match out with | .ok r => r == exitThree | .error _ => false)
      expectStep s!"self_escape_flood excl {lbl}" (fun _ => ExecPlan.exact exitThree) env sp out
      assertTrue s!"self_escape_flood excl {lbl} fifo eof" (← waitFifoEof exclFd)
    finally
      rawCloseFd exclFd
    let (actualMode, _, _) ← requireLstatMeta s!"esc_excl {lbl}" escExcl
    assertTrue s!"self_escape_flood excl {lbl} mode" (actualMode == wantMode)
    assertTrue s!"self_escape_flood excl {lbl} lstat"
      ((← fsOk s!"lstat esc_excl {lbl}" (LeanSwe.Io.Fs.lstat escExcl)) == .file 4 actualMode)
    assertTrue s!"self_escape_flood excl {lbl} contents"
      ((← fsOk s!"read esc_excl {lbl}" (LeanSwe.Io.Fs.readFile escExcl)) == b "keep")
    env ← trackUnlink s!"unlink esc_excl {lbl}" env escExcl

  let escBadCases : Array (String × Array ByteArray) := #[
    ("self_escape_flood root bad ms", #[b "self_escape_flood", b "/", b "f", b "bad"]),
    ("self_escape_flood bad ms", #[b "self_escape_flood", fresh, fresh, b "bad"]),
    ("self_escape_flood u64 overflow", #[b "self_escape_flood", fresh, fresh, b "18446744073709551616"]),
    ("self_escape_flood short arity", #[b "self_escape_flood", fresh, fresh]),
    ("self_escape_flood extra arity", #[b "self_escape_flood", fresh, fresh, b "10", b "extra"])
  ]
  for (lbl, args) in escBadCases do
    let sp : RunSpec := { program := probe, args, maxOutputBytes := some 0 }
    let out ← run sp
    assertTrue s!"{lbl} exit 2" (match out with | .ok r => r == exitTwo | .error _ => false)
    expectStep lbl oracle env sp out
    assertTrue s!"{lbl} no fresh file"
      ((← LeanSwe.Io.Fs.lstat fresh) matches .error .notFound)

  pure (env, aliveFifo, stopFifo)

private def checkDirectedTimeout (probe : ByteArray) (oracle : ChildOracle)
    (tmpDir pat twoMiB aliveFifo stopFifo : ByteArray) (env0 : Env) : IO (Env × ByteArray) := do
  let mut env := env0
  let spStdinOk : RunSpec := {
    program := probe
    args := #[b "close_stdin_sleep", b "5"]
    timeoutMs := some 15000
  }
  let (o1, dt1) ← runTimed spStdinOk
  assertEmptyOk "tmo close_stdin_sleep 15s" o1
  expectStep "tmo close_stdin_sleep 15s" oracle env spStdinOk o1 (elapsedNs := some dt1)

  let spStdinMax : RunSpec := { spStdinOk with timeoutMs := some u64Max }
  let (o2, dt2) ← runTimed spStdinMax
  assertEmptyOk "tmo close_stdin_sleep u64Max" o2
  expectStep "tmo close_stdin_sleep u64Max" oracle env spStdinMax o2 (elapsedNs := some dt2)

  let spIoOk : RunSpec := {
    program := probe
    args := #[b "close_io_sleep", b "5"]
    timeoutMs := some 15000
  }
  let (o3, dt3) ← runTimed spIoOk
  assertEmptyOk "tmo close_io_sleep 15s" o3
  expectStep "tmo close_io_sleep 15s" oracle env spIoOk o3 (elapsedNs := some dt3)

  let spPgid : RunSpec := { program := probe, args := #[b "pgid"], timeoutMs := some 15000 }
  let (pgOut, pgDt) ← runTimed spPgid
  assertTrue "tmo pgid ok" (pgOut matches .ok _)
  let (pgCpid, pgParsed) := match pgOut with
    | .ok r =>
      match parseFirstDec? r.stdout with
      | some p => (p, true)
      | none => (env.1.procs.nextFreshPid, false)
    | .error _ => (env.1.procs.nextFreshPid, false)
  assertTrue "tmo pgid parsed pid" pgParsed
  expectStep "tmo pgid" oracle env spPgid pgOut env.1 pgCpid (probeChild := true)
    (elapsedNs := some pgDt)

  let sigBlkBefore ← readThreadSigBlk
  let spStdin50 : RunSpec := {
    program := probe
    args := #[b "close_stdin_sleep", b "30000"]
    stdin := repPat pat 262144
    timeoutMs := some 50
  }
  let (o50, dt50) ← runTimed spStdin50
  assertTrue "tmo close_stdin_sleep 50ms timedOut" (o50 matches .error .timedOut)
  expectStep "tmo close_stdin_sleep 50ms" oracle env spStdin50 o50 (elapsedNs := some dt50)
  assertTrue "tmo close_stdin_sleep 50ms preserves thread SigBlk"
    ((← readThreadSigBlk) == sigBlkBefore)

  let spStdin0 : RunSpec := { spStdin50 with timeoutMs := some 0 }
  let (o0, dt0) ← runTimed spStdin0
  assertTrue "tmo close_stdin_sleep 0ms timedOut" (o0 matches .error .timedOut)
  expectStep "tmo close_stdin_sleep 0ms" oracle env spStdin0 o0 (elapsedNs := some dt0)
  assertTrue "tmo close_stdin_sleep 0ms preserves thread SigBlk"
    ((← readThreadSigBlk) == sigBlkBefore)

  let spIo50 : RunSpec := {
    program := probe
    args := #[b "close_io_sleep", b "30000"]
    timeoutMs := some 50
  }
  let (ioOut, ioDt) ← runTimed spIo50
  assertTrue "tmo close_io_sleep 50ms timedOut" (ioOut matches .error .timedOut)
  expectStep "tmo close_io_sleep 50ms" oracle env spIo50 ioOut (elapsedNs := some ioDt)

  let spRel : RunSpec := { program := b "relative", timeoutMs := some 0 }
  let (relOut, relDt) ← runTimed spRel
  assertTrue "tmo relative invalidInput" (relOut matches .error .invalidInput)
  expectStep "tmo relative" rejectOracle env spRel relOut (elapsedNs := some relDt)

  let missPath := joinPath tmpDir (b "tmo_missing")
  let spMiss15 : RunSpec := { program := missPath, timeoutMs := some 15000 }
  let (miss15Out, miss15Dt) ← runTimed spMiss15
  assertTrue "tmo missing 15s notFound" (miss15Out matches .error .notFound)
  expectStep "tmo missing 15s" rejectOracle env spMiss15 miss15Out (elapsedNs := some miss15Dt)

  let spMiss0 : RunSpec := { program := missPath, timeoutMs := some 0 }
  let (miss0Out, miss0Dt) ← runTimed spMiss0
  expectStep "tmo missing 0ms" rejectOracle env spMiss0 miss0Out (elapsedNs := some miss0Dt)

  let spFlood15 : RunSpec := {
    program := probe
    args := #[b "flood_out"]
    maxOutputBytes := some 16
    timeoutMs := some 15000
  }
  let (fl15Out, fl15Dt) ← runTimed spFlood15
  assertTrue "tmo flood_out 15s outputTooLarge" (fl15Out matches .error .outputTooLarge)
  expectStep "tmo flood_out 15s" oracle env spFlood15 fl15Out (elapsedNs := some fl15Dt)

  let spFlood0 : RunSpec := { spFlood15 with timeoutMs := some 0 }
  let (fl0Out, fl0Dt) ← runTimed spFlood0
  expectStep "tmo flood_out 0ms" oracle env spFlood0 fl0Out (elapsedNs := some fl0Dt)

  let tmoMarker := joinPath tmpDir (b "tmo_bg_marker")
  runGcBgCase "tmo gc_bg_fifo 15s" probe oracle env aliveFifo stopFifo tmoMarker none (some 15000)

  let tmoEscPid := joinPath tmpDir (b "tmo_esc_pid")
  runSelfEscapeFloodCase "tmo self_escape_flood 15s" probe oracle env tmoEscPid aliveFifo 16
    (some 15000)

  for (lbl, args) in #[
    ("bad", #[b "close_io_sleep", b "bad"]),
    ("overflow", #[b "close_io_sleep", b "18446744073709551616"]),
    ("short arity", #[b "close_io_sleep"]),
    ("extra arity", #[b "close_io_sleep", b "1", b "2"])
  ] do
    let sp : RunSpec := { program := probe, args, timeoutMs := some 15000 }
    let (out, dt) ← runTimed sp
    assertTrue s!"tmo close_io_sleep {lbl} exit 2"
      (match out with | .ok r => r == exitTwo | .error _ => false)
    expectStep s!"tmo close_io_sleep {lbl}" oracle env sp out (elapsedNs := some dt)

  let tmoAliveFifo := joinPath tmpDir (b "tmo_alive_fifo")
  env ← trackMkfifo "mkfifo tmo alive" env tmoAliveFifo 0o600
  let rfdCheck ← rawOpenFifo tmoAliveFifo false
  try
    assertTrue "tmo fifo no_writer initial true" (← rawFifoNoWriter rfdCheck)
    assertTrue "tmo fifo read_eof initial false" (!(← rawReadEof rfdCheck))
    let wfdCheck ← rawOpenFifo tmoAliveFifo true
    try
      assertTrue "tmo fifo no_writer with writer false" (!(← rawFifoNoWriter rfdCheck))
    finally
      rawCloseFd wfdCheck
    assertTrue "tmo fifo no_writer after close true" (← rawFifoNoWriter rfdCheck)
    assertTrue "tmo fifo read_eof after close true" (← rawReadEof rfdCheck)
  finally
    rawCloseFd rfdCheck

  let tmoTouch := joinPath tmpDir (b "tmo_touch_sleep")
  let mut touchObserved := false
  for i in [:tmoRetryBudgets.size] do
    let ms := tmoRetryBudgets[i]!
    let sigBlkTouch ← readThreadSigBlk
    let created ← runTouchSleepTimeoutCase s!"tmo touch_sleep {ms}ms #{i}" probe oracle env
      tmoTouch twoMiB ms (checkFakeNonEmpty := true)
    assertTrue s!"tmo touch_sleep {ms}ms #{i} preserves thread SigBlk"
      ((← readThreadSigBlk) == sigBlkTouch)
    if created then
      touchObserved := true
      break
  if !touchObserved then
    throw (IO.userError "tmo touch_sleep: never observed created file across retry budgets")

  let tmoTouchAbs ← requireCanonical "tmo touch_sleep ok" tmoTouch
  try
    let spTouchOk : RunSpec := {
      program := probe
      args := #[b "touch_sleep", tmoTouch, b "5"]
      timeoutMs := some 15000
    }
    let (out, dt) ← runTimed spTouchOk
    assertEmptyOk "tmo touch_sleep ok" out
    match ← LeanSwe.Io.Fs.lstat tmoTouch with
    | .ok (.file 0 md) =>
      let (md', uid, gid) ← requireLstatMeta "tmo touch_sleep ok" tmoTouch
      assertTrue "tmo touch_sleep ok mode match" (md' == md)
      let envT := setNode env tmoTouchAbs (.file ByteArray.empty md) (uid, gid)
      checkValid "tmo touch_sleep ok" envT
      expectStep "tmo touch_sleep ok" oracle env spTouchOk out envT.1 (elapsedNs := some dt)
      assertTrue "tmo touch_sleep ok rejects unchanged world"
        (!step oracle env.1 env.2 spTouchOk out env.1 (elapsedNs := some dt))
      fsOk "unlink tmo touch_sleep ok" (LeanSwe.Io.Fs.unlink tmoTouch)
    | other =>
      throw (IO.userError s!"tmo touch_sleep ok: unexpected lstat {repr other}")
  finally
    discard <| LeanSwe.Io.Fs.unlink tmoTouch

  for pe in #["0", "1"] do
    let mut gcObserved := false
    for i in [:tmoRetryBudgets.size] do
      let ms := tmoRetryBudgets[i]!
      let fifo := joinPath tmpDir (b s!"tmo_gc_fifo_{pe}_{i}")
      let pidFile := joinPath tmpDir (b s!"tmo_gc_pid_{pe}_{i}")
      let hit ← withTempFifo s!"tmo gc_sleep_fifo pe={pe} #{i}" env fifo fun envF rfd =>
        runPidSleepTimeoutAttempt s!"tmo gc_sleep_fifo {ms}ms pe={pe} #{i}" probe oracle envF
          pidFile #[b "gc_sleep_fifo", pidFile, fifo, b "30000", b pe] rfd ms
          (escaped := false) (checkPollHup := true) (checkFakeWrongPid := true)
      if hit then
        gcObserved := true
        break
    if !gcObserved then
      throw (IO.userError s!"tmo gc_sleep_fifo pe={pe}: never observed live writer and pid file")

  for pe in #["0", "1"] do
    let pidFile := joinPath tmpDir (b s!"tmo_gc_pid0_{pe}")
    withOpenFifo tmoAliveFifo fun rfd =>
      discard <| runPidSleepTimeoutAttempt s!"tmo gc_sleep_fifo 0ms pe={pe}" probe oracle env
        pidFile #[b "gc_sleep_fifo", pidFile, tmoAliveFifo, b "30000", b pe] rfd 0
        (escaped := false) (checkPollHup := false) (checkFakeWrongPid := false)

  for pe in #["0", "1"] do
    let fifo := joinPath tmpDir (b s!"tmo_gc_ok_fifo_{pe}")
    let pidFile := joinPath tmpDir (b s!"tmo_gc_ok_pid_{pe}")
    runPidSleepOkCase s!"tmo gc_sleep_fifo ok pe={pe}" probe oracle env fifo pidFile
      #[b "gc_sleep_fifo", pidFile, fifo, b "5", b pe] (escaped := false)

  for pe in #["0", "1"] do
    let pidFile := joinPath tmpDir (b s!"tmo_gc_miss_pid_{pe}")
    let sp : RunSpec := {
      program := probe
      args := #[b "gc_sleep_fifo", pidFile, missPath, b "10", b pe]
      maxOutputBytes := some 0
      timeoutMs := some 15000
    }
    let (out, dt) ← runTimed sp
    assertTrue s!"tmo gc_sleep_fifo missing pe={pe} exit 3"
      (match out with | .ok r => r == exitThree | .error _ => false)
    expectStep s!"tmo gc_sleep_fifo missing pe={pe}" oracle env sp out (elapsedNs := some dt)
    assertTrue s!"tmo gc_sleep_fifo missing pe={pe} no pid file"
      ((← LeanSwe.Io.Fs.lstat pidFile) matches .error .notFound)

  let gcExclFifo := joinPath tmpDir (b "tmo_gc_excl_fifo")
  let gcExclSentinel := joinPath tmpDir (b "tmo_gc_excl_sentinel")
  env ← runPidExclSentinelCase "tmo gc_sleep_fifo pe=0" probe env gcExclFifo gcExclSentinel
    #[b "gc_sleep_fifo", gcExclSentinel, gcExclFifo, b "10", b "0"]

  let mut escObserved := false
  for i in [:tmoRetryBudgets.size] do
    let ms := tmoRetryBudgets[i]!
    let fifo := joinPath tmpDir (b s!"tmo_esc_fifo_{i}")
    let pidFile := joinPath tmpDir (b s!"tmo_esc_pid_{i}")
    let hit ← withTempFifo s!"tmo self_escape_sleep #{i}" env fifo fun envF rfd =>
      runPidSleepTimeoutAttempt s!"tmo self_escape_sleep {ms}ms #{i}" probe oracle envF
        pidFile #[b "self_escape_sleep", pidFile, fifo, b "30000"] rfd ms
        (escaped := true) (checkPollHup := true) (checkFakeWrongPid := true)
    if hit then
      escObserved := true
      break
  if !escObserved then
    throw (IO.userError "tmo self_escape_sleep: never observed live writer and pid file")

  let escPid0 := joinPath tmpDir (b "tmo_esc_sleep_pid0")
  withOpenFifo tmoAliveFifo fun rfd =>
    discard <| runPidSleepTimeoutAttempt "tmo self_escape_sleep 0ms" probe oracle env
      escPid0 #[b "self_escape_sleep", escPid0, tmoAliveFifo, b "30000"] rfd 0
      (escaped := true) (checkPollHup := false) (checkFakeWrongPid := false)

  let escOkFifo := joinPath tmpDir (b "tmo_esc_ok_fifo")
  let escOkPid := joinPath tmpDir (b "tmo_esc_ok_pid")
  runPidSleepOkCase "tmo self_escape_sleep ok" probe oracle env escOkFifo escOkPid
    #[b "self_escape_sleep", escOkPid, escOkFifo, b "5"] (escaped := true)

  let escMissPid := joinPath tmpDir (b "tmo_esc_miss_pid")
  let spEscMiss : RunSpec := {
    program := probe
    args := #[b "self_escape_sleep", escMissPid, missPath, b "10"]
    maxOutputBytes := some 0
    timeoutMs := some 15000
  }
  let (escMissOut, escMissDt) ← runTimed spEscMiss
  assertTrue "tmo self_escape_sleep missing exit 3"
    (match escMissOut with | .ok r => r == exitThree | .error _ => false)
  expectStep "tmo self_escape_sleep missing" oracle env spEscMiss escMissOut
    (elapsedNs := some escMissDt)
  assertTrue "tmo self_escape_sleep missing no pid file"
    ((← LeanSwe.Io.Fs.lstat escMissPid) matches .error .notFound)

  let escExclFifo := joinPath tmpDir (b "tmo_esc_excl_fifo")
  let escExclSentinel := joinPath tmpDir (b "tmo_esc_excl_sentinel")
  env ← runPidExclSentinelCase "tmo self_escape_sleep" probe env escExclFifo escExclSentinel
    #[b "self_escape_sleep", escExclSentinel, escExclFifo, b "10"]

  let spFloodUncapped20 : RunSpec := {
    program := probe
    args := #[b "flood_out"]
    maxOutputBytes := none
    timeoutMs := some 20
  }
  let (fl20Out, fl20Dt) ← runTimed spFloodUncapped20
  assertTrue "tmo flood_out uncapped 20ms timedOut" (fl20Out matches .error .timedOut)
  expectStep "tmo flood_out uncapped 20ms" oracle env spFloodUncapped20 fl20Out
    (elapsedNs := some fl20Dt)

  let td20Path := joinPath tmpDir (b "tmo_td_20")
  let td20Abs ← requireCanonical "tmo touch_dual 20ms" td20Path
  assertTrue "tmo touch_dual 20ms pre absent"
    ((← LeanSwe.Io.Fs.lstat td20Path) matches .error .notFound)
  try
    let spTd20 : RunSpec := {
      program := probe
      args := #[b "touch_dual", td20Path, b "1000000000000000", b "0"]
      maxOutputBytes := none
      timeoutMs := some 20
    }
    let (td20Out, td20Dt) ← runTimed spTd20
    assertTrue "tmo touch_dual 20ms timedOut" (td20Out matches .error .timedOut)
    match ← LeanSwe.Io.Fs.lstat td20Path with
    | .ok (.file 0 md) =>
      let (md', uid, gid) ← requireLstatMeta "tmo touch_dual 20ms" td20Path
      assertTrue "tmo touch_dual 20ms mode match" (md' == md)
      let envT := setNode env td20Abs (.file ByteArray.empty md) (uid, gid)
      checkValid "tmo touch_dual 20ms" envT
      expectStep "tmo touch_dual 20ms" oracle env spTd20 td20Out envT.1 (elapsedNs := some td20Dt)
      let envFake := setNode env td20Abs (.file (b "x") md) (uid, gid)
      checkValid "tmo touch_dual 20ms fake" envFake
      assertTrue "tmo touch_dual 20ms rejects non-empty"
        (!step oracle env.1 env.2 spTd20 td20Out envFake.1 (elapsedNs := some td20Dt))
      fsOk "unlink tmo touch_dual 20ms" (LeanSwe.Io.Fs.unlink td20Path)
    | .error .notFound =>
      expectStep "tmo touch_dual 20ms" oracle env spTd20 td20Out env.1 (elapsedNs := some td20Dt)
    | other =>
      throw (IO.userError s!"tmo touch_dual 20ms: unexpected lstat {repr other}")
  finally
    discard <| LeanSwe.Io.Fs.unlink td20Path

  for ms in (#[0, 1] : Array UInt64) do
    let pTouch := joinPath tmpDir (b s!"tmo_fast_touch_{ms}")
    runObservedFastTimeoutCase s!"tmo fast touch {ms}ms" probe oracle env pTouch
      #[b "touch", pTouch] ByteArray.empty ms
    let pTd := joinPath tmpDir (b s!"tmo_fast_td_{ms}")
    runObservedFastTimeoutCase s!"tmo fast touch_dual {ms}ms" probe oracle env pTd
      #[b "touch_dual", pTd, b "262144", b "262144"] ByteArray.empty ms
    let pCors := joinPath tmpDir (b s!"tmo_fast_cors_{ms}")
    runObservedFastTimeoutCase s!"tmo fast close_out_read_stdin {ms}ms" probe oracle env pCors
      #[b "close_out_read_stdin", pCors] twoMiB ms

  let escFloodPid0 := joinPath tmpDir (b "tmo_esc_flood_pid0")
  withOpenFifo tmoAliveFifo fun rfd =>
    discard <| runPidSleepTimeoutAttempt "tmo self_escape_flood 0ms" probe oracle env
      escFloodPid0 #[b "self_escape_flood", escFloodPid0, tmoAliveFifo, b "30000"] rfd 0
      (escaped := true) (checkPollHup := false) (checkFakeWrongPid := false) (expectNl := false)

  let tmoFresh := joinPath tmpDir (b "tmo_bad_fresh")
  for (lbl, args) in #[
    ("touch_sleep root bad ms", #[b "touch_sleep", b "/", b "bad"]),
    ("touch_sleep bad ms", #[b "touch_sleep", tmoFresh, b "bad"]),
    ("touch_sleep overflow ms", #[b "touch_sleep", tmoFresh, b "18446744073709551616"]),
    ("touch_sleep short arity", #[b "touch_sleep", tmoFresh]),
    ("touch_sleep extra arity", #[b "touch_sleep", tmoFresh, b "10", b "extra"]),
    ("gc_sleep_fifo root bad ms", #[b "gc_sleep_fifo", b "/", tmoFresh, b "bad", b "0"]),
    ("gc_sleep_fifo root bad pe", #[b "gc_sleep_fifo", b "/", tmoFresh, b "10", b "2"]),
    ("gc_sleep_fifo bad ms", #[b "gc_sleep_fifo", tmoFresh, tmoFresh, b "bad", b "0"]),
    ("gc_sleep_fifo overflow ms",
      #[b "gc_sleep_fifo", tmoFresh, tmoFresh, b "18446744073709551616", b "0"]),
    ("gc_sleep_fifo bad pe", #[b "gc_sleep_fifo", tmoFresh, tmoFresh, b "10", b "2"]),
    ("gc_sleep_fifo short arity", #[b "gc_sleep_fifo", tmoFresh, tmoFresh, b "10"]),
    ("gc_sleep_fifo extra arity",
      #[b "gc_sleep_fifo", tmoFresh, tmoFresh, b "10", b "0", b "extra"]),
    ("self_escape_sleep root bad ms", #[b "self_escape_sleep", b "/", tmoFresh, b "bad"]),
    ("self_escape_sleep bad ms", #[b "self_escape_sleep", tmoFresh, tmoFresh, b "bad"]),
    ("self_escape_sleep overflow ms",
      #[b "self_escape_sleep", tmoFresh, tmoFresh, b "18446744073709551616"]),
    ("self_escape_sleep short arity", #[b "self_escape_sleep", tmoFresh, tmoFresh]),
    ("self_escape_sleep extra arity",
      #[b "self_escape_sleep", tmoFresh, tmoFresh, b "10", b "extra"])
  ] do
    let sp : RunSpec := {
      program := probe
      args
      maxOutputBytes := some 0
      timeoutMs := some 15000
    }
    let (out, dt) ← runTimed sp
    assertTrue s!"tmo {lbl} exit 2"
      (match out with | .ok r => r == exitTwo | .error _ => false)
    expectStep s!"tmo {lbl}" oracle env sp out (elapsedNs := some dt)
    assertTrue s!"tmo {lbl} no fresh file"
      ((← LeanSwe.Io.Fs.lstat tmoFresh) matches .error .notFound)

  pure (env, tmoAliveFifo)

private def checkDirectedExecFormats (probeBytes : ByteArray) (oracle : ChildOracle)
    (tmpDir probeLink : ByteArray) (env0 : Env) :
    IO (Env × ByteArray × ByteArray × ByteArray) := do
  let elfPrefix : ByteArray := ⟨#[0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01]⟩
  assertTrue "probe elf header" (probeBytes.size >= 20 && hasPfx probeBytes elfPrefix)
  let emLo := probeBytes.get! 18
  let emHi := probeBytes.get! 19
  let eMachine := emLo.toNat + emHi.toNat * 256
  assertTrue "probe elf machine" (eMachine == 62 || eMachine == 183)
  let corruptElfFile := joinPath tmpDir (b "corrupt_elf")
  let zero64File := joinPath tmpDir (b "zero64")
  let badInterpElfFile := joinPath tmpDir (b "bad_interp_elf")
  let corruptElfData := mkElfWithInterp emLo emHi 0x8000000000000000 2 ByteArray.empty
  let zero64Data := repByte 0 64
  let badInterpTail := zero64File.push 0
  let badInterpElfData := mkElfWithInterp emLo emHi 120 badInterpTail.size.toUInt64 badInterpTail
  assertTrue "corrupt elf differs from probe" (corruptElfData != probeBytes)
  assertTrue "zero64 differs from probe" (zero64Data != probeBytes)
  assertTrue "bad interp elf differs from probe" (badInterpElfData != probeBytes)
  let mut env := env0
  env ← trackWriteFile "write corrupt_elf" env corruptElfFile corruptElfData
  env ← trackChmod "chmod corrupt_elf" env corruptElfFile 0o755
  env ← trackWriteFile "write zero64" env zero64File zero64Data
  env ← trackChmod "chmod zero64" env zero64File 0o755
  env ← trackWriteFile "write bad_interp_elf" env badInterpElfFile badInterpElfData
  env ← trackChmod "chmod bad_interp_elf" env badInterpElfFile 0o755
  let corruptElfSpec : RunSpec := { program := corruptElfFile, env := some #[] }
  let corruptElfOut ← run corruptElfSpec
  assertTrue "corrupt elf notExecutable" (corruptElfOut matches .error .notExecutable)
  expectStep "corrupt elf" oracle env corruptElfSpec corruptElfOut
  let zero64Spec : RunSpec := { program := zero64File, env := some #[] }
  let zero64Out ← run zero64Spec
  assertTrue "zero64 notExecutable" (zero64Out matches .error .notExecutable)
  expectStep "zero64" oracle env zero64Spec zero64Out
  let badInterpElfSpec : RunSpec := { program := badInterpElfFile, env := some #[] }
  let badInterpElfOut ← run badInterpElfSpec
  assertTrue "bad interp elf notExecutable" (badInterpElfOut matches .error .notExecutable)
  expectStep "bad interp elf" oracle env badInterpElfSpec badInterpElfOut
  let shOkData := b "#!" ++ probeLink ++ b " args\n"
  let shMissData := b "#!" ++ joinPath tmpDir (b "no_interp") ++ b "\n"
  if shOkData.size <= 256 && !hasShebangWs tmpDir then
    let shOkFile := joinPath tmpDir (b "sh_ok")
    let shMissFile := joinPath tmpDir (b "sh_miss")
    env ← trackWriteFile "write sh_ok" env shOkFile shOkData
    env ← trackChmod "chmod sh_ok" env shOkFile 0o755
    env ← trackWriteFile "write sh_miss" env shMissFile shMissData
    env ← trackChmod "chmod sh_miss" env shMissFile 0o755
    let shWant : RunResult := { emptyOk with stdout := renderNullArgs #[shOkFile, b "hi", b ""] }
    let shOracle : ChildOracle := fun call =>
      if !execCallValid call then
        .exec fun _ _ => false
      else
        .exec
          (fun r _ => call.programData == shOkData && r == shWant)
          (if call.programData == shMissData then [.notFound] else [])
    let shOkSpec : RunSpec := { program := shOkFile, args := #[b "hi", b ""], env := some #[] }
    let shOkOut ← run shOkSpec
    assertTrue "sh_ok ok" (shOkOut matches .ok _)
    expectStep "sh_ok" shOracle env shOkSpec shOkOut
    let shMissSpec : RunSpec := { program := shMissFile, env := some #[] }
    let shMissOut ← run shMissSpec
    assertTrue "sh_miss notFound" (shMissOut matches .error .notFound)
    expectStep "sh_miss" shOracle env shMissSpec shMissOut
    assertTrue "sh_miss rejectOracle" (!step rejectOracle env.1 env.2 shMissSpec shMissOut env.1)
  pure (env, corruptElfFile, zero64File, badInterpElfFile)

private def checkDirectedSharedStdin (probe : ByteArray) (oracle : ChildOracle) (env : Env)
    (binStdin pat : ByteArray) : IO Unit := do
  let sharedBig := repPat pat (max 262144 (20 * env.2.pageSize))
  let sharedCap := some (sharedBig.size + 64).toUInt64
  for (lbl, chunk, st, cap) in #[
    ("dup_stdin empty", "13", ByteArray.empty, none),
    ("dup_stdin binary NUL", "13", binStdin, none),
    ("dup_stdin big", "4097", sharedBig, sharedCap)
  ] do
    let sp : RunSpec := {
      program := probe
      args := #[b "dup_stdin", b chunk]
      stdin := st
      maxOutputBytes := cap
    }
    expectStep lbl oracle env sp (← run sp)
  for (lbl, pfx, pauseMs, st, cap) in #[
    ("fork_stdin empty", "17", "0", ByteArray.empty, none),
    ("fork_stdin binary NUL", "137", "0", binStdin, none),
    ("fork_stdin big pause", "4097", "20", sharedBig, sharedCap)
  ] do
    let sp : RunSpec := {
      program := probe
      args := #[b "fork_stdin", b pfx, b pauseMs]
      stdin := st
      maxOutputBytes := cap
    }
    let (out, dt) ← runTimed sp
    expectStep lbl oracle env sp out (elapsedNs := some dt)
  for (lbl, args) in #[
    ("live dup_stdin arity", #[b "dup_stdin"]),
    ("live dup_stdin zero", #[b "dup_stdin", b "0"]),
    ("live dup_stdin over", #[b "dup_stdin", b "8193"]),
    ("live fork_stdin arity", #[b "fork_stdin", b "0"]),
    ("live fork_stdin prefix overflow", #[b "fork_stdin", b "18446744073709551616", b "0"]),
    ("live fork_stdin pause overflow", #[b "fork_stdin", b "0", b "18446744073709551616"])
  ] do
    let sp : RunSpec := { program := probe, args }
    expectStep lbl oracle env sp (← run sp)

private def checkDirected (seed : UInt64) (probe probeBytes : ByteArray) (oracle : ChildOracle)
    (tmpDir noPermDir parentCwd : ByteArray) (env0 : Env) (dacMatch : Bool) :
    IO (Env × RandFixtures) := do
  let subDir := joinPath tmpDir (b "sub")
  let noPermProg := joinPath noPermDir (b "p")
  let noPermSub := joinPath noPermDir (b "d")
  let regFile := joinPath tmpDir (b "reg")
  let fifoFile := joinPath tmpDir (b "fifo")
  let symFifoSlash := joinPath tmpDir (b "sym_fifo_slash")
  let noExecFile := joinPath tmpDir (b "noexec")
  let probe001 := joinPath tmpDir (b "probe_001")
  let probe010 := joinPath tmpDir (b "probe_010")
  let probe100 := joinPath tmpDir (b "probe_100")
  let emptyExecFile := joinPath tmpDir (b "empty_exec")
  let loopA := joinPath tmpDir (b "loop_a")
  let loopB := joinPath tmpDir (b "loop_b")
  let probeLink := joinPath tmpDir (b "probe_link")
  let symRegSlash := joinPath tmpDir (b "sym_reg_slash")
  let symDirSlash := joinPath tmpDir (b "sym_dir_slash")
  let symLongSeg := joinPath tmpDir (b "sym_long_seg")
  let symMissing := joinPath tmpDir (b "sym_missing")
  let sinkFile := joinPath tmpDir (b "stdin_sink")
  let touchFile := joinPath tmpDir (b "touched")

  let canRestoreParent ← rawChdir parentCwd
  let mut env := env0
  env ← trackMkdir "mkdir sub" env subDir
  env ← trackMkdir "mkdir noperm" env noPermDir
  env ← trackWriteFile "write noperm prog" env noPermProg probeBytes
  env ← trackChmod "chmod noperm prog" env noPermProg 0o755
  env ← trackMkdir "mkdir noperm sub" env noPermSub
  if canRestoreParent then
    try
      env ← trackChdir "cd noperm" env noPermDir
      env ← trackChmod "chmod noperm" env noPermDir 0o000
      let sp000 : RunSpec := { program := probe, args := #[b "exit", b "0"], cwd := none }
      let out000 ← run sp000
      assertEmptyOk "cwd none in 000" out000
      expectStep "cwd none in 000" oracle env sp000 out000
      env ← trackChdir "restore after 000" env parentCwd
    finally
      discard <| rawChdir parentCwd
  else
    env ← trackChmod "chmod noperm" env noPermDir 0o000
  env ← trackWriteFile "write reg" env regFile (b "data")
  env ← trackMkfifo "mkfifo fifo" env fifoFile 0o755
  env ← trackSymlink "symlink symFifoSlash" env (b "fifo/") symFifoSlash
  env ← trackWriteFile "write noexec" env noExecFile (b "#!/bin/sh\n")
  env ← trackChmod "chmod noexec" env noExecFile 0o644
  env ← trackWriteFile "write probe_001" env probe001 probeBytes
  env ← trackChmod "chmod probe_001" env probe001 0o001
  env ← trackWriteFile "write probe_010" env probe010 probeBytes
  env ← trackChmod "chmod probe_010" env probe010 0o010
  env ← trackWriteFile "write probe_100" env probe100 probeBytes
  env ← trackChmod "chmod probe_100" env probe100 0o100
  env ← trackWriteFile "write empty_exec" env emptyExecFile ByteArray.empty
  env ← trackChmod "chmod empty_exec" env emptyExecFile 0o755
  env ← trackSymlink "symlink loopA" env loopB loopA
  env ← trackSymlink "symlink loopB" env loopA loopB
  env ← trackSymlink "symlink probeLink" env probe probeLink
  env ← trackSymlink "symlink symRegSlash" env (b "reg/") symRegSlash
  env ← trackSymlink "symlink symDirSlash" env (b "sub/") symDirSlash
  env ← trackSymlink "symlink symLongSeg" env (repByte 0x61 256) symLongSeg
  env ← trackSymlink "symlink symMissing" env (b "dangling") symMissing

  let path4096 ← makeExactLenPath tmpDir 4096
  let path4095 ← makeExactLenPath tmpDir 4095
  let seg256 := joinPath tmpDir (repByte 0x78 256)
  let seg255 := joinPath tmpDir (repByte 0x78 255)
  assertTrue "path4095 valid" (validateAbsPath path4095)
  assertTrue "path4096 invalid" (!validateAbsPath path4096)
  assertTrue "seg255 valid" (validateAbsPath seg255)
  assertTrue "seg256 invalid" (!validateAbsPath seg256)

  let badPaths : Array ByteArray := #[
    b "", b "rel", b "bin/true", b "/tmp/", b "/tmp//a", b "/tmp/.", b "/tmp/..",
    b "/tmp/./a", b "/tmp/../a", ⟨#[0x2f, 0x74, 0, 0x61]⟩, path4096, seg256
  ]
  for h : i in [0 : badPaths.size] do
    let bp := badPaths[i]
    let sp1 : RunSpec := { program := bp }
    expectStep s!"bad program[{i}]" rejectOracle env sp1 (← run sp1)
    let sp2 : RunSpec := { program := probe, args := #[b "pwd"], cwd := some bp }
    expectStep s!"bad cwd[{i}]" rejectOracle env sp2 (← run sp2)

  let badArgSpecs : Array (Array ByteArray) := #[
    #[⟨#[0]⟩],
    #[⟨#[0x61, 0, 0x62]⟩],
    #[b "echo", ⟨#[0x78, 0]⟩]
  ]
  for h : i in [0 : badArgSpecs.size] do
    let sp : RunSpec := { program := probe, args := badArgSpecs[i] }
    expectStep s!"bad args[{i}]" rejectOracle env sp (← run sp)

  let badEnvs : Array (Array (ByteArray × ByteArray)) := #[
    #[(b "", b "v")],
    #[(⟨#[0x41, 0, 0x42]⟩, b "v")],
    #[(b "A=B", b "v")],
    #[(b "A", ⟨#[0x76, 0, 0x77]⟩)],
    #[(b "OK", b "1"), (b "BAD=KEY", b "2")]
  ]
  for h : i in [0 : badEnvs.size] do
    let sp : RunSpec := { program := probe, args := #[b "env"], env := some badEnvs[i] }
    expectStep s!"bad env[{i}]" rejectOracle env sp (← run sp)

  let rootProg : RunSpec := { program := b "/" }
  expectStep "program=/" rejectOracle env rootProg (← run rootProg)
  let p4095Spec : RunSpec := { program := path4095 }
  expectStep "program 4095" rejectOracle env p4095Spec (← run p4095Spec)
  let s255Spec : RunSpec := { program := seg255 }
  expectStep "program seg255" rejectOracle env s255Spec (← run s255Spec)

  let missProg : RunSpec := { program := joinPath tmpDir (b "missing") }
  expectStep "notFound" rejectOracle env missProg (← run missProg)
  let dirProg : RunSpec := { program := b "/tmp" }
  expectStep "dir /tmp" rejectOracle env dirProg (← run dirProg)
  let tmpDirProg : RunSpec := { program := tmpDir }
  expectStep "dir tmpDir" rejectOracle env tmpDirProg (← run tmpDirProg)
  let noExecSpec : RunSpec := { program := noExecFile }
  expectStep "noexec 0644" rejectOracle env noExecSpec (← run noExecSpec)
  let notDirSpec : RunSpec := { program := joinPath regFile (b "child") }
  expectStep "notDir prog" rejectOracle env notDirSpec (← run notDirSpec)
  let emptyExecSpec : RunSpec := { program := emptyExecFile }
  expectStep "empty +x" rejectOracle env emptyExecSpec (← run emptyExecSpec)
  let (envFmt, corruptElfFile, zero64File, badInterpElfFile) ←
    checkDirectedExecFormats probeBytes oracle tmpDir probeLink env
  env := envFmt
  let loopProgSpec : RunSpec := { program := loopA }
  expectStep "symlinkLoop prog" rejectOracle env loopProgSpec (← run loopProgSpec)
  let symRegProg : RunSpec := { program := symRegSlash }
  expectStep "symRegSlash prog" rejectOracle env symRegProg (← run symRegProg)
  let symDirProg : RunSpec := { program := symDirSlash }
  expectStep "symDirSlash prog" rejectOracle env symDirProg (← run symDirProg)
  let symLongProg : RunSpec := { program := symLongSeg }
  expectStep "symLongSeg prog" rejectOracle env symLongProg (← run symLongProg)
  let symMissProg : RunSpec := { program := symMissing }
  expectStep "symMissing prog" rejectOracle env symMissProg (← run symMissProg)

  let cwdMiss : RunSpec := { program := probe, args := #[b "pwd"], cwd := some (joinPath tmpDir (b "no_dir")) }
  expectStep "cwd notFound" rejectOracle env cwdMiss (← run cwdMiss)
  let cwdNotDir : RunSpec := { program := probe, args := #[b "pwd"], cwd := some regFile }
  expectStep "cwd notDir" rejectOracle env cwdNotDir (← run cwdNotDir)
  let cwdLoop : RunSpec := { program := probe, args := #[b "pwd"], cwd := some loopA }
  expectStep "cwd symlinkLoop" rejectOracle env cwdLoop (← run cwdLoop)
  let cwdSymReg : RunSpec := { program := probe, args := #[b "pwd"], cwd := some symRegSlash }
  expectStep "cwd symRegSlash" rejectOracle env cwdSymReg (← run cwdSymReg)
  let cwdSymLong : RunSpec := { program := probe, args := #[b "pwd"], cwd := some symLongSeg }
  expectStep "cwd symLongSeg" rejectOracle env cwdSymLong (← run cwdSymLong)
  let cwdSymMiss : RunSpec := { program := probe, args := #[b "pwd"], cwd := some symMissing }
  expectStep "cwd symMissing" rejectOracle env cwdSymMiss (← run cwdSymMiss)
  let chdirBeforeMiss : RunSpec := { program := loopA, cwd := some (joinPath tmpDir (b "no_dir")) }
  let chdirBeforeMissOut ← run chdirBeforeMiss
  assertTrue "chdir before execve missing" (chdirBeforeMissOut matches .error .notFound)
  expectStep "chdir before execve missing" rejectOracle env chdirBeforeMiss chdirBeforeMissOut
  let chdirBeforeNotDir : RunSpec := { program := joinPath tmpDir (b "missing"), cwd := some regFile }
  let chdirBeforeNotDirOut ← run chdirBeforeNotDir
  assertTrue "chdir before execve notDir" (chdirBeforeNotDirOut matches .error .notDir)
  expectStep "chdir before execve notDir" rejectOracle env chdirBeforeNotDir chdirBeforeNotDirOut
  let fifoProg : RunSpec := { program := fifoFile }
  let fifoProgOut ← run fifoProg
  assertTrue "fifo prog permissionDenied" (fifoProgOut matches .error .permissionDenied)
  expectStep "fifo prog" rejectOracle env fifoProg fifoProgOut
  let symFifoProg : RunSpec := { program := symFifoSlash }
  let symFifoProgOut ← run symFifoProg
  assertTrue "symFifoSlash prog notDir" (symFifoProgOut matches .error .notDir)
  expectStep "symFifoSlash prog" rejectOracle env symFifoProg symFifoProgOut
  let cwdFifo : RunSpec := { program := probe, args := #[b "pwd"], cwd := some fifoFile }
  let cwdFifoOut ← run cwdFifo
  assertTrue "cwd fifo notDir" (cwdFifoOut matches .error .notDir)
  expectStep "cwd fifo" rejectOracle env cwdFifo cwdFifoOut
  let cwdSymFifo : RunSpec := { program := probe, args := #[b "pwd"], cwd := some symFifoSlash }
  let cwdSymFifoOut ← run cwdSymFifo
  assertTrue "cwd symFifoSlash notDir" (cwdSymFifoOut matches .error .notDir)
  expectStep "cwd symFifoSlash" rejectOracle env cwdSymFifo cwdSymFifoOut

  let sp100 : RunSpec := { program := probe100, args := #[b "exit", b "0"] }
  let out100 ← run sp100
  assertEmptyOk "exec probe 100" out100
  expectStep "exec probe 100" oracle env sp100 out100

  if dacMatch then
    let cwdNoPerm : RunSpec := { program := probe, args := #[b "pwd"], cwd := some noPermDir }
    if env.2.fs.euid == 0 then
      expectStep "cwd noperm root" oracle env cwdNoPerm (← run cwdNoPerm)
    else
      expectStep "cwd permissionDenied" rejectOracle env cwdNoPerm (← run cwdNoPerm)
    for (lbl, pf) in #[("001", probe001), ("010", probe010)] do
      let sp : RunSpec := { program := pf, args := #[b "exit", b "0"] }
      let out ← run sp
      if env.2.fs.euid == 0 then
        assertEmptyOk s!"exec probe {lbl} root" out
        expectStep s!"exec probe {lbl} root" oracle env sp out
      else
        assertTrue s!"exec probe {lbl} permissionDenied" (out matches .error .permissionDenied)
        expectStep s!"exec probe {lbl}" rejectOracle env sp out
    let ancProgSpec : RunSpec := { program := noPermProg, args := #[b "exit", b "0"] }
    let ancCwdSpec : RunSpec := { program := probe, args := #[b "pwd"], cwd := some noPermSub }
    let checkAnc (lbl : String) (curEnv : Env) : IO Unit := do
      let pOut ← run ancProgSpec
      let cOut ← run ancCwdSpec
      if curEnv.2.fs.euid == 0 then
        assertEmptyOk s!"anc {lbl} prog root" pOut
        expectStep s!"anc {lbl} prog root" oracle curEnv ancProgSpec pOut
        expectStep s!"anc {lbl} cwd root" oracle curEnv ancCwdSpec cOut
      else
        assertTrue s!"anc {lbl} prog denied" (pOut matches .error .permissionDenied)
        expectStep s!"anc {lbl} prog denied" rejectOracle curEnv ancProgSpec pOut
        assertTrue s!"anc {lbl} cwd denied" (cOut matches .error .permissionDenied)
        expectStep s!"anc {lbl} cwd denied" rejectOracle curEnv ancCwdSpec cOut
    checkAnc "000" env
    env ← trackChmod "chmod noperm 444" env noPermDir 0o444
    checkAnc "444" env
    env ← trackChmod "chmod noperm 000" env noPermDir 0o000

  if canRestoreParent then
    let deadDir := joinPath tmpDir (b "dead_cwd")
    env ← trackMkdir "mkdir dead_cwd" env deadDir
    try
      env ← trackChdir "cd dead_cwd" env deadDir
      env ← trackRmdir "rmdir dead_cwd" env deadDir
      assertTrue "dead_cwd state" (env.2.fs.deadCwds.contains env.1.procs.self)
      let deadNone : RunSpec := { program := probe, args := #[b "exit", b "7"], cwd := none }
      let deadNoneOut ← run deadNone
      match deadNoneOut with
      | .ok r =>
        assertTrue "dead cwd none exit 7" (r == { emptyOk with status := .exited 7 })
      | .error e =>
        throw (IO.userError s!"process fuzz unexpected error (dead cwd none): {repr e}")
      expectStep "dead cwd none" oracle env deadNone deadNoneOut
      let deadSome : RunSpec := { program := probe, args := #[b "pwd"], cwd := some subDir }
      expectStep "dead cwd some" oracle env deadSome (← run deadSome)
      env ← trackChdir "restore after dead_cwd" env parentCwd
    finally
      discard <| rawChdir parentCwd

  let e2bigSpec : RunSpec := { program := probe, args := #[b "echo", repByte 0x41 4194304] }
  let e2bigOut ← run e2bigSpec
  assertTrue "e2big 4MiB returns invalidInput" (e2bigOut matches .error .invalidInput)
  expectStep "e2big 4MiB" rejectOracle env e2bigSpec e2bigOut

  let argLimit := match env.2.rlimStack with
    | none => 6291456
    | some r => max (min (r / 4) 6291456) 131072
  let headroom := 4128 + 64 + env.2.pageSize
  let baseArgs := (probe.size + 1) + 5 + headroom + 2 * 8
  let baseEnv := (probe.size + 1) + 5 + 2 + 7 + headroom + 4 * 8

  if env.2.rlimStack.all (· >= 262144) then
    if argLimit >= baseArgs + 9 then
      let okArgSizes ← packSizes "exact argLimit args" 100000 9 (argLimit - baseArgs)
      let exactArgsSpec : RunSpec :=
        { program := probe, args := #[b "echo"] ++ okArgSizes.map (repByte 0x61), env := some #[] }
      assertTrue "exact argLimit args not mayBeTooBig" (!mayBeTooBig env.2 exactArgsSpec #[])
      let exactArgsOut ← run exactArgsSpec
      assertTrue "exact argLimit args ok" (exactArgsOut matches .ok _)
      expectStep "exact argLimit args" oracle env exactArgsSpec exactArgsOut

      let overArgSizes ← packSizes "over argLimit+1 args" 100000 9 (argLimit - baseArgs + 1)
      let overArgsSpec : RunSpec :=
        { program := probe, args := #[b "echo"] ++ overArgSizes.map (repByte 0x61), env := some #[] }
      assertTrue "over argLimit+1 args mayBeTooBig" (mayBeTooBig env.2 overArgsSpec #[])
      expectStep "over argLimit+1 args" oracle env overArgsSpec (← run overArgsSpec)

    if argLimit >= baseEnv + 11 then
      let okEnvSizes ← packSizes "exact argLimit env" 100000 11 (argLimit - baseEnv)
      let (exactPairs, exactEff) := mkPackedEnv okEnvSizes
      let exactEnvSpec : RunSpec :=
        { program := probe, args := #[b "exit", b "0"], env := some exactPairs }
      assertTrue "exact argLimit env not mayBeTooBig" (!mayBeTooBig env.2 exactEnvSpec exactEff)
      let exactEnvOut ← run exactEnvSpec
      assertTrue "exact argLimit env ok" (exactEnvOut matches .ok _)
      expectStep "exact argLimit env" oracle env exactEnvSpec exactEnvOut

      let overEnvSizes ← packSizes "over argLimit+1 env" 100000 11 (argLimit - baseEnv + 1)
      let (bigPairs, bigEff) := mkPackedEnv overEnvSizes
      let spBig : RunSpec :=
        { program := probe, args := #[b "exit", b "0"], env := some bigPairs }
      assertTrue "over argLimit+1 env mayBeTooBig" (mayBeTooBig env.2 spBig bigEff)
      expectStep "over argLimit+1 env" oracle env spBig (← run spBig)

    let nearEnvPairs : Array (ByteArray × ByteArray) :=
      #[(b "EMPTY", b ""), (b "BIG", repByte 0x62 100000)]
    let nearEnvEff : Array EnvEntry := nearEnvPairs.map fun (k, v) => ⟨k, v⟩
    let nearEnvSpec : RunSpec := { program := probe, args := #[b "env"], env := some nearEnvPairs }
    let nearEnvOut ← run nearEnvSpec
    if argLimit >= (probe.size + 1) + 4 + 100012 + headroom + 4 * 8 then
      assertTrue "near-128k env not mayBeTooBig" (!mayBeTooBig env.2 nearEnvSpec nearEnvEff)
      assertTrue "near-128k env ok" (nearEnvOut matches .ok _)
    expectStep "near-128k env" oracle env nearEnvSpec nearEnvOut

  let strLim := 32 * env.2.pageSize
  let overOneStr : RunSpec :=
    { program := probe, args := #[b "echo", repByte 0x61 strLim], env := some #[] }
  assertTrue "over MAX_ARG_STRLEN mayBeTooBig" (mayBeTooBig env.2 overOneStr #[])
  let overOneStrOut ← run overOneStr
  assertTrue "over MAX_ARG_STRLEN returns invalidInput" (overOneStrOut matches .error .invalidInput)
  expectStep "over MAX_ARG_STRLEN" oracle env overOneStr overOneStrOut

  if argLimit >= strLim + baseArgs + 8 && env.2.rlimStack.all (· >= 262144) then
    let okOneStr : RunSpec :=
      { program := probe, args := #[b "args", repByte 0x61 (strLim - 1)], env := some #[] }
    assertTrue "ok MAX_ARG_STRLEN-1 not mayBeTooBig" (!mayBeTooBig env.2 okOneStr #[])
    let okOneStrOut ← run okOneStr
    assertTrue "ok MAX_ARG_STRLEN-1 ok" (okOneStrOut matches .ok _)
    expectStep "ok MAX_ARG_STRLEN-1" oracle env okOneStr okOneStrOut

  let env4m : RunSpec :=
    { program := probe, args := #[b "env"], env := some #[(b "BIG", repByte 0x42 4194304)] }
  let env4mOut ← run env4m
  assertTrue "e2big env 4MiB returns invalidInput" (env4mOut matches .error .invalidInput)
  expectStep "e2big env 4MiB" rejectOracle env env4m env4mOut

  let multiSpec : RunSpec := {
    program := probe
    args := #[b "echo"] ++ Array.replicate 24 (repByte 0x61 100000)
    env := some #[]
  }
  let multiOut ← run multiSpec
  if env.2.rlimStack.any (· <= 8388608) then
    assertTrue "e2big multi-arg mayBeTooBig" (mayBeTooBig env.2 multiSpec #[])
    assertTrue "e2big multi-arg returns invalidInput" (multiOut matches .error .invalidInput)
  if argLimit >= (probe.size + 1) + 5 + 2400024 + headroom + 26 * 8 then
    assertTrue "multi-arg not mayBeTooBig" (!mayBeTooBig env.2 multiSpec #[])
    assertTrue "multi-arg ok" (multiOut matches .ok _)
  expectStep "e2big multi-arg" oracle env multiSpec multiOut

  let over6mSpec : RunSpec := {
    program := probe
    args := #[b "echo"] ++ Array.replicate 64 (repByte 0x61 100000)
    env := some #[]
  }
  assertTrue "e2big over 6MiB mayBeTooBig" (mayBeTooBig env.2 over6mSpec #[])
  let over6mOut ← run over6mSpec
  assertTrue "e2big over 6MiB returns invalidInput" (over6mOut matches .error .invalidInput)
  expectStep "e2big over 6MiB" oracle env over6mSpec over6mOut

  let chunk65k := repByte 0x61 65600
  let pairSpec : RunSpec :=
    { program := probe, args := #[b "echo", chunk65k, chunk65k], env := some #[] }
  let pairOut ← run pairSpec
  if env.2.rlimStack.any (· <= 524288) then
    assertTrue "e2big pair 131k mayBeTooBig" (mayBeTooBig env.2 pairSpec #[])
    assertTrue "e2big pair 131k returns invalidInput" (pairOut matches .error .invalidInput)
  if argLimit >= (probe.size + 1) + 5 + 131202 + headroom + 4 * 8 then
    assertTrue "pair 131k not mayBeTooBig" (!mayBeTooBig env.2 pairSpec #[])
    assertTrue "pair 131k ok" (pairOut matches .ok _)
  expectStep "e2big pair 131k" oracle env pairSpec pairOut

  let arg4m := repByte 0x41 4194304
  let bigMiss : RunSpec := { program := joinPath tmpDir (b "missing"), args := #[arg4m] }
  expectStep "e2big+notFound" rejectOracle env bigMiss (← run bigMiss)
  let bigNoExec : RunSpec := { program := noExecFile, args := #[arg4m] }
  expectStep "e2big+noexec" rejectOracle env bigNoExec (← run bigNoExec)

  let unknownCmdSpec : RunSpec := { program := probe, args := #[b "unknown_cmd"] }
  expectStep "unknown command" oracle env unknownCmdSpec (← run unknownCmdSpec)

  let argv0Spec : RunSpec := { program := probe, args := #[b "argv0"] }
  expectStep "argv0 direct" oracle env argv0Spec (← run argv0Spec)
  let argv0LinkSpec : RunSpec := { program := probeLink, args := #[b "argv0"] }
  expectStep "argv0 symlink" oracle env argv0LinkSpec (← run argv0LinkSpec)

  let sampleArgs : Array ByteArray := #[b "", b "hello", ⟨#[0x01, 0x7f, 0x80, 0xfe, 0xff]⟩, b ""]
  let argsSpec : RunSpec := { program := probe, args := #[b "args"] ++ sampleArgs }
  expectStep "args empty+binary" oracle env argsSpec (← run argsSpec)

  let pwdInhSpec : RunSpec := { program := probe, args := #[b "pwd"], cwd := none }
  expectStep "pwd inherit" oracle env pwdInhSpec (← run pwdInhSpec)
  let pwdSubSpec : RunSpec := { program := probe, args := #[b "pwd"], cwd := some subDir }
  expectStep "pwd explicit sub" oracle env pwdSubSpec (← run pwdSubSpec)
  let pwdSymDirSpec : RunSpec := { program := probe, args := #[b "pwd"], cwd := some symDirSlash }
  expectStep "pwd symDirSlash" oracle env pwdSymDirSpec (← run pwdSymDirSpec)
  let parentAfter ← fsOk "parent cwd unchanged" LeanSwe.Io.Fs.cwd
  assertTrue "parent cwd unchanged after sub" (parentAfter == parentCwd)
  let pwdRootSpec : RunSpec := { program := probe, args := #[b "pwd"], cwd := some (b "/") }
  expectStep "pwd root" oracle env pwdRootSpec (← run pwdRootSpec)
  let parentAfterRoot ← fsOk "parent cwd unchanged root" LeanSwe.Io.Fs.cwd
  assertTrue "parent cwd unchanged after root" (parentAfterRoot == parentCwd)

  let explicitEnv : Array (ByteArray × ByteArray) := #[
    (b "EMPTY", b ""),
    (b "WITH_EQ", b "a=b=c"),
    (b "WITH_NL", b "line1\nline2"),
    (b "DUP", b "first"),
    (b "DUP", b "second"),
    (b "DUP", b ""),
    (⟨#[0x80, 0xfe, 0x4b]⟩, ⟨#[0xff, 0x01, 0x7f]⟩)
  ]
  let envExpSpec : RunSpec := { program := probe, args := #[b "env"], env := some explicitEnv }
  expectStep "env explicit+dup" oracle env envExpSpec (← run envExpSpec)
  let envEmptySpec : RunSpec := { program := probe, args := #[b "env"], env := some #[] }
  expectStep "env empty" oracle env envEmptySpec (← run envEmptySpec)
  let envInhSpec : RunSpec := { program := probe, args := #[b "env"], env := none }
  expectStep "env inherit" oracle env envInhSpec (← run envInhSpec)

  let allBytes := ByteArray.mk (Array.ofFn fun (i : Fin 256) => i.val.toUInt8)
  let binStdin := repPat allBytes 4096
  let echoEmpty : RunSpec := { program := probe, args := #[b "echo"], stdin := ByteArray.empty }
  expectStep "echo empty" oracle env echoEmpty (← run echoEmpty)
  let echoBin : RunSpec := { program := probe, args := #[b "echo"], stdin := binStdin }
  expectStep "echo binary NUL" oracle env echoBin (← run echoBin)

  let (pat, _) := (Rng.seed (seed ^^^ 0x50524f43)).nextBytes 251
  let twoMiB := repPat pat 2097152
  checkDirectedSharedStdin probe oracle env binStdin pat

  let earlyCloseSpec : RunSpec := {
    program := probe
    args := #[b "close_stdin_sleep", b "10"]
    stdin := twoMiB
  }
  let (earlyOut, earlyDt) ← runTimed earlyCloseSpec
  expectStep "2MiB close_stdin_sleep" oracle env earlyCloseSpec earlyOut (elapsedNs := some earlyDt)

  let sinkAbs ← requireCanonical "sinkFile" sinkFile
  let closeOutSpec : RunSpec := {
    program := probe
    args := #[b "close_out_read_stdin", sinkFile]
    stdin := twoMiB
  }
  let sinkOut ← run closeOutSpec
  assertEmptyOk "2MiB close_out_read_stdin" sinkOut
  let sinkData ← fsOk "read sink" (LeanSwe.Io.Fs.readFile sinkFile)
  let (smd, suid, sgid) ← requireLstatMeta "sink" sinkFile
  assertTrue "lstat sink regular"
    ((← fsOk "lstat sink" (LeanSwe.Io.Fs.lstat sinkFile)) == .file sinkData.size smd)
  let envSink := setNode env sinkAbs (.file sinkData smd) (suid, sgid)
  checkValid "sink" envSink
  expectStep "2MiB close_out_read_stdin" oracle env closeOutSpec sinkOut envSink.1
  env ← trackUnlink "unlink sink" envSink sinkFile

  let floodSpec : RunSpec := {
    program := probe
    args := #[b "flood_while_stdin"]
    stdin := twoMiB
  }
  expectStep "2MiB flood_while_stdin" oracle env floodSpec (← run floodSpec)
  assertTrue "flood oracle accepts empty stdout" <|
    step oracle env.1 env.2 floodSpec
      (.ok { status := .exited 0, stdout := ByteArray.empty, stderr := b "2097152" }) env.1

  let dualSpec : RunSpec := {
    program := probe
    args := #[b "dual", b "2097152", b "2097152"]
  }
  expectStep "dual 2MiB" oracle env dualSpec (← run dualSpec)

  for code in [:256] do
    let sp : RunSpec := { program := probe, args := #[b "exit", b (toString code)] }
    expectStep s!"exit {code}" oracle env sp (← run sp)

  for sig in #[10, 15] do
    let sp : RunSpec := { program := probe, args := #[b "sig", b (toString sig)] }
    expectStep s!"sig {sig}" oracle env sp (← run sp)

  let targetAbs ← requireCanonical "touchFile" touchFile
  let touchSpec : RunSpec := { program := probe, args := #[b "touch", touchFile] }
  let touchOut ← run touchSpec
  assertEmptyOk "touch" touchOut
  let (tmd, tuid, tgid) ← requireLstatMeta "touched" touchFile
  assertTrue "lstat touched empty regular"
    ((← fsOk "lstat touched" (LeanSwe.Io.Fs.lstat touchFile)) == .file 0 tmd)
  let envTouched := setNode env targetAbs (.file ByteArray.empty tmd) (tuid, tgid)
  checkValid "touched" envTouched
  expectStep "touch accepts wTouched" oracle env touchSpec touchOut envTouched.1
  assertTrue "touch rejects w0" (!step oracle env.1 env.2 touchSpec touchOut env.1)
  assertTrue "touch rejects FsState.empty"
    (!step oracle env.1 env.2 touchSpec touchOut { env.1 with fs := FsState.empty })
  env ← trackUnlink "unlink touched" envTouched touchFile
  env ← checkDirectedMaxOutput probe oracle tmpDir noExecFile pat arg4m env
  let (envPgid, pgidAliveFifo, pgidStopFifo) ← checkDirectedPgid probe oracle tmpDir env
  env := envPgid
  let (envTmo, tmoAliveFifo) ←
    checkDirectedTimeout probe oracle tmpDir pat twoMiB pgidAliveFifo pgidStopFifo env
  env := envTmo
  let fx : RandFixtures := {
    tmpDir
    subDir
    noPermDir
    noPermProg
    noPermSub
    regFile
    fifoFile
    symFifoSlash
    noExecFile
    probe001
    probe010
    probe100
    emptyExecFile
    corruptElfFile
    zero64File
    badInterpElfFile
    loopA
    probeLink
    symRegSlash
    symDirSlash
    symLongSeg
    symMissing
    pgidAliveFifo
    pgidStopFifo
    tmoAliveFifo
  }
  pure (env, fx)

private def genNonNulBytes (len : Nat) (allowEq : Bool) : Gen ByteArray := do
  let mut out := ByteArray.emptyWithCapacity len
  for _ in [:len] do
    let ascii ← modifyGet Rng.nextBool
    let v ← modifyGet fun r => if ascii then r.nextRange 0x20 0x7e else r.nextRange 0x01 0xff
    out := out.push (if !allowEq && v == 0x3d then 0x5f else v.toUInt8)
  return out

private def genNonNulPayload (len : Nat) : Gen ByteArray := do
  if len <= 64 then
    genNonNulBytes len true
  else
    let patLen ← modifyGet (·.nextRange 1 64)
    let pat ← genNonNulBytes patLen true
    return repPat pat len

private def genEnvKey : Gen ByteArray := do
  let k ← genNonNulBytes (← modifyGet (·.nextRange 1 20)) false
  return if hasPfx k (b "LD_") || hasPfx k (b "GLIBC_") then b "X" ++ k else k

private def genEnvPairs : Gen (Array (ByteArray × ByteArray)) := do
  let large ← modifyGet Rng.nextBool
  let cnt ← modifyGet fun r => if large then r.nextRange 2 4 else r.nextRange 0 12
  let mut out : Array (ByteArray × ByteArray) := #[]
  let mut keys : Array ByteArray := #[]
  for _ in [:cnt] do
    let dup ← modifyGet (·.nextNat 4)
    let k ← if dup == 0 && !keys.isEmpty then
      modifyGet (·.choose keys (b "K"))
    else do
      let nk ← genEnvKey
      keys := keys.push nk
      pure nk
    let vlen ← modifyGet fun r => if large then r.nextRange 4096 12288 else r.nextRange 0 48
    let v ← genNonNulPayload vlen
    out := out.push (k, v)
  return out

private def genRandInvalid (probe : ByteArray) : Gen RunSpec := do
  let kind ← modifyGet (·.nextNat 5)
  match kind with
  | 0 => pure { program := b "" }
  | 1 =>
    let bad ← modifyGet (·.choose #[b "rel", b "/tmp/", b "/tmp//x", b "/tmp/.", b "/tmp/.."] (b "rel"))
    pure { program := bad }
  | 2 =>
    let bad ← modifyGet (·.choose #[b "", b "rel", b "/tmp/", b "/tmp//x", b "/tmp/.."] (b "rel"))
    pure { program := probe, args := #[b "pwd"], cwd := some bad }
  | 3 =>
    let pfx ← genNonNulBytes (← modifyGet (·.nextRange 0 8)) true
    let sfx ← genNonNulBytes (← modifyGet (·.nextRange 0 8)) true
    pure { program := probe, args := #[b "args", (pfx.push 0) ++ sfx] }
  | _ =>
    let sub ← modifyGet (·.nextNat 3)
    let pair := match sub with
      | 0 => (b "", b "v")
      | 1 => (b "A=B", b "v")
      | _ => (b "A", b "x" |>.push 0)
    pure { program := probe, args := #[b "env"], env := some #[pair] }

private def genMaxOutput (rng : Rng) (boundary? : Option Nat) : Option UInt64 × Rng :=
  let toCap (n : Nat) : UInt64 := if n < UInt64.size then n.toUInt64 else u64Max
  let (tag, rng) := rng.nextNat 8
  match tag with
  | 0 => (none, rng)
  | 1 => (none, rng)
  | 2 => (some 0, rng)
  | 3 =>
    match boundary? with
    | some n => (some (toCap n), rng)
    | none => (none, rng)
  | 4 =>
    match boundary? with
    | some n => (some (toCap (n - 1)), rng)
    | none =>
      let (c, r') := rng.nextRange 1 128
      (some c.toUInt64, r')
  | 5 =>
    match boundary? with
    | some n => (some (toCap (n + 1)), rng)
    | none =>
      let (c, r') := rng.nextRange 128 16384
      (some c.toUInt64, r')
  | 6 =>
    let (small, r1) := rng.nextBool
    let (c, r2) := if small then r1.nextRange 1 256 else r1.nextRange 257 16384
    (some c.toUInt64, r2)
  | _ => (some u64Max, rng)

private def resolvedCwdLen? (env : Env) (cwdOpt : Option ByteArray) : Option Nat :=
  match cwdOpt with
  | none => env.1.procs.selfProc?.map fun p => (Fs.Model.renderAbsPath p.cwd).size
  | some raw =>
    match Fs.Model.parseCanonical? raw with
    | none => none
    | some p =>
      match Fs.Model.resolvePath env.1 env.2.fs p .followFinal with
      | .found target _ _ => some (Fs.Model.renderAbsPath target).size
      | _ => none

private def randTimeoutPool : Array (Option UInt64) :=
  #[none, some 0, some 15000, some u64Max]

private def randInvTimeoutPool : Array (Option UInt64) :=
  #[none, some 0, some 1, some 15000, some u64Max]

private def runRandomStep (idx : Nat) (rng : Rng) (probe : ByteArray) (oracle : ChildOracle)
    (fx : RandFixtures) (dacMatch tmpCwdValid : Bool) (env : Env) : IO Rng := do
  let (kind, rng) := rng.nextNat 13
  match kind with
  | 0 =>
    let (n, rng) := rng.nextRange 0 8192
    let (data, rng) := rng.nextBytes n
    let (maxOutputBytes, rng) := genMaxOutput rng (some data.size)
    let (timeoutMs, rng) := rng.choose randTimeoutPool none
    let sp : RunSpec := {
      program := probe, args := #[b "echo"], stdin := data, maxOutputBytes, timeoutMs
    }
    let (out, elapsedNs) ← runMaybeTimed sp
    expectStep s!"rand[{idx}] echo" oracle env sp out (elapsedNs := elapsedNs)
    pure rng
  | 1 =>
    let (no, rng) := rng.nextRange 0 8192
    let (ne, rng) := rng.nextRange 0 8192
    let (maxOutputBytes, rng) := genMaxOutput rng (some (no + ne))
    let (timeoutMs, rng) := rng.choose randTimeoutPool none
    let sp : RunSpec := {
      program := probe
      args := #[b "dual", b (toString no), b (toString ne)]
      maxOutputBytes
      timeoutMs
    }
    let (out, elapsedNs) ← runMaybeTimed sp
    expectStep s!"rand[{idx}] dual" oracle env sp out (elapsedNs := elapsedNs)
    pure rng
  | 2 =>
    let (inherit, rng) := rng.nextBool
    let (envOpt, rng) :=
      if inherit then (none, rng)
      else
        let (ps, r') := genEnvPairs.run rng
        (some ps, r')
    let envLen? := match envOpt with
      | some ps => some (renderEnvEntries (ps.map fun (k, v) => ⟨k, v⟩)).size
      | none => env.1.procs.selfProc?.map fun p => (renderEnvEntries p.env).size
    let (maxOutputBytes, rng) := genMaxOutput rng envLen?
    let (timeoutMs, rng) := rng.choose randTimeoutPool none
    let sp : RunSpec := {
      program := probe, args := #[b "env"], env := envOpt, maxOutputBytes, timeoutMs
    }
    let (out, elapsedNs) ← runMaybeTimed sp
    expectStep s!"rand[{idx}] env" oracle env sp out (elapsedNs := elapsedNs)
    pure rng
  | 3 =>
    let baseCwds : Array (Option ByteArray) :=
      #[none, some fx.tmpDir, some fx.subDir, some (b "/"), some fx.symDirSlash]
    let cwdChoices := if tmpCwdValid then baseCwds.push (some (b "/tmp")) else baseCwds
    let (cwdOpt, rng) := rng.choose cwdChoices none
    let (maxOutputBytes, rng) := genMaxOutput rng (resolvedCwdLen? env cwdOpt)
    let (timeoutMs, rng) := rng.choose randTimeoutPool none
    let sp : RunSpec := {
      program := probe, args := #[b "pwd"], cwd := cwdOpt, maxOutputBytes, timeoutMs
    }
    let (out, elapsedNs) ← runMaybeTimed sp
    expectStep s!"rand[{idx}] pwd" oracle env sp out (elapsedNs := elapsedNs)
    pure rng
  | 4 =>
    let (large, rng) := rng.nextBool
    let (ac, rng) := if large then rng.nextRange 2 4 else rng.nextRange 0 8
    let (xs, rng) := (Id.run do
      let mut arr : Array ByteArray := #[]
      let mut cur := rng
      for _ in [:ac] do
        let (l, r1) := if large then cur.nextRange 4096 12288 else cur.nextRange 0 24
        let (a, r2) := (genNonNulPayload l).run r1
        arr := arr.push a
        cur := r2
      return (arr, cur))
    let (maxOutputBytes, rng) := genMaxOutput rng (some (renderNullArgs xs).size)
    let (timeoutMs, rng) := rng.choose randTimeoutPool none
    let sp : RunSpec := {
      program := probe, args := #[b "args"] ++ xs, maxOutputBytes, timeoutMs
    }
    let (out, elapsedNs) ← runMaybeTimed sp
    expectStep s!"rand[{idx}] args" oracle env sp out (elapsedNs := elapsedNs)
    pure rng
  | 5 =>
    let (code, rng) := rng.nextNat 256
    let (maxOutputBytes, rng) := genMaxOutput rng (some 0)
    let (timeoutMs, rng) := rng.choose randTimeoutPool none
    let sp : RunSpec := {
      program := probe, args := #[b "exit", b (toString code)], maxOutputBytes, timeoutMs
    }
    let (out, elapsedNs) ← runMaybeTimed sp
    expectStep s!"rand[{idx}] exit" oracle env sp out (elapsedNs := elapsedNs)
    pure rng
  | 6 =>
    let (isTerm, rng) := rng.nextBool
    let sig : Nat := if isTerm then 15 else 10
    let (maxOutputBytes, rng) := genMaxOutput rng (some 0)
    let (timeoutMs, rng) := rng.choose randTimeoutPool none
    let sp : RunSpec := {
      program := probe, args := #[b "sig", b (toString sig)], maxOutputBytes, timeoutMs
    }
    let (out, elapsedNs) ← runMaybeTimed sp
    expectStep s!"rand[{idx}] sig" oracle env sp out (elapsedNs := elapsedNs)
    pure rng
  | 7 =>
    let (sp0, rng) := (genRandInvalid probe).run rng
    let (maxOutputBytes, rng) := genMaxOutput rng none
    let (timeoutMs, rng) := rng.choose randInvTimeoutPool none
    let sp := { sp0 with maxOutputBytes, timeoutMs }
    let (out, elapsedNs) ← runMaybeTimed sp
    expectStep s!"rand[{idx}] invalid" rejectOracle env sp out (elapsedNs := elapsedNs)
    pure rng
  | 8 =>
    let (maxOutputBytes, rng) := rng.choose #[none, some 0, some 1, some 2, some 64] none
    let (timeoutMs, rng) := rng.choose randTimeoutPool none
    let sp : RunSpec := { program := probe, args := #[b "pgid"], maxOutputBytes, timeoutMs }
    let (out, elapsedNs) ← runMaybeTimed sp
    let (cpid, probeChild) := match out with
      | .ok r =>
        match parseFirstDec? r.stdout with
        | some p => (p, true)
        | none => (env.1.procs.nextFreshPid, false)
      | .error _ => (env.1.procs.nextFreshPid, false)
    expectStep s!"rand[{idx}] pgid" oracle env sp out env.1 cpid (probeChild := probeChild)
      (elapsedNs := elapsedNs)
    pure rng
  | 9 =>
    let (sub, rng) := rng.nextNat 3
    let (timeoutMs, rng) := rng.choose #[none, some 15000] none
    match sub with
    | 0 =>
      let (peBit, rng) := rng.nextBool
      let pe := if peBit then "1" else "0"
      let (capNat, rng) := rng.nextRange 0 64
      runGcFloodCase s!"rand[{idx}] gc_flood_fifo pe={pe}" probe oracle env
        fx.pgidAliveFifo pe capNat.toUInt64 timeoutMs
      pure rng
    | 1 =>
      let (cap, rng) := rng.choose #[none, some 0, some 64] none
      let marker := joinPath fx.tmpDir (b "pgid_rand_marker")
      runGcBgCase s!"rand[{idx}] gc_bg_fifo" probe oracle env
        fx.pgidAliveFifo fx.pgidStopFifo marker cap timeoutMs
      pure rng
    | _ =>
      let (capNat, rng) := rng.nextRange 0 64
      let pidFile := joinPath fx.tmpDir (b "pgid_rand_esc_pid")
      runSelfEscapeFloodCase s!"rand[{idx}] self_escape_flood" probe oracle env
        pidFile fx.pgidAliveFifo capNat.toUInt64 timeoutMs
      pure rng
  | 10 =>
    let (sub, rng) := rng.nextNat 5
    let (timeoutMs, rng) := rng.choose (#[0, 20, 40] : Array UInt64) 20
    match sub with
    | 0 | 1 =>
      let cmd := if sub == 0 then b "close_stdin_sleep" else b "close_io_sleep"
      let sp : RunSpec := { program := probe, args := #[cmd, b "30000"], timeoutMs := some timeoutMs }
      let (out, dt) ← runTimed sp
      assertTrue s!"rand[{idx}] timeout timedOut" (out matches .error .timedOut)
      expectStep s!"rand[{idx}] timeout" oracle env sp out (elapsedNs := some dt)
      pure rng
    | 2 =>
      let path := joinPath fx.tmpDir (b "tmo_rand_touch")
      discard <| runTouchSleepTimeoutCase s!"rand[{idx}] touch_sleep" probe oracle env
        path ByteArray.empty timeoutMs
      pure rng
    | 3 =>
      let (peBit, rng) := rng.nextBool
      let pe := if peBit then "1" else "0"
      let pidFile := joinPath fx.tmpDir (b "tmo_rand_gc_pid")
      withOpenFifo fx.tmoAliveFifo fun rfd =>
        discard <| runPidSleepTimeoutAttempt s!"rand[{idx}] gc_sleep_fifo pe={pe}" probe oracle env
          pidFile #[b "gc_sleep_fifo", pidFile, fx.tmoAliveFifo, b "30000", b pe] rfd timeoutMs
          (escaped := false) (checkPollHup := false) (checkFakeWrongPid := false)
      pure rng
    | _ =>
      let pidFile := joinPath fx.tmpDir (b "tmo_rand_esc_sleep_pid")
      withOpenFifo fx.tmoAliveFifo fun rfd =>
        discard <| runPidSleepTimeoutAttempt s!"rand[{idx}] self_escape_sleep" probe oracle env
          pidFile #[b "self_escape_sleep", pidFile, fx.tmoAliveFifo, b "30000"] rfd timeoutMs
          (escaped := true) (checkPollHup := false) (checkFakeWrongPid := false)
      pure rng
  | _ =>
    let isRoot := env.2.fs.euid == 0
    let baseCwdPool : Array (Option ByteArray × Bool) := #[
      (none, true),
      (some (b "/"), true),
      (some fx.tmpDir, true),
      (some fx.subDir, true),
      (some fx.symDirSlash, true),
      (some (b "/tmp"), tmpCwdValid),
      (some (joinPath fx.tmpDir (b "no_dir")), false),
      (some fx.regFile, false),
      (some fx.fifoFile, false),
      (some fx.symFifoSlash, false),
      (some fx.loopA, false),
      (some fx.symRegSlash, false),
      (some fx.symLongSeg, false),
      (some fx.symMissing, false)
    ]
    let cwdPool :=
      if dacMatch then
        baseCwdPool ++ #[(some fx.noPermDir, isRoot), (some fx.noPermSub, isRoot)]
      else baseCwdPool
    let baseProgPool : Array (ByteArray × Bool) := #[
      (probe, true),
      (fx.probeLink, true),
      (fx.probe100, true),
      (fx.corruptElfFile, true),
      (fx.zero64File, true),
      (fx.badInterpElfFile, true),
      (b "/", false),
      (b "/tmp", false),
      (fx.tmpDir, false),
      (joinPath fx.tmpDir (b "missing"), false),
      (joinPath fx.regFile (b "child"), false),
      (fx.fifoFile, false),
      (fx.symFifoSlash, false),
      (fx.noExecFile, false),
      (fx.emptyExecFile, false),
      (fx.loopA, false),
      (fx.symRegSlash, false),
      (fx.symDirSlash, false),
      (fx.symLongSeg, false),
      (fx.symMissing, false)
    ]
    let progPool :=
      if dacMatch then
        baseProgPool ++ #[(fx.probe001, isRoot), (fx.probe010, isRoot), (fx.noPermProg, isRoot)]
      else baseProgPool
    let ((cwdOpt, cwdValid), rng) := rng.choose cwdPool (none, true)
    let ((prog, progOk), rng) := rng.choose progPool (probe, true)
    let bnd? := if cwdValid && progOk then resolvedCwdLen? env cwdOpt else none
    let (maxOutputBytes, rng) := genMaxOutput rng bnd?
    let (timeoutMs, rng) := rng.choose randTimeoutPool none
    let sp : RunSpec := {
      program := prog, args := #[b "pwd"], cwd := cwdOpt, maxOutputBytes, timeoutMs
    }
    let stepOracle := if cwdValid && progOk then oracle else rejectOracle
    let (out, elapsedNs) ← runMaybeTimed sp
    expectStep s!"rand[{idx}] preexec" stepOracle env sp out (elapsedNs := elapsedNs)
    pure rng

private structure ProbeInit where
  env : Env
  probeReal : System.FilePath
  probe : ByteArray
  probeBytes : ByteArray
  parentCwd : ByteArray

private def initProbeEnv (probePath : System.FilePath)
    (envOverride? : Option (Array EnvEntry) := none) : IO ProbeInit := do
  let (euid, egid, grpArr) ← rawGetCreds
  let groups := grpArr.foldl (init := ({} : Std.HashSet UInt32)) (·.insert ·)
  let protectedSymlinks := (← readSysctl "protected_symlinks" 1) == 1
  let pageSize ← readPageSize
  let rlimStack := (← rawGetRlimStack).1.map UInt64.toNat
  let probeReal ← IO.FS.realPath probePath
  let probe := probeReal.toString.toUTF8
  assertTrue "probe path valid" (validateAbsPath probe)
  let probeAbs ← requireCanonical "probe" probe
  let probeBytes ← IO.FS.readBinFile probeReal
  let (probeMode, probeUid, probeGid) ← requireLstatMeta "probe" probe
  let parentCwd ← fsOk "parent cwd" LeanSwe.Io.Fs.cwd
  let parentAbs ← requireCanonical "parent cwd" parentCwd
  let (parentPid, parentPgid) ← rawGetIds
  let selfEnv ← match envOverride? with
    | some es => pure es
    | none => pure <| (← LeanSwe.Io.EnvVars.listEnv).map fun (k, v) => ⟨k, v⟩
  let wInit : World := {
    fs := FsState.empty
    procs := ProcsState.single parentPid.toNat {
      cwd := parentAbs
      env := selfEnv
      pgid := parentPgid.toNat
    }
  }
  let emInit : ExecMeta := {
    fs := { euid, egid, groups, protectedSymlinks }
    pageSize
    rlimStack
  }
  let mut env : Env := (wInit, emInit)
  env ← recordDirChain env parentAbs
  env ← recordDirChain env (probeAbs.parent?.getD .root)
  env := setNode env probeAbs (.file probeBytes probeMode) (probeUid, probeGid)
  checkValid "init" env
  pure { env, probeReal, probe, probeBytes, parentCwd }

private def parseRlimTarget (s : String) : IO (Option UInt64) := do
  if s == "unlimited" then
    pure none
  else match parseDecNat? s with
    | some n =>
      if n < UInt64.size then pure (some n.toUInt64)
      else throw (IO.userError s!"rlim target out of range: {s}")
    | none => throw (IO.userError s!"invalid rlim target: {s}")

private def fmtRlimTarget : Option Nat → String
  | none => "unlimited"
  | some n => toString n

private def fmtProcOut (out : IO.Process.Output) : String :=
  let parts := [out.stderr.trimAscii.toString, out.stdout.trimAscii.toString].filter (!·.isEmpty)
  if parts.isEmpty then "(no output)" else " ".intercalate parts

private structure SigModeSpec where
  name : String
  pipeDisp : UInt32
  pipeBlk : UInt32
  pipePnd : UInt32
  pipeState : UInt32
  usr1Disp : UInt32
  usr1Blk : UInt32
  usr1Pnd : UInt32
  usr1State : UInt32
  wantChild : ByteArray

private def sigModes : List SigModeSpec := [
  { name := "ign",
    pipeDisp := 1, pipeBlk := 0, pipePnd := 0, pipeState := 1,
    usr1Disp := 0, usr1Blk := 0, usr1Pnd := 0, usr1State := 0,
    wantChild := b "pipe=ign,0,0 usr1=dfl,0,0" },
  { name := "ign_blk",
    pipeDisp := 1, pipeBlk := 1, pipePnd := 0, pipeState := 5,
    usr1Disp := 1, usr1Blk := 0, usr1Pnd := 0, usr1State := 1,
    wantChild := b "pipe=ign,1,0 usr1=ign,0,0" },
  { name := "dfl",
    pipeDisp := 0, pipeBlk := 0, pipePnd := 0, pipeState := 0,
    usr1Disp := 0, usr1Blk := 1, usr1Pnd := 0, usr1State := 4,
    wantChild := b "pipe=dfl,0,0 usr1=dfl,1,0" },
  { name := "caught",
    pipeDisp := 2, pipeBlk := 0, pipePnd := 0, pipeState := 2,
    usr1Disp := 1, usr1Blk := 1, usr1Pnd := 0, usr1State := 5,
    wantChild := b "pipe=dfl,0,0 usr1=ign,1,0" },
  { name := "blk_clean",
    pipeDisp := 0, pipeBlk := 1, pipePnd := 0, pipeState := 4,
    usr1Disp := 2, usr1Blk := 1, usr1Pnd := 1, usr1State := 14,
    wantChild := b "pipe=dfl,1,0 usr1=dfl,1,0" },
  { name := "blk_pending",
    pipeDisp := 0, pipeBlk := 1, pipePnd := 1, pipeState := 12,
    usr1Disp := 2, usr1Blk := 0, usr1Pnd := 0, usr1State := 2,
    wantChild := b "pipe=dfl,1,0 usr1=dfl,0,0" }
]

private def assertSigMode (tag : String) (m : SigModeSpec) : IO Unit := do
  let pipeGot ← rawGetSig 0
  assertTrue s!"{tag}: SIGPIPE expected=({m.pipeState}, 0) got={repr pipeGot}"
    (pipeGot == (m.pipeState, 0))
  let usr1Got ← rawGetSig 1
  assertTrue s!"{tag}: SIGUSR1 expected=({m.usr1State}, 0) got={repr usr1Got}"
    (usr1Got == (m.usr1State, 0))

private def runEnvInheritCheck (tag probeStr : String) (wantEnv : Array EnvEntry) : IO UInt32 := do
  let init ← initProbeEnv probeStr (envOverride? := some wantEnv)
  let spec : RunSpec := { program := init.probe, args := #[b "env"], env := none }
  assertTrue s!"{tag}: not mayBeTooBig" (!mayBeTooBig init.env.2 spec wantEnv)
  let out ← run spec
  assertTrue s!"{tag}: ok" (out matches .ok _)
  expectStep tag (probeOracle init.probeBytes) init.env spec out
  pure 0

private def withEpipeTrap {α : Type} (act : IO α) : IO (α × UInt32) := do
  rawStartEpipeTrap
  try
    let res ← act
    let hits ← rawStopEpipeTrap
    pure (res, hits)
  catch e =>
    try discard rawStopEpipeTrap catch _ => pure ()
    throw e

private def runSigModeCheck (probeStr modeName : String) : IO UInt32 := do
  let some m := sigModes.find? (·.name == modeName)
    | throw (IO.userError s!"unknown process sig mode: {modeName}")
  let init ← initProbeEnv probeStr
  let probe := init.probe
  let oracle := probeOracle init.probeBytes
  let env := init.env
  let ps := env.2.pageSize
  let stdinSz := max 262144 (20 * ps)
  let bigStdin := repByte 0x5a stdinSz
  try
    rawSetSig 0 m.pipeDisp m.pipeBlk m.pipePnd
    try
      rawSetSig 1 m.usr1Disp m.usr1Blk m.usr1Pnd
      assertSigMode s!"sig {m.name} init" m
      for (lbl, st) in [("empty", ByteArray.empty), ("4096", repByte 0x41 4096)] do
        let sp : RunSpec := { program := probe, args := #[b "sigstate"], env := some #[], stdin := st }
        let out ← run sp
        assertSigMode s!"sig {m.name} sigstate {lbl}" m
        expectStep s!"sig {m.name} sigstate {lbl}" oracle env sp out
        match out with
        | .ok r =>
          assertTrue s!"sig {m.name} sigstate {lbl}: stdout={repr r.stdout.data}"
            (r.stdout == m.wantChild)
        | .error e =>
          throw (IO.userError s!"sig {m.name} sigstate {lbl}: unexpected error {repr e}")
      let closeSpec : RunSpec := {
        program := probe
        args := #[b "close_stdin_sleep", b "10"]
        env := some #[]
        stdin := bigStdin
      }
      let (closeOut, closeDt) ← runTimed closeSpec
      assertSigMode s!"sig {m.name} close_stdin_sleep 10" m
      expectStep s!"sig {m.name} close_stdin_sleep 10" oracle env closeSpec closeOut
        (elapsedNs := some closeDt)
      assertEmptyOk s!"sig {m.name} close_stdin_sleep 10" closeOut
      let ((epipeOut, epipeDt), epipeHits) ← withEpipeTrap (runTimed closeSpec)
      assertTrue s!"sig {m.name} forced epipe hits={epipeHits}" (epipeHits >= 1)
      assertSigMode s!"sig {m.name} forced epipe" m
      expectStep s!"sig {m.name} forced epipe" oracle env closeSpec epipeOut
        (elapsedNs := some epipeDt)
      assertEmptyOk s!"sig {m.name} forced epipe" epipeOut
      for tms in ([50, 0] : List UInt64) do
        let toSpec : RunSpec := {
          program := probe
          args := #[b "close_stdin_sleep", b "30000"]
          env := some #[]
          stdin := bigStdin
          timeoutMs := some tms
        }
        let (toOut, toDt) ← runTimed toSpec
        assertSigMode s!"sig {m.name} timeout {tms}" m
        expectStep s!"sig {m.name} timeout {tms}" oracle env toSpec toOut
          (elapsedNs := some toDt)
      let capSpec : RunSpec := {
        program := probe
        args := #[b "echo"]
        env := some #[]
        stdin := bigStdin
        maxOutputBytes := some 16
      }
      let capOut ← run capSpec
      assertSigMode s!"sig {m.name} echo cap16" m
      expectStep s!"sig {m.name} echo cap16" oracle env capSpec capOut
    finally
      rawSetSig 1 0 0 0
  finally
    rawSetSig 0 1 0 0
  pure 0

def rlimitProbeMain (args : List String) : IO UInt32 := do
  match args with
  | ["ping"] => pure 0
  | ["check", probeStr, targetStr] =>
    let target? ← parseRlimTarget targetStr
    let init ← initProbeEnv probeStr
    let (origSoft?, _) ← rawGetRlimStack
    if !(← rawSetRlimCoreZero) then
      IO.eprintln s!"process rlim note: target={targetStr} could not lower RLIMIT_CORE to 0"
    if !(← rawSetRlimStackSoft target?) then
      IO.eprintln s!"process rlim skip: target={targetStr} denied"
      return 77
    try
      let actual := (← rawGetRlimStack).1.map UInt64.toNat
      assertTrue s!"rlim {targetStr}: actual={repr actual}" (actual == target?.map UInt64.toNat)
      let env : Env := (init.env.1, { init.env.2 with rlimStack := actual })
      checkValid s!"rlim {targetStr}" env
      let probe := init.probe
      let ps := env.2.pageSize
      let headroom := 4128 + 64 + ps
      let argLimit := match actual with
        | none => 6291456
        | some r => max (min (r / 4) 6291456) 131072
      let execOkOracle : ChildOracle := fun _ => .exec (fun _ _ => true) []
      if actual.any (· < 2 * ps) then
        let tinySpec : RunSpec := { program := probe, args := #[b "exit", b "0"], env := some #[] }
        let tinyOut ← run tinySpec
        if !mayBeTooBig env.2 tinySpec #[] then
          assertTrue s!"rlim {targetStr}: tiny ok" (tinyOut matches .ok _)
        expectStep s!"rlim {targetStr}: tiny" execOkOracle env tinySpec tinyOut
        let overSpec : RunSpec := { program := probe, args := #[repByte 0x61 ps], env := some #[] }
        assertTrue s!"rlim {targetStr}: over page mayBeTooBig" (mayBeTooBig env.2 overSpec #[])
        let overOut ← run overSpec
        assertTrue s!"rlim {targetStr}: over page invalidInput" (overOut matches .error .invalidInput)
        expectStep s!"rlim {targetStr}: over page" execOkOracle env overSpec overOut
      else if let some r := actual.filter (· < 262144) then
        let cap := r - r % ps
        let fixed := (probe.size + 1) + 4128 + 64
        let budget := min cap (argLimit - ps - 16)
        if budget >= fixed + 1 then
          let okLen := budget - fixed - 1
          let okSpec : RunSpec := { program := probe, args := #[repByte 0x61 okLen], env := some #[] }
          assertTrue s!"rlim {targetStr}: at budget not mayBeTooBig" (!mayBeTooBig env.2 okSpec #[])
          let okOut ← run okSpec
          assertTrue s!"rlim {targetStr}: at budget ok" (okOut matches .ok _)
          expectStep s!"rlim {targetStr}: at budget" execOkOracle env okSpec okOut
          let bigSpec : RunSpec := { program := probe, args := #[repByte 0x61 (budget - fixed)], env := some #[] }
          assertTrue s!"rlim {targetStr}: over budget mayBeTooBig" (mayBeTooBig env.2 bigSpec #[])
          expectStep s!"rlim {targetStr}: over budget" execOkOracle env bigSpec (← run bigSpec)
        let overSpec : RunSpec := {
          program := probe
          args := Array.replicate 2 (repByte 0x61 (cap / 2 + 1))
          env := some #[]
        }
        assertTrue s!"rlim {targetStr}: over stack mayBeTooBig" (mayBeTooBig env.2 overSpec #[])
        let overOut ← run overSpec
        assertTrue s!"rlim {targetStr}: over stack invalidInput" (overOut matches .error .invalidInput)
        expectStep s!"rlim {targetStr}: over stack" execOkOracle env overSpec overOut
      else
        let oracle := probeOracle init.probeBytes
        let baseArgs := (probe.size + 1) + 5 + headroom + 2 * 8
        let baseEnv := (probe.size + 1) + 5 + 2 + 7 + headroom + 4 * 8
        if argLimit >= baseArgs + 9 then
          let okArgSizes ← packSizes s!"rlim {targetStr} args" 100000 9 (argLimit - baseArgs)
          let okArgsSpec : RunSpec :=
            { program := probe, args := #[b "echo"] ++ okArgSizes.map (repByte 0x61), env := some #[] }
          assertTrue s!"rlim {targetStr}: args not mayBeTooBig" (!mayBeTooBig env.2 okArgsSpec #[])
          let okArgsOut ← run okArgsSpec
          assertTrue s!"rlim {targetStr}: args ok" (okArgsOut matches .ok _)
          expectStep s!"rlim {targetStr}: args" oracle env okArgsSpec okArgsOut
          let bigArgSizes ← packSizes s!"rlim {targetStr} args+1" 100000 9 (argLimit - baseArgs + 1)
          let bigArgsSpec : RunSpec :=
            { program := probe, args := #[b "echo"] ++ bigArgSizes.map (repByte 0x61), env := some #[] }
          assertTrue s!"rlim {targetStr}: args+1 mayBeTooBig" (mayBeTooBig env.2 bigArgsSpec #[])
          expectStep s!"rlim {targetStr}: args+1" oracle env bigArgsSpec (← run bigArgsSpec)
        if actual.any (· <= 524288) then
          if argLimit >= baseEnv + 11 then
            let okEnvSizes ← packSizes s!"rlim {targetStr} env" 100000 11 (argLimit - baseEnv)
            let (okPairs, okEff) := mkPackedEnv okEnvSizes
            let okEnvSpec : RunSpec :=
              { program := probe, args := #[b "exit", b "0"], env := some okPairs }
            assertTrue s!"rlim {targetStr}: env not mayBeTooBig" (!mayBeTooBig env.2 okEnvSpec okEff)
            let okEnvOut ← run okEnvSpec
            assertTrue s!"rlim {targetStr}: env ok" (okEnvOut matches .ok _)
            expectStep s!"rlim {targetStr}: env" oracle env okEnvSpec okEnvOut
            let bigEnvSizes ← packSizes s!"rlim {targetStr} env+1" 100000 11 (argLimit - baseEnv + 1)
            let (bigPairs, bigEff) := mkPackedEnv bigEnvSizes
            let bigEnvSpec : RunSpec :=
              { program := probe, args := #[b "exit", b "0"], env := some bigPairs }
            assertTrue s!"rlim {targetStr}: env+1 mayBeTooBig" (mayBeTooBig env.2 bigEnvSpec bigEff)
            expectStep s!"rlim {targetStr}: env+1" oracle env bigEnvSpec (← run bigEnvSpec)
          let chunk65k := repByte 0x61 65600
          let pairSpec : RunSpec :=
            { program := probe, args := #[b "echo", chunk65k, chunk65k], env := some #[] }
          assertTrue s!"rlim {targetStr}: pair mayBeTooBig" (mayBeTooBig env.2 pairSpec #[])
          let pairOut ← run pairSpec
          assertTrue s!"rlim {targetStr}: pair invalidInput" (pairOut matches .error .invalidInput)
          expectStep s!"rlim {targetStr}: pair" oracle env pairSpec pairOut
        if argLimit >= (probe.size + 1) + 5 + 2400024 + headroom + 26 * 8 && argLimit < 3600000 then
          let multiSpec : RunSpec := {
            program := probe
            args := #[b "echo"] ++ Array.replicate 24 (repByte 0x61 100000)
            env := some #[]
          }
          assertTrue s!"rlim {targetStr}: multi not mayBeTooBig" (!mayBeTooBig env.2 multiSpec #[])
          let multiOut ← run multiSpec
          assertTrue s!"rlim {targetStr}: multi ok" (multiOut matches .ok _)
          expectStep s!"rlim {targetStr}: multi" oracle env multiSpec multiOut
          let over3mSpec : RunSpec := {
            program := probe
            args := #[b "echo"] ++ Array.replicate 36 (repByte 0x61 100000)
            env := some #[]
          }
          assertTrue s!"rlim {targetStr}: over3m mayBeTooBig" (mayBeTooBig env.2 over3mSpec #[])
          let over3mOut ← run over3mSpec
          assertTrue s!"rlim {targetStr}: over3m invalidInput" (over3mOut matches .error .invalidInput)
          expectStep s!"rlim {targetStr}: over3m" oracle env over3mSpec over3mOut
        if argLimit == 6291456 then
          let over6mSpec : RunSpec := {
            program := probe
            args := #[b "echo"] ++ Array.replicate 64 (repByte 0x61 100000)
            env := some #[]
          }
          assertTrue s!"rlim {targetStr}: over6m mayBeTooBig" (mayBeTooBig env.2 over6mSpec #[])
          let over6mOut ← run over6mSpec
          assertTrue s!"rlim {targetStr}: over6m invalidInput" (over6mOut matches .error .invalidInput)
          expectStep s!"rlim {targetStr}: over6m" oracle env over6mSpec over6mOut
    finally
      discard <| rawSetRlimStackSoft origSoft?
    pure 0
  | ["env_inherit:empty", probeStr] =>
    runEnvInheritCheck "env_inherit:empty" probeStr #[]
  | ["env_inherit:malformed", probeStr] =>
    runEnvInheritCheck "env_inherit:malformed" probeStr #[]
  | ["env_inherit:mixed", probeStr] =>
    runEnvInheritCheck "env_inherit:mixed" probeStr #[
      ⟨b "ALPHA", b "one"⟩,
      ⟨b "EMPTY", ByteArray.empty⟩,
      ⟨b "MULTI", b "a=b=c"⟩,
      ⟨b "DUP", b "first"⟩,
      ⟨ByteArray.mk #[0x80, 0xfe], ByteArray.mk #[0xff, 0x01, 0x7f]⟩,
      ⟨b "DUP", b "second"⟩,
      ⟨b "EQVAL", b "="⟩
    ]
  | ["sigmode", probeStr, modeName] =>
    runSigModeCheck probeStr modeName
  | _ => throw (IO.userError s!"unexpected process rlimit probe args: {repr args}")

private def runEnvInheritSubprocessChecks (helper : String) (probeReal : System.FilePath)
    (cwd : Option System.FilePath) : IO Unit := do
  let cases : List (String × Array ByteArray) := [
    ("env_inherit:empty", #[]),
    ("env_inherit:malformed", #[
      b "",
      b "NOEQ",
      b "=",
      b "=orphan",
      b "=a=b",
      ByteArray.mk #[0x80, 0xfe],
      ByteArray.mk #[0x3d, 0xff, 0x01]
    ]),
    ("env_inherit:mixed", #[
      b "",
      b "ALPHA=one",
      b "NOEQ",
      b "EMPTY=",
      b "=",
      b "MULTI=a=b=c",
      b "=leading",
      b "DUP=first",
      b "=x=y",
      ByteArray.mk #[0x80, 0xfe, 0x3d, 0xff, 0x01, 0x7f],
      ByteArray.mk #[0x80, 0xfe],
      b "DUP=second",
      b "EQVAL==",
      b "=trailing"
    ])
  ]
  for (tag, envp) in cases do
    let code ← rawExecEnv helper tag probeReal.toString envp
    assertTrue s!"process {tag} failed exit={code}" (code == 0)
  let bad ← IO.Process.output { cmd := helper, args := #["env_inherit:unknown", probeReal.toString], cwd }
  assertTrue s!"process env_inherit:unknown expected non-zero exit, got 0: {fmtProcOut bad}"
    (bad.exitCode != 0)

private def runSigModeSubprocessChecks (helper : String) (probeReal : System.FilePath)
    (cwd : Option System.FilePath) : IO Unit := do
  for m in sigModes do
    let res ← IO.Process.output {
      cmd := helper
      args := #["sigmode", probeReal.toString, m.name]
      cwd
    }
    if res.exitCode != 0 then
      throw (IO.userError s!"process sigmode failed mode={m.name} exit={res.exitCode}: {fmtProcOut res}")

private def runRlimSubprocessChecks (probeReal : System.FilePath) (pageSize : Nat)
    (cwd : Option System.FilePath) : IO Unit := do
  let helper := ((← IO.appDir) / "leanswe-process-rlimit").toString
  let ping ← IO.Process.output { cmd := helper, args := #["ping"], cwd }
  assertTrue s!"process rlimit probe ping failed exit={ping.exitCode}: {fmtProcOut ping}"
    (ping.exitCode == 0)
  let (_, hard?) ← rawGetRlimStack
  let rawTargets : List (Option Nat) := [
    some 0,
    some pageSize,
    some (2 * pageSize),
    some (4 * pageSize),
    some 262144,
    some 524288,
    some 12582912,
    some 33554432,
    none
  ]
  let targets := rawTargets.foldl (init := ([] : List (Option Nat))) fun acc t =>
    if acc.contains t then acc else acc ++ [t]
  for t? in targets do
    let label := fmtRlimTarget t?
    let blocked := match hard?, t? with
      | some h, none => some h.toNat
      | some h, some t => if t > h.toNat then some h.toNat else none
      | none, _ => none
    match blocked with
    | some h =>
      IO.eprintln s!"process rlim skip: target={label} exceeds hard={h}"
    | none =>
      let res ← IO.Process.output { cmd := helper, args := #["check", probeReal.toString, label], cwd }
      if res.exitCode == 77 then
        IO.eprintln s!"process rlim skip: target={label} ({fmtProcOut res})"
      else if res.exitCode != 0 then
        throw (IO.userError s!"process rlim probe failed target={label} exit={res.exitCode}: {fmtProcOut res}")
      else
        let err := res.stderr.trimAscii.toString
        if !err.isEmpty then
          IO.eprintln err
  runEnvInheritSubprocessChecks helper probeReal cwd
  runSigModeSubprocessChecks helper probeReal cwd

private def runProcess (seed : UInt64) (steps : Nat) : IO Unit := do
  checkPureModel
  let capEff ← readCapEff
  let init ← initProbeEnv ((← IO.appDir) / "leanswe-process-probe")
  let probe := init.probe
  let probeBytes := init.probeBytes
  let parentCwd := init.parentCwd
  let euid := init.env.2.fs.euid
  let (envAfterTmp, realTmpAbs) ← recordPathWithSymlinks init.env (b "/tmp")
  let mut env : Env := envAfterTmp
  checkValid "init" env

  let (envWithDir, tmpDir) ← makeTempDir env realTmpAbs seed
  env := envWithDir
  let noPermDir := joinPath tmpDir (b "noperm")
  let oracle := probeOracle probeBytes
  let dacMatch := (capEff &&& 0x6) == (if euid == 0 then 0x6 else 0)
  try
    let (envDirected, fx) ←
      checkDirected seed probe probeBytes oracle tmpDir noPermDir parentCwd env dacMatch
    env := envDirected
    let tmpCwdValid : Bool :=
      match Fs.Model.resolvePath env.1 env.2.fs ⟨[b "tmp"]⟩ .followFinal with
      | .found target _ _ =>
        match Fs.Model.expectDir env.1 env.2.fs target with
        | .ok _ => true
        | .err _ => false
      | _ => false
    let spawnSteps := (steps + 9) / 10
    let (_, hits) ← withSigalrm 200_000 do
      let warm : RunSpec := {
        program := probe
        args := #[b "close_stdin_sleep", b "10"]
        stdin := repByte 0x5a 1024
      }
      let (warmOut, warmDt) ← runTimed warm
      expectStep "sigalrm warm" oracle env warm warmOut (elapsedNs := some warmDt)
      let mut rng := Rng.seed (seed ^^^ 0x9e3779b97f4a7c15)
      for idx in [:spawnSteps] do
        rng ← runRandomStep idx rng probe oracle fx dacMatch tmpCwdValid env
      for idx in [:steps] do
        let (sp0, r1) := (genRandInvalid probe).run rng
        let (maxOutputBytes, r2) := genMaxOutput r1 none
        let (timeoutMs, r3) := r2.choose randInvTimeoutPool none
        rng := r3
        let sp := { sp0 with maxOutputBytes, timeoutMs }
        let (out, elapsedNs) ← runMaybeTimed sp
        expectStep s!"rand_inv[{idx}]" rejectOracle env sp out (elapsedNs := elapsedNs)
    assertTrue s!"sigalrm fired (hits={hits})" (hits > 0)
    let rlimCwd? := (String.fromUTF8? tmpDir).map System.FilePath.mk
    runRlimSubprocessChecks init.probeReal init.env.2.pageSize rlimCwd?
  finally
    discard <| LeanSwe.Io.Fs.chmod noPermDir 0o700
    rmtreeBestEffort tmpDir

def suite : FuzzSuite := { name := "process", run := runProcess }

end Fuzz.Process
