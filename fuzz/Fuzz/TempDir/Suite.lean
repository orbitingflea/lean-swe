import Fuzz.Common.Rng
import Fuzz.Common.Suite
import Fuzz.Fs.Sysctl
import LeanSwe.Io.EnvVars.Interface
import LeanSwe.Io.Fs.Interface
import LeanSwe.Io.Fs.Types
import LeanSwe.Io.TempDir.Interface
import LeanSweProofs.Io.Fs.Model
import LeanSweProofs.Io.TempDir.Model
import LeanSweProofs.World

namespace Fuzz.TempDir

open Fuzz.Common LeanSwe.Io.EnvVars LeanSwe.Io.Fs LeanSwe.Io.TempDir
open LeanSweProofs LeanSweProofs.World LeanSweProofs.Io.TempDir.Model

@[extern "leanswe_fuzz_fs_mkdtemp"]
private opaque rawMkdtemp : IO ByteArray

@[extern "leanswe_fuzz_fs_rmtree"]
private opaque rawRmtree (path : @& ByteArray) : IO Unit

@[extern "leanswe_fuzz_fs_mkfifo"]
private opaque rawMkfifo (path : @& ByteArray) (mode : UInt32) : IO Bool

@[extern "leanswe_fuzz_fs_chdir"]
private opaque rawChdir (path : @& ByteArray) : IO Bool

@[extern "leanswe_fuzz_fs_set_umask"]
private opaque rawSetUmask (mask : UInt32) : IO UInt32

@[extern "leanswe_fuzz_fs_get_creds"]
private opaque rawGetCreds : IO (UInt32 × UInt32 × Array UInt32)

@[extern "leanswe_fuzz_fs_lstat_meta"]
private opaque rawLstatMeta (path : @& ByteArray) : IO (Option (UInt32 × UInt32 × UInt32))

@[extern "leanswe_fuzz_fs_mount_tmpfs"]
private opaque rawMountTmpfs (path : @& ByteArray) (mode : UInt32) : IO Bool

@[extern "leanswe_fuzz_fs_bind_mount"]
private opaque rawBindMount (src dst : @& ByteArray) : IO Bool

@[extern "leanswe_fuzz_fs_lchown"]
private opaque rawLchown (path : @& ByteArray) (uid gid : UInt32) : IO Bool

@[extern "leanswe_fuzz_fs_drop_creds"]
private opaque rawDropCreds (uid gid : UInt32) (groups : @& Array UInt32) : IO Bool

@[extern "leanswe_fuzz_exec_env"]
private opaque rawExecEnv (exe seed idx : @& String) (envp : @& Array ByteArray) : IO UInt32

private abbrev PlainOutcome := Outcome Unit Unit

private def b (s : String) : ByteArray := s.toUTF8
private def join (dir name : ByteArray) : ByteArray :=
  if dir == b "/" then dir ++ name else dir.push 0x2f ++ name
private def repByte (byte : UInt8) (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n byte)

private def assertTrue (tag : String) (ok : Bool) : IO Unit := do
  if !ok then throw (IO.userError s!"tempdir fuzz failed ({tag})")

private def fmtOut {α ε : Type} : Outcome α ε → String
  | .created p => s!"created(len={p.size})"
  | .removed => "removed"
  | .bracketOk p _ => s!"bracketOk(len={p.size})"
  | .bracketThrew p _ => s!"bracketThrew(len={p.size})"
  | .err e => s!"err({repr e})"

private def fmtFsOut : Io.Fs.Model.Outcome → String
  | .err e => s!"err({repr e})"
  | .bytes bs => s!"bytes(len={bs.size})"
  | .unit => "unit"
  | .entries xs => s!"entries(n={xs.size})"
  | .info i => s!"info({repr i})"

private def parseAbs (tag : String) (raw : ByteArray) : IO AbsPath := do
  let some ap := Io.Fs.Model.parseCanonical? raw
    | throw (IO.userError s!"{tag}: non-canonical path")
  pure ap

private def seedPath (nodes : Std.HashMap AbsPath Node)
    (owners : Std.HashMap AbsPath (UInt32 × UInt32)) (raw : ByteArray) :
    IO (Std.HashMap AbsPath Node × Std.HashMap AbsPath (UInt32 × UInt32)) := do
  let ap ← parseAbs "seedPath" raw
  let mut ns := nodes
  let mut os := owners
  if !ns.contains .root then
    let some (rm, ru, rg) ← rawLstatMeta (b "/") | throw (IO.userError "cannot lstat /")
    ns := ns.insert .root (.dir rm)
    os := os.insert .root (ru, rg)
  let mut segs : List ByteArray := []
  for seg in ap.segments do
    segs := segs ++ [seg]
    let cur : AbsPath := ⟨segs⟩
    if !ns.contains cur then
      let curRaw := Io.Fs.Model.renderAbsPath cur
      let some (md, u, g) ← rawLstatMeta curRaw | throw (IO.userError "cannot lstat ancestor")
      let node ← match ← lstat curRaw with
        | .ok (.dir _) => pure (.dir md)
        | .ok (.file _ _) =>
          match ← readFile curRaw with
          | .ok bs => pure (.file bs md)
          | .error e => throw (IO.userError s!"cannot read seed file: {repr e}")
        | .ok (.symlink _) =>
          match ← readLink curRaw with
          | .ok tgt => pure (.symlink tgt)
          | .error e => throw (IO.userError s!"cannot read seed symlink: {repr e}")
        | other => throw (IO.userError s!"unexpected seed entry: {repr other}")
      ns := ns.insert cur node
      os := os.insert cur (u, g)
  pure (ns, os)

private def initState (paths : List ByteArray) (umask : UInt32) : IO State := do
  let (euid, egid, grpArr) ← rawGetCreds
  let groups := grpArr.foldl (init := ({} : Std.HashSet UInt32)) (·.insert ·)
  let protectedSymlinks := (← Fuzz.Fs.readSysctl "protected_symlinks" 1) == 1
  let protectedRegular ← Fuzz.Fs.readSysctl "protected_regular" 2
  let protectedFifos ← Fuzz.Fs.readSysctl "protected_fifos" 2
  let envPairs ← listEnv
  let env := envPairs.map fun (k, v) => EnvEntry.mk k v
  let mut ns : Std.HashMap AbsPath Node := {}
  let mut os : Std.HashMap AbsPath (UInt32 × UInt32) := {}
  for p in paths do
    let (ns', os') ← seedPath ns os p
    ns := ns'
    os := os'
  let w : World := { fs := { nodes := ns }, procs := ProcsState.single 0 { env } }
  let m : Io.Fs.Model.HostMeta := {
    umask, euid, egid, groups, owners := os, protectedSymlinks, protectedRegular, protectedFifos
  }
  let s : State := { world := w, host := m }
  assertTrue "initState invalid" s.isValid
  pure s

private def applyFs (tag : String) (s : State) (op : Io.Fs.Model.Op)
    (want : Io.Fs.Model.Outcome := .unit) : IO State := do
  let out ← match op with
    | .mkdir p => returnOutUnit (← mkdir p)
    | .writeFile p data => returnOutUnit (← writeFile p data)
    | .symlink tgt link => returnOutUnit (← symlink tgt link)
    | .chmod p mode => returnOutUnit (← chmod p mode)
    | _ => throw (IO.userError s!"unsupported helper fs op ({tag})")
  assertTrue s!"{tag}: fs expected {fmtFsOut want}, got {fmtFsOut out}" (out == want)
  let some (w', m') := Io.Fs.Model.step s.world s.host op out
    | throw (IO.userError s!"{tag}: fs model mismatch")
  pure { s with world := w', host := m' }
where
  returnOutUnit : Except FsError Unit → IO Io.Fs.Model.Outcome
    | .ok () => pure .unit
    | .error e => pure (.err e)

private def setUmaskState (s : State) (mask : UInt32) : IO State := do
  discard <| rawSetUmask mask
  pure { s with host := { s.host with umask := mask &&& 0o777 } }

private def suffixOf (tag : String) (dirPrefix path : ByteArray) : IO ByteArray := do
  let ap ← parseAbs tag path
  let some seg := ap.segments.getLast?
    | throw (IO.userError s!"{tag}: empty segments")
  assertTrue s!"{tag}: prefix mismatch"
    (seg.size > dirPrefix.size && seg.extract 0 dirPrefix.size == dirPrefix)
  pure (seg.extract dirPrefix.size seg.size)

private def verifyCreatedMode (tag : String) (s : State) (path : ByteArray) : IO UInt32 := do
  let ap ← parseAbs tag path
  let some (md, uid, gid) ← rawLstatMeta path
    | throw (IO.userError s!"{tag}: lstat created path failed")
  assertTrue s!"{tag}: group/other mode bits leaked: {md}" ((md &&& 0o077) == 0)
  match Io.Fs.Model.resolvePath s.world s.host ap .nofollow with
  | .found resolved _ _ =>
    assertTrue s!"{tag}: mode got {md}, want {repr (Io.Fs.Model.modeAt? s.world s.host resolved)}"
      (Io.Fs.Model.modeAt? s.world s.host resolved == some md)
    assertTrue s!"{tag}: owner mismatch" (s.host.owners.get? resolved == some (uid, gid))
    pure md
  | _ => throw (IO.userError s!"{tag}: created path missing in model")

private def eraseResolvedSubtree (tag : String) (s : State) (path : ByteArray) :
    IO (World × Io.Fs.Model.HostMeta) := do
  let ap ← parseAbs tag path
  match Io.Fs.Model.resolvePath s.world s.host ap .nofollow with
  | .found target _ _ =>
    let drop {α : Type} (mp : Std.HashMap AbsPath α) :=
      mp.fold (init := ({} : Std.HashMap AbsPath α)) fun acc k v =>
        if target.segments.isPrefixOf k.segments then acc else acc.insert k v
    let deadCwds' := s.world.procs.table.fold (init := s.host.deadCwds) fun dc pid p =>
      if target.segments.isPrefixOf p.cwd.segments then dc.insert pid else dc
    pure ({ s.world with fs := { nodes := drop s.world.fs.nodes } },
      { s.host with others := drop s.host.others, owners := drop s.host.owners, deadCwds := deadCwds' })
  | _ => throw (IO.userError s!"{tag}: target missing in model")

private def assertAbsent (tag : String) (path : ByteArray) : IO Unit := do
  match ← lstat path with
  | .error .notFound => pure ()
  | other => throw (IO.userError s!"{tag}: expected notFound, got {repr other}")

private def observeRemoved (tag : String) (s : State) (path : ByteArray) :
    IO (World × Io.Fs.Model.HostMeta) := do
  assertAbsent tag path
  eraseResolvedSubtree tag s path

private def observeOptionalLeaf (tag : String) (s : State) (leaf : ByteArray) :
    IO (World × Io.Fs.Model.HostMeta) := do
  match ← lstat leaf with
  | .ok _ => pure (s.world, s.host)
  | .error .notFound =>
    let p ← parseAbs tag leaf
    pure ({ s.world with fs := { nodes := s.world.fs.nodes.erase p } },
      { s.host with owners := s.host.owners.erase p })
  | other => throw (IO.userError s!"{tag}: lstat leaf failed: {repr other}")

private def doCreate (tag : String) (s : State) (root? : Option ByteArray)
    (dirPrefix : ByteArray) : IO (State × PlainOutcome) := do
  let out : PlainOutcome := match ← createTempDir root? dirPrefix with
    | .ok p => .created p
    | .error e => .err e
  let some s' := step s (.createTempDir (α := Unit) (ε := Unit) root? dirPrefix) out
    | throw (IO.userError s!"{tag}: createTempDir model mismatch out={fmtOut out}")
  assertTrue s!"{tag}: post-create invalid" s'.isValid
  if let .created p := out then
    discard <| verifyCreatedMode tag s' p
  pure (s', out)

private def doCreateOk (tag : String) (s : State) (root? : Option ByteArray)
    (dirPrefix : ByteArray) : IO (State × ByteArray) := do
  let (s', out) ← doCreate tag s root? dirPrefix
  match out with
  | .created p => pure (s', p)
  | _ => throw (IO.userError s!"{tag}: expected created, got {fmtOut out}")

private def doCreateErr (tag : String) (s : State) (root? : Option ByteArray)
    (dirPrefix : ByteArray) (want : FsError) : IO State := do
  let (s', out) ← doCreate tag s root? dirPrefix
  assertTrue s!"{tag}: expected err {repr want}, got {fmtOut out}" (out == .err want)
  pure s'

private def doRemove (tag : String) (s : State) (path : ByteArray)
    (post? : Option (World × Io.Fs.Model.HostMeta) := none) : IO (State × PlainOutcome) := do
  let out : PlainOutcome := match ← removeTree path with
    | .ok () => .removed
    | .error e => .err e
  let some s' := step s (.removeTree (α := Unit) (ε := Unit) path) out post?
    | throw (IO.userError s!"{tag}: removeTree model mismatch out={fmtOut out}")
  assertTrue s!"{tag}: post-remove invalid" s'.isValid
  if out == .removed then
    assertAbsent tag path
  pure (s', out)

private def doRemoveOk (tag : String) (s : State) (path : ByteArray) : IO State := do
  let (s', out) ← doRemove tag s path
  assertTrue s!"{tag}: expected removed, got {fmtOut out}" (out == .removed)
  pure s'

private def doRemoveErr (tag : String) (s : State) (path : ByteArray) (want : FsError)
    (post? : Option (World × Io.Fs.Model.HostMeta) := none) : IO State := do
  let (s', out) ← doRemove tag s path post?
  assertTrue s!"{tag}: expected err {repr want}, got {fmtOut out}" (out == .err want)
  pure s'

private def runBracket {α : Type} [BEq α] (tag : String) (s : State)
    (root? : Option ByteArray) (dirPrefix : ByteArray)
    (body : State → ByteArray → (State → IO Unit) → IO (State × α))
    (observePost : State → ByteArray → IO (World × Io.Fs.Model.HostMeta)) :
    IO (State × Outcome α String) := do
  let callsRef ← IO.mkRef 0
  let argRef ← IO.mkRef (none : Option ByteArray)
  let preRef ← IO.mkRef (none : Option State)
  let postRef ← IO.mkRef s
  let resRef ← IO.mkRef (none : Option (Except String α))
  let out : Outcome α String ← try
    match ← withTempDir root? dirPrefix fun dir => do
      callsRef.modify (· + 1)
      let some sCr := step s (.createTempDir (α := Unit) (ε := Unit) root? dirPrefix) (.created dir)
        | throw (IO.userError s!"{tag}: create mismatch")
      discard <| verifyCreatedMode tag sCr dir
      argRef.set (some dir)
      preRef.set (some sCr)
      postRef.set sCr
      try
        let (sAfter, val) ← body sCr dir postRef.set
        postRef.set sAfter
        resRef.set (some (.ok val))
        pure val
      catch e =>
        resRef.set (some (.error e.toString))
        throw e with
    | .ok val =>
      let some dir := ← argRef.get | throw (IO.userError s!"{tag}: missing bracket dir")
      pure (.bracketOk dir val)
    | .error e => pure (.err e)
  catch e =>
    let some dir := ← argRef.get | throw e
    pure (.bracketThrew dir e.toString)
  let calls ← callsRef.get
  let sAfter ← postRef.get
  let trace : ActionTrace α String := {
    calls
    arg? := ← argRef.get
    pre? := ← preRef.get
    post := sAfter
    result? := ← resRef.get
  }
  let expectedPost ← match out with
    | .err _ =>
      assertTrue s!"{tag}: callback called {calls} times on create error" (calls == 0)
      pure (s.world, s.host)
    | .bracketOk dir _ | .bracketThrew dir _ =>
      assertTrue s!"{tag}: callback called {calls} times, want 1" (calls == 1)
      observePost sAfter dir
    | _ => throw (IO.userError s!"{tag}: unexpected outcome {fmtOut out}")
  let some s' := step s (.withTempDir root? dirPrefix trace) out (some expectedPost)
    | throw (IO.userError s!"{tag}: bracket model mismatch out={fmtOut out}")
  assertTrue s!"{tag}: post-bracket invalid" s'.isValid
  pure (s', out)

private def assertFileBytes (tag : String) (path payload : ByteArray) : IO Unit := do
  match ← readFile path with
  | .ok got => assertTrue s!"{tag}: payload altered" (got == payload)
  | .error e => throw (IO.userError s!"{tag}: file missing: {repr e}")

private def buildDirOfLen (tag : String) (s0 : State) (base : ByteArray) (targetLen : Nat) :
    IO (State × ByteArray × ByteArray) := do
  let mut s := s0
  let mut cur := base
  let mut first := base
  while cur.size < targetLen do
    let rem := targetLen - cur.size
    assertTrue s!"{tag}: cannot reach targetLen" (rem >= 2)
    let segLen := if rem <= 256 then rem - 1 else if rem == 257 then 254 else 255
    cur := join cur (repByte 0x64 segLen)
    if first == base then first := cur
    s ← applyFs tag s (.mkdir cur)
  assertTrue s!"{tag}: built len {cur.size} != {targetLen}" (cur.size == targetLen)
  pure (s, cur, first)

private def buildDeepTree (tag : String) (s0 : State) (top : ByteArray)
    (depth segLen : Nat) : IO State := do
  let origCwd ← match ← cwd with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"{tag}: cwd failed: {repr e}")
  let mut s ← applyFs s!"{tag}.top" s0 (.mkdir top)
  let topAbs ← parseAbs s!"{tag}.top" top
  let segStr := String.ofList (List.replicate segLen 'd')
  let segBytes := b segStr
  let mut segs := topAbs.segments
  try
    assertTrue s!"{tag}.cd.top" (← rawChdir top)
    for i in [:depth] do
      IO.FS.createDir segStr
      let some (md, u, g) ← rawLstatMeta segBytes
        | throw (IO.userError s!"{tag}: lstat seg {i} failed")
      segs := segs ++ [segBytes]
      let cur : AbsPath := ⟨segs⟩
      s := {
        s with
        world := { s.world with fs := { nodes := s.world.fs.nodes.insert cur (.dir md) } }
        host := { s.host with owners := s.host.owners.insert cur (u, g) }
      }
      assertTrue s!"{tag}.cd[{i}]" (← rawChdir segBytes)
    IO.FS.writeBinFile "leaf" (b "deep")
    let leafBytes := b "leaf"
    let some (lmd, lu, lg) ← rawLstatMeta leafBytes
      | throw (IO.userError s!"{tag}: lstat leaf failed")
    let leafAbs : AbsPath := ⟨segs ++ [leafBytes]⟩
    s := {
      s with
      world := { s.world with fs := { nodes := s.world.fs.nodes.insert leafAbs (.file (b "deep") lmd) } }
      host := { s.host with owners := s.host.owners.insert leafAbs (lu, lg) }
    }
  finally
    discard <| rawChdir origCwd
  assertTrue s!"{tag}: invalid state" s.isValid
  pure s

private def runUnprivDirected (pfx : String) (sandbox : ByteArray) (s0 : State) : IO State := do
  let mut s := s0
  let roDir := join sandbox (b "ro")
  s ← applyFs s!"{pfx}.ro.mk" s (.mkdir roDir)
  s ← applyFs s!"{pfx}.ro.chmod" s (.chmod roDir 0o500)
  s ← doCreateErr s!"{pfx}.ro.create" s (some roDir) (b "p-") .permissionDenied
  s ← applyFs s!"{pfx}.ro.restore" s (.chmod roDir 0o700)
  s ← doRemoveOk s!"{pfx}.ro.rm" s roDir
  for (label, mode) in [("empty000", 0o000), ("empty100", 0o100)] do
    let d := join sandbox (b label)
    s ← applyFs s!"{pfx}.{label}.mk" s (.mkdir d)
    s ← applyFs s!"{pfx}.{label}.chmod" s (.chmod d mode)
    s ← doRemoveOk s!"{pfx}.{label}.rm" s d
  for (label, mode) in [("ne000", 0o000), ("ne400", 0o400), ("ne500", 0o500)] do
    let d := join sandbox (b label)
    let f := join d (b "f")
    s ← applyFs s!"{pfx}.{label}.mk" s (.mkdir d)
    s ← applyFs s!"{pfx}.{label}.f" s (.writeFile f (b "keep"))
    s ← applyFs s!"{pfx}.{label}.chmod" s (.chmod d mode)
    s ← doRemoveErr s!"{pfx}.{label}.rm" s d .permissionDenied (some (s.world, s.host))
    s ← applyFs s!"{pfx}.{label}.restore" s (.chmod d 0o700)
    assertFileBytes s!"{pfx}.{label}.intact" f (b "keep")
    s ← doRemoveOk s!"{pfx}.{label}.clean" s d
  let blk := join sandbox (b "blocked")
  let blkA := join blk (b "a")
  let blkB := join blk (b "b")
  let blkInner := join blkB (b "inner")
  s ← applyFs s!"{pfx}.blk.mk" s (.mkdir blk)
  s ← applyFs s!"{pfx}.blk.a" s (.writeFile blkA (b "1"))
  s ← applyFs s!"{pfx}.blk.b" s (.mkdir blkB)
  s ← applyFs s!"{pfx}.blk.inner" s (.writeFile blkInner (b "2"))
  s ← applyFs s!"{pfx}.blk.chmod0" s (.chmod blkB 0o000)
  let obs ← match ← removeTree blk with
    | .error e => pure e
    | .ok () => throw (IO.userError s!"{pfx}.blk.rm unexpectedly succeeded")
  assertTrue s!"{pfx}.blk.rm err: {repr obs}" (obs == .permissionDenied)
  let obsPair ← observeOptionalLeaf s!"{pfx}.blkA" s blkA
  let some sBlk := step s (.removeTree (α := Unit) (ε := Unit) blk) (.err obs) (some obsPair)
    | throw (IO.userError s!"{pfx}.blk.rm model mismatch")
  s := sBlk
  s ← applyFs s!"{pfx}.blk.chmod7" s (.chmod blkB 0o700)
  assertFileBytes s!"{pfx}.blk.inner.intact" blkInner (b "2")
  s ← doRemoveOk s!"{pfx}.blk.rm.clean" s blk
  let selfRo := join sandbox (b "selfro")
  let selfRoD := join selfRo (b "d")
  let selfRoUp := join selfRoD (b "up")
  s ← applyFs s!"{pfx}.selfro.a" s (.mkdir selfRo)
  s ← applyFs s!"{pfx}.selfro.d" s (.mkdir selfRoD)
  s ← applyFs s!"{pfx}.selfro.up" s (.symlink sandbox selfRoUp)
  s ← applyFs s!"{pfx}.selfro.chmod" s (.chmod selfRo 0o500)
  let selfRoVia := join selfRoUp (b "selfro")
  let selfRoObs ← match ← removeTree selfRoVia with
    | .error e => pure e
    | .ok () => throw (IO.userError s!"{pfx}.selfro unexpectedly succeeded")
  assertTrue s!"{pfx}.selfro err: {repr selfRoObs}" (selfRoObs == .permissionDenied)
  let selfRoPair ← observeOptionalLeaf s!"{pfx}.selfro.up" s selfRoUp
  let some sSelfRo := step s (.removeTree (α := Unit) (ε := Unit) selfRoVia)
    (.err selfRoObs) (some selfRoPair)
    | throw (IO.userError s!"{pfx}.selfro model mismatch")
  s := sSelfRo
  assertTrue s!"{pfx}.selfro.d survived" ((← lstat selfRoD) matches .ok (.dir _))
  s ← applyFs s!"{pfx}.selfro.restore" s (.chmod selfRo 0o700)
  s ← doRemoveOk s!"{pfx}.selfro.clean" s selfRo
  let (sLock, lockOut) ← runBracket s!"{pfx}.wt.lock" s (some sandbox) (b "lock-")
    (fun sCr dir _ => do
      let s1 ← applyFs s!"{pfx}.wt.lock.f" sCr (.writeFile (join dir (b "k")) (b "stay"))
      let s2 ← applyFs s!"{pfx}.wt.lock.0" s1 (.chmod dir 0o000)
      pure (s2, (77 : Nat)))
    (fun sAfter dir => do
      assertTrue s!"{pfx}.wt.lock survived" ((← lstat dir) matches .ok (.dir _))
      pure (sAfter.world, sAfter.host))
  let .bracketOk lDir 77 := lockOut
    | throw (IO.userError s!"{pfx}.wt.lock unexpected {fmtOut lockOut}")
  s ← applyFs s!"{pfx}.wt.lock.7" sLock (.chmod lDir 0o700)
  assertFileBytes s!"{pfx}.wt.lock.intact" (join lDir (b "k")) (b "stay")
  s ← doRemoveOk s!"{pfx}.wt.lock.rm" s lDir
  let lockPar := join sandbox (b "lockpar")
  s ← applyFs s!"{pfx}.wt.tlock.par" s (.mkdir lockPar)
  let (sTLock, tLockOut) ← runBracket (α := Unit) s!"{pfx}.wt.tlock" s (some lockPar) (b "tl-")
    (fun sCr dir setAfter => do
      let s1 ← applyFs s!"{pfx}.wt.tlock.f" sCr (.writeFile (join dir (b "k")) (b "stay"))
      let s2 ← applyFs s!"{pfx}.wt.tlock.5" s1 (.chmod lockPar 0o500)
      setAfter s2
      throw (IO.userError "orig-boom"))
    (fun sAfter dir => do
      assertTrue s!"{pfx}.wt.tlock survived" ((← lstat dir) matches .ok (.dir _))
      observeOptionalLeaf s!"{pfx}.wt.tlock.f" sAfter (join dir (b "k")))
  let .bracketThrew tlDir "orig-boom" := tLockOut
    | throw (IO.userError s!"{pfx}.wt.tlock unexpected {fmtOut tLockOut}")
  s ← applyFs s!"{pfx}.wt.tlock.7" sTLock (.chmod lockPar 0o700)
  assertTrue s!"{pfx}.wt.tlock.dir" ((← lstat tlDir) matches .ok (.dir _))
  s ← doRemoveOk s!"{pfx}.wt.tlock.clean" s lockPar
  pure s

private def runDirected (sandbox : ByteArray) (priv : Bool) : IO State := do
  let mut s ← initState [sandbox] 0o022
  let sibDir := join sandbox (b "sibling")
  let sibFile := join sibDir (b "keep.txt")
  let sibData := b "untouched-sibling-data"
  s ← applyFs "sib.dir" s (.mkdir sibDir)
  s ← applyFs "sib.file" s (.writeFile sibFile sibData)
  let regFile := join sandbox (b "reg")
  s ← applyFs "reg.file" s (.writeFile regFile (b "x"))
  let symTarget := join sandbox (b "symtarget")
  s ← applyFs "sym.target" s (.mkdir symTarget)
  let symDir := join sandbox (b "symdir")
  s ← applyFs "sym.dir" s (.symlink symTarget symDir)
  let symDangle := join sandbox (b "dangle")
  s ← applyFs "sym.dangle" s (.symlink (join sandbox (b "absent")) symDangle)
  let loopA := join sandbox (b "loopA")
  let loopB := join sandbox (b "loopB")
  s ← applyFs "loop.a" s (.symlink loopB loopA)
  s ← applyFs "loop.b" s (.symlink loopA loopB)
  let validPrefixes : Array ByteArray := #[
    b "", b "tmp-", b "abc-", b ".", b "..",
    "tëmp-🚀-".toUTF8, ⟨#[0x80, 0xfe, 0x01, 0x7f]⟩, repByte 0x7a 223
  ]
  for h : i in [0 : validPrefixes.size] do
    let (s1, p) ← doCreateOk s!"pfx.ok[{i}]" s (some sandbox) validPrefixes[i]
    s ← doRemoveOk s!"pfx.rm[{i}]" s1 p
  let badPrefixes : Array ByteArray := #[
    repByte 0x7a 224, repByte 0x7a 243, repByte 0x7a 244, repByte 0x7a 255, repByte 0x7a 256,
    b "a/b", b "/", ⟨#[0x61, 0x00, 0x62]⟩, ⟨#[0x00]⟩
  ]
  for h : i in [0 : badPrefixes.size] do
    s ← doCreateErr s!"pfx.bad[{i}]" s (some sandbox) badPrefixes[i] .invalidInput
  let badPaths : Array ByteArray := #[
    b "", b "rel", b "rel/sub", sandbox.push 0x2f, join sandbox (b "") ++ b "/a",
    join sandbox (b "."), join sandbox (b ".."), sandbox ++ ⟨#[0x2f, 0x61, 0x00, 0x62]⟩,
    join sandbox (repByte 0x71 256), b "/" ++ repByte 0x71 4095
  ]
  for h : i in [0 : badPaths.size] do
    s ← doCreateErr s!"root.bad[{i}]" s (some badPaths[i]) (b "p-") .invalidInput
    s ← doRemoveErr s!"rm.bad[{i}]" s badPaths[i] .invalidInput
  s ← doRemoveErr "rm.root" s (b "/") .invalidInput
  s ← doRemoveErr "rm.missing" s (join sandbox (b "nope")) .notFound
  s ← doCreateErr "root.missing" s (some (join sandbox (b "nope"))) (b "p-") .notFound
  s ← doCreateErr "root.file" s (some regFile) (b "p-") .notDir
  s ← doCreateErr "root.dangle" s (some symDangle) (b "p-") .notFound
  s ← doCreateErr "root.loop" s (some loopA) (b "p-") .symlinkLoop
  let (s1, viaSym) ← doCreateOk "root.sym" s (some symDir) (b "sym-")
  s ← doRemoveOk "root.sym.rm" s1 viaSym
  let sgidDir := join sandbox (b "sgid")
  s ← applyFs "sgid.mk" s (.mkdir sgidDir)
  s ← applyFs "sgid.chmod" s (.chmod sgidDir 0o2700)
  let (sSgid, sgidChild) ← doCreateOk "sgid.create" s (some sgidDir) (b "sg-")
  let sgidMode ← verifyCreatedMode "sgid.child" sSgid sgidChild
  assertTrue s!"sgid.bit lost: {sgidMode}" ((sgidMode &&& 0o2000) != 0)
  s ← doRemoveOk "sgid.rm" sSgid sgidDir
  let fifoPath := join sandbox (b "pipe")
  assertTrue "fifo.mk" (← rawMkfifo fifoPath 0o600)
  let some (fmd, fu, fg) ← rawLstatMeta fifoPath | throw (IO.userError "fifo.lstat failed")
  let fifoAbs ← parseAbs "fifo.abs" fifoPath
  s := {
    s with
    host := {
      s.host with
      others := s.host.others.insert fifoAbs fmd
      owners := s.host.owners.insert fifoAbs (fu, fg)
    }
  }
  assertTrue "fifo.valid" s.isValid
  s ← doRemoveOk "fifo.rm" s fifoPath
  for mask in #[0o000, 0o022, 0o027, 0o077, 0o100, 0o200, 0o070] do
    s ← setUmaskState s mask
    let (su, p) ← doCreateOk s!"umask[{mask}]" s (some sandbox) (b "u-")
    s ← applyFs s!"umask.chmod[{mask}]" su (.chmod p 0o700)
    s ← doRemoveOk s!"umask.rm[{mask}]" s p
  s ← setUmaskState s 0o022
  let (sTree, tree) ← doCreateOk "tree.mk" s (some sandbox) (b "tree-")
  let treeSib := tree.push 0x32
  s ← applyFs "tree.prefix_sib" sTree (.writeFile treeSib (b "keep"))
  let nested := join (join tree (b "a")) (b "b")
  s ← applyFs "tree.a" s (.mkdir (join tree (b "a")))
  s ← applyFs "tree.b" s (.mkdir nested)
  s ← applyFs "tree.f1" s (.writeFile (join tree (b "f1")) (b "one"))
  s ← applyFs "tree.f2" s (.writeFile (join nested (b "f2")) (b "two"))
  s ← applyFs "tree.dangle" s (.symlink (b "missing-rel") (join nested (b "dlink")))
  s ← applyFs "tree.extsym" s (.symlink sibDir (join tree (b "ext")))
  s ← doRemoveOk "tree.rm" s tree
  assertFileBytes "tree.rm.sib" sibFile sibData
  assertFileBytes "tree.rm.prefix_sib" treeSib (b "keep")
  s ← doRemoveOk "rm.single_file" s treeSib
  let singleSym := join sandbox (b "single-sym")
  s ← applyFs "single_sym.mk" s (.symlink sibDir singleSym)
  s ← doRemoveOk "single_sym.rm" s singleSym
  assertFileBytes "single_sym.sib" sibFile sibData
  let singleDangle := join sandbox (b "single-dangle")
  s ← applyFs "single_dangle.mk" s (.symlink (b "nowhere") singleDangle)
  s ← doRemoveOk "single_dangle.rm" s singleDangle
  let self1 := join sandbox (b "self1")
  let self1Up := join self1 (b "up")
  s ← applyFs "self1.a" s (.mkdir self1)
  s ← applyFs "self1.up" s (.symlink sandbox self1Up)
  s ← doRemoveOk "self1.rm" s (join self1Up (b "self1"))
  assertAbsent "self1.gone" self1
  let self2 := join sandbox (b "self2")
  let self2D := join self2 (b "d")
  let self2Up := join self2D (b "up")
  s ← applyFs "self2.a" s (.mkdir self2)
  s ← applyFs "self2.d" s (.mkdir self2D)
  s ← applyFs "self2.up" s (.symlink sandbox self2Up)
  s ← doRemoveOk "self2.rm" s (join self2Up (b "self2"))
  assertAbsent "self2.gone" self2
  let (sDeep, deep4052, deepTop) ← buildDirOfLen "deep4052" s sandbox 4052
  let (sDeep1, p4095) ← doCreateOk "len.4095.pfx10" sDeep (some deep4052) (repByte 0x70 10)
  assertTrue "len.4095.pfx10 size" (p4095.size == 4095)
  s ← doRemoveOk "len.4095.pfx10.rm" sDeep1 p4095
  s ← doCreateErr "len.4096.pfx11" s (some deep4052) (repByte 0x70 11) .invalidInput
  let deep4062 := join deep4052 (b "123456789")
  s ← applyFs "deep4062.mk" s (.mkdir deep4062)
  let (sDeep2, p4095Empty) ← doCreateOk "len.4095.empty" s (some deep4062) (b "")
  assertTrue "len.4095.empty size" (p4095Empty.size == 4095)
  s ← doRemoveOk "len.4095.empty.rm" sDeep2 p4095Empty
  s ← doCreateErr "len.4096.pfx1" s (some deep4062) (b "x") .invalidInput
  let longTgt := join sandbox (b "longtgt")
  let longSub := join longTgt (b "sub")
  let longLeaf := join longSub (repByte 0x6c 40)
  s ← applyFs "long.tgt" s (.mkdir longTgt)
  s ← applyFs "long.sub" s (.mkdir longSub)
  s ← applyFs "long.leaf" s (.writeFile longLeaf (b "safe"))
  let deepLink := join deep4062 (b "L")
  s ← applyFs "long.link" s (.symlink longTgt deepLink)
  s ← doRemoveOk "rm.desc_4096_via_sym" s (join deepLink (b "sub"))
  assertAbsent "rm.desc_4096_via_sym.gone" longSub
  s ← doRemoveOk "deep.rm" s deepTop
  s ← doRemoveOk "long.rm" s longTgt
  let deep5000 := join sandbox (b "deep5000")
  s ← buildDeepTree "deep5000" s deep5000 25 200
  s ← doRemoveOk "deep5000.rm" s deep5000
  let deep80 := join sandbox (b "deep80")
  s ← buildDeepTree "deep80" s deep80 80 1
  s ← doRemoveOk "deep80.rm" s deep80
  let (sW, wOut) ← runBracket "withTempDir.ok" s (some sandbox) (b "ok-")
    (fun sCr dir _ => do
      let s1 ← applyFs "withTempDir.ok.file" sCr (.writeFile (join dir (b "k")) (b "v"))
      let s2 ← applyFs "withTempDir.ok.sym" s1 (.symlink sibDir (join dir (b "s")))
      pure (s2, (42 : Nat)))
    (observeRemoved "withTempDir.ok.post")
  assertTrue s!"withTempDir.ok out: {fmtOut wOut}" (wOut matches .bracketOk _ 42)
  s := sW
  assertFileBytes "withTempDir.ok.sib" sibFile sibData
  let (sNest, nestOut) ← runBracket "withTempDir.nested" s (some sandbox) (b "out-")
    (fun sCr dir _ => do
      let (s1, inner) ← doCreateOk "withTempDir.nested.inner" sCr (some dir) (b "in-")
      let s2 ← doRemoveOk "withTempDir.nested.rm" s1 inner
      pure (s2, inner))
    (observeRemoved "withTempDir.nested.post")
  let .bracketOk outerDir innerDir := nestOut
    | throw (IO.userError s!"withTempDir.nested unexpected {fmtOut nestOut}")
  let outerSfx ← suffixOf "withTempDir.nested.outer" (b "out-") outerDir
  let innerSfx ← suffixOf "withTempDir.nested.inner" (b "in-") innerDir
  assertTrue "withTempDir.nested outer suffix dropped" (sNest.usedSuffixes.contains outerSfx)
  assertTrue "withTempDir.nested inner suffix dropped" (sNest.usedSuffixes.contains innerSfx)
  s := sNest
  let (sT, tOut) ← runBracket (α := Unit) "withTempDir.throw" s (some sandbox) (b "err-")
    (fun sCr dir setAfter => do
      let s1 ← applyFs "withTempDir.throw.file" sCr (.writeFile (join dir (b "k")) (b "v"))
      setAfter s1
      throw (IO.userError "boom"))
    (observeRemoved "withTempDir.throw.post")
  assertTrue s!"withTempDir.throw out: {fmtOut tOut}" (tOut matches .bracketThrew _ "boom")
  s := sT
  let (sSelf, selfOut) ← runBracket "withTempDir.self" s (some sandbox) (b "self-")
    (fun sCr dir _ => do
      let s1 ← doRemoveOk "withTempDir.self.rm" sCr dir
      pure (s1, (9 : Nat)))
    (fun sAfter dir => do
      assertAbsent "withTempDir.self.gone" dir
      pure (sAfter.world, sAfter.host))
  assertTrue s!"withTempDir.self out: {fmtOut selfOut}" (selfOut matches .bracketOk _ 9)
  s := sSelf
  let (sFail, failOut) ← runBracket "withTempDir.fail" s (some regFile) (b "no-")
    (fun sCr _ _ => pure (sCr, ()))
    (fun sAfter _ => pure (sAfter.world, sAfter.host))
  assertTrue s!"withTempDir.fail out: {fmtOut failOut}" (failOut == .err .notDir)
  s := sFail
  if !priv then
    s ← runUnprivDirected "unpriv" sandbox s
  pure s

private def envCaseEnv (sandbox : ByteArray) (idx : Fin 15) : Array ByteArray :=
  let base := b "LEANSWE_TEMPDIR_SANDBOX=" ++ sandbox
  let kv (v : ByteArray) := b "TMPDIR=" ++ v
  let extra : Array ByteArray := match idx with
    | 0 => #[kv (join sandbox (b "envroot"))]
    | 1 => #[kv (b "")]
    | 2 => #[]
    | 3 => #[kv (b "rel/tmp")]
    | 4 => #[kv ((join sandbox (b "envroot")).push 0x2f)]
    | 5 => #[kv (b "/tmp//x")]
    | 6 => #[kv (b "/tmp/.")]
    | 7 => #[kv (b "/tmp/..")]
    | 8 => #[kv (join sandbox (b "missing"))]
    | 9 => #[kv (join sandbox (b "envfile"))]
    | 10 => #[kv (join sandbox (b "envsym"))]
    | 11 => #[kv (join sandbox ⟨#[0x80, 0xff]⟩)]
    | 12 => #[kv (join sandbox (b "envroot")), kv (join sandbox (b "missing"))]
    | 13 => #[kv (b ""), kv (join sandbox (b "missing"))]
    | 14 => #[kv (join sandbox (b "envroot"))]
  #[base] ++ extra

private def runEnvProbe (idxStr : String) : IO UInt32 := do
  let some idx := idxStr.toNat? | throw (IO.userError s!"invalid idx: {idxStr}")
  let some sandbox ← getEnv (b "LEANSWE_TEMPDIR_SANDBOX")
    | throw (IO.userError "missing LEANSWE_TEMPDIR_SANDBOX")
  let origUmask ← rawSetUmask 0o022
  let mut created? : Option ByteArray := none
  try
    let envRoot := join sandbox (b "envroot")
    let envFile := join sandbox (b "envfile")
    let envSym := join sandbox (b "envsym")
    let rawDir := join sandbox ⟨#[0x80, 0xff]⟩
    let realTmp ← IO.FS.realPath "/tmp"
    let s ← initState [b "/tmp", realTmp.toString.toUTF8, envRoot, envFile, envSym, rawDir] 0o022
    let pfx := b "leanswe-td-probe-"
    if idx == 14 then
      let (_, out) ← runBracket "probe[14]" s none pfx
        (fun sCr dir _ => do
          let s1 ← applyFs "probe[14].f" sCr (.writeFile (join dir (b "x")) (b "1"))
          pure (s1, (5 : Nat)))
        (observeRemoved "probe[14].post")
      assertTrue s!"probe[14]: out {fmtOut out}" (out matches .bracketOk _ 5)
    else
      let (s1, out) ← doCreate s!"probe[{idx}]" s none pfx
      if let .created p := out then
        created? := some p
        let expectedRoot := match idx with
          | 0 | 12 => envRoot
          | 10 => envSym
          | 11 => rawDir
          | _ => b "/tmp"
        let wantPfx := join expectedRoot pfx
        assertTrue s!"probe[{idx}]: wrong root"
          (p.size == wantPfx.size + 32 && p.extract 0 wantPfx.size == wantPfx)
        discard <| doRemoveOk s!"probe[{idx}].rm" s1 p
        created? := none
      else
        let want : FsError ← match idx with
          | 3 | 4 | 5 | 6 | 7 => pure .invalidInput
          | 8 => pure .notFound
          | 9 => pure .notDir
          | _ => throw (IO.userError s!"probe[{idx}]: unexpected error {fmtOut out}")
        assertTrue s!"probe[{idx}]: expected {repr want}, got {fmtOut out}" (out == .err want)
    pure 0
  finally
    if let some p := created? then
      try discard (removeTree p) catch _ => pure ()
    discard <| rawSetUmask origUmask

private def nsSkip (mode reason : String) : IO UInt32 := do
  IO.eprintln s!"tempdir ns {mode} skipped: {reason}"
  pure 77

private def addModelNode (tag : String) (s : State) (raw : ByteArray) (node : Node)
    (isMount : Bool := false) : IO State := do
  let ap ← parseAbs tag raw
  let some (_, u, g) ← rawLstatMeta raw | throw (IO.userError s!"{tag}: lstat failed")
  let mounts := if isMount then s.host.mounts.insert ap else s.host.mounts
  pure {
    s with
    world := { s.world with fs := { nodes := s.world.fs.nodes.insert ap node } }
    host := { s.host with owners := s.host.owners.insert ap (u, g), mounts }
  }

private def runNsMount (nsRoot : ByteArray) : IO UInt32 := do
  discard <| rawSetUmask 0o022
  if !(← rawMountTmpfs nsRoot 0o755) then return ← nsSkip "mount" "tmpfs_root_denied"
  let rootAbs ← parseAbs "ns.mount.root" nsRoot
  let s0 ← initState [nsRoot] 0o022
  let mut s : State := { s0 with host := { s0.host with mounts := s0.host.mounts.insert rootAbs } }
  let srcEmpty := join nsRoot (b "src_empty")
  let mntEmpty := join nsRoot (b "mnt_empty")
  let srcFull := join nsRoot (b "src_full")
  let srcKeep := join srcFull (b "keep.txt")
  let mntFull := join nsRoot (b "mnt_full")
  let wrap := join nsRoot (b "wrap")
  let wrapSib := join wrap (b "sib")
  let wrapMnt := join wrap (b "submnt")
  s ← applyFs "ns.mnt.se" s (.mkdir srcEmpty)
  s ← applyFs "ns.mnt.me" s (.mkdir mntEmpty)
  s ← applyFs "ns.mnt.sf" s (.mkdir srcFull)
  s ← applyFs "ns.mnt.sk" s (.writeFile srcKeep (b "stay"))
  s ← applyFs "ns.mnt.mf" s (.mkdir mntFull)
  s ← applyFs "ns.mnt.wrap" s (.mkdir wrap)
  s ← applyFs "ns.mnt.sib" s (.writeFile wrapSib (b "x"))
  s ← applyFs "ns.mnt.wm" s (.mkdir wrapMnt)
  if !(← rawBindMount srcEmpty mntEmpty) then return ← nsSkip "mount" "bind_empty_denied"
  if !(← rawBindMount srcFull mntFull) then return ← nsSkip "mount" "bind_full_denied"
  if !(← rawBindMount srcFull wrapMnt) then return ← nsSkip "mount" "bind_wrap_denied"
  let some (em, _, _) ← rawLstatMeta mntEmpty | throw (IO.userError "ns.mnt.me stat")
  let some (fm, _, _) ← rawLstatMeta mntFull | throw (IO.userError "ns.mnt.mf stat")
  let some (km, _, _) ← rawLstatMeta (join mntFull (b "keep.txt")) | throw (IO.userError "ns.mnt.mfk stat")
  s ← addModelNode "ns.mnt.me.m" s mntEmpty (.dir em) true
  s ← addModelNode "ns.mnt.mf.m" s mntFull (.dir fm) true
  s ← addModelNode "ns.mnt.mfk.m" s (join mntFull (b "keep.txt")) (.file (b "stay") km)
  s ← addModelNode "ns.mnt.wm.m" s wrapMnt (.dir fm) true
  s ← addModelNode "ns.mnt.wmk.m" s (join wrapMnt (b "keep.txt")) (.file (b "stay") km)
  assertTrue "ns.mnt.valid" s.isValid
  s ← doRemoveErr "ns.mnt.rm_empty" s mntEmpty .busy (some (s.world, s.host))
  s ← doRemoveErr "ns.mnt.rm_full" s mntFull .busy (some (s.world, s.host))
  assertFileBytes "ns.mnt.full_intact" (join mntFull (b "keep.txt")) (b "stay")
  assertFileBytes "ns.mnt.src_intact" srcKeep (b "stay")
  let wrapObs ← match ← removeTree wrap with
    | .error e => pure e
    | .ok () => throw (IO.userError "ns.mnt.wrap unexpectedly succeeded")
  assertTrue s!"ns.mnt.wrap err: {repr wrapObs}" (wrapObs == .busy)
  let wrapPair ← observeOptionalLeaf "ns.mnt.sib" s wrapSib
  assertTrue "ns.mnt.wrap model mismatch"
    (step s (.removeTree (α := Unit) (ε := Unit) wrap) (.err wrapObs) (some wrapPair)).isSome
  assertFileBytes "ns.mnt.wrap_intact" (join wrapMnt (b "keep.txt")) (b "stay")
  pure 0

private def setOwnerOrSkip (raw : ByteArray) (uid gid : UInt32) : IO Bool :=
  rawLchown raw uid gid

private def runNsMultiUid (nsRoot : ByteArray) : IO UInt32 := do
  discard <| rawSetUmask 0o000
  if !(← rawMountTmpfs nsRoot 0o755) then return ← nsSkip "multiuid" "tmpfs_root_denied"
  let j (name : String) := join nsRoot (b name)
  let stWw := j "st_ww"
  let fU2 := join stWw (b "f_u2")
  let dU2 := join stWw (b "d_u2")
  let dU2Inner := join dU2 (b "inner")
  let dU2Empty := join stWw (b "d_u2_empty")
  let mpU2 := join stWw (b "mp_u2")
  let fU1 := join stWw (b "f_u1")
  let dU1 := join stWw (b "d_u1")
  let tgtU2 := j "tgt_u2"
  let tgtVictim := join tgtU2 (b "victim")
  let symD2 := join stWw (b "sym_d2")
  let stOwn := j "st_own"
  let ownFU2 := join stOwn (b "f_u2")
  let unpriv := j "unpriv"
  assertTrue "ns.mu.st_ww" ((← mkdir stWw) matches .ok ())
  assertTrue "ns.mu.st_ww.m" ((← chmod stWw 0o1777) matches .ok ())
  assertTrue "ns.mu.f_u2" ((← writeFile fU2 (b "b")) matches .ok ())
  assertTrue "ns.mu.d_u2" ((← mkdir dU2) matches .ok ())
  assertTrue "ns.mu.d_u2.m" ((← chmod dU2 0o777) matches .ok ())
  assertTrue "ns.mu.d_u2.in" ((← writeFile dU2Inner (b "i")) matches .ok ())
  assertTrue "ns.mu.d_u2_e" ((← mkdir dU2Empty) matches .ok ())
  assertTrue "ns.mu.d_u2_e.m" ((← chmod dU2Empty 0o777) matches .ok ())
  assertTrue "ns.mu.mp_u2" ((← mkdir mpU2) matches .ok ())
  if !(← rawMountTmpfs mpU2 0o755) then return ← nsSkip "multiuid" "tmpfs_mp_u2_denied"
  assertTrue "ns.mu.f_u1" ((← writeFile fU1 (b "a")) matches .ok ())
  assertTrue "ns.mu.d_u1" ((← mkdir dU1) matches .ok ())
  assertTrue "ns.mu.d_u1.m" ((← chmod dU1 0o700) matches .ok ())
  assertTrue "ns.mu.tgt_u2" ((← mkdir tgtU2) matches .ok ())
  assertTrue "ns.mu.tgt_u2.m" ((← chmod tgtU2 0o777) matches .ok ())
  assertTrue "ns.mu.victim" ((← writeFile tgtVictim (b "v")) matches .ok ())
  assertTrue "ns.mu.sym_d2" ((← symlink tgtU2 symD2) matches .ok ())
  assertTrue "ns.mu.st_own" ((← mkdir stOwn) matches .ok ())
  assertTrue "ns.mu.st_own.m" ((← chmod stOwn 0o1777) matches .ok ())
  assertTrue "ns.mu.own_f_u2" ((← writeFile ownFU2 (b "c")) matches .ok ())
  assertTrue "ns.mu.unpriv" ((← mkdir unpriv) matches .ok ())
  assertTrue "ns.mu.unpriv.m" ((← chmod unpriv 0o700) matches .ok ())
  let chowns : List (ByteArray × UInt32 × UInt32) := [
    (stWw, 0, 0), (fU2, 2, 2), (dU2, 2, 2), (dU2Inner, 1, 1), (dU2Empty, 2, 2),
    (mpU2, 2, 2), (fU1, 1, 1), (dU1, 1, 1), (tgtU2, 2, 2), (tgtVictim, 1, 1),
    (symD2, 2, 2), (stOwn, 1, 1), (ownFU2, 2, 2), (unpriv, 1, 1)
  ]
  for (p, u, g) in chowns do
    if !(← setOwnerOrSkip p u g) then return ← nsSkip "multiuid" "lchown_denied"
  if !(← rawDropCreds 1 1 #[1]) then return ← nsSkip "multiuid" "drop_creds_denied"
  discard <| rawSetUmask 0o022
  let seedList := [
    nsRoot, stWw, fU2, dU2, dU2Inner, dU2Empty, mpU2, fU1, dU1,
    tgtU2, tgtVictim, symD2, stOwn, ownFU2, unpriv
  ]
  let s0 ← initState seedList 0o022
  let rootAbs ← parseAbs "ns.mu.root" nsRoot
  let mpAbs ← parseAbs "ns.mu.mp" mpU2
  let mut s : State := {
    s0 with
    host := { s0.host with mounts := (s0.host.mounts.insert rootAbs).insert mpAbs }
  }
  assertTrue "ns.mu.valid" s.isValid
  s ← doRemoveErr "ns.mu.sticky.f_u2" s fU2 .permissionDenied (some (s.world, s.host))
  s ← doRemoveErr "ns.mu.sticky.d_u2_empty" s dU2Empty .permissionDenied (some (s.world, s.host))
  let dU2Obs ← match ← removeTree dU2 with
    | .error e => pure e
    | .ok () => throw (IO.userError "ns.mu.sticky.d_u2 unexpectedly succeeded")
  assertTrue s!"ns.mu.sticky.d_u2 err: {repr dU2Obs}" (dU2Obs == .permissionDenied)
  let dU2Pair ← observeOptionalLeaf "ns.mu.sticky.d_u2.in" s dU2Inner
  let some sDU2 := step s (.removeTree (α := Unit) (ε := Unit) dU2) (.err dU2Obs) (some dU2Pair)
    | throw (IO.userError "ns.mu.sticky.d_u2 model mismatch")
  s := sDU2
  assertTrue "ns.mu.sticky.d_u2 survived" ((← lstat dU2) matches .ok (.dir _))
  let mpObs : PlainOutcome := match ← removeTree mpU2 with
    | .ok () => .removed
    | .error e => .err e
  assertTrue s!"ns.mu.sticky.mp_u2 got {fmtOut mpObs}"
    (mpObs == .err .busy || mpObs == .err .permissionDenied)
  let some sMp := step s (.removeTree (α := Unit) (ε := Unit) mpU2) mpObs (some (s.world, s.host))
    | throw (IO.userError "ns.mu.sticky.mp_u2 model mismatch")
  s := sMp
  s ← doRemoveOk "ns.mu.sticky.f_u1" s fU1
  s ← doRemoveOk "ns.mu.sticky.d_u1" s dU1
  s ← doRemoveOk "ns.mu.sticky.own_f_u2" s ownFU2
  let symVictim := join symD2 (b "victim")
  let protObs : PlainOutcome := match ← removeTree symVictim with
    | .ok () => .removed
    | .error e => .err e
  let protPost ← match protObs with
    | .removed => observeRemoved "ns.mu.prot.gone" s symVictim
    | .err e =>
      assertTrue s!"ns.mu.prot.err got {repr e}" (s.host.protectedSymlinks && e == .permissionDenied)
      assertFileBytes "ns.mu.prot.intact" tgtVictim (b "v")
      pure (s.world, s.host)
    | _ => throw (IO.userError "ns.mu.prot unexpected outcome")
  let some sProt := step s (.removeTree (α := Unit) (ε := Unit) symVictim) protObs (some protPost)
    | throw (IO.userError "ns.mu.prot model mismatch")
  s := sProt
  discard <| runUnprivDirected "ns.mu.unpriv" unpriv s
  pure 0

private def cLocaleEnv : Array (String × Option String) :=
  #[("LC_ALL", some "C"), ("LANGUAGE", none)]

private def fmtProcOut (out : IO.Process.Output) : String :=
  let parts := [out.stderr.trimAscii.toString, out.stdout.trimAscii.toString].filter (!·.isEmpty)
  if parts.isEmpty then "(no output)" else " ".intercalate parts

private def softLimitForFreeFds (freeSlots : Nat) : IO Nat := do
  assertTrue "nofile.freeSlots" (freeSlots >= 2)
  let entries ← System.FilePath.readDir "/proc/self/fd"
  let used := entries.foldl (init := ({} : Std.HashSet Nat)) fun acc ent =>
    match ent.fileName.toNat? with
    | some fd => acc.insert fd
    | none => acc
  let rec go (fd rem fuel : Nat) : Nat :=
    match fuel with
    | 0 => fd
    | fuel' + 1 =>
      if used.contains fd then go (fd + 1) rem fuel'
      else if rem <= 1 then fd + 1
      else go (fd + 1) (rem - 1) fuel'
  pure (go 0 (freeSlots - 1) (used.size + freeSlots + 1))

private def runNofileProbe (targetStr freeStr mode : String) : IO UInt32 := do
  let some freeSlots := freeStr.toNat?
    | throw (IO.userError s!"invalid free fd count: {freeStr}")
  let expectOk ← match mode with
    | "ok" => pure true
    | "emfile" => pure false
    | _ => throw (IO.userError s!"invalid nofile probe mode: {mode}")
  let soft ← softLimitForFreeFds freeSlots
  let pid ← IO.Process.getPID
  let lim ← IO.Process.output {
    cmd := "/usr/bin/prlimit"
    args := #["--pid", toString pid, s!"--nofile={soft}:"]
    env := cLocaleEnv
  }
  if lim.exitCode != 0 then
    throw (IO.userError s!"prlimit failed exit={lim.exitCode}: {fmtProcOut lim}")
  let res ← try
    pure (Except.ok (← removeTree (b targetStr)))
  catch e =>
    pure (Except.error e)
  match expectOk, res with
  | true, .ok (.ok ()) => pure 0
  | true, .ok (.error e) =>
    throw (IO.userError s!"nofile free={freeSlots} returned fs error {repr e}")
  | true, .error e =>
    throw (IO.userError s!"nofile free={freeSlots} threw {e}")
  | false, .error (.resourceExhausted ..) => pure 0
  | false, .error e =>
    throw (IO.userError s!"nofile free={freeSlots} threw unexpected io error: {e}")
  | false, .ok out =>
    throw (IO.userError s!"nofile free={freeSlots} unexpectedly returned {repr out}")

def probeMain (args : List String) : IO UInt32 :=
  match args with
  | ["ping"] => pure 0
  | ["mount", rootStr] => runNsMount (b rootStr)
  | ["multiuid", rootStr] => runNsMultiUid (b rootStr)
  | ["nofile", targetStr, freeStr, mode] => runNofileProbe targetStr freeStr mode
  | [_, idxStr] => runEnvProbe idxStr
  | _ => throw (IO.userError s!"unexpected tempdir probe args: {repr args}")

private def requireNsFlag : IO Bool := do
  match ← IO.getEnv "LEANSWE_FS_REQUIRE_NS" with
  | none | some "" | some "0" => pure false
  | some "1" => pure true
  | some v => throw (IO.userError s!"invalid LEANSWE_FS_REQUIRE_NS value: {v}")

private def pingSkipReason? (allowSubid : Bool) (out : IO.Process.Output) : Option String :=
  let skippable := out.exitCode == 1 ||
    (allowSubid && (out.exitCode == 126 || out.exitCode == 127))
  if !out.stdout.isEmpty || !skippable then
    none
  else
    let lines := (out.stderr.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    if lines.isEmpty then none else some ("; ".intercalate lines)

private def idMapCovers (path : String) (maxId : Nat) : IO Bool := do
  let raw ← try IO.FS.readFile path catch | _ => return false
  let mut ranges : Array (Nat × Nat) := #[]
  for line in raw.splitOn "\n" do
    let toks := (((line.splitOn " ").flatMap (·.splitOn "\t")).flatMap (·.splitOn "\r")).filter
      (!·.isEmpty)
    if toks.isEmpty then continue
    match toks with
    | [sIn, _, sLen] =>
      let (some lo, some len) := (sIn.toNat?, sLen.toNat?) | return false
      ranges := ranges.push (lo, len)
    | _ => return false
  pure <| (List.range (maxId + 1)).all fun id =>
    ranges.any fun (lo, len) => lo <= id && id < lo + len

private structure NsCandidate where
  flags : Array String
  allowSubid : Bool

private inductive PingResult where
  | ok
  | noUnshare
  | skip (reason : String)

private def pingNs (probe mode : String) (cand : NsCandidate) : IO PingResult := do
  let out? ← try
    some <$> IO.Process.output {
      cmd := "unshare"
      args := cand.flags ++ #["--", probe, "ping"]
      env := cLocaleEnv
    }
  catch
    | .noFileOrDirectory .. => pure none
    | e => throw e
  let some out := out? | return .noUnshare
  if out.exitCode == 0 then pure .ok
  else if let some reason := pingSkipReason? cand.allowSubid out then pure (.skip reason)
  else throw (IO.userError s!"tempdir ns {mode} ping failed exit={out.exitCode}: {fmtProcOut out}")

private def runNsLayer (probe mode : String) (cands : List NsCandidate)
    (requireNs : Bool) : IO Bool := do
  let mut reasons : Array String := #[]
  let mut sawProbe77 := false
  for cand in cands do
    match ← pingNs probe mode cand with
    | .noUnshare =>
      reasons := reasons.push "unshare not found"
      break
    | .skip reason =>
      reasons := reasons.push reason
    | .ok =>
      let nsRoot ← rawMkdtemp
      let mut stopLoop := false
      try
        match String.fromUTF8? nsRoot with
        | none =>
          reasons := reasons.push "sandbox path is not valid UTF-8"
          stopLoop := true
        | some rootStr =>
          let r ← IO.Process.output {
            cmd := "unshare"
            args := cand.flags ++ #["--", probe, mode, rootStr]
            env := cLocaleEnv
          }
          if r.exitCode == 0 then
            if !reasons.isEmpty then
              let skipped := " | ".intercalate reasons.toList
              IO.eprintln s!"tempdir ns {mode} fallback succeeded after: {skipped}"
            return true
          if r.exitCode == 77 then
            sawProbe77 := true
            reasons := reasons.push s!"probe exit 77 ({fmtProcOut r})"
          else
            throw (IO.userError s!"tempdir ns {mode} probe failed exit={r.exitCode}: {fmtProcOut r}")
      finally
        rawRmtree nsRoot
      if stopLoop then break
  let summary := if reasons.isEmpty then "no candidates" else " | ".intercalate reasons.toList
  if requireNs then
    throw (IO.userError s!"tempdir ns {mode} required but skipped: {summary}")
  IO.eprintln s!"tempdir ns {mode} skipped: {summary}"
  pure sawProbe77

private def runNsParent (requireNs : Bool) : IO Unit := do
  let probe := ((← IO.appDir) / "leanswe-tempdir-probe").toString
  let selfPing ← IO.Process.output { cmd := probe, args := #["ping"] }
  assertTrue s!"tempdir probe ping failed exit={selfPing.exitCode}" (selfPing.exitCode == 0)
  let (euid, _, _) ← rawGetCreds
  let mOnly : NsCandidate := ⟨#["-m", "--propagation", "private"], false⟩
  let rmUser : NsCandidate := ⟨#["-rm"], false⟩
  let rmAuto : NsCandidate := ⟨#["-rm", "--map-users=auto", "--map-groups=auto"], true⟩
  let mountCands := if euid == 0 then [mOnly, rmUser] else [rmUser]
  let multiCands ←
    if euid == 0 then
      let hasIds := (← idMapCovers "/proc/self/uid_map" 2) &&
        (← idMapCovers "/proc/self/gid_map" 2)
      pure (if hasIds then [mOnly, rmAuto] else [rmAuto])
    else
      pure [rmAuto]
  if ← runNsLayer probe "mount" mountCands requireNs then
    discard <| runNsLayer probe "multiuid" multiCands requireNs

private def runEnvProbes (sandbox : ByteArray) (seed : UInt64) : IO Unit := do
  let envRoot := join sandbox (b "envroot")
  let envFile := join sandbox (b "envfile")
  let envSym := join sandbox (b "envsym")
  let rawDir := join sandbox ⟨#[0x80, 0xff]⟩
  assertTrue "envprobe.root" ((← mkdir envRoot) matches .ok ())
  assertTrue "envprobe.file" ((← writeFile envFile (b "f")) matches .ok ())
  assertTrue "envprobe.sym" ((← symlink envRoot envSym) matches .ok ())
  assertTrue "envprobe.raw" ((← mkdir rawDir) matches .ok ())
  let probe := ((← IO.appDir) / "leanswe-tempdir-probe").toString
  for h : idx in [:15] do
    let code ← rawExecEnv probe (toString seed) (toString idx) (envCaseEnv sandbox ⟨idx, h.upper⟩)
    if code != 0 then
      throw (IO.userError s!"tempdir env probe idx={idx} exit={code}")

private def genPrefix (r : Rng) : ByteArray × Rng := Id.run do
  let (kind, r0) := r.nextNat 10
  let mut r := r0
  let mut len := 0
  if kind == 0 then
    len := 0
  else if kind == 1 then
    len := 223
  else if kind == 2 then
    len := 224
  else
    let (l, r') := r.nextRange 1 24
    r := r'
    len := l
  let mut out := ByteArray.emptyWithCapacity len
  for _ in [:len] do
    let (ascii, r1) := r.nextBool
    let (v, r2) := if ascii then r1.nextRange 0x21 0x7e else r1.nextRange 0x01 0xff
    r := r2
    let byte := if v == 0x2f then 0x5f else v.toUInt8
    out := out.push byte
  if kind == 3 then
    out := out.push 0x2f
  else if kind == 4 then
    out := out.push 0x00
  return (out, r)

private def populateDir (tag : String) (s0 : State) (r0 : Rng) (dir sibDir : ByteArray) :
    IO (State × Rng) := do
  let (count, r1) := r0.nextRange 0 4
  let mut s := s0
  let mut r := r1
  for i in [:count] do
    let (kind, r') := r.nextNat 4
    r := r'
    let entry := join dir (b s!"e{i}")
    if kind == 0 then
      s ← applyFs tag s (.writeFile entry (b s!"v{i}"))
    else if kind == 1 then
      s ← applyFs tag s (.mkdir entry)
      s ← applyFs tag s (.writeFile (join entry (b "n")) (b "x"))
    else if kind == 2 then
      s ← applyFs tag s (.symlink (b "dangling") entry)
    else
      s ← applyFs tag s (.symlink sibDir entry)
  pure (s, r)

private def runRandom (sandbox : ByteArray) (seed : UInt64) (steps : Nat) (s0 : State) : IO Unit := do
  let sibDir := join sandbox (b "sibling")
  let sibFile := join sibDir (b "keep.txt")
  let sibData := b "untouched-sibling-data"
  let regFile := join sandbox (b "reg")
  let symDir := join sandbox (b "symdir")
  let masks : Array UInt32 := #[0o000, 0o022, 0o027, 0o077]
  let mut s := s0
  let mut r := Rng.seed seed
  let mut live : Array ByteArray := #[]
  for i in [:steps] do
    let (act, r1) := r.nextNat 10
    r := r1
    if act == 0 then
      let (m, r2) := r.choose masks 0o022
      r := r2
      s ← setUmaskState s m
    else if act < 5 && live.size < 24 then
      let (pfx, r2) := genPrefix r
      let (rk, r3) := r2.nextNat 8
      r := r3
      let root := match rk with
        | 0 | 1 | 2 | 3 => sandbox
        | 4 => symDir
        | 5 => join sandbox (b "nope")
        | 6 => regFile
        | _ => sandbox.push 0x2f
      let (s1, out) ← doCreate s!"rand[{i}].mk" s (some root) pfx
      s := s1
      if let .created dir := out then
        let (s2, r4) ← populateDir s!"rand[{i}].pop" s r dir sibDir
        s := s2
        r := r4
        live := live.push dir
    else if act < 8 then
      if live.isEmpty then
        let (s1, _) ← doRemove s!"rand[{i}].rm_miss" s (join sandbox (b "nope"))
        s := s1
      else
        let (idx, r2) := r.nextNat live.size
        r := r2
        let target := live[idx]!
        live := live.eraseIdxIfInBounds idx
        s ← doRemoveOk s!"rand[{i}].rm" s target
    else
      let (pfx, r2) := genPrefix r
      let (mode, r3) := r2.nextNat 3
      r := r3
      let rRef ← IO.mkRef r
      let okTok := s!"ok-{i}"
      let errTok := s!"boom-{i}"
      let (s', out) ← runBracket s!"rand[{i}].w" s (some sandbox) pfx
        (fun sCr dir setAfter => do
          if mode == 1 then
            let (s1, r4) ← populateDir s!"rand[{i}].wt.pop" sCr (← rRef.get) dir sibDir
            rRef.set r4
            setAfter s1
            throw (IO.userError errTok)
          else if mode == 2 then
            let s1 ← doRemoveOk s!"rand[{i}].w.self" sCr dir
            pure (s1, okTok)
          else
            let (s1, r4) ← populateDir s!"rand[{i}].w.pop" sCr (← rRef.get) dir sibDir
            rRef.set r4
            pure (s1, okTok))
        (fun sAfter dir =>
          if mode == 2 then do
            assertAbsent s!"rand[{i}].w.self.gone" dir
            pure (sAfter.world, sAfter.host)
          else
            observeRemoved s!"rand[{i}].w.post" sAfter dir)
      r ← rRef.get
      match out with
      | .err _ => pure ()
      | .bracketOk _ got => assertTrue s!"rand[{i}].w.val" (mode != 1 && got == okTok)
      | .bracketThrew _ got => assertTrue s!"rand[{i}].wt.err" (mode == 1 && got == errTok)
      | _ => throw (IO.userError s!"rand[{i}].w unexpected {fmtOut out}")
      s := s'
    assertFileBytes s!"rand[{i}].sib" sibFile sibData
  for dir in live do
    s ← doRemoveOk "rand.drain" s dir

private def buildRawChain (top : ByteArray) (depth : Nat) : IO Unit := do
  let origCwd ← match ← cwd with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"nofile.cwd failed: {repr e}")
  assertTrue "nofile.mkdir.top" ((← mkdir top) matches .ok ())
  try
    assertTrue "nofile.cd.top" (← rawChdir top)
    for i in [:depth] do
      IO.FS.createDir "d"
      assertTrue s!"nofile.cd[{i}]" (← rawChdir (b "d"))
    IO.FS.writeBinFile "f" (b "x")
  finally
    discard <| rawChdir origCwd

private def runNofileProbes (sandbox : ByteArray) : IO Unit := do
  let probe := ((← IO.appDir) / "leanswe-tempdir-probe").toString
  let cases : List (String × Nat × Nat × String) := [
    ("nf_40_5", 40, 5, "ok"),
    ("nf_20_3", 20, 3, "ok"),
    ("nf_20_2", 20, 2, "emfile")
  ]
  for (label, depth, freeSlots, mode) in cases do
    let target := join sandbox (b label)
    let some targetStr := String.fromUTF8? target
      | throw (IO.userError s!"nofile.{label}: non-UTF-8 sandbox path")
    buildRawChain target depth
    try
      let out ← IO.Process.output {
        cmd := probe
        args := #["nofile", targetStr, toString freeSlots, mode]
        env := cLocaleEnv
      }
      if out.exitCode != 0 then
        throw (IO.userError s!"nofile.{label} failed exit={out.exitCode}: {fmtProcOut out}")
      if mode == "ok" then
        assertAbsent s!"nofile.{label}.gone" target
    finally
      try discard (removeTree target) catch _ => pure ()

private def runTempDir (seed : UInt64) (steps : Nat) : IO Unit := do
  let requireNs ← requireNsFlag
  let origUmask ← rawSetUmask 0o022
  let sandbox ← rawMkdtemp
  try
    let (euid, _, _) ← rawGetCreds
    let s ← runDirected sandbox (euid == 0)
    runRandom sandbox seed steps s
    runEnvProbes sandbox seed
    runNofileProbes sandbox
  finally
    discard <| rawSetUmask origUmask
    rawRmtree sandbox
  runNsParent requireNs

def suite : FuzzSuite := { name := "tempdir", run := runTempDir }

end Fuzz.TempDir
