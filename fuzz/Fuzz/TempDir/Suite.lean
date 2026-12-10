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

@[extern "leanswe_fuzz_fs_set_umask"]
private opaque rawSetUmask (mask : UInt32) : IO UInt32

@[extern "leanswe_fuzz_fs_get_creds"]
private opaque rawGetCreds : IO (UInt32 × UInt32 × Array UInt32)

@[extern "leanswe_fuzz_fs_lstat_meta"]
private opaque rawLstatMeta (path : @& ByteArray) : IO (Option (UInt32 × UInt32 × UInt32))

@[extern "leanswe_fuzz_exec_env"]
private opaque rawExecEnv (exe seed idx : @& String) (envp : @& Array ByteArray) : IO UInt32

private def b (s : String) : ByteArray := s.toUTF8
private def join (dir name : ByteArray) : ByteArray :=
  if dir == b "/" then dir ++ name else dir.push 0x2f ++ name
private def repByte (byte : UInt8) (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n byte)

private def assertTrue (tag : String) (ok : Bool) : IO Unit := do
  if !ok then throw (IO.userError s!"tempdir fuzz failed ({tag})")

private def fmtOut : Outcome → String
  | .created p => s!"created(len={p.size})"
  | .removed => "removed"
  | .bracketOk p => s!"bracketOk(len={p.size})"
  | .bracketThrew p => s!"bracketThrew(len={p.size})"
  | .err e => s!"err({repr e})"

private def fmtFsOut : Io.Fs.Model.Outcome → String
  | .err e => s!"err({repr e})"
  | .bytes bs => s!"bytes(len={bs.size})"
  | .unit => "unit"
  | .entries xs => s!"entries(n={xs.size})"
  | .info i => s!"info({repr i})"

private def seedPath (nodes : Std.HashMap AbsPath Node)
    (owners : Std.HashMap AbsPath (UInt32 × UInt32)) (raw : ByteArray) :
    IO (Std.HashMap AbsPath Node × Std.HashMap AbsPath (UInt32 × UInt32)) := do
  let some ap := Io.Fs.Model.parseCanonical? raw
    | throw (IO.userError "non-canonical seed path")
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
    | .unlink p => returnOutUnit (← unlink p)
    | .rmdir p => returnOutUnit (← rmdir p)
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

private def verifyCreatedMode (tag : String) (s : State) (path : ByteArray) : IO Unit := do
  let some ap := Io.Fs.Model.parseCanonical? path
    | throw (IO.userError s!"{tag}: created path not canonical")
  let some (md, uid, gid) ← rawLstatMeta path
    | throw (IO.userError s!"{tag}: lstat created path failed")
  assertTrue s!"{tag}: group/other mode bits leaked: {md}" ((md &&& 0o077) == 0)
  match Io.Fs.Model.resolvePath s.world s.host ap .nofollow with
  | .found resolved _ _ =>
    assertTrue s!"{tag}: mode got {md}, want {repr (Io.Fs.Model.modeAt? s.world s.host resolved)}"
      (Io.Fs.Model.modeAt? s.world s.host resolved == some md)
    assertTrue s!"{tag}: owner mismatch" (s.host.owners.get? resolved == some (uid, gid))
  | _ => throw (IO.userError s!"{tag}: created path missing in model")

private def doCreate (tag : String) (s : State) (root? : Option ByteArray)
    (dirPrefix : ByteArray) : IO (State × Outcome) := do
  let out : Outcome := match ← createTempDir root? dirPrefix with
    | .ok p => .created p
    | .error e => .err e
  let some s' := step s (.createTempDir root? dirPrefix) out
    | throw (IO.userError s!"{tag}: createTempDir model mismatch out={fmtOut out}")
  assertTrue s!"{tag}: post-create invalid" s'.isValid
  if let .created p := out then
    verifyCreatedMode tag s' p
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
    (post? : Option (World × Io.Fs.Model.HostMeta) := none) : IO (State × Outcome) := do
  let out : Outcome := match ← removeTree path with
    | .ok () => .removed
    | .error e => .err e
  let some s' := step s (.removeTree path) out post?
    | throw (IO.userError s!"{tag}: removeTree model mismatch out={fmtOut out}")
  assertTrue s!"{tag}: post-remove invalid" s'.isValid
  if out == .removed then
    match ← lstat path with
    | .error .notFound => pure ()
    | other => throw (IO.userError s!"{tag}: target survived removeTree: {repr other}")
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

private def assertSiblingIntact (tag : String) (sibFile payload : ByteArray) : IO Unit := do
  match ← readFile sibFile with
  | .ok got => assertTrue s!"{tag}: sibling payload altered" (got == payload)
  | .error e => throw (IO.userError s!"{tag}: sibling missing: {repr e}")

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
    repByte 0x7a 224, b "a/b", b "/", ⟨#[0x61, 0x00, 0x62]⟩, ⟨#[0x00]⟩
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
  assertSiblingIntact "tree.rm.sib" sibFile sibData
  assertSiblingIntact "tree.rm.prefix_sib" treeSib (b "keep")
  s ← doRemoveOk "rm.single_file" s treeSib
  let singleSym := join sandbox (b "single-sym")
  s ← applyFs "single_sym.mk" s (.symlink sibDir singleSym)
  s ← doRemoveOk "single_sym.rm" s singleSym
  assertSiblingIntact "single_sym.sib" sibFile sibData
  let singleDangle := join sandbox (b "single-dangle")
  s ← applyFs "single_dangle.mk" s (.symlink (b "nowhere") singleDangle)
  s ← doRemoveOk "single_dangle.rm" s singleDangle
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
  s ← doRemoveErr "rm.desc_4096" s (join deepLink (b "sub")) .invalidInput
  assertSiblingIntact "rm.desc_4096.leaf" longLeaf (b "safe")
  s ← doRemoveOk "deep.rm" s deepTop
  s ← doRemoveOk "long.rm" s longTgt
  let afterRef ← IO.mkRef (s.world, s.host)
  let dirRef ← IO.mkRef (b "")
  let wRes ← withTempDir (some sandbox) (b "ok-") fun dir => do
    dirRef.set dir
    let some sCr := step s (.createTempDir (some sandbox) (b "ok-")) (.created dir)
      | throw (IO.userError "withTempDir.ok: create mismatch")
    verifyCreatedMode "withTempDir.ok" sCr dir
    let s1 ← applyFs "withTempDir.ok.file" sCr (.writeFile (join dir (b "k")) (b "v"))
    let s2 ← applyFs "withTempDir.ok.sym" s1 (.symlink sibDir (join dir (b "s")))
    afterRef.set (s2.world, s2.host)
    pure 42
  assertTrue "withTempDir.ok ret" (wRes matches .ok 42)
  let wDir ← dirRef.get
  let some sW := step s (.withTempDir (some sandbox) (b "ok-") (← afterRef.get) .returned)
    (.bracketOk wDir)
    | throw (IO.userError "withTempDir.ok: bracket mismatch")
  s := sW
  assertTrue "withTempDir.ok removed" ((← lstat wDir) matches .error .notFound)
  assertSiblingIntact "withTempDir.ok.sib" sibFile sibData
  let mut caughtBoom := false
  try
    discard <| withTempDir (α := Unit) (some sandbox) (b "err-") fun dir => do
      dirRef.set dir
      let some sCr := step s (.createTempDir (some sandbox) (b "err-")) (.created dir)
        | throw (IO.userError "withTempDir.throw: create mismatch")
      let s1 ← applyFs "withTempDir.throw.file" sCr (.writeFile (join dir (b "k")) (b "v"))
      afterRef.set (s1.world, s1.host)
      throw (IO.userError "boom")
  catch e =>
    assertTrue s!"withTempDir.throw msg: {e}" (e.toString == "boom")
    caughtBoom := true
  assertTrue "withTempDir.throw rethrown" caughtBoom
  let tDir ← dirRef.get
  let some sT := step s (.withTempDir (some sandbox) (b "err-") (← afterRef.get) .threw)
    (.bracketThrew tDir)
    | throw (IO.userError "withTempDir.throw: bracket mismatch")
  s := sT
  assertTrue "withTempDir.throw removed" ((← lstat tDir) matches .error .notFound)
  let selfDelRes ← withTempDir (some sandbox) (b "self-") fun dir => do
    dirRef.set dir
    let some sCr := step s (.createTempDir (some sandbox) (b "self-")) (.created dir)
      | throw (IO.userError "withTempDir.self: create mismatch")
    let s1 ← doRemoveOk "withTempDir.self.rm" sCr dir
    afterRef.set (s1.world, s1.host)
    pure 9
  assertTrue "withTempDir.self ret" (selfDelRes matches .ok 9)
  let some sSelf := step s (.withTempDir (some sandbox) (b "self-") (← afterRef.get) .returned)
    (.bracketOk (← dirRef.get))
    | throw (IO.userError "withTempDir.self: bracket mismatch")
  s := sSelf
  let calledRef ← IO.mkRef false
  let failRes ← withTempDir (some regFile) (b "no-") fun _ => do
    calledRef.set true
    pure ()
  assertTrue "withTempDir.fail uncalled" (!(← calledRef.get))
  assertTrue "withTempDir.fail err" (failRes matches .error .notDir)
  let some sFail := step s (.withTempDir (some regFile) (b "no-") (s.world, s.host) .returned)
    (.err .notDir)
    | throw (IO.userError "withTempDir.fail: model mismatch")
  s := sFail
  if !priv then
    let roDir := join sandbox (b "ro")
    s ← applyFs "ro.mk" s (.mkdir roDir)
    s ← applyFs "ro.chmod" s (.chmod roDir 0o500)
    s ← doCreateErr "ro.create" s (some roDir) (b "p-") .permissionDenied
    s ← applyFs "ro.restore" s (.chmod roDir 0o700)
    s ← doRemoveOk "ro.rm" s roDir
    let blk := join sandbox (b "blocked")
    let blkA := join blk (b "a")
    let blkB := join blk (b "b")
    let blkInner := join blkB (b "inner")
    s ← applyFs "blk.mk" s (.mkdir blk)
    s ← applyFs "blk.a" s (.writeFile blkA (b "1"))
    s ← applyFs "blk.b" s (.mkdir blkB)
    s ← applyFs "blk.inner" s (.writeFile blkInner (b "2"))
    s ← applyFs "blk.chmod0" s (.chmod blkB 0o000)
    let obs ← match ← removeTree blk with
      | .error e => pure e
      | .ok () => throw (IO.userError "blk.rm unexpectedly succeeded")
    assertTrue s!"blk.rm err: {repr obs}" (obs == .permissionDenied)
    let (wObs, mObs) ← match ← lstat blkA with
      | .ok _ => pure (s.world, s.host)
      | .error .notFound =>
        let some p := Io.Fs.Model.parseCanonical? blkA | throw (IO.userError "blkA path")
        pure ({ s.world with fs := { nodes := s.world.fs.nodes.erase p } },
          { s.host with owners := s.host.owners.erase p })
      | other => throw (IO.userError s!"blkA lstat: {repr other}")
    let some sBlk := step s (.removeTree blk) (.err obs) (some (wObs, mObs))
      | throw (IO.userError "blk.rm model mismatch")
    s := sBlk
    s ← applyFs "blk.chmod7" s (.chmod blkB 0o700)
    s ← doRemoveOk "blk.rm.clean" s blk
    let lockRes ← withTempDir (some sandbox) (b "lock-") fun dir => do
      dirRef.set dir
      let some sCr := step s (.createTempDir (some sandbox) (b "lock-")) (.created dir)
        | throw (IO.userError "withTempDir.lock: create mismatch")
      let s1 ← applyFs "withTempDir.lock.0" sCr (.chmod dir 0o000)
      afterRef.set (s1.world, s1.host)
      pure 77
    assertTrue "withTempDir.lock ret" (lockRes matches .ok 77)
    let lDir ← dirRef.get
    let some sLock := step s (.withTempDir (some sandbox) (b "lock-") (← afterRef.get) .returned)
      (.bracketOk lDir)
      | throw (IO.userError "withTempDir.lock: bracket mismatch")
    s := sLock
    s ← applyFs "withTempDir.lock.7" s (.chmod lDir 0o700)
    s ← doRemoveOk "withTempDir.lock.rm" s lDir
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

def probeMain (args : List String) : IO Unit := do
  let [_, idxStr] := args | throw (IO.userError s!"expected <seed> <idx>, got {args.length}")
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
      let afterRef ← IO.mkRef (s.world, s.host)
      let dirRef ← IO.mkRef (b "")
      let res ← withTempDir none pfx fun dir => do
        dirRef.set dir
        let some sCr := step s (.createTempDir none pfx) (.created dir)
          | throw (IO.userError "probe[14]: create mismatch")
        let s1 ← applyFs "probe[14].f" sCr (.writeFile (join dir (b "x")) (b "1"))
        afterRef.set (s1.world, s1.host)
        pure 5
      assertTrue "probe[14]: ret" (res matches .ok 5)
      let dir ← dirRef.get
      assertTrue "probe[14]: bracket"
        (step s (.withTempDir none pfx (← afterRef.get) .returned) (.bracketOk dir)).isSome
      assertTrue "probe[14]: removed" ((← lstat dir) matches .error .notFound)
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
  finally
    if let some p := created? then
      try discard (removeTree p) catch _ => pure ()
    discard <| rawSetUmask origUmask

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
      let afterRef ← IO.mkRef (s.world, s.host)
      let dirRef ← IO.mkRef (b "")
      let rRef ← IO.mkRef r
      if mode == 1 then
        let mut threw := false
        let res? : Option (Except FsError Unit) ← try
          some <$> withTempDir (α := Unit) (some sandbox) pfx fun dir => do
            dirRef.set dir
            let some sCr := step s (.createTempDir (some sandbox) pfx) (.created dir)
              | throw (IO.userError s!"rand[{i}].wt: create mismatch")
            let (s1, r4) ← populateDir s!"rand[{i}].wt.pop" sCr (← rRef.get) dir sibDir
            rRef.set r4
            afterRef.set (s1.world, s1.host)
            throw (IO.userError "rand-boom")
        catch e =>
          assertTrue s!"rand[{i}].wt.err" (e.toString == "rand-boom")
          threw := true
          pure none
        r ← rRef.get
        let gotDir ← dirRef.get
        let out : Outcome := match res? with
          | some (.error e) => .err e
          | _ => .bracketThrew gotDir
        assertTrue s!"rand[{i}].wt.threw" (threw || (out matches .err _))
        let some s' := step s (.withTempDir (some sandbox) pfx (← afterRef.get) .threw) out
          | throw (IO.userError s!"rand[{i}].wt.model")
        s := s'
      else
        let res ← withTempDir (some sandbox) pfx fun dir => do
          dirRef.set dir
          let some sCr := step s (.createTempDir (some sandbox) pfx) (.created dir)
            | throw (IO.userError s!"rand[{i}].w: create mismatch")
          let s1 ←
            if mode == 2 then doRemoveOk s!"rand[{i}].w.self" sCr dir
            else
              let (sp, r4) ← populateDir s!"rand[{i}].w.pop" sCr (← rRef.get) dir sibDir
              rRef.set r4
              pure sp
          afterRef.set (s1.world, s1.host)
          pure ()
        r ← rRef.get
        let gotDir ← dirRef.get
        let out : Outcome := match res with
          | .ok () => .bracketOk gotDir
          | .error e => .err e
        let some s' := step s (.withTempDir (some sandbox) pfx (← afterRef.get) .returned) out
          | throw (IO.userError s!"rand[{i}].w.model")
        s := s'
    assertSiblingIntact s!"rand[{i}].sib" sibFile sibData
  for dir in live do
    s ← doRemoveOk "rand.drain" s dir

private def runTempDir (seed : UInt64) (steps : Nat) : IO Unit := do
  let origUmask ← rawSetUmask 0o022
  let sandbox ← rawMkdtemp
  try
    let (euid, _, _) ← rawGetCreds
    let s ← runDirected sandbox (euid == 0)
    runRandom sandbox seed steps s
    runEnvProbes sandbox seed
  finally
    discard <| rawSetUmask origUmask
    rawRmtree sandbox

def suite : FuzzSuite := { name := "tempdir", run := runTempDir }

end Fuzz.TempDir
