import Fuzz.Common.Rng
import Fuzz.Common.Suite
import LeanSwe.Io.Fs.Interface
import LeanSweProofs.Io.Fs.Model

namespace Fuzz.Fs

open Fuzz.Common LeanSwe.Io.Fs LeanSweProofs LeanSweProofs.World LeanSweProofs.Io.Fs.Model

@[extern "leanswe_fuzz_fs_mkdtemp"]
private opaque rawMkdtemp : IO ByteArray

@[extern "leanswe_fuzz_fs_rmtree"]
private opaque rawRmtree (path : @& ByteArray) : IO Unit

@[extern "leanswe_fuzz_fs_symlink"]
private opaque rawSymlink (target link : @& ByteArray) : IO Bool

@[extern "leanswe_fuzz_fs_mkfifo"]
private opaque rawMkfifo (path : @& ByteArray) (mode : UInt32) : IO Bool

@[extern "leanswe_fuzz_fs_chmod"]
private opaque rawChmod (path : @& ByteArray) (mode : UInt32) : IO Bool

@[extern "leanswe_fuzz_fs_chdir"]
private opaque rawChdir (path : @& ByteArray) : IO Bool

@[extern "leanswe_fuzz_fs_set_umask"]
private opaque rawSetUmask (mask : UInt32) : IO UInt32

@[extern "leanswe_fuzz_fs_geteuid"]
private opaque rawGeteuid : IO UInt32

@[extern "leanswe_fuzz_fs_stat_meta"]
private opaque rawStatMeta (path : @& ByteArray) : IO (Option (UInt32 × Bool))

@[extern "leanswe_fuzz_fs_lstat_meta"]
private opaque rawLstatMeta (path : @& ByteArray) : IO (Option (UInt32 × Bool))

@[extern "leanswe_fuzz_fs_open_fifo"]
private opaque rawOpenFifo (path : @& ByteArray) (rdwr : Bool) : IO UInt32

@[extern "leanswe_fuzz_fs_read_eof_close"]
private opaque rawReadEofClose (fd : UInt32) : IO Bool

@[extern "leanswe_fuzz_fs_close_fd"]
private opaque rawCloseFd (fd : UInt32) : IO Unit

private abbrev Env := World × HostMeta

private def b (s : String) : ByteArray := s.toUTF8
private def join (dir name : ByteArray) : ByteArray := dir.push 0x2f ++ name
private def repByte (byte : UInt8) (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n byte)

private def assertTrue (tag : String) (ok : Bool) : IO Unit := do
  if !ok then throw (IO.userError s!"fs fuzz failed ({tag})")

private def ap (segs : List String) : AbsPath := ⟨segs.map b⟩

private def checkValid (tag : String) (env : Env) : IO Unit := do
  assertTrue s!"{tag}: world invalid" env.1.isValid
  assertTrue s!"{tag}: meta invalid" (env.2.isValid env.1)

private def runOp (op : Op) : IO (Outcome × Option UInt32) := do
  match op with
  | .cwd =>
    match ← cwd with
    | .error e => pure (.err e, none)
    | .ok bs => pure (.bytes bs, none)
  | .readFile p =>
    match ← readFile p with
    | .error e => pure (.err e, none)
    | .ok bs => pure (.bytes bs, none)
  | .writeFile p data =>
    match ← writeFile p data with
    | .error e => pure (.err e, none)
    | .ok () =>
      let obs? := (← rawStatMeta p).map Prod.fst
      pure (.unit, obs?)
  | .mkdir p =>
    match ← mkdir p with
    | .error e => pure (.err e, none)
    | .ok () => pure (.unit, none)
  | .unlink p =>
    match ← unlink p with
    | .error e => pure (.err e, none)
    | .ok () => pure (.unit, none)
  | .rmdir p =>
    match ← rmdir p with
    | .error e => pure (.err e, none)
    | .ok () => pure (.unit, none)
  | .rename s d =>
    match ← rename s d with
    | .error e => pure (.err e, none)
    | .ok () => pure (.unit, none)
  | .listDir p =>
    match ← listDir p with
    | .error e => pure (.err e, none)
    | .ok xs => pure (.entries xs, none)
  | .stat p =>
    match ← stat p with
    | .error e => pure (.err e, none)
    | .ok info => pure (.info info, none)
  | .lstat p =>
    match ← lstat p with
    | .error e => pure (.err e, none)
    | .ok info => pure (.info info, none)

private def fmtOut : Outcome → String
  | .err e => s!"err({repr e})"
  | .bytes bs => s!"bytes(len={bs.size})"
  | .unit => "unit"
  | .entries xs => s!"entries(n={xs.size})"
  | .info i => s!"info({repr i})"

private def execStep (tag : String) (env : Env) (op : Op) : IO (Env × Outcome) := do
  let (out, obs?) ← runOp op
  match step env.1 env.2 op out obs? with
  | none =>
    throw (IO.userError s!"fs model mismatch ({tag}): out={fmtOut out} obs={repr obs?}")
  | some env' =>
    checkValid tag env'
    pure (env', out)

private def execExpect (tag : String) (env : Env) (op : Op) (want : Outcome) : IO Env := do
  let (env', out) ← execStep tag env op
  assertTrue s!"{tag}: expected {fmtOut want}, got {fmtOut out}" (out == want)
  pure env'

private def execExpectAny (tag : String) (env : Env) (op : Op) (wants : List Outcome) : IO Env := do
  let (env', out) ← execStep tag env op
  assertTrue s!"{tag}: unexpected {fmtOut out}" (wants.contains out)
  pure env'

private def initEnv (sandbox : ByteArray) (umask : UInt32) (priv : Bool) : IO Env := do
  let some sbPath := parseCanonical? sandbox
    | throw (IO.userError "sandbox path not canonical")
  let mut nodes : Std.HashMap AbsPath Node := {}
  let mut foreign : Std.HashSet AbsPath := {}
  let mut curSegs : List ByteArray := []
  let some (rm, rf) ← rawLstatMeta (b "/") | throw (IO.userError "cannot lstat /")
  nodes := nodes.insert .root (.dir rm)
  if rf then foreign := foreign.insert .root
  for seg in sbPath.segments do
    curSegs := curSegs ++ [seg]
    let p : AbsPath := ⟨curSegs⟩
    let some (pm, pf) ← rawLstatMeta (renderAbsPath p)
      | throw (IO.userError "cannot lstat ancestor")
    nodes := nodes.insert p (.dir pm)
    if pf then foreign := foreign.insert p
  let ok ← rawChdir sandbox
  assertTrue "init chdir" ok
  let w : World := { fs := { nodes }, procs := ProcsState.single 0 { cwd := sbPath } }
  let m : HostMeta := { umask, privileged := priv, foreign, cwdAlive := true }
  checkValid "init" (w, m)
  pure (w, m)

private def setupSymlink (tag : String) (env : Env) (target link : ByteArray) : IO Env := do
  let some lp := parseCanonical? link | throw (IO.userError s!"{tag}: bad link path")
  let ok ← rawSymlink target link
  assertTrue s!"{tag}: symlink syscall" ok
  let nodes' := env.1.fs.nodes.insert lp (.symlink target)
  let w' := { env.1 with fs := { env.1.fs with nodes := nodes' } }
  let m' := { env.2 with foreign := env.2.foreign.erase lp }
  checkValid tag (w', m')
  pure (w', m')

private def setupFifo (tag : String) (env : Env) (path : ByteArray) (mode : UInt32) : IO Env := do
  let some fp := parseCanonical? path | throw (IO.userError s!"{tag}: bad fifo path")
  let ok ← rawMkfifo path mode
  assertTrue s!"{tag}: mkfifo syscall" ok
  let some (actual, _) ← rawLstatMeta path | throw (IO.userError s!"{tag}: lstat fifo")
  let m' := { env.2 with
    others := env.2.others.insert fp actual
    foreign := env.2.foreign.erase fp }
  checkValid tag (env.1, m')
  pure (env.1, m')

private def setupChmod (tag : String) (env : Env) (path : ByteArray) (mode : UInt32)
    (exact : Bool := true) : IO (Env × UInt32) := do
  let some p := parseCanonical? path | throw (IO.userError s!"{tag}: bad chmod path")
  let ok ← rawChmod path mode
  assertTrue s!"{tag}: chmod syscall" ok
  let some (actual, _) ← rawLstatMeta path | throw (IO.userError s!"{tag}: lstat after chmod")
  if exact then assertTrue s!"{tag}: chmod got {actual} want {mode}" (actual == mode)
  let nodes' := match env.1.fs.nodes.get? p with
    | some (.file data _) => env.1.fs.nodes.insert p (.file data actual)
    | some (.dir _) => env.1.fs.nodes.insert p (.dir actual)
    | _ => env.1.fs.nodes
  let others' := if env.2.others.contains p then env.2.others.insert p actual else env.2.others
  let env' := (
    { env.1 with fs := { env.1.fs with nodes := nodes' } },
    { env.2 with others := others' })
  checkValid tag env'
  pure (env', actual)

private def setupChdir (tag : String) (env : Env) (path : ByteArray) : IO Env := do
  let some p := parseCanonical? path | throw (IO.userError s!"{tag}: bad chdir path")
  let ok ← rawChdir path
  assertTrue s!"{tag}: chdir syscall" ok
  let some proc := env.1.procs.selfProc? | throw (IO.userError s!"{tag}: missing self proc")
  let table' := env.1.procs.table.insert env.1.procs.self { proc with cwd := p }
  let env' := ({ env.1 with procs := { env.1.procs with table := table' } },
    { env.2 with cwdAlive := true })
  checkValid tag env'
  pure env'

private def setupUmask (env : Env) (mask : UInt32) : IO Env := do
  discard <| rawSetUmask mask
  let env' := (env.1, { env.2 with umask := mask })
  checkValid "setUmask" env'
  pure env'

private def checkModelRules : IO Unit := do
  let mkBase (nodes : List (AbsPath × Node)) (foreign mounts : List AbsPath)
      (priv : Bool := false) (cwdPath : AbsPath := .root) : Env :=
    let nm := nodes.foldl (init := ({} : Std.HashMap AbsPath Node).insert .root (.dir 0o755))
      fun acc (p, n) => acc.insert p n
    let fm := foreign.foldl (init := ({} : Std.HashSet AbsPath).insert .root) (·.insert ·)
    let mm := mounts.foldl (init := ({} : Std.HashSet AbsPath).insert .root) (·.insert ·)
    ({ fs := { nodes := nm }, procs := ProcsState.single 0 { cwd := cwdPath } },
     { privileged := priv, foreign := fm, mounts := mm })
  let (w1, m1) := mkBase [(ap ["m"], .dir 0o755), (ap ["m", "a"], .file (b "x") 0o644),
    (ap ["d"], .dir 0o750)] [ap ["d"]] [ap ["m"]]
  checkValid "model.xdev" (w1, m1)
  assertTrue "model.xdev.err"
    (step w1 m1 (.rename (b "/m/a") (b "/d/b")) (.err .crossDevice)).isSome
  assertTrue "model.xdev.flush"
    (step w1 m1 (.rename (b "/m/a") (b "/d/b")) (.err .permissionDenied)).isSome
  assertTrue "model.xdev.no_ok" (step w1 m1 (.rename (b "/m/a") (b "/d/b")) .unit).isNone
  assertTrue "model.busy.rmdir" (step w1 m1 (.rmdir (b "/m")) (.err .busy)).isSome
  assertTrue "model.busy.rename_src" (step w1 m1 (.rename (b "/m") (b "/n")) (.err .busy)).isSome
  let (w2, m2) := mkBase [(ap ["d"], .dir 0o750), (ap ["d", "f"], .file (b "") 0o644)] [ap ["d"]] []
  assertTrue "model.self_rename.ok" (step w2 m2 (.rename (b "/d/f") (b "/d/f")) .unit).isSome
  assertTrue "model.self_rename.perm"
    (step w2 m2 (.rename (b "/d/f") (b "/d/f")) (.err .permissionDenied)).isSome
  let (w3, m3) := mkBase [(ap ["a"], .dir 0o755), (ap ["b"], .dir 0o755),
    (ap ["a", "mp"], .dir 0o555)] [] [ap ["a", "mp"]]
  assertTrue "model.mp.unpriv.busy"
    (step w3 m3 (.rename (b "/a/mp") (b "/b/mp")) (.err .busy)).isSome
  assertTrue "model.mp.unpriv.perm"
    (step w3 m3 (.rename (b "/a/mp") (b "/b/mp")) (.err .permissionDenied)).isSome
  let m3p := { m3 with privileged := true }
  assertTrue "model.mp.priv.busy"
    (step w3 m3p (.rename (b "/a/mp") (b "/b/mp")) (.err .busy)).isSome
  assertTrue "model.mp.priv.noperm"
    (step w3 m3p (.rename (b "/a/mp") (b "/b/mp")) (.err .permissionDenied)).isNone
  let (w4, m4) := mkBase [(ap ["sp"], .dir 0o752)] [ap ["sp"]] []
  assertTrue "model.split_bit.deny"
    (step w4 m4 (.mkdir (b "/sp/x")) (.err .permissionDenied)).isSome
  assertTrue "model.split_bit.no_ok" (step w4 m4 (.mkdir (b "/sp/x")) .unit).isNone
  let (w5, m5) := mkBase [(ap ["st"], .dir 0o1777), (ap ["st", "ff"], .file (b "") 0o666),
    (ap ["st", "of"], .file (b "") 0o644), (ap ["st", "sl"], .symlink (b "of")),
    (ap ["st", "ml"], .symlink (b "of"))]
    [ap ["st"], ap ["st", "ff"], ap ["st", "sl"]] [ap ["st", "ml"]]
  checkValid "model.symlink_mount" (w5, m5)
  assertTrue "model.sticky.unlink_foreign"
    (step w5 m5 (.unlink (b "/st/ff")) (.err .permissionDenied)).isSome
  assertTrue "model.sticky.unlink_foreign_no_ok" (step w5 m5 (.unlink (b "/st/ff")) .unit).isNone
  assertTrue "model.sticky.unlink_owned" (step w5 m5 (.unlink (b "/st/of")) .unit).isSome
  assertTrue "model.sticky.unlink_mount_busy"
    (step w5 m5 (.unlink (b "/st/ml")) (.err .busy)).isSome
  assertTrue "model.sticky.unlink_mount_perm"
    (step w5 m5 (.unlink (b "/st/ml")) (.err .permissionDenied)).isSome
  let m5p := { m5 with privileged := true }
  assertTrue "model.prot_open.priv.ok" (step w5 m5p (.writeFile (b "/st/ff") (b "a")) .unit).isSome
  assertTrue "model.prot_open.priv.deny"
    (step w5 m5p (.writeFile (b "/st/ff") (b "a")) (.err .permissionDenied)).isSome
  let (w5o, m5o) := mkBase [(ap ["st"], .dir 0o1777), (ap ["st", "of"], .file (b "hi") 0o644),
    (ap ["st", "sl"], .symlink (b "of"))] [ap ["st", "sl"]] [] true
  assertTrue "model.prot_sym.owned_par.ok"
    (step w5o m5o (.readFile (b "/st/sl")) (.bytes (b "hi"))).isSome
  assertTrue "model.prot_sym.owned_par.deny"
    (step w5o m5o (.readFile (b "/st/sl")) (.err .permissionDenied)).isSome
  let seg200 := repByte 0x61 200
  let mut longNodes : Std.HashMap AbsPath Node :=
    ({} : Std.HashMap AbsPath Node).insert .root (.dir 0o711)
  let mut segs : List ByteArray := []
  for _ in [:21] do
    segs := segs ++ [seg200]
    longNodes := longNodes.insert ⟨segs⟩ (.dir 0o755)
  let longCwd : AbsPath := ⟨segs⟩
  let w6 : World := {
    fs := { nodes := longNodes }
    procs := ProcsState.single 0 { cwd := longCwd } }
  let m6 : HostMeta := { foreign := ({} : Std.HashSet AbsPath).insert .root }
  checkValid "model.long_cwd" (w6, m6)
  assertTrue "model.long_cwd.ok" (step w6 m6 .cwd (.bytes (renderAbsPath longCwd))).isSome
  assertTrue "model.long_cwd.inv" (step w6 m6 .cwd (.err .invalidInput)).isSome
  assertTrue "model.long_cwd.perm" (step w6 m6 .cwd (.err .permissionDenied)).isSome
  assertTrue "model.long_cwd.enoent" (step w6 m6 .cwd (.err .notFound)).isSome
  assertTrue "model.wmode.suid"
    (writeFileModeOk false 0o4644 0o0644 && !writeFileModeOk false 0o4644 0o4644)
  assertTrue "model.wmode.sgid_x"
    (writeFileModeOk false 0o2654 0o0654 && !writeFileModeOk false 0o2654 0o2654)
  assertTrue "model.wmode.sgid_nx"
    (writeFileModeOk false 0o2644 0o2644 && writeFileModeOk false 0o2644 0o0644)
  assertTrue "model.wmode.sticky"
    (writeFileModeOk false 0o1644 0o1644 && !writeFileModeOk false 0o1644 0o0644)
  assertTrue "model.wmode.priv"
    (writeFileModeOk true 0o6755 0o6755 && writeFileModeOk true 0o6755 0o0755)

private def mkLong4096 : ByteArray := Id.run do
  let seg := repByte 0x61 255
  let mut out := ByteArray.empty
  for _ in [:16] do
    out := out.push 0x2f ++ seg
  return out

private def runInvalidPaths (sandbox : ByteArray) (env0 : Env) : IO Env := do
  let mut env := env0
  env ← execExpect "dir.cwd0" env .cwd (.bytes sandbox)
  let badPaths : Array ByteArray := #[
    b "", b "a", b "a/b", b "/a/", b "//", b "/a//b", b "/.", b "/..",
    b "/a/./b", b "/a/../b", ⟨#[0x2f, 0]⟩, ⟨#[0x2f, 0x61, 0, 0x62]⟩,
    (b "/").append (repByte 0x78 256), mkLong4096
  ]
  for bp in badPaths do
    env ← execExpect "bad.read" env (.readFile bp) (.err .invalidInput)
    env ← execExpect "bad.write" env (.writeFile bp (b "x")) (.err .invalidInput)
    env ← execExpect "bad.mkdir" env (.mkdir bp) (.err .invalidInput)
    env ← execExpect "bad.unlink" env (.unlink bp) (.err .invalidInput)
    env ← execExpect "bad.rmdir" env (.rmdir bp) (.err .invalidInput)
    env ← execExpect "bad.rename.s" env (.rename bp (join sandbox (b "z"))) (.err .invalidInput)
    env ← execExpect "bad.rename.d" env (.rename (join sandbox (b "z")) bp) (.err .invalidInput)
    env ← execExpect "bad.list" env (.listDir bp) (.err .invalidInput)
    env ← execExpect "bad.stat" env (.stat bp) (.err .invalidInput)
    env ← execExpect "bad.lstat" env (.lstat bp) (.err .invalidInput)
  env ← execExpect "root.mkdir" env (.mkdir (b "/")) (.err .invalidInput)
  env ← execExpect "root.unlink" env (.unlink (b "/")) (.err .invalidInput)
  env ← execExpect "root.rmdir" env (.rmdir (b "/")) (.err .invalidInput)
  env ← execExpect "root.ren.s" env (.rename (b "/") (join sandbox (b "z"))) (.err .invalidInput)
  execExpect "root.ren.d" env (.rename (join sandbox (b "z")) (b "/")) (.err .invalidInput)

private def runCoreOps (sandbox : ByteArray) (env0 : Env) : IO Env := do
  let mut env := env0
  let p255 := join sandbox (repByte 0x6b 255)
  let pDots := join sandbox (b "...")
  let pRaw := join sandbox ⟨#[0x80, 0xfe, 0x01, 0xff]⟩
  let bigData := ByteArray.mk (Array.ofFn fun (i : Fin 20000) => (i.val % 256).toUInt8)
  env ← execExpect "edge.255.w" env (.writeFile p255 bigData) .unit
  env ← execExpect "edge.255.r" env (.readFile p255) (.bytes bigData)
  env ← execExpect "edge.255.s" env (.stat p255) (.info (.file 20000 0o644))
  env ← execExpect "edge.255.ls" env (.lstat p255) (.info (.file 20000 0o644))
  env ← execExpect "edge.dots.w" env (.writeFile pDots ByteArray.empty) .unit
  env ← execExpect "edge.dots.r" env (.readFile pDots) (.bytes ByteArray.empty)
  env ← execExpect "edge.raw.w" env (.writeFile pRaw ⟨#[0, 1, 255]⟩) .unit
  env ← execExpect "edge.raw.r" env (.readFile pRaw) (.bytes ⟨#[0, 1, 255]⟩)
  let (env1, _) ← execStep "edge.list" env (.listDir sandbox)
  env := env1
  env ← execExpect "edge.255.u" env (.unlink p255) .unit
  env ← execExpect "edge.dots.u" env (.unlink pDots) .unit
  env ← execExpect "edge.raw.u" env (.unlink pRaw) .unit
  let d1 := join sandbox (b "d1")
  let d2 := join sandbox (b "d2")
  let sub := join d1 (b "sub")
  let f1 := join d1 (b "f1")
  let f2 := join d2 (b "f2")
  env ← execExpect "op.mkdir1" env (.mkdir d1) .unit
  env ← execExpect "op.mkdir.dup" env (.mkdir d1) (.err .alreadyExists)
  env ← execExpect "op.mkdir2" env (.mkdir d2) .unit
  env ← execExpect "op.mkdir.sub" env (.mkdir sub) .unit
  env ← execExpect "op.wf1" env (.writeFile f1 (b "hello")) .unit
  env ← execExpect "op.rdir" env (.readFile d1) (.err .isDir)
  env ← execExpect "op.wdir" env (.writeFile d1 (b "x")) (.err .isDir)
  env ← execExpect "op.ldfile" env (.listDir f1) (.err .notDir)
  env ← execExpect "op.udir" env (.unlink d1) (.err .isDir)
  env ← execExpect "op.rmfile" env (.rmdir f1) (.err .notDir)
  env ← execExpect "op.rmnonempty" env (.rmdir d1) (.err .notEmpty)
  env ← execExpect "op.ren.self" env (.rename f1 f1) .unit
  env ← execExpect "op.ren.d_over_f" env (.rename d2 f1) (.err .notDir)
  env ← execExpect "op.ren.f_over_d" env (.rename f1 d2) (.err .isDir)
  env ← execExpect "op.ren.d_over_ne" env (.rename d2 d1) (.err .notEmpty)
  env ← execExpect "op.ren.anc" env (.rename d1 (join sub (b "x"))) (.err .invalidInput)
  env ← execExpect "op.ren.desc" env (.rename sub d1) (.err .notEmpty)
  env ← execExpect "op.ren.f" env (.rename f1 f2) .unit
  execExpect "op.rf2" env (.readFile f2) (.bytes (b "hello"))

private def runSymlinks (sandbox : ByteArray) (env0 : Env) : IO Env := do
  let mut env := env0
  let sDir := join sandbox (b "sym")
  env ← execExpect "sym.mkdir" env (.mkdir sDir) .unit
  let sFile := join sDir (b "target")
  let sSub := join sDir (b "sub")
  env ← execExpect "sym.wf" env (.writeFile sFile (b "symdata")) .unit
  env ← execExpect "sym.sub" env (.mkdir sSub) .unit
  let lRel := join sDir (b "l_rel")
  let lAbs := join sDir (b "l_abs")
  let lRoot := join sDir (b "l_root")
  let lTrailF := join sDir (b "l_tf")
  let lTrailD := join sDir (b "l_td")
  let lTrailM := join sDir (b "l_tm")
  let lMidM := join sDir (b "l_mm")
  let lDang := join sDir (b "l_dang")
  let lLong := join sDir (b "l_long")
  let lSelf := join sDir (b "l_self")
  let lTrailLoop := join sDir (b "l_tloop")
  env ← setupSymlink "sym.rel" env (b "./sub/../target") lRel
  env ← setupSymlink "sym.abs" env sFile lAbs
  env ← setupSymlink "sym.root" env (b "/") lRoot
  env ← setupSymlink "sym.tf" env (b "target/") lTrailF
  env ← setupSymlink "sym.td" env (b "sub/") lTrailD
  env ← setupSymlink "sym.tm" env (b "missing/") lTrailM
  env ← setupSymlink "sym.mm" env (b "missing/x/") lMidM
  env ← setupSymlink "sym.dang" env (b "created_via_link") lDang
  env ← setupSymlink "sym.long" env (repByte 0x7a 256) lLong
  env ← setupSymlink "sym.self" env (b "l_self") lSelf
  env ← setupSymlink "sym.tloop" env (b "l_self/") lTrailLoop
  env ← execExpect "sym.rel.r" env (.readFile lRel) (.bytes (b "symdata"))
  env ← execExpect "sym.abs.r" env (.readFile lAbs) (.bytes (b "symdata"))
  let (env2, _) ← execStep "sym.root.s" env (.stat lRoot)
  env := env2
  env ← execExpect "sym.root.ls" env (.lstat lRoot) (.info (.symlink 1))
  env ← execExpect "sym.root.r" env (.readFile lRoot) (.err .isDir)
  env ← execExpect "sym.root.w" env (.writeFile lRoot (b "x")) (.err .isDir)
  env ← execExpect "sym.tf.r" env (.readFile lTrailF) (.err .notDir)
  env ← execExpect "sym.tf.s" env (.stat lTrailF) (.err .notDir)
  env ← execExpect "sym.tf.ls" env (.lstat lTrailF) (.info (.symlink 7))
  env ← execExpect "sym.tf.ld" env (.listDir lTrailF) (.err .notDir)
  env ← execExpectAny "sym.tf.w" env (.writeFile lTrailF (b "x")) [.err .isDir, .err .notDir]
  env ← execExpect "sym.td.s" env (.stat lTrailD) (.info (.dir 0o755))
  env ← execExpect "sym.td.ld" env (.listDir lTrailD) (.entries #[])
  env ← execExpect "sym.td.r" env (.readFile lTrailD) (.err .isDir)
  env ← execExpect "sym.td.w" env (.writeFile lTrailD (b "x")) (.err .isDir)
  env ← execExpect "sym.tm.s" env (.stat lTrailM) (.err .notFound)
  env ← execExpect "sym.tm.r" env (.readFile lTrailM) (.err .notFound)
  env ← execExpect "sym.tm.w" env (.writeFile lTrailM (b "x")) (.err .isDir)
  env ← execExpect "sym.mm.w" env (.writeFile lMidM (b "x")) (.err .notFound)
  env ← execExpect "sym.dang.r" env (.readFile lDang) (.err .notFound)
  env ← execExpect "sym.dang.s" env (.stat lDang) (.err .notFound)
  env ← execExpect "sym.dang.ls" env (.lstat lDang) (.info (.symlink 16))
  env ← execExpect "sym.dang.w" env (.writeFile lDang (b "born")) .unit
  env ← execExpect "sym.dang.r2" env
    (.readFile (join sDir (b "created_via_link"))) (.bytes (b "born"))
  env ← execExpect "sym.long.s" env (.stat lLong) (.err .invalidInput)
  env ← execExpect "sym.self.s" env (.stat lSelf) (.err .symlinkLoop)
  env ← execExpectAny "sym.tloop.w" env (.writeFile lTrailLoop (b "x"))
    [.err .symlinkLoop, .err .isDir]
  let cDir := join sandbox (b "chain")
  env ← execExpect "chain.mkdir" env (.mkdir cDir) .unit
  env ← execExpect "chain.base" env (.writeFile (join cDir (b "h0")) (b "ok40")) .unit
  for i in [1 : 42] do
    env ← setupSymlink s!"chain.h{i}" env (b s!"h{i - 1}") (join cDir (b s!"h{i}"))
  env ← execExpect "chain.40.r" env (.readFile (join cDir (b "h40"))) (.bytes (b "ok40"))
  env ← execExpect "chain.40.s" env (.stat (join cDir (b "h40"))) (.info (.file 4 0o644))
  env ← execExpect "chain.40.w" env (.writeFile (join cDir (b "h40")) (b "mut40")) .unit
  env ← execExpect "chain.41.r" env (.readFile (join cDir (b "h41"))) (.err .symlinkLoop)
  env ← execExpect "chain.41.s" env (.stat (join cDir (b "h41"))) (.err .symlinkLoop)
  execExpect "chain.41.ls" env (.lstat (join cDir (b "h41"))) (.info (.symlink 3))

private def runPerms (sandbox : ByteArray) (env0 : Env) : IO Env := do
  let mut env := env0
  let pDir := join sandbox (b "perm")
  env ← execExpect "perm.mkdir" env (.mkdir pDir) .unit
  let pf := join pDir (b "f")
  env ← execExpect "perm.wf" env (.writeFile pf (b "secret")) .unit
  (env, _) ← setupChmod "perm.f000" env pf 0o000
  env ← execExpect "perm.f000.r" env (.readFile pf) (.err .permissionDenied)
  env ← execExpect "perm.f000.w" env (.writeFile pf (b "z")) (.err .permissionDenied)
  env ← execExpect "perm.f000.s" env (.stat pf) (.info (.file 6 0o000))
  (env, _) ← setupChmod "perm.f444" env pf 0o444
  env ← execExpect "perm.f444.r" env (.readFile pf) (.bytes (b "secret"))
  env ← execExpect "perm.f444.w" env (.writeFile pf (b "z")) (.err .permissionDenied)
  (env, _) ← setupChmod "perm.f222" env pf 0o222
  env ← execExpect "perm.f222.r" env (.readFile pf) (.err .permissionDenied)
  env ← execExpect "perm.f222.w" env (.writeFile pf (b "new")) .unit
  let roDir := join pDir (b "ro")
  let roChild := join roDir (b "c")
  let roOther := join pDir (b "other")
  env ← execExpect "perm.ro.mk" env (.mkdir roDir) .unit
  env ← execExpect "perm.oth.mk" env (.mkdir roOther) .unit
  env ← execExpect "perm.ro.wc" env (.writeFile roChild (b "hi")) .unit
  (env, _) ← setupChmod "perm.ro.555" env roDir 0o555
  env ← execExpect "perm.ro.mknew" env (.mkdir (join roDir (b "n"))) (.err .permissionDenied)
  env ← execExpect "perm.ro.mkdup" env (.mkdir roChild) (.err .alreadyExists)
  env ← execExpect "perm.ro.un" env (.unlink roChild) (.err .permissionDenied)
  env ← execExpect "perm.ro.wnew" env (.writeFile (join roDir (b "n")) (b "x"))
    (.err .permissionDenied)
  env ← execExpect "perm.ro.wex" env (.writeFile roChild (b "ok")) .unit
  env ← execExpect "perm.ro.ren_cross" env (.rename roDir (join roOther (b "moved")))
    (.err .permissionDenied)
  (env, _) ← setupChmod "perm.ro.111" env roDir 0o111
  env ← execExpect "perm.111.ld" env (.listDir roDir) (.err .permissionDenied)
  env ← execExpect "perm.111.rdir" env (.readFile roDir) (.err .permissionDenied)
  env ← execExpect "perm.111.rc" env (.readFile roChild) (.bytes (b "ok"))
  (env, _) ← setupChmod "perm.ro.444" env roDir 0o444
  env ← execExpect "perm.444.ld" env (.listDir roDir) (.entries #[b "c"])
  env ← execExpect "perm.444.rc" env (.readFile roChild) (.err .permissionDenied)
  (env, _) ← setupChmod "perm.ro.000" env roDir 0o000
  env ← execExpect "perm.000.ld" env (.listDir roDir) (.err .permissionDenied)
  env ← execExpect "perm.000.s" env (.stat roChild) (.err .permissionDenied)
  (env, _) ← setupChmod "perm.ro.755" env roDir 0o755
  let fSuid := join pDir (b "suid")
  let fSgidX := join pDir (b "sgidx")
  let fSgidN := join pDir (b "sgidn")
  env ← execExpect "perm.suid.w" env (.writeFile fSuid (b "a")) .unit
  env ← execExpect "perm.sgidx.w" env (.writeFile fSgidX (b "a")) .unit
  env ← execExpect "perm.sgidn.w" env (.writeFile fSgidN (b "a")) .unit
  (env, _) ← setupChmod "perm.suid.m" env fSuid 0o4644 false
  (env, _) ← setupChmod "perm.sgidx.m" env fSgidX 0o2654 false
  (env, _) ← setupChmod "perm.sgidn.m" env fSgidN 0o2644 false
  env ← execExpect "perm.suid.ow" env (.writeFile fSuid (b "b")) .unit
  env ← execExpect "perm.sgidx.ow" env (.writeFile fSgidX (b "b")) .unit
  env ← execExpect "perm.sgidn.ow" env (.writeFile fSgidN (b "b")) .unit
  let sgDir := join pDir (b "sgdir")
  env ← execExpect "perm.sgdir.mk" env (.mkdir sgDir) .unit
  let (envSg, sgAct) ← setupChmod "perm.sgdir.m" env sgDir 0o2755 false
  env := envSg
  let sgSub := join sgDir (b "child")
  env ← execExpect "perm.sgsub.mk" env (.mkdir sgSub) .unit
  let wantMode := (0o777 &&& ~~~env.2.umask) ||| (sgAct &&& 0o2000)
  execExpect "perm.sgsub.s" env (.stat sgSub) (.info (.dir wantMode))

private def runFifoAndCwd (sandbox : ByteArray) (env0 : Env) : IO Env := do
  let mut env ← setupUmask env0 0o077
  let uFile := join sandbox (b "umask_f")
  let uDir := join sandbox (b "umask_d")
  env ← execExpect "umask.wf" env (.writeFile uFile (b "u")) .unit
  env ← execExpect "umask.sf" env (.stat uFile) (.info (.file 1 0o600))
  env ← execExpect "umask.md" env (.mkdir uDir) .unit
  env ← execExpect "umask.sd" env (.stat uDir) (.info (.dir 0o700))
  env ← setupUmask env 0o022
  let fifo := join sandbox (b "pipe1")
  let fifo2 := join sandbox (b "pipe2")
  env ← setupFifo "fifo.mk" env fifo 0o644
  env ← execExpect "fifo.s" env (.stat fifo) (.info (.other 0o644))
  env ← execExpect "fifo.ls" env (.lstat fifo) (.info (.other 0o644))
  env ← execExpect "fifo.w.nr" env (.writeFile fifo (b "abc")) (.err .invalidInput)
  env ← execExpect "fifo.r.nw" env (.readFile fifo) (.err .invalidInput)
  env ← execExpect "fifo.ld" env (.listDir fifo) (.err .notDir)
  env ← execExpect "fifo.rm" env (.rmdir fifo) (.err .notDir)
  let rfd ← rawOpenFifo fifo false
  try
    env ← execExpect "fifo.w.rd" env (.writeFile fifo (b "abc")) (.err .invalidInput)
  finally
    let gotEof ← rawReadEofClose rfd
    assertTrue "fifo.w.rd.eof" gotEof
  let rwfd ← rawOpenFifo fifo true
  try
    env ← execExpect "fifo.r.rw" env (.readFile fifo) (.err .invalidInput)
    env ← execExpect "fifo.w.rw" env (.writeFile fifo (b "abc")) (.err .invalidInput)
  finally
    rawCloseFd rwfd
  env ← execExpect "fifo.ren" env (.rename fifo fifo2) .unit
  env ← execExpect "fifo.un" env (.unlink fifo2) .unit
  let ca := join sandbox (b "cwda")
  let csub := join ca (b "sub")
  let cb := join sandbox (b "cwdb")
  let cbsub := join cb (b "sub")
  env ← execExpect "cwd.mka" env (.mkdir ca) .unit
  env ← execExpect "cwd.mksub" env (.mkdir csub) .unit
  env ← setupChdir "cwd.cdsub" env csub
  env ← execExpect "cwd.1" env .cwd (.bytes csub)
  env ← execExpect "cwd.ren_anc" env (.rename ca cb) .unit
  env ← execExpect "cwd.2" env .cwd (.bytes cbsub)
  env ← execExpect "cwd.rm_self" env (.rmdir cbsub) .unit
  env ← execExpect "cwd.dead1" env .cwd (.err .notFound)
  env ← setupChdir "cwd.restore1" env sandbox
  let csrc := join sandbox (b "cwd_src")
  let cdst := join sandbox (b "cwd_dst")
  env ← execExpect "cwd.mksrc" env (.mkdir csrc) .unit
  env ← execExpect "cwd.mkdst" env (.mkdir cdst) .unit
  env ← setupChdir "cwd.cddst" env cdst
  env ← execExpect "cwd.ren_over" env (.rename csrc cdst) .unit
  env ← execExpect "cwd.dead2" env .cwd (.err .notFound)
  setupChdir "cwd.restore2" env sandbox

private def runDirected (sandbox : ByteArray) (env0 : Env) (priv : Bool) : IO Env := do
  let env1 ← runInvalidPaths sandbox env0
  let env2 ← runCoreOps sandbox env1
  let env3 ← runSymlinks sandbox env2
  let env4 ← if priv then pure env3 else runPerms sandbox env3
  runFifoAndCwd sandbox env4

private def fuzzNames : Array ByteArray := #[
  b "a", b "b", b "c", b "d", b "e", b "sub", b "lnk", b "fifo", b "...",
  ⟨#[0x80, 0xff, 0x61]⟩
]

private def fuzzModes : Array UInt32 := #[
  0o000, 0o111, 0o222, 0o444, 0o555, 0o644, 0o755, 0o1755, 0o2644, 0o2654, 0o2755
]

private def bytesLt (a b : ByteArray) : Bool := Id.run do
  let n := min a.size b.size
  for i in [:n] do
    let x := a.get! i
    let y := b.get! i
    if x != y then return x < y
  return a.size < b.size

private def collectInside (env : Env) (root : AbsPath) :
    Array AbsPath × Array AbsPath × Array AbsPath := Id.run do
  let pfx := root.segments
  let mut all : Array AbsPath := #[]
  let mut dirs : Array AbsPath := #[]
  let mut chmodable : Array AbsPath := #[]
  for (p, n) in env.1.fs.nodes.toList do
    if pfx.length < p.segments.length && pfx.isPrefixOf p.segments then
      all := all.push p
      match n with
      | .dir _ => dirs := dirs.push p; chmodable := chmodable.push p
      | .file _ _ => chmodable := chmodable.push p
      | .symlink _ => pure ()
  for (p, _) in env.2.others.toList do
    if pfx.length < p.segments.length && pfx.isPrefixOf p.segments then
      all := all.push p
      chmodable := chmodable.push p
  let cmp (x y : AbsPath) : Bool := bytesLt (renderAbsPath x) (renderAbsPath y)
  return (all.qsort cmp, dirs.qsort cmp, chmodable.qsort cmp)

private def pickPath (r : Rng) (env : Env) (root : AbsPath) (allowInvalid : Bool) :
    ByteArray × Rng :=
  let (all, dirs, _) := collectInside env root
  let (kind, r1) := r.nextNat 10
  if allowInvalid && kind == 0 then
    let bads : Array ByteArray := #[
      b "", b "rel/p", renderAbsPath root ++ b "/", b "//", b "/.", b "/..",
      renderAbsPath root ++ b "//a", renderAbsPath root ++ ⟨#[0x2f, 0]⟩,
      b "/" ++ repByte 0x61 256, mkLong4096
    ]
    r1.choose bads (b "")
  else if kind < 5 && !all.isEmpty then
    let (p, r2) := r1.choose all root
    (renderAbsPath p, r2)
  else
    let baseDirs := #[root] ++ dirs
    let (base, r2) := r1.choose baseDirs root
    let (nm, r3) := r2.choose fuzzNames (b "a")
    let (viaLink, r4) := r3.nextNat 5
    if viaLink == 0 && !all.isEmpty then
      let (anyP, r5) := r4.choose all root
      (join (renderAbsPath anyP) nm, r5)
    else
      (join (renderAbsPath base) nm, r4)

private def isSafeMut (env : Env) (root : AbsPath) (raw : ByteArray) : Bool :=
  match parseCanonical? raw with
  | none => true
  | some p =>
    match p.segments.reverse with
    | [] => true
    | base :: revPar =>
      match resolveParent env.1 env.2 revPar.reverse base with
      | .err _ _ _ => true
      | .ok par _ _ _ _ => root.segments.isPrefixOf par.segments

private def isSafeList (env : Env) (root : AbsPath) (raw : ByteArray) : Bool :=
  match parseCanonical? raw with
  | none => true
  | some p =>
    match resolvePath env.1 env.2 p true with
    | .found target _ _ _ _ => root.segments.isPrefixOf target.segments
    | _ => true

private def isSafeWrite (env : Env) (root : AbsPath) (raw : ByteArray) : Bool :=
  match parseCanonical? raw with
  | none => true
  | some p =>
    match resolvePath env.1 env.2 p true with
    | .found target _ _ _ _ =>
      root.segments.length < target.segments.length && root.segments.isPrefixOf target.segments
    | .missing par _ _ _ _ _ => root.segments.isPrefixOf par.segments
    | .err _ _ _ _ => true

private def runRandom (seed : UInt64) (steps : Nat) (sandbox : ByteArray) (env0 : Env) :
    IO Env := do
  let fuzzDir := join sandbox (b "fuzz")
  let some fRoot := parseCanonical? fuzzDir | throw (IO.userError "bad fuzz dir")
  let mut env ← execExpect "rand.mkroot" env0 (.mkdir fuzzDir) .unit
  let mut rng := Rng.seed (seed ^^^ 0x46535f46555a5a21)
  for idx in [:steps] do
    let tag := s!"seed={seed} step={idx}"
    let (act, r1) := rng.nextNat 100
    rng := r1
    if act < 8 then
      let (_, dirs, _) := collectInside env fRoot
      let (base, r2) := rng.choose (#[fRoot] ++ dirs) fRoot
      let (lnm, r3) := r2.choose fuzzNames (b "lnk")
      let (tk, r4) := r3.nextNat 6
      let (nm, r5) := r4.choose fuzzNames (b "a")
      rng := r5
      let lp : AbsPath := ⟨base.segments ++ [lnm]⟩
      let p := renderAbsPath lp
      let target := match tk with
        | 0 => nm
        | 1 => nm.push 0x2f
        | 2 => b "../" ++ nm
        | 3 => join fuzzDir nm
        | 4 => b "/"
        | _ => b "./" ++ nm ++ b "/x"
      if !existsAt env.1 env.2 lp then
        if (← rawSymlink target p) then
          let w' := { env.1 with fs := { env.1.fs with
            nodes := env.1.fs.nodes.insert lp (.symlink target) } }
          env := (w', { env.2 with foreign := env.2.foreign.erase lp })
          checkValid s!"{tag}.setup_sym" env
    else if act < 12 then
      let (_, dirs, _) := collectInside env fRoot
      let (base, r2) := rng.choose (#[fRoot] ++ dirs) fRoot
      let (fnm, r3) := r2.choose fuzzNames (b "fifo")
      rng := r3
      let fp : AbsPath := ⟨base.segments ++ [fnm]⟩
      let p := renderAbsPath fp
      if !existsAt env.1 env.2 fp then
        if (← rawMkfifo p 0o644) then
          if let some (actual, _) ← rawLstatMeta p then
            env := (env.1, { env.2 with others := env.2.others.insert fp actual,
                                        foreign := env.2.foreign.erase fp })
            checkValid s!"{tag}.setup_fifo" env
    else if act < 19 then
      let (_, _, chmodable) := collectInside env fRoot
      if !chmodable.isEmpty then
        let (p, r2) := rng.choose chmodable fRoot
        let (md, r3) := r2.choose fuzzModes 0o755
        rng := r3
        let raw := renderAbsPath p
        if (← rawChmod raw md) then
          if let some (actual, _) ← rawLstatMeta raw then
            let nodes' := match env.1.fs.nodes.get? p with
              | some (.file data _) => env.1.fs.nodes.insert p (.file data actual)
              | some (.dir _) => env.1.fs.nodes.insert p (.dir actual)
              | _ => env.1.fs.nodes
            let others' := if env.2.others.contains p then
              env.2.others.insert p actual else env.2.others
            env := ({ env.1 with fs := { env.1.fs with nodes := nodes' } },
              { env.2 with others := others' })
            checkValid s!"{tag}.setup_chmod" env
    else if act < 23 then
      let (_, dirs, _) := collectInside env fRoot
      let cands := #[fRoot] ++ dirs
      let (d, r2) := rng.choose cands fRoot
      rng := r2
      if (← rawChdir (renderAbsPath d)) then
        if let some proc := env.1.procs.selfProc? then
          let tbl := env.1.procs.table.insert env.1.procs.self { proc with cwd := d }
          env := ({ env.1 with procs := { env.1.procs with table := tbl } },
            { env.2 with cwdAlive := true })
          checkValid s!"{tag}.setup_chdir" env
    else if act < 25 then
      let (um, r2) := rng.choose #[0o022, 0o077, 0o002] 0o022
      rng := r2
      env ← setupUmask env um
    else
      let (opK, r2) := rng.nextNat 10
      rng := r2
      let op : Op ← match opK with
        | 0 => pure .cwd
        | 1 =>
          let (p, r3) := pickPath rng env fRoot true; rng := r3; pure (.readFile p)
        | 2 =>
          let (p, r3) := pickPath rng env fRoot true
          let (lenBkt, r4) := r3.nextNat 10
          let (len, r5) := if lenBkt == 0 then (0, r4)
            else if lenBkt < 9 then r4.nextRange 1 128
            else r4.nextRange 4096 9000
          let (data, r6) := r5.nextBytes len
          rng := r6
          pure (if isSafeWrite env fRoot p then .writeFile p data else .stat p)
        | 3 =>
          let (p, r3) := pickPath rng env fRoot true; rng := r3
          pure (if isSafeMut env fRoot p then .mkdir p else .stat p)
        | 4 =>
          let (p, r3) := pickPath rng env fRoot true; rng := r3
          pure (if isSafeMut env fRoot p then .unlink p else .lstat p)
        | 5 =>
          let (p, r3) := pickPath rng env fRoot true; rng := r3
          pure (if isSafeMut env fRoot p then .rmdir p else .lstat p)
        | 6 =>
          let (s, r3) := pickPath rng env fRoot true
          let (d, r4) := pickPath r3 env fRoot true
          rng := r4
          pure (if isSafeMut env fRoot s && isSafeMut env fRoot d then .rename s d else .stat s)
        | 7 =>
          let (p, r3) := pickPath rng env fRoot true; rng := r3
          pure (if isSafeList env fRoot p then .listDir p else .stat p)
        | 8 =>
          let (p, r3) := pickPath rng env fRoot true; rng := r3; pure (.stat p)
        | _ =>
          let (p, r3) := pickPath rng env fRoot true; rng := r3; pure (.lstat p)
      let (env', _) ← execStep tag env op
      env := env'
  pure env

private def runFs (seed : UInt64) (steps : Nat) : IO Unit := do
  checkModelRules
  let origCwd ← match ← cwd with
    | .ok bs => pure bs
    | .error e => throw (IO.userError s!"initial cwd failed: {repr e}")
  let origUmask ← rawSetUmask 0o022
  let sandbox ← rawMkdtemp
  try
    let priv := (← rawGeteuid) == 0
    let env0 ← initEnv sandbox 0o022 priv
    let env1 ← runDirected sandbox env0 priv
    discard <| runRandom seed steps sandbox env1
  finally
    discard <| rawSetUmask origUmask
    discard <| rawChdir origCwd
    rawRmtree sandbox

def suite : FuzzSuite := { name := "fs", run := runFs }

end Fuzz.Fs
