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

@[extern "leanswe_fuzz_fs_mkfifo"]
private opaque rawMkfifo (path : @& ByteArray) (mode : UInt32) : IO Bool

@[extern "leanswe_fuzz_fs_open_path"]
private opaque rawOpenPath (path : @& ByteArray) : IO (Option UInt32)

@[extern "leanswe_fuzz_fs_fstat_mode"]
private opaque rawFstatMode (fd : UInt32) : IO UInt32

@[extern "leanswe_fuzz_fs_chdir"]
private opaque rawChdir (path : @& ByteArray) : IO Bool

@[extern "leanswe_fuzz_fs_set_umask"]
private opaque rawSetUmask (mask : UInt32) : IO UInt32

@[extern "leanswe_fuzz_fs_get_creds"]
private opaque rawGetCreds : IO (UInt32 × UInt32 × Array UInt32)

@[extern "leanswe_fuzz_fs_stat_meta"]
private opaque rawStatMeta (path : @& ByteArray) : IO (Option (UInt32 × UInt32 × UInt32))

@[extern "leanswe_fuzz_fs_lstat_meta"]
private opaque rawLstatMeta (path : @& ByteArray) : IO (Option (UInt32 × UInt32 × UInt32))

@[extern "leanswe_fuzz_fs_open_fifo"]
private opaque rawOpenFifo (path : @& ByteArray) (rdwr : Bool) : IO UInt32

@[extern "leanswe_fuzz_fs_read_eof"]
private opaque rawReadEof (fd : UInt32) : IO Bool

@[extern "leanswe_fuzz_fs_is_rdonly"]
private opaque rawIsRdonly (path : @& ByteArray) : IO Bool

@[extern "leanswe_fuzz_fs_chgrp"]
private opaque rawChgrp (path : @& ByteArray) (gid : UInt32) : IO Bool

@[extern "leanswe_fuzz_fs_close_fd"]
private opaque rawCloseFd (fd : UInt32) : IO Unit

@[extern "leanswe_fuzz_fs_mount_tmpfs"]
private opaque rawMountTmpfs (path : @& ByteArray) (mode : UInt32) : IO Bool

@[extern "leanswe_fuzz_fs_bind_mount"]
private opaque rawBindMount (src dst : @& ByteArray) : IO Bool

@[extern "leanswe_fuzz_fs_lchown"]
private opaque rawLchown (path : @& ByteArray) (uid gid : UInt32) : IO Bool

@[extern "leanswe_fuzz_fs_drop_creds"]
private opaque rawDropCreds (uid gid : UInt32) (groups : @& Array UInt32) : IO Bool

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

private inductive ObsMeta where
  | empty
  | chmod (mode : UInt32)
  | write (mode uid gid : UInt32)
  | mkdir (mode uid gid : UInt32)
  | symlink (uid gid : UInt32)
  deriving Repr

private def ObsMeta.stepMode? : ObsMeta → Option UInt32
  | .chmod m | .write m _ _ => some m
  | .empty | .mkdir .. | .symlink .. => Option.none

private def runOp (op : Op) : IO (Outcome × ObsMeta) := do
  match op with
  | .cwd =>
    match ← cwd with
    | .error e => pure (.err e, .empty)
    | .ok bs => pure (.bytes bs, .empty)
  | .readFile p =>
    match ← readFile p with
    | .error e => pure (.err e, .empty)
    | .ok bs => pure (.bytes bs, .empty)
  | .writeFile p data =>
    match ← writeFile p data with
    | .error e => pure (.err e, .empty)
    | .ok () =>
      let some (md, uid, gid) ← rawStatMeta p
        | throw (IO.userError "writeFile succeeded without stat metadata")
      pure (.unit, .write md uid gid)
  | .mkdir p =>
    match ← mkdir p with
    | .error e => pure (.err e, .empty)
    | .ok () =>
      let some (md, uid, gid) ← rawLstatMeta p
        | throw (IO.userError "mkdir succeeded without lstat metadata")
      pure (.unit, .mkdir md uid gid)
  | .unlink p =>
    match ← unlink p with
    | .error e => pure (.err e, .empty)
    | .ok () => pure (.unit, .empty)
  | .rmdir p =>
    match ← rmdir p with
    | .error e => pure (.err e, .empty)
    | .ok () => pure (.unit, .empty)
  | .rename s d =>
    match ← rename s d with
    | .error e => pure (.err e, .empty)
    | .ok () => pure (.unit, .empty)
  | .listDir p =>
    match ← listDir p with
    | .error e => pure (.err e, .empty)
    | .ok xs => pure (.entries xs, .empty)
  | .stat p =>
    match ← stat p with
    | .error e => pure (.err e, .empty)
    | .ok info => pure (.info info, .empty)
  | .lstat p =>
    match ← lstat p with
    | .error e => pure (.err e, .empty)
    | .ok info => pure (.info info, .empty)
  | .symlink target linkPath =>
    match ← symlink target linkPath with
    | .error e => pure (.err e, .empty)
    | .ok () =>
      let some (_, uid, gid) ← rawLstatMeta linkPath
        | throw (IO.userError "symlink succeeded without lstat metadata")
      pure (.unit, .symlink uid gid)
  | .readLink p =>
    match ← readLink p with
    | .error e => pure (.err e, .empty)
    | .ok bs => pure (.bytes bs, .empty)
  | .chmod p mode =>
    let fd? ← if mode <= modeBitsMask && validateAbsPath p then rawOpenPath p else pure none
    try
      match ← chmod p mode with
      | .error e => pure (.err e, .empty)
      | .ok () =>
        let some fd := fd? | throw (IO.userError "chmod succeeded without O_PATH fd")
        let actual ← rawFstatMode fd
        pure (.unit, .chmod actual)
    finally
      if let some fd := fd? then rawCloseFd fd

private def resolvedOwnerTarget? (env : Env) (op : Op) : Option AbsPath :=
  match op with
  | .writeFile p _ =>
    match parseCanonical? p with
    | none => none
    | some abs =>
      match resolvePath env.1 env.2 abs .followFinal with
      | .missing _ child _ _ _ | .found child _ _ _ => some child
      | .err _ _ _ _ => none
  | .mkdir p | .symlink _ p =>
    match parseCanonical? p with
    | none => none
    | some abs =>
      match abs.segments.reverse with
      | [] => none
      | base :: revPar =>
        match resolveParent env.1 env.2 revPar.reverse base with
        | .ok par _ name _ _ => some ⟨par.segments ++ [name]⟩
        | .err _ _ _ => none
  | _ => none

private def expectDirMode (env : Env) (parent : ByteArray) (base : UInt32) : UInt32 :=
  base ||| ((parseCanonical? parent >>= modeAt? env.1 env.2).getD 0 &&& 0o2000)

private def fmtOut : Outcome → String
  | .err e => s!"err({repr e})"
  | .bytes bs => s!"bytes(len={bs.size})"
  | .unit => "unit"
  | .entries xs => s!"entries(n={xs.size})"
  | .info i => s!"info({repr i})"

private def execStep (tag : String) (env : Env) (op : Op) : IO (Env × Outcome) := do
  let (out, obs) ← runOp op
  match step env.1 env.2 op out obs.stepMode? with
  | none =>
    throw (IO.userError s!"fs model mismatch ({tag}): out={fmtOut out} obs={repr obs}")
  | some env' =>
    checkValid tag env'
    match obs with
    | .write _ uid gid | .symlink uid gid =>
      let some target := resolvedOwnerTarget? env op
        | throw (IO.userError s!"{tag}: unresolved owner target")
      assertTrue s!"{tag}: owner got ({uid}, {gid}) want {repr (env'.2.owners.get? target)}"
        (env'.2.owners.get? target == some (uid, gid))
    | .mkdir md uid gid =>
      let some target := resolvedOwnerTarget? env op
        | throw (IO.userError s!"{tag}: unresolved owner target")
      assertTrue s!"{tag}: owner got ({uid}, {gid}) want {repr (env'.2.owners.get? target)}"
        (env'.2.owners.get? target == some (uid, gid))
      assertTrue s!"{tag}: mkdir mode got {md} want {repr (modeAt? env'.1 env'.2 target)}"
        (modeAt? env'.1 env'.2 target == some md)
    | .empty | .chmod _ => pure ()
    pure (env', out)

private def execExpect (tag : String) (env : Env) (op : Op) (want : Outcome) : IO Env := do
  let (env', out) ← execStep tag env op
  assertTrue s!"{tag}: expected {fmtOut want}, got {fmtOut out}" (out == want)
  pure env'

private def execExpectAny (tag : String) (env : Env) (op : Op) (wants : List Outcome) : IO Env := do
  let (env', out) ← execStep tag env op
  assertTrue s!"{tag}: unexpected {fmtOut out}" (wants.contains out)
  pure env'

private def readSysctl (name : String) (maxVal : UInt8) : IO UInt8 := do
  let path := s!"/proc/sys/fs/{name}"
  let raw ← try IO.FS.readFile path catch e =>
    throw (IO.userError s!"cannot read {path}: {e}")
  let trimmed := raw.trimAscii.toString
  let val? : Option UInt8 := match trimmed with
    | "0" => some 0
    | "1" => some 1
    | "2" => if maxVal >= 2 then some 2 else none
    | _ => none
  match val? with
  | some v => pure v
  | none => throw (IO.userError s!"unexpected value in {path}: {repr trimmed}")

private def initEnv (sandbox : ByteArray) (umask : UInt32)
    (creds : UInt32 × UInt32 × Array UInt32) : IO Env := do
  let some sbPath := parseCanonical? sandbox
    | throw (IO.userError "sandbox path not canonical")
  let (euid, egid, grpArr) := creds
  let groups := grpArr.foldl (init := ({} : Std.HashSet UInt32)) (·.insert ·)
  let protectedSymlinks := (← readSysctl "protected_symlinks" 1) == 1
  let protectedRegular ← readSysctl "protected_regular" 2
  let protectedFifos ← readSysctl "protected_fifos" 2
  let mut nodes : Std.HashMap AbsPath Node := {}
  let mut owners : Std.HashMap AbsPath (UInt32 × UInt32) := {}
  let mut curSegs : List ByteArray := []
  let some (rm, rUid, rGid) ← rawLstatMeta (b "/") | throw (IO.userError "cannot lstat /")
  nodes := nodes.insert .root (.dir rm)
  owners := owners.insert .root (rUid, rGid)
  for seg in sbPath.segments do
    curSegs := curSegs ++ [seg]
    let p : AbsPath := ⟨curSegs⟩
    let some (pm, pUid, pGid) ← rawLstatMeta (renderAbsPath p)
      | throw (IO.userError "cannot lstat ancestor")
    nodes := nodes.insert p (.dir pm)
    owners := owners.insert p (pUid, pGid)
  let ok ← rawChdir sandbox
  assertTrue "init chdir" ok
  let w : World := { fs := { nodes }, procs := ProcsState.single 0 { cwd := sbPath } }
  let m : HostMeta := {
    umask, euid, egid, groups, owners,
    protectedSymlinks, protectedRegular, protectedFifos,
    cwd := .alive
  }
  checkValid "init" (w, m)
  pure (w, m)

private def setupSymlink (tag : String) (env : Env) (target link : ByteArray) : IO Env :=
  execExpect tag env (.symlink target link) .unit

private def setupFifo (tag : String) (env : Env) (path : ByteArray) (mode : UInt32) : IO Env := do
  let some fp := parseCanonical? path | throw (IO.userError s!"{tag}: bad fifo path")
  let ok ← rawMkfifo path mode
  assertTrue s!"{tag}: mkfifo syscall" ok
  let some (actual, uid, gid) ← rawLstatMeta path | throw (IO.userError s!"{tag}: lstat fifo")
  let m' := { env.2 with
    others := env.2.others.insert fp ⟨.fifo, actual⟩
    owners := env.2.owners.insert fp (uid, gid) }
  checkValid tag (env.1, m')
  pure (env.1, m')

private def setupChmod (tag : String) (env : Env) (path : ByteArray) (mode : UInt32)
    (exact : Bool := true) : IO (Env × UInt32) := do
  let some p := parseCanonical? path | throw (IO.userError s!"{tag}: bad chmod path")
  let env' ← execExpect tag env (.chmod path mode) .unit
  let some actual := modeAt? env'.1 env'.2 p
    | throw (IO.userError s!"{tag}: missing mode after chmod")
  if exact then assertTrue s!"{tag}: chmod got {actual} want {mode}" (actual == mode)
  pure (env', actual)

private def setupChdir (tag : String) (env : Env) (path : ByteArray) : IO Env := do
  let some p := parseCanonical? path | throw (IO.userError s!"{tag}: bad chdir path")
  let ok ← rawChdir path
  assertTrue s!"{tag}: chdir syscall" ok
  let some proc := env.1.procs.selfProc? | throw (IO.userError s!"{tag}: missing self proc")
  let table' := env.1.procs.table.insert env.1.procs.self { proc with cwd := p }
  let env' := ({ env.1 with procs := { env.1.procs with table := table' } },
    { env.2 with cwd := .alive })
  checkValid tag env'
  pure env'

private def setupUmask (env : Env) (mask : UInt32) : IO Env := do
  discard <| rawSetUmask mask
  let env' := (env.1, { env.2 with umask := mask })
  checkValid "setUmask" env'
  pure env'

private def splitTarget (target : ByteArray) : Bool × List ByteArray := Id.run do
  let isAbs := !target.isEmpty && target.get! 0 == 0x2f
  let mut out : Array ByteArray := #[]
  let mut i := 0
  let mut segStart := 0
  while i < target.size do
    if target.get! i == 0x2f then
      if i > segStart then out := out.push (target.extract segStart i)
      i := i + 1
      segStart := i
    else
      i := i + 1
  if target.size > segStart then out := out.push (target.extract segStart target.size)
  return (isAbs, out.toList)

private def isModeledPath (sandbox p : AbsPath) : Bool :=
  sandbox.segments.isPrefixOf p.segments || p.segments.isPrefixOf sandbox.segments

private def staysInModeled (env : Env) (sandbox path : AbsPath) (followFinal : Bool) : Bool :=
  go 40 .root path.segments
where
  go (fuel : Nat) (cur : AbsPath) (segs : List ByteArray) : Bool :=
    match segs with
    | [] => isModeledPath sandbox cur
    | seg :: rest =>
      if !isModeledPath sandbox cur then false
      else match env.1.fs.nodes.get? cur with
      | some (.dir _) =>
        if seg == b "." then go fuel cur rest
        else if seg == b ".." then go fuel (cur.parent?.getD .root) rest
        else
          let child : AbsPath := ⟨cur.segments ++ [seg]⟩
          if !isModeledPath sandbox child then false
          else if seg.size > 255 then true
          else match env.1.fs.nodes.get? child with
          | some (.symlink target) =>
            if !rest.isEmpty || followFinal then
              match fuel with
              | 0 => true
              | fuel' + 1 =>
                let (tAbs, tSegs) := splitTarget target
                let nextCur := if tAbs then .root else cur
                go fuel' nextCur (tSegs ++ rest)
            else true
          | _ =>
            if rest.isEmpty then true
            else if !existsAt env.1 env.2 child then true
            else go fuel child rest
      | _ => true
  termination_by (fuel, segs.length)

private def checkModelRules : IO Unit := do
  let mkBase (nodes : List (AbsPath × Node))
      (owners : List (AbsPath × UInt32 × UInt32)) (mounts : List AbsPath)
      (euid : UInt32 := 1000) (egid : UInt32 := 1000) (groups : List UInt32 := [])
      (cwdPath : AbsPath := .root) : Env :=
    let nm := nodes.foldl (init := ({} : Std.HashMap AbsPath Node).insert .root (.dir 0o755))
      fun acc (p, n) => acc.insert p n
    let om0 := (nodes.foldl (init := ({} : Std.HashMap AbsPath (UInt32 × UInt32)))
      fun acc (p, _) => acc.insert p (1000, 1000)).insert .root (0, 0)
    let om := owners.foldl (init := om0) fun acc (p, o) => acc.insert p o
    let mm := mounts.foldl (init := ({} : Std.HashSet AbsPath).insert .root) (·.insert ·)
    let gm := groups.foldl (init := ({} : Std.HashSet UInt32)) (·.insert ·)
    ({ fs := { nodes := nm }, procs := ProcsState.single 0 { cwd := cwdPath } },
     { euid, egid, groups := gm, owners := om, mounts := mm })
  let (w1, m1) := mkBase [(ap ["m"], .dir 0o755), (ap ["m", "a"], .file (b "x") 0o644),
    (ap ["d"], .dir 0o750)] [(ap ["d"], (0, 1000))] [ap ["m"]]
  checkValid "model.xdev" (w1, m1)
  assertTrue "model.xdev.err"
    (step w1 m1 (.rename (b "/m/a") (b "/d/b")) (.err .crossDevice)).isSome
  assertTrue "model.xdev.flush"
    (step w1 m1 (.rename (b "/m/a") (b "/d/b")) (.err .permissionDenied)).isSome
  assertTrue "model.xdev.no_ok" (step w1 m1 (.rename (b "/m/a") (b "/d/b")) .unit).isNone
  assertTrue "model.busy.rmdir" (step w1 m1 (.rmdir (b "/m")) (.err .busy)).isSome
  assertTrue "model.busy.rename_src" (step w1 m1 (.rename (b "/m") (b "/n")) (.err .busy)).isSome
  let (w2, m2) := mkBase [(ap ["d"], .dir 0o750), (ap ["d", "f"], .file (b "") 0o644)]
    [(ap ["d"], (0, 1000))] []
  assertTrue "model.self_rename.ok" (step w2 m2 (.rename (b "/d/f") (b "/d/f")) .unit).isSome
  assertTrue "model.self_rename.perm"
    (step w2 m2 (.rename (b "/d/f") (b "/d/f")) (.err .permissionDenied)).isSome
  let (w3, m3) := mkBase [(ap ["a"], .dir 0o755), (ap ["b"], .dir 0o755),
    (ap ["a", "mp"], .dir 0o555)] [] [ap ["a", "mp"]]
  assertTrue "model.mp.unpriv.busy"
    (step w3 m3 (.rename (b "/a/mp") (b "/b/mp")) (.err .busy)).isSome
  assertTrue "model.mp.unpriv.perm"
    (step w3 m3 (.rename (b "/a/mp") (b "/b/mp")) (.err .permissionDenied)).isSome
  let m3p := { m3 with euid := 0 }
  assertTrue "model.mp.priv.busy"
    (step w3 m3p (.rename (b "/a/mp") (b "/b/mp")) (.err .busy)).isSome
  assertTrue "model.mp.priv.noperm"
    (step w3 m3p (.rename (b "/a/mp") (b "/b/mp")) (.err .permissionDenied)).isNone
  let (w4, m4) := mkBase [(ap ["sp"], .dir 0o752)] [(ap ["sp"], (0, 1000))] []
  assertTrue "model.split_bit.deny"
    (step w4 m4 (.mkdir (b "/sp/x")) (.err .permissionDenied)).isSome
  assertTrue "model.split_bit.no_ok" (step w4 m4 (.mkdir (b "/sp/x")) .unit).isNone
  let (w5, m5) := mkBase [(ap ["st"], .dir 0o1777), (ap ["st", "ff"], .file (b "") 0o666),
    (ap ["st", "of"], .file (b "") 0o644), (ap ["st", "sl"], .symlink (b "of")),
    (ap ["st", "ml"], .symlink (b "of"))]
    [(ap ["st"], (0, 0)), (ap ["st", "ff"], (2000, 2000)), (ap ["st", "sl"], (2000, 2000))]
    [ap ["st", "ml"]]
  checkValid "model.symlink_mount" (w5, m5)
  assertTrue "model.sticky.unlink_foreign"
    (step w5 m5 (.unlink (b "/st/ff")) (.err .permissionDenied)).isSome
  assertTrue "model.sticky.unlink_foreign_no_ok" (step w5 m5 (.unlink (b "/st/ff")) .unit).isNone
  assertTrue "model.sticky.unlink_owned" (step w5 m5 (.unlink (b "/st/of")) .unit).isSome
  assertTrue "model.sticky.unlink_mount_busy"
    (step w5 m5 (.unlink (b "/st/ml")) (.err .busy)).isSome
  assertTrue "model.sticky.unlink_mount_perm"
    (step w5 m5 (.unlink (b "/st/ml")) (.err .permissionDenied)).isSome
  let m5p := { m5 with euid := 0 }
  assertTrue "model.prot_open.priv.ok" (step w5 m5p (.writeFile (b "/st/ff") (b "a")) .unit).isNone
  assertTrue "model.prot_open.priv.deny"
    (step w5 m5p (.writeFile (b "/st/ff") (b "a")) (.err .permissionDenied)).isSome
  let (w5o, m5o) := mkBase [(ap ["st"], .dir 0o1777), (ap ["st", "of"], .file (b "hi") 0o644),
    (ap ["st", "sl"], .symlink (b "of"))]
    [(ap ["st"], (0, 0)), (ap ["st", "sl"], (2000, 2000))] [] (euid := 0)
  assertTrue "model.prot_sym.owned_par.ok"
    (step w5o m5o (.readFile (b "/st/sl")) (.bytes (b "hi"))).isNone
  assertTrue "model.prot_sym.owned_par.deny"
    (step w5o m5o (.readFile (b "/st/sl")) (.err .permissionDenied)).isSome
  let seg200 := repByte 0x61 200
  let mut longNodes : Std.HashMap AbsPath Node :=
    ({} : Std.HashMap AbsPath Node).insert .root (.dir 0o711)
  let mut longOwners : Std.HashMap AbsPath (UInt32 × UInt32) :=
    ({} : Std.HashMap AbsPath (UInt32 × UInt32)).insert .root (0, 0)
  let mut segs : List ByteArray := []
  for _ in [:21] do
    segs := segs ++ [seg200]
    let p : AbsPath := ⟨segs⟩
    longNodes := longNodes.insert p (.dir 0o755)
    longOwners := longOwners.insert p (1000, 1000)
  let longCwd : AbsPath := ⟨segs⟩
  let w6 : World := {
    fs := { nodes := longNodes }
    procs := ProcsState.single 0 { cwd := longCwd } }
  let m6 : HostMeta := { owners := longOwners }
  checkValid "model.long_cwd" (w6, m6)
  assertTrue "model.long_cwd.ok" (step w6 m6 .cwd (.bytes (renderAbsPath longCwd))).isSome
  assertTrue "model.long_cwd.inv" (step w6 m6 .cwd (.err .invalidInput)).isSome
  assertTrue "model.long_cwd.perm" (step w6 m6 .cwd (.err .permissionDenied)).isSome
  assertTrue "model.long_cwd.enoent" (step w6 m6 .cwd (.err .notFound)).isNone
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
  let (ws, ms) := mkBase [(ap ["d"], .dir 0o755), (ap ["d", "f"], .file (b "x") 0o644)]
    [(ap ["d", "f"], (0, 0))] []
  let some (ws1, ms1) := step ws ms (.unlink (b "/d/f")) .unit
    | throw (IO.userError "model.sym.unlink")
  let some (ws2, ms2) := step ws1 ms1 (.symlink (b "tgt") (b "/d/f")) .unit
    | throw (IO.userError "model.sym.recreate")
  checkValid "model.sym.recreate" (ws2, ms2)
  assertTrue "model.sym.clears_foreign"
    (ms2.owners.get? (ap ["d", "f"]) == some (1000, 1000))
  assertTrue "model.sym.node" (ws2.fs.nodes.get? (ap ["d", "f"]) == some (.symlink (b "tgt")))
  let (wm, mm) := mkBase [(ap ["ro"], .dir 0o555), (ap ["ro", "mp"], .dir 0o755)]
    [(ap ["ro", "mp"], (0, 0))] [ap ["ro", "mp"]]
  assertTrue "model.sym.mp_eexist"
    (step wm mm (.symlink (b "t") (b "/ro/mp")) (.err .alreadyExists)).isSome
  assertTrue "model.sym.mp_may_eacces"
    (step wm mm (.symlink (b "t") (b "/ro/mp")) (.err .permissionDenied)).isSome
  assertTrue "model.sym.ro_unpriv_deny"
    (step wm mm (.symlink (b "t") (b "/ro/new")) (.err .permissionDenied)).isSome
  assertTrue "model.sym.ro_unpriv_no_ok"
    (step wm mm (.symlink (b "t") (b "/ro/new")) .unit).isNone
  let mmp := { mm with euid := 0 }
  assertTrue "model.sym.ro_priv_ok" (step wm mmp (.symlink (b "t") (b "/ro/new")) .unit).isSome
  let (wr0, mr0) := mkBase [
    (ap ["x"], .dir 0o111), (ap ["x", "sl"], .symlink (b "f")),
    (ap ["x", "f"], .file (b "s") 0o000), (ap ["x", "d"], .dir 0o000)
  ] [] []
  let mr := { mr0 with
    others := mr0.others.insert (ap ["x", "o"]) ⟨.fifo, 0o000⟩
    owners := mr0.owners.insert (ap ["x", "o"]) (1000, 1000) }
  checkValid "model.readlink" (wr0, mr)
  assertTrue "model.rl.noread" (step wr0 mr (.readLink (b "/x/sl")) (.bytes (b "f"))).isSome
  assertTrue "model.rl.file" (step wr0 mr (.readLink (b "/x/f")) (.err .invalidInput)).isSome
  assertTrue "model.rl.dir" (step wr0 mr (.readLink (b "/x/d")) (.err .invalidInput)).isSome
  assertTrue "model.rl.other" (step wr0 mr (.readLink (b "/x/o")) (.err .invalidInput)).isSome
  assertTrue "model.rl.root" (step wr0 mr (.readLink (b "/")) (.err .invalidInput)).isSome
  assertTrue "model.rl.obsmode"
    (step wr0 mr (.readLink (b "/x/sl")) (.bytes (b "f")) (some 0o777)).isNone
  assertTrue "model.sym.obsmode"
    (step wm mmp (.symlink (b "t") (b "/ro/new")) .unit (some 0o777)).isNone
  let sb := ap ["tmp", "sb"]
  let (we, me) := mkBase [
    (ap ["tmp"], .dir 0o755), (sb, .dir 0o755),
    (ap ["tmp", "sb", "a"], .symlink (b "/")),
    (ap ["tmp", "sb", "b"], .symlink (b "./a/x"))
  ] [(ap ["tmp"], (0, 0))] []
  checkValid "model.stays" (we, me)
  assertTrue "model.stays.escape" (!staysInModeled (we, me) sb (ap ["tmp", "sb", "b"]) true)
  assertTrue "model.stays.nofollow" (staysInModeled (we, me) sb (ap ["tmp", "sb", "b"]) false)
  assertTrue "model.stays.parent" (!staysInModeled (we, me) sb (ap ["tmp", "sb", "b", "y"]) false)
  assertTrue "model.stays.raw_utf8"
    (splitTarget ⟨#[0x80, 0x2f, 0xff, 0x61]⟩ == (false, [⟨#[0x80]⟩, ⟨#[0xff, 0x61]⟩]))
  let pTgt := ap ["f"]
  let mInGrp : HostMeta := {
    owners := ({} : Std.HashMap AbsPath (UInt32 × UInt32)).insert pTgt (1000, 1000) }
  let mForGid : HostMeta := {
    owners := ({} : Std.HashMap AbsPath (UInt32 × UInt32)).insert pTgt (1000, 2000) }
  let mPrivGid : HostMeta := { mForGid with euid := 0 }
  assertTrue "model.cmode.bounds"
    (chmodModeOk mInGrp pTgt 0o0000 0o0000 && chmodModeOk mInGrp pTgt 0o7777 0o7777 &&
      !chmodModeOk mPrivGid pTgt 0o10000 0o10000 && !chmodModeOk mInGrp pTgt 0o10000 0o0000 &&
      !chmodModeOk mInGrp pTgt 0o0755 0o10755)
  assertTrue "model.cmode.sgid"
    (chmodModeOk mInGrp pTgt 0o2755 0o2755 && !chmodModeOk mInGrp pTgt 0o2755 0o0755 &&
      chmodModeOk mForGid pTgt 0o2755 0o0755 && !chmodModeOk mForGid pTgt 0o2755 0o2755 &&
      chmodModeOk mForGid pTgt 0o6755 0o4755 &&
      !chmodModeOk mForGid pTgt 0o4755 0o0755 && !chmodModeOk mForGid pTgt 0o1755 0o0755 &&
      !chmodModeOk mPrivGid pTgt 0o2755 0o0755 && chmodModeOk mPrivGid pTgt 0o2755 0o2755)
  let (wc, mc0) := mkBase [
    (ap ["c"], .dir 0o755),
    (ap ["c", "of"], .file (b "a") 0o644),
    (ap ["c", "ofg"], .file (b "g") 0o644),
    (ap ["c", "ff"], .file (b "b") 0o644),
    (ap ["c", "fd"], .dir 0o755),
    (ap ["c", "od0"], .dir 0o000),
    (ap ["c", "lff"], .symlink (b "ff/")),
    (ap ["c", "lfo"], .symlink (b "fo/")),
    (ap ["c", "lod0"], .symlink (b "od0/"))
  ] [(ap ["c", "ofg"], (1000, 2000)), (ap ["c", "ff"], (0, 0)), (ap ["c", "fd"], (0, 0))] []
  let mc := { mc0 with
    others := mc0.others.insert (ap ["c", "fo"]) ⟨.fifo, 0o644⟩
    owners := mc0.owners.insert (ap ["c", "fo"]) (0, 0) }
  let mcp := { mc with euid := 0 }
  checkValid "model.chmod" (wc, mc)
  assertTrue "model.chmod.lff.notdir"
    (step wc mc (.chmod (b "/c/lff") 0o600) (.err .notDir)).isSome
  assertTrue "model.chmod.lff.perm"
    (step wc mc (.chmod (b "/c/lff") 0o600) (.err .permissionDenied)).isSome
  assertTrue "model.chmod.lff.no_ok"
    (step wc mc (.chmod (b "/c/lff") 0o600) .unit).isNone
  assertTrue "model.chmod.lfo.notdir"
    (step wc mc (.chmod (b "/c/lfo") 0o600) (.err .notDir)).isSome
  assertTrue "model.chmod.lfo.perm"
    (step wc mc (.chmod (b "/c/lfo") 0o600) (.err .permissionDenied)).isSome
  assertTrue "model.chmod.lfo.no_ok"
    (step wc mc (.chmod (b "/c/lfo") 0o600) .unit).isNone
  assertTrue "model.chmod.foreign.deny"
    ((step wc mc (.chmod (b "/c/ff") 0o600) (.err .permissionDenied)).isSome &&
      (step wc mc (.chmod (b "/c/ff") 0o600) .unit).isNone &&
      (step wc mc (.chmod (b "/c/fd") 0o700) (.err .permissionDenied)).isSome &&
      (step wc mc (.chmod (b "/c/fo") 0o600) (.err .permissionDenied)).isSome)
  assertTrue "model.chmod.foreign.priv"
    ((step wc mcp (.chmod (b "/c/ff") 0o600) .unit (some 0o600)).isSome &&
      (step wc mcp (.chmod (b "/c/fd") 0o700) .unit (some 0o700)).isSome &&
      (step wc mcp (.chmod (b "/c/fo") 0o600) .unit (some 0o600)).isSome)
  assertTrue "model.chmod.lod0.ok"
    (step wc mc (.chmod (b "/c/lod0") 0o700) .unit (some 0o700)).isSome
  assertTrue "model.chmod.obs.err"
    ((step wc mc (.chmod (b "/c/of") 0o10000) (.err .invalidInput) (some 0o644)).isNone &&
      (step wc mc (.chmod (b "bad") 0o644) (.err .invalidInput) (some 0o644)).isNone &&
      (step wc mc (.chmod (b "/c/ff") 0o600) (.err .permissionDenied) (some 0o600)).isNone &&
      (step wc mc (.chmod (b "/c/missing") 0o600) (.err .notFound) (some 0o600)).isNone &&
      (step wc mc (.chmod (b "/c/lff") 0o600) (.err .notDir) (some 0o600)).isNone)
  assertTrue "model.write.obs.err"
    ((step wc mc (.writeFile (b "/c/fd") (b "x")) (.err .isDir) (some 0o644)).isNone &&
      (step wc mc (.writeFile (b "/c/ff") (b "x")) (.err .permissionDenied) (some 0o644)).isNone &&
      (step wc mc (.writeFile (b "bad") (b "x")) (.err .invalidInput) (some 0o644)).isNone)
  assertTrue "model.chmod.obs.unit"
    ((step wc mc (.chmod (b "/c/of") 0o644) .unit (some 0o10000)).isNone &&
      (step wc mc (.chmod (b "/c/of") 0o644) .unit (some 0o600)).isNone &&
      (step wc mc (.chmod (b "/c/of") 0o10000) .unit (some 0o644)).isNone &&
      (step wc mc (.chmod (b "/c/ofg") 0o2755) .unit (some 0o0755)).isSome &&
      (step wc mc (.chmod (b "/c/ofg") 0o2755) .unit (some 0o2755)).isNone &&
      (step wc mc (.chmod (b "/c/of") 0o2755) .unit (some 0o2755)).isSome &&
      (step wc mc (.chmod (b "/c/of") 0o2755) .unit (some 0o0755)).isNone &&
      (step wc mcp (.chmod (b "/c/ofg") 0o2755) .unit (some 0o0755)).isNone &&
      (step wc mc (.chmod (b "/c/of") 0o600) .unit).isSome)
  let (wcwd, mcwd) := mkBase [(ap ["anc"], .dir 0o444), (ap ["anc", "sub"], .dir 0o755)]
    [] [] (cwdPath := ap ["anc", "sub"])
  checkValid "model.short_cwd" (wcwd, mcwd)
  assertTrue "model.short_cwd.live"
    ((step wcwd mcwd .cwd (.bytes (b "/anc/sub"))).isSome &&
      (step wcwd mcwd .cwd (.err .permissionDenied)).isSome &&
      (step wcwd mcwd .cwd (.err .notFound)).isNone &&
      (step wcwd mcwd .cwd (.err .invalidInput)).isNone)
  assertTrue "model.short_cwd.priv"
    ((step wcwd { mcwd with euid := 0 } .cwd (.bytes (b "/anc/sub"))).isSome &&
      (step wcwd { mcwd with euid := 0 } .cwd (.err .permissionDenied)).isNone)
  let mcwdDead := { mcwd with cwd := .dead 0o755 1000 1000 (.live (ap ["anc"])) }
  checkValid "model.short_cwd.dead" (wcwd, mcwdDead)
  assertTrue "model.short_cwd.dead"
    ((step wcwd mcwdDead .cwd (.err .notFound)).isSome &&
      (step wcwd mcwdDead .cwd (.err .permissionDenied)).isSome &&
      (step wcwd mcwdDead .cwd (.bytes (b "/anc/sub"))).isNone &&
      (step wcwd mcwdDead .cwd (.err .invalidInput)).isNone &&
      (step wcwd { mcwdDead with euid := 0 } .cwd (.err .notFound)).isSome &&
      (step wcwd { mcwdDead with euid := 0 } .cwd (.err .permissionDenied)).isNone)
  let (wd1, md1) := mkBase [
    (ap ["base"], .dir 0o755),
    (ap ["base", "anc"], .dir 0o755),
    (ap ["base", "anc", "sub"], .dir 0o755),
    (ap ["base", "f"], .file (b "x") 0o644)
  ] [] [] (cwdPath := ap ["base", "anc", "sub"])
  let some (wd1a, md1a) := step wd1 md1 (.rmdir (b "/base/anc/sub")) .unit
    | throw (IO.userError "model.dead_cwd.rm755")
  checkValid "model.dead_cwd.rm755" (wd1a, md1a)
  assertTrue "model.dead_cwd.755_strict"
    (md1a.cwd == .dead 0o755 1000 1000 (.live (ap ["base", "anc"])) &&
      (step wd1a md1a .cwd (.err .notFound)).isSome &&
      (step wd1a md1a .cwd (.err .permissionDenied)).isNone)
  let some (wd1b, md1b) := step wd1a md1a (.rename (b "/base/anc") (b "/base/other")) .unit
    | throw (IO.userError "model.dead_cwd.ren_par")
  checkValid "model.dead_cwd.ren_par" (wd1b, md1b)
  let some (wd1c, md1c) := step wd1b md1b (.chmod (b "/base/other") 0o444) .unit
    | throw (IO.userError "model.dead_cwd.ch_par")
  checkValid "model.dead_cwd.ch_par" (wd1c, md1c)
  assertTrue "model.dead_cwd.par_444"
    (md1c.cwd == .dead 0o755 1000 1000 (.live (ap ["base", "other"])) &&
      (step wd1c md1c .cwd (.err .permissionDenied)).isSome &&
      (step wd1c { md1c with euid := 0 } .cwd (.err .permissionDenied)).isNone)
  let some (wd1d, md1d) := step wd1c md1c (.rmdir (b "/base/other")) .unit
    | throw (IO.userError "model.dead_cwd.rm_par")
  checkValid "model.dead_cwd.rm_par" (wd1d, md1d)
  assertTrue "model.dead_cwd.par_dead"
    (md1d.cwd == .dead 0o755 1000 1000 (.dead 0o444 1000 1000 (.live (ap ["base"]))) &&
      (step wd1d md1d .cwd (.err .permissionDenied)).isSome &&
      (step wd1d { md1d with euid := 0 } .cwd (.err .permissionDenied)).isNone)
  let (wd2, md2) := mkBase [
    (ap ["base"], .dir 0o755),
    (ap ["base", "anc"], .dir 0o755),
    (ap ["base", "anc", "sub"], .dir 0o000)
  ] [] [] (cwdPath := ap ["base", "anc", "sub"])
  let some (wd2a, md2a) := step wd2 md2 (.rmdir (b "/base/anc/sub")) .unit
    | throw (IO.userError "model.dead_cwd.rm000")
  checkValid "model.dead_cwd.rm000" (wd2a, md2a)
  assertTrue "model.dead_cwd.000_deny"
    ((step wd2a md2a .cwd (.err .permissionDenied)).isSome &&
      (step wd2a { md2a with euid := 0 } .cwd (.err .permissionDenied)).isNone)
  let some (wd2b, md2b) := step wd2a md2a (.mkdir (b "/base/anc/sub")) .unit
    | throw (IO.userError "model.dead_cwd.recreate")
  checkValid "model.dead_cwd.recreate" (wd2b, md2b)
  assertTrue "model.dead_cwd.recreate_deny"
    ((step wd2b md2b .cwd (.err .permissionDenied)).isSome &&
      (step wd2b { md2b with euid := 0 } .cwd (.err .permissionDenied)).isNone)
  let some (wd2c, md2c) := step wd2b md2b (.rmdir (b "/base/anc/sub")) .unit
    | throw (IO.userError "model.dead_cwd.re_rm")
  checkValid "model.dead_cwd.re_rm" (wd2c, md2c)
  assertTrue "model.dead_cwd.re_rm_deny"
    ((step wd2c md2c .cwd (.err .permissionDenied)).isSome &&
      (step wd2c { md2c with euid := 0 } .cwd (.err .permissionDenied)).isNone)
  let (wd3, md3) := mkBase [
    (ap ["base"], .dir 0o755),
    (ap ["base", "src"], .dir 0o755),
    (ap ["base", "dst"], .dir 0o000)
  ] [] [] (cwdPath := ap ["base", "dst"])
  let some (wd3a, md3a) := step wd3 md3 (.rename (b "/base/src") (b "/base/dst")) .unit
    | throw (IO.userError "model.dead_cwd.ren_over_cwd")
  checkValid "model.dead_cwd.ren_over_cwd" (wd3a, md3a)
  assertTrue "model.dead_cwd.ren_over_cwd"
    (md3a.cwd == .dead 0o000 1000 1000 (.live (ap ["base"])) &&
      (step wd3a md3a .cwd (.err .permissionDenied)).isSome &&
      (step wd3a { md3a with euid := 0 } .cwd (.err .permissionDenied)).isNone)
  let (wd4, md4) := mkBase [
    (ap ["base"], .dir 0o755),
    (ap ["base", "src"], .dir 0o755),
    (ap ["base", "anc"], .dir 0o111)
  ] [] [] (cwdPath := ap ["base", "anc", "sub"])
  let md4Dead := { md4 with cwd := .dead 0o755 1000 1000 (.live (ap ["base", "anc"])) }
  checkValid "model.dead_cwd.ren_over_par0" (wd4, md4Dead)
  let some (wd4a, md4a) := step wd4 md4Dead (.rename (b "/base/src") (b "/base/anc")) .unit
    | throw (IO.userError "model.dead_cwd.ren_over_par")
  checkValid "model.dead_cwd.ren_over_par" (wd4a, md4a)
  assertTrue "model.dead_cwd.ren_over_par"
    (md4a.cwd == .dead 0o755 1000 1000 (.dead 0o111 1000 1000 (.live (ap ["base"]))) &&
      (step wd4a md4a .cwd (.err .permissionDenied)).isSome &&
      (step wd4a { md4a with euid := 0 } .cwd (.err .permissionDenied)).isNone)
  let badPar : AbsPath := ⟨[b ""]⟩
  assertTrue "model.dead_cwd.valid"
    (!badPar.isValid &&
      !({ md1 with cwd := .dead 0o10000 1000 1000 (.live (ap ["base"])) }).isValid wd1 &&
      !({ md1 with cwd := .dead 0o755 1000 1000 (.dead 0o10000 1000 1000 (.live (ap ["base"]))) }).isValid wd1 &&
      !({ md1 with cwd := .dead 0o755 1000 1000 (.live (ap ["base", "missing"])) }).isValid wd1 &&
      !({ md1 with cwd := .dead 0o755 1000 1000 (.live (ap ["base", "f"])) }).isValid wd1 &&
      !({ md1 with cwd := .dead 0o755 1000 1000 (.live badPar) }).isValid wd1)
  let (wd5, md5) := mkBase [
    (ap ["base"], .dir 0o755),
    (ap ["base", "a"], .dir 0o755),
    (ap ["base", "a", "b"], .dir 0o755),
    (ap ["base", "a", "b", "c"], .dir 0o755),
    (ap ["base", "src"], .dir 0o755),
    (ap ["base", "f"], .file (b "x") 0o644)
  ] [] [] (cwdPath := ap ["base", "a", "b", "c"])
  let some (wd5a, md5a) := step wd5 md5 (.rmdir (b "/base/a/b/c")) .unit
    | throw (IO.userError "model.dead_cwd.chain_rm_c")
  checkValid "model.dead_cwd.chain_rm_c" (wd5a, md5a)
  assertTrue "model.dead_cwd.chain_755"
    (md5a.cwd == .dead 0o755 1000 1000 (.live (ap ["base", "a", "b"])) &&
      (step wd5a md5a .cwd (.err .notFound)).isSome &&
      (step wd5a md5a .cwd (.err .permissionDenied)).isNone)
  for am in ([0o111, 0o444, 0o000] : List UInt32) do
    let some (wm, mm) := step wd5a md5a (.chmod (b "/base/a") am) .unit
      | throw (IO.userError s!"model.dead_cwd.chain_ch_a_{am}")
    checkValid s!"model.dead_cwd.chain_ch_a_{am}" (wm, mm)
    assertTrue s!"model.dead_cwd.chain_a_deny_{am}"
      ((step wm mm .cwd (.err .permissionDenied)).isSome &&
        (step wm { mm with euid := 0 } .cwd (.err .permissionDenied)).isNone)
  let some (wd5b, md5b) := step wd5a md5a (.rmdir (b "/base/a/b")) .unit
    | throw (IO.userError "model.dead_cwd.chain_rm_b")
  checkValid "model.dead_cwd.chain_rm_b" (wd5b, md5b)
  assertTrue "model.dead_cwd.chain_b_755"
    (md5b.cwd == .dead 0o755 1000 1000 (.dead 0o755 1000 1000 (.live (ap ["base", "a"]))) &&
      (step wd5b md5b .cwd (.err .notFound)).isSome &&
      (step wd5b md5b .cwd (.err .permissionDenied)).isNone)
  let some (wd5c, md5c) := step wd5b md5b (.rename (b "/base/a") (b "/base/x")) .unit
    | throw (IO.userError "model.dead_cwd.chain_ren_a")
  checkValid "model.dead_cwd.chain_ren_a" (wd5c, md5c)
  let some (wd5d, md5d) := step wd5c md5c (.chmod (b "/base/x") 0o111) .unit
    | throw (IO.userError "model.dead_cwd.chain_ch_x")
  checkValid "model.dead_cwd.chain_ch_x" (wd5d, md5d)
  assertTrue "model.dead_cwd.chain_x_111"
    (md5d.cwd == .dead 0o755 1000 1000 (.dead 0o755 1000 1000 (.live (ap ["base", "x"]))) &&
      (step wd5d md5d .cwd (.err .permissionDenied)).isSome &&
      (step wd5d { md5d with euid := 0 } .cwd (.err .permissionDenied)).isNone)
  let some (wd5e, md5e) := step wd5d md5d (.rmdir (b "/base/x")) .unit
    | throw (IO.userError "model.dead_cwd.chain_rm_x")
  checkValid "model.dead_cwd.chain_rm_x" (wd5e, md5e)
  let expectTriple :=
    CwdState.dead 0o755 1000 1000
      (.dead 0o755 1000 1000 (.dead 0o111 1000 1000 (.live (ap ["base"]))))
  assertTrue "model.dead_cwd.chain_triple"
    (md5e.cwd == expectTriple &&
      (step wd5e md5e .cwd (.err .permissionDenied)).isSome &&
      (step wd5e { md5e with euid := 0 } .cwd (.err .permissionDenied)).isNone)
  let some (wd5f, md5f) := step wd5c md5c (.chmod (b "/base/x") 0o444) .unit
    | throw (IO.userError "model.dead_cwd.chain_ch_x444")
  let some (wd5g, md5g) := step wd5f md5f (.rename (b "/base/src") (b "/base/x")) .unit
    | throw (IO.userError "model.dead_cwd.chain_ren_over_x")
  checkValid "model.dead_cwd.chain_ren_over_x" (wd5g, md5g)
  let expectRenOver :=
    CwdState.dead 0o755 1000 1000
      (.dead 0o755 1000 1000 (.dead 0o444 1000 1000 (.live (ap ["base"]))))
  assertTrue "model.dead_cwd.chain_ren_over_x"
    (md5g.cwd == expectRenOver &&
      (step wd5g md5g .cwd (.err .permissionDenied)).isSome &&
      (step wd5g { md5g with euid := 0 } .cwd (.err .permissionDenied)).isNone)
  let (wd6, md6) := mkBase [
    (.root, .dir 0o711),
    (ap ["base"], .dir 0o755),
    (ap ["base", "sub"], .dir 0o755)
  ] [(.root, (0, 0))] [] (cwdPath := ap ["base", "sub"])
  let some (wd6a, md6a) := step wd6 md6 (.rmdir (b "/base/sub")) .unit
    | throw (IO.userError "model.dead_cwd.root_711_rm")
  checkValid "model.dead_cwd.root_711" (wd6a, md6a)
  assertTrue "model.dead_cwd.root_711"
    ((step wd6a md6a .cwd (.err .permissionDenied)).isSome &&
      (step wd6a { md6a with euid := 0 } .cwd (.err .permissionDenied)).isNone)
  let nestBadMode :=
    CwdState.dead 0o755 1000 1000
      (.dead 0o755 1000 1000 (.dead 0o10000 1000 1000 (.live (ap ["base"]))))
  let nestMissing :=
    CwdState.dead 0o755 1000 1000 (.dead 0o755 1000 1000 (.live (ap ["base", "missing"])))
  let nestFile :=
    CwdState.dead 0o755 1000 1000 (.dead 0o755 1000 1000 (.live (ap ["base", "f"])))
  let nestBadPar :=
    CwdState.dead 0o755 1000 1000 (.dead 0o755 1000 1000 (.live badPar))
  assertTrue "model.dead_cwd.valid_nested"
    (!({ md5 with cwd := nestBadMode }).isValid wd5 &&
      !({ md5 with cwd := nestMissing }).isValid wd5 &&
      !({ md5 with cwd := nestFile }).isValid wd5 &&
      !({ md5 with cwd := nestBadPar }).isValid wd5)
  let (wrn, mrn) := mkBase [
    (ap ["f"], .file (b "x") 0o644),
    (ap ["ro"], .dir 0o555),
    (ap ["ro", "x"], .file (b "a") 0o644),
    (ap ["ro", "mp"], .dir 0o755),
    (ap ["sp"], .dir 0o752),
    (ap ["sp", "x"], .file (b "b") 0o644),
    (ap ["st"], .dir 0o1777),
    (ap ["st", "ff"], .file (b "c") 0o644),
    (ap ["mnt"], .dir 0o755),
    (ap ["empty"], .dir 0o755)
  ] [(ap ["sp"], (0, 1000)), (ap ["st"], (0, 0)), (ap ["st", "ff"], (2000, 2000))]
    [ap ["ro", "mp"], ap ["mnt"]]
  checkValid "model.rename_arms" (wrn, mrn)
  assertTrue "model.ren.err_err"
    ((step wrn mrn (.rename (b "/no/a") (b "/f/b")) (.err .notFound)).isSome &&
      (step wrn mrn (.rename (b "/no/a") (b "/f/b")) (.err .notDir)).isSome &&
      (step wrn mrn (.rename (b "/no/a") (b "/f/b")) .unit).isNone)
  assertTrue "model.ren.err_ok"
    ((step wrn mrn (.rename (b "/no/a") (b "/ro/mp")) (.err .notFound)).isSome &&
      (step wrn mrn (.rename (b "/no/a") (b "/ro/mp")) (.err .permissionDenied)).isSome &&
      (step wrn mrn (.rename (b "/no/a") (b "/ro/mp")) (.err .busy)).isSome &&
      (step wrn mrn (.rename (b "/no/a") (b "/st/ff")) (.err .permissionDenied)).isSome &&
      (step wrn mrn (.rename (b "/no/a") (b "/ro/mp")) .unit).isNone)
  assertTrue "model.ren.ok_err"
    ((step wrn mrn (.rename (b "/ro/missing") (b "/f/b")) (.err .notDir)).isSome &&
      (step wrn mrn (.rename (b "/ro/missing") (b "/f/b")) (.err .notFound)).isSome &&
      (step wrn mrn (.rename (b "/ro/missing") (b "/f/b")) (.err .permissionDenied)).isSome &&
      (step wrn mrn (.rename (b "/ro/mp") (b "/f/b")) (.err .busy)).isSome &&
      (step wrn mrn (.rename (b "/st/ff") (b "/f/b")) (.err .permissionDenied)).isSome &&
      (step wrn mrn (.rename (b "/ro/missing") (b "/f/b")) .unit).isNone)
  assertTrue "model.ren.xdev_all"
    ((step wrn mrn (.rename (b "/mnt/missing") (b "/ro/mp")) (.err .crossDevice)).isSome &&
      (step wrn mrn (.rename (b "/mnt/missing") (b "/ro/mp")) (.err .notFound)).isSome &&
      (step wrn mrn (.rename (b "/mnt/missing") (b "/ro/mp")) (.err .permissionDenied)).isSome &&
      (step wrn mrn (.rename (b "/mnt/missing") (b "/ro/mp")) (.err .busy)).isSome &&
      (step wrn mrn (.rename (b "/mnt/missing") (b "/st/ff")) (.err .permissionDenied)).isSome &&
      (step wrn mrn (.rename (b "/mnt/missing") (b "/ro/mp")) .unit).isNone)
  assertTrue "model.ren.self_ro"
    ((step wrn mrn (.rename (b "/ro/x") (b "/ro/x")) .unit).isSome &&
      (step wrn mrn (.rename (b "/ro/x") (b "/ro/x")) (.err .permissionDenied)).isSome)
  assertTrue "model.ren.self_split"
    ((step wrn mrn (.rename (b "/sp/x") (b "/sp/x")) .unit).isSome &&
      (step wrn mrn (.rename (b "/sp/x") (b "/sp/x")) (.err .permissionDenied)).isSome)
  assertTrue "model.ren.self_sticky"
    ((step wrn mrn (.rename (b "/st/ff") (b "/st/ff")) .unit).isSome &&
      (step wrn mrn (.rename (b "/st/ff") (b "/st/ff")) (.err .permissionDenied)).isSome)
  assertTrue "model.ren.self_mp"
    ((step wrn mrn (.rename (b "/ro/mp") (b "/ro/mp")) .unit).isSome &&
      (step wrn mrn (.rename (b "/ro/mp") (b "/ro/mp")) (.err .busy)).isSome &&
      (step wrn mrn (.rename (b "/ro/mp") (b "/ro/mp")) (.err .permissionDenied)).isSome)
  assertTrue "model.ren.self_missing"
    ((step wrn mrn (.rename (b "/ro/missing") (b "/ro/missing")) (.err .notFound)).isSome &&
      (step wrn mrn (.rename (b "/ro/missing") (b "/ro/missing")) (.err .permissionDenied)).isSome &&
      (step wrn mrn (.rename (b "/ro/missing") (b "/ro/missing")) .unit).isNone)
  assertTrue "model.ren.missing_prefix"
    ((step wrn mrn (.rename (b "/empty/missing") (b "/empty")) (.err .notFound)).isSome &&
      (step wrn mrn (.rename (b "/empty/missing") (b "/empty")) (.err .notEmpty)).isNone &&
      (step wrn mrn (.rename (b "/empty/missing") (b "/empty")) .unit).isNone)
  let (wme, mme0) := mkBase [
    (ap ["ro"], .dir 0o555),
    (ap ["ro", "f0"], .file (b "z") 0o000),
    (ap ["ro", "d0"], .dir 0o000),
    (ap ["ro", "lf"], .symlink (b "f0/")),
    (ap ["ro", "lo"], .symlink (b "o0/")),
    (ap ["ro", "lm"], .symlink (b "missing/")),
    (ap ["ro", "lmm"], .symlink (b "missing/x/")),
    (ap ["st"], .dir 0o1777),
    (ap ["st", "lfo"], .symlink (b "fo/"))
  ] [(ap ["st"], (0, 0))] []
  let mme := { mme0 with
    others := (mme0.others.insert (ap ["ro", "o0"]) ⟨.fifo, 0o000⟩).insert
      (ap ["st", "fo"]) ⟨.fifo, 0o666⟩
    owners := (mme0.owners.insert (ap ["ro", "o0"]) (1000, 1000)).insert (ap ["st", "fo"]) (2000, 2000) }
  checkValid "model.multi_err" (wme, mme)
  assertTrue "model.mkdir.multi"
    ((step wme mme (.mkdir (b "/ro/f0")) (.err .alreadyExists)).isSome &&
      (step wme mme (.mkdir (b "/ro/f0")) (.err .permissionDenied)).isSome &&
      (step wme mme (.mkdir (b "/ro/f0")) .unit).isNone)
  assertTrue "model.unlink.multi"
    ((step wme mme (.unlink (b "/ro/missing")) (.err .notFound)).isSome &&
      (step wme mme (.unlink (b "/ro/missing")) (.err .permissionDenied)).isSome &&
      (step wme mme (.unlink (b "/ro/missing")) .unit).isNone)
  assertTrue "model.rmdir.multi"
    ((step wme mme (.rmdir (b "/ro/missing")) (.err .notFound)).isSome &&
      (step wme mme (.rmdir (b "/ro/missing")) (.err .permissionDenied)).isSome &&
      (step wme mme (.rmdir (b "/ro/missing")) .unit).isNone)
  assertTrue "model.listdir.multi"
    ((step wme mme (.listDir (b "/ro/f0")) (.err .notDir)).isSome &&
      (step wme mme (.listDir (b "/ro/f0")) (.err .permissionDenied)).isSome &&
      (step wme mme (.listDir (b "/ro/f0")) (.entries #[])).isNone)
  assertTrue "model.read.file_trail"
    ((step wme mme (.readFile (b "/ro/lf")) (.err .notDir)).isSome &&
      (step wme mme (.readFile (b "/ro/lf")) (.err .permissionDenied)).isSome &&
      (step wme mme (.readFile (b "/ro/lf")) (.bytes (b "z"))).isNone)
  assertTrue "model.read.other_trail"
    ((step wme mme (.readFile (b "/ro/lo")) (.err .invalidInput)).isSome &&
      (step wme mme (.readFile (b "/ro/lo")) (.err .notDir)).isSome &&
      (step wme mme (.readFile (b "/ro/lo")) (.err .permissionDenied)).isSome)
  assertTrue "model.write.dir_perm"
    ((step wme mme (.writeFile (b "/ro/d0") (b "a")) (.err .isDir)).isSome &&
      (step wme mme (.writeFile (b "/ro/d0") (b "a")) (.err .permissionDenied)).isSome &&
      (step wme mme (.writeFile (b "/ro/d0") (b "a")) .unit).isNone)
  assertTrue "model.write.file_trail"
    ((step wme mme (.writeFile (b "/ro/lf") (b "a")) (.err .isDir)).isSome &&
      (step wme mme (.writeFile (b "/ro/lf") (b "a")) (.err .notDir)).isSome &&
      (step wme mme (.writeFile (b "/ro/lf") (b "a")) (.err .permissionDenied)).isSome &&
      (step wme mme (.writeFile (b "/ro/lf") (b "a")) .unit).isNone)
  assertTrue "model.write.missing_trail"
    ((step wme mme (.writeFile (b "/ro/lm") (b "a")) (.err .isDir)).isSome &&
      (step wme mme (.writeFile (b "/ro/lm") (b "a")) (.err .notFound)).isSome &&
      (step wme mme (.writeFile (b "/ro/lm") (b "a")) (.err .notDir)).isSome &&
      (step wme mme (.writeFile (b "/ro/lm") (b "a")) (.err .permissionDenied)).isSome &&
      (step wme mme (.writeFile (b "/ro/lm") (b "a")) .unit).isNone)
  assertTrue "model.write.other_trail"
    ((step wme mme (.writeFile (b "/ro/lo") (b "a")) (.err .invalidInput)).isSome &&
      (step wme mme (.writeFile (b "/ro/lo") (b "a")) (.err .isDir)).isSome &&
      (step wme mme (.writeFile (b "/ro/lo") (b "a")) (.err .notDir)).isSome &&
      (step wme mme (.writeFile (b "/ro/lo") (b "a")) (.err .permissionDenied)).isSome &&
      (step wme mme (.writeFile (b "/st/lfo") (b "a")) (.err .invalidInput)).isSome &&
      (step wme mme (.writeFile (b "/st/lfo") (b "a")) (.err .permissionDenied)).isSome &&
      (step wme mme (.writeFile (b "/ro/lo") (b "a")) .unit).isNone)
  assertTrue "model.write.mid_trail"
    ((step wme mme (.writeFile (b "/ro/lmm") (b "a")) (.err .notFound)).isSome &&
      (step wme mme (.writeFile (b "/ro/lmm") (b "a")) (.err .isDir)).isSome &&
      (step wme mme (.writeFile (b "/ro/lmm") (b "a")) .unit).isNone)
  let (wdac, mdacEgid) := mkBase [
    (ap ["d750"], .dir 0o750),
    (ap ["f640"], .file (b "a") 0o640),
    (ap ["f664"], .file (b "b") 0o664),
    (ap ["f044"], .file (b "c") 0o044)
  ] [(ap ["d750"], (0, 2000)), (ap ["f640"], (0, 2000)), (ap ["f664"], (0, 2000))]
    [] (egid := 2000)
  let mdacSupp := { mdacEgid with egid := 1000, groups := ({} : Std.HashSet UInt32).insert 2000 }
  let mdacOth := { mdacEgid with egid := 1000, groups := ({} : Std.HashSet UInt32).insert 3000 }
  checkValid "model.dac" (wdac, mdacEgid)
  for (tag, md) in [("egid", mdacEgid), ("supp", mdacSupp)] do
    assertTrue s!"model.dac.{tag}"
      ((step wdac md (.listDir (b "/d750")) (.entries #[])).isSome &&
        (step wdac md (.listDir (b "/d750")) (.err .permissionDenied)).isNone &&
        (step wdac md (.readFile (b "/f640")) (.bytes (b "a"))).isSome &&
        (step wdac md (.readFile (b "/f640")) (.err .permissionDenied)).isNone &&
        (step wdac md (.writeFile (b "/f640") (b "x")) (.err .permissionDenied)).isSome &&
        (step wdac md (.writeFile (b "/f640") (b "x")) .unit).isNone &&
        (step wdac md (.writeFile (b "/f664") (b "x")) .unit).isSome &&
        (step wdac md (.writeFile (b "/f664") (b "x")) (.err .permissionDenied)).isNone)
  assertTrue "model.dac.other"
    ((step wdac mdacOth (.listDir (b "/d750")) (.err .permissionDenied)).isSome &&
      (step wdac mdacOth (.listDir (b "/d750")) (.entries #[])).isNone &&
      (step wdac mdacOth (.readFile (b "/f640")) (.err .permissionDenied)).isSome &&
      (step wdac mdacOth (.readFile (b "/f640")) (.bytes (b "a"))).isNone &&
      (step wdac mdacOth (.readFile (b "/f664")) (.bytes (b "b"))).isSome &&
      (step wdac mdacOth (.readFile (b "/f664")) (.err .permissionDenied)).isNone &&
      (step wdac mdacOth (.writeFile (b "/f664") (b "x")) (.err .permissionDenied)).isSome &&
      (step wdac mdacOth (.writeFile (b "/f664") (b "x")) .unit).isNone &&
      (step wdac mdacEgid (.readFile (b "/f044")) (.err .permissionDenied)).isSome &&
      (step wdac mdacEgid (.readFile (b "/f044")) (.bytes (b "c"))).isNone)
  let mut walkNodes : List (AbsPath × Node) := [
    (ap ["st"], .dir 0o1777),
    (ap ["dir"], .dir 0o755),
    (ap ["dir", "f"], .file (b "ok") 0o644),
    (ap ["st", "sl"], .symlink (b "/dir")),
    (ap ["st", "sl_par"], .symlink (b "/dir")),
    (ap ["st", "sl_own"], .symlink (b "/dir")),
    (ap ["dir", "outer_dot"], .symlink (b "/st/sl/.")),
    (ap ["dir", "outer_trail"], .symlink (b "/st/sl")),
    (ap ["dir", "c1"], .symlink (b "/st/sl"))
  ]
  for i in [2 : 41] do
    walkNodes := walkNodes ++ [(ap ["dir", s!"c{i}"], .symlink (b s!"/dir/c{i - 1}"))]
  let (ww, mw) := mkBase walkNodes
    [(ap ["st"], (0, 0)), (ap ["st", "sl"], (2000, 2000)), (ap ["st", "sl_par"], (0, 0))] []
  let mwp := { mw with euid := 0 }
  checkValid "model.walk_trailing" (ww, mw)
  let midOk (m : HostMeta) : Bool :=
    (step ww m (.readFile (b "/st/sl/f")) (.bytes (b "ok"))).isSome &&
      (step ww m (.readFile (b "/st/sl/f")) (.err .permissionDenied)).isSome &&
      (step ww m (.readFile (b "/st/sl/f")) (.err .notFound)).isNone
  assertTrue "model.walk.mid" (midOk mw && midOk mwp)
  assertTrue "model.walk.parent_mkdir"
    ((step ww mw (.mkdir (b "/st/sl/new")) .unit).isSome &&
      (step ww mw (.mkdir (b "/st/sl/new")) (.err .permissionDenied)).isSome)
  let rpOk := match resolveParent ww mw [b "st", b "sl"] (b "missing") with
    | .ok par _ _ _ mp => par == ap ["dir"] && mp
    | .err _ _ _ => false
  let renMay (src dst : String) (alt : Outcome) : Bool :=
    (step ww mw (.rename (b src) (b dst)) alt).isSome &&
      (step ww mw (.rename (b src) (b dst)) (.err .permissionDenied)).isSome
  assertTrue "model.walk.parent_rename"
    (rpOk &&
      renMay "/st/sl/missing" "/dir/g" (.err .notFound) &&
      renMay "/st/sl/f" "/st/sl/f" .unit &&
      renMay "/st/sl/no/a" "/dir/no/b" (.err .notFound) &&
      renMay "/st/sl/no/a" "/dir/g" (.err .notFound) &&
      renMay "/st/sl/missing" "/dir/no/b" (.err .notFound) &&
      renMay "/dir/missing" "/st/sl/no/b" (.err .notFound) &&
      renMay "/dir/f" "/st/sl/f" .unit &&
      renMay "/dir/f" "/st/sl/g" .unit)
  assertTrue "model.walk.outer_dot"
    ((step ww mw (.stat (b "/dir/outer_dot")) (.info (.dir 0o755))).isSome &&
      (step ww mw (.stat (b "/dir/outer_dot")) (.err .permissionDenied)).isSome)
  assertTrue "model.walk.nofollow_no_deny"
    ((step ww mw (.lstat (b "/st/sl")) (.info (.symlink 4))).isSome &&
      (step ww mw (.lstat (b "/st/sl")) (.err .permissionDenied)).isNone &&
      (step ww mw (.readLink (b "/st/sl")) (.bytes (b "/dir"))).isSome &&
      (step ww mw (.readLink (b "/st/sl")) (.err .permissionDenied)).isNone &&
      (step ww mw (.mkdir (b "/st/sl")) (.err .alreadyExists)).isSome &&
      (step ww mw (.mkdir (b "/st/sl")) (.err .permissionDenied)).isNone &&
      (step ww mw (.symlink (b "t") (b "/st/sl")) (.err .alreadyExists)).isSome &&
      (step ww mw (.symlink (b "t") (b "/st/sl")) (.err .permissionDenied)).isNone &&
      (step ww mwp (.unlink (b "/st/sl")) .unit).isSome &&
      (step ww mwp (.unlink (b "/st/sl")) (.err .permissionDenied)).isNone &&
      (step ww mw (.unlink (b "/st/sl")) (.err .permissionDenied)).isSome &&
      (step ww mw (.unlink (b "/st/sl")) .unit).isNone &&
      (step ww mw (.lstat (b "/st/sl/f")) (.info (.file 2 0o644))).isSome &&
      (step ww mw (.lstat (b "/st/sl/f")) (.err .permissionDenied)).isSome &&
      (step ww mw (.readLink (b "/st/sl/f")) (.err .invalidInput)).isSome &&
      (step ww mw (.readLink (b "/st/sl/f")) (.err .permissionDenied)).isSome)
  assertTrue "model.walk.trailing_deny"
    ((step ww mw (.stat (b "/st/sl")) (.err .permissionDenied)).isSome &&
      (step ww mw (.stat (b "/st/sl")) (.info (.dir 0o755))).isNone &&
      (step ww mwp (.stat (b "/st/sl")) (.err .permissionDenied)).isSome &&
      (step ww mwp (.stat (b "/st/sl")) (.info (.dir 0o755))).isNone &&
      (step ww mw (.stat (b "/dir/outer_trail")) (.err .permissionDenied)).isSome &&
      (step ww mw (.stat (b "/dir/outer_trail")) (.info (.dir 0o755))).isNone &&
      (step ww mwp (.stat (b "/dir/outer_trail")) (.err .permissionDenied)).isSome &&
      (step ww mwp (.stat (b "/dir/outer_trail")) (.info (.dir 0o755))).isNone)
  let mwNoProt := { mw with protectedSymlinks := false }
  assertTrue "model.walk.exempt"
    ((step ww mw (.stat (b "/st/sl_par")) (.info (.dir 0o755))).isSome &&
      (step ww mw (.stat (b "/st/sl_par")) (.err .permissionDenied)).isNone &&
      (step ww mw (.stat (b "/st/sl_own")) (.info (.dir 0o755))).isSome &&
      (step ww mw (.stat (b "/st/sl_own")) (.err .permissionDenied)).isNone &&
      (step ww mwNoProt (.stat (b "/st/sl")) (.info (.dir 0o755))).isSome &&
      (step ww mwNoProt (.stat (b "/st/sl")) (.err .permissionDenied)).isNone &&
      (step ww mw (.readFile (b "/st/sl_par/f")) (.bytes (b "ok"))).isSome &&
      (step ww mw (.readFile (b "/st/sl_par/f")) (.err .permissionDenied)).isNone &&
      (step ww mw (.readFile (b "/st/sl_own/f")) (.bytes (b "ok"))).isSome &&
      (step ww mw (.readFile (b "/st/sl_own/f")) (.err .permissionDenied)).isNone &&
      (step ww mwNoProt (.readFile (b "/st/sl/f")) (.bytes (b "ok"))).isSome &&
      (step ww mwNoProt (.readFile (b "/st/sl/f")) (.err .permissionDenied)).isNone)
  assertTrue "model.walk.fuel0"
    ((step ww mw (.stat (b "/dir/c40")) (.err .symlinkLoop)).isSome &&
      (step ww mw (.stat (b "/dir/c40")) (.err .permissionDenied)).isSome &&
      (step ww mw (.stat (b "/dir/c40/f")) (.err .symlinkLoop)).isSome &&
      (step ww mw (.stat (b "/dir/c40/f")) (.err .permissionDenied)).isSome &&
      (step ww mwNoProt (.stat (b "/dir/c40/f")) (.err .symlinkLoop)).isSome &&
      (step ww mwNoProt (.stat (b "/dir/c40/f")) (.err .permissionDenied)).isNone)
  let (wp, mp0) := mkBase [
    (ap ["stw"], .dir 0o1777),
    (ap ["stg"], .dir 0o1775),
    (ap ["stn"], .dir 0o1755),
    (ap ["stw", "f"], .file (b "") 0o666),
    (ap ["stg", "f"], .file (b "") 0o666),
    (ap ["stw", "f_par"], .file (b "") 0o666),
    (ap ["stw", "f_own"], .file (b "") 0o666)
  ] [(ap ["stw"], (0, 0)), (ap ["stg"], (0, 0)), (ap ["stn"], (0, 0)),
     (ap ["stw", "f"], (2000, 2000)), (ap ["stg", "f"], (2000, 2000)),
     (ap ["stw", "f_par"], (0, 0))] []
  let otherSpecs : List (AbsPath × OtherEntry × (UInt32 × UInt32)) := [
    (ap ["stw", "o"], ⟨.fifo, 0o666⟩, (2000, 2000)),
    (ap ["stw", "s"], ⟨.special, 0o666⟩, (2000, 2000)),
    (ap ["stg", "o"], ⟨.fifo, 0o666⟩, (2000, 2000)),
    (ap ["stg", "s"], ⟨.special, 0o666⟩, (2000, 2000)),
    (ap ["stn", "o"], ⟨.fifo, 0o666⟩, (2000, 2000)),
    (ap ["stn", "s"], ⟨.special, 0o666⟩, (2000, 2000)),
    (ap ["stw", "o_par"], ⟨.fifo, 0o666⟩, (0, 0)),
    (ap ["stw", "s_par"], ⟨.special, 0o666⟩, (0, 0)),
    (ap ["stw", "o_own"], ⟨.fifo, 0o666⟩, (1000, 1000)),
    (ap ["stw", "s_own"], ⟨.special, 0o666⟩, (1000, 1000))
  ]
  let mp := otherSpecs.foldl (init := mp0) fun acc (p, oe, own) =>
    { acc with others := acc.others.insert p oe, owners := acc.owners.insert p own }
  checkValid "model.prot_sticky" (wp, mp)
  let mpR0 := { mp with protectedRegular := 0 }
  let mpR1 := { mp with protectedRegular := 1 }
  let mpR2 := { mp with protectedRegular := 2 }
  assertTrue "model.prot_reg"
    ((step wp mpR0 (.writeFile (b "/stw/f") (b "x")) .unit).isSome &&
      (step wp mpR0 (.writeFile (b "/stw/f") (b "x")) (.err .permissionDenied)).isNone &&
      (step wp mpR0 (.writeFile (b "/stg/f") (b "x")) .unit).isSome &&
      (step wp mpR1 (.writeFile (b "/stw/f") (b "x")) (.err .permissionDenied)).isSome &&
      (step wp mpR1 (.writeFile (b "/stw/f") (b "x")) .unit).isNone &&
      (step wp { mpR1 with euid := 0 } (.writeFile (b "/stw/f") (b "x")) (.err .permissionDenied)).isSome &&
      (step wp { mpR1 with euid := 0 } (.writeFile (b "/stw/f") (b "x")) .unit).isNone &&
      (step wp mpR1 (.writeFile (b "/stg/f") (b "x")) .unit).isSome &&
      (step wp mpR1 (.writeFile (b "/stg/f") (b "x")) (.err .permissionDenied)).isNone &&
      (step wp mpR2 (.writeFile (b "/stg/f") (b "x")) (.err .permissionDenied)).isSome &&
      (step wp mpR2 (.writeFile (b "/stg/f") (b "x")) .unit).isNone &&
      (step wp { mpR2 with euid := 0 } (.writeFile (b "/stg/f") (b "x")) (.err .permissionDenied)).isSome &&
      (step wp { mpR2 with euid := 0 } (.writeFile (b "/stg/f") (b "x")) .unit).isNone &&
      (step wp mpR2 (.writeFile (b "/stw/f_par") (b "x")) .unit).isSome &&
      (step wp mpR2 (.writeFile (b "/stw/f_par") (b "x")) (.err .permissionDenied)).isNone &&
      (step wp mpR2 (.writeFile (b "/stw/f_own") (b "x")) .unit).isSome &&
      (step wp mpR2 (.writeFile (b "/stw/f_own") (b "x")) (.err .permissionDenied)).isNone)
  let checkOther (m : HostMeta) (raw : String) (wantDeny : Bool) : Bool :=
    (step wp m (.writeFile (b raw) (b "x")) (.err .permissionDenied)).isSome == wantDeny &&
      (step wp m (.writeFile (b raw) (b "x")) (.err .invalidInput)).isSome &&
      (step wp m (.writeFile (b raw) (b "x")) .unit).isNone
  let stickyDirs := [("stw", true, true), ("stg", false, true), ("stn", false, false)]
  let mut protOtherOk := true
  for lvl in ([0, 1, 2] : List UInt8) do
    for uid in ([1000, 0] : List UInt32) do
      let m := { mp with protectedFifos := lvl, euid := uid }
      for (dir, isW, isG) in stickyDirs do
        let fifoDeny := lvl > 0 && (isW || (lvl >= 2 && isG))
        protOtherOk := protOtherOk &&
          checkOther m s!"/{dir}/o" fifoDeny &&
          checkOther m s!"/{dir}/s" isW
      protOtherOk := protOtherOk &&
        checkOther m "/stw/o_par" false &&
        checkOther m "/stw/s_par" false
    let mU := { mp with protectedFifos := lvl, euid := 1000 }
    let mR := { mp with protectedFifos := lvl, euid := 0 }
    protOtherOk := protOtherOk &&
      checkOther mU "/stw/o_own" false &&
      checkOther mU "/stw/s_own" false &&
      checkOther mR "/stw/o_own" (lvl > 0) &&
      checkOther mR "/stw/s_own" true
  let chmodKeepsKind (m : HostMeta) (raw : String) (p : AbsPath) (k : OtherKind) : Bool :=
    (step wp m (.chmod (b raw) 0o600) .unit).bind (fun (_, m') => m'.others.get? p) ==
      some ⟨k, 0o600⟩
  let mpPriv := { mp with euid := 0 }
  assertTrue "model.prot_other"
    (protOtherOk &&
      chmodKeepsKind mpPriv "/stw/o" (ap ["stw", "o"]) .fifo &&
      chmodKeepsKind mpPriv "/stw/s" (ap ["stw", "s"]) .special &&
      chmodKeepsKind mp "/stw/o_own" (ap ["stw", "o_own"]) .fifo &&
      chmodKeepsKind mp "/stw/s_own" (ap ["stw", "s_own"]) .special)
  let mcSupp := { mc with groups := ({} : Std.HashSet UInt32).insert 2000 }
  let chmodModeOf (m : HostMeta) (raw : ByteArray) (p : AbsPath) : Option UInt32 :=
    (step wc m (.chmod raw 0o2755) .unit).bind fun (w', m') => modeAt? w' m' p
  assertTrue "model.chmod.default_mode"
    (chmodModeOf mc (b "/c/ofg") (ap ["c", "ofg"]) == some 0o0755 &&
      chmodModeOf mc (b "/c/of") (ap ["c", "of"]) == some 0o2755 &&
      chmodModeOf mcSupp (b "/c/ofg") (ap ["c", "ofg"]) == some 0o2755 &&
      chmodModeOf mcp (b "/c/ofg") (ap ["c", "ofg"]) == some 0o2755)
  let mpRoot := { mp with euid := 0 }
  assertTrue "model.owners.isolation"
    (ownerOf mpRoot (ap ["stw", "f_own"]) == (1000, 1000) &&
      (step wp mpRoot (.writeFile (b "/stw/f_own") (b "x")) (.err .permissionDenied)).isSome &&
      (step wp mpRoot (.writeFile (b "/stw/f_own") (b "x")) .unit).isNone)
  assertTrue "model.owners.valid"
    (!({ mp with owners := mp.owners.erase (ap ["stw", "f"]) }).isValid wp &&
      !({ mp with owners := mp.owners.erase (ap ["stw", "o"]) }).isValid wp &&
      !({ mp with owners := mp.owners.insert (ap ["ghost"]) (0, 0) }).isValid wp &&
      !({ mp with protectedRegular := 3 }).isValid wp &&
      !({ mp with protectedFifos := 3 }).isValid wp)
  let (wcr, mcr) := mkBase [
    (ap ["sg"], .dir 0o2775),
    (ap ["pl"], .dir 0o775)
  ] [(ap ["sg"], (0, 2000)), (ap ["pl"], (0, 2000))] [] (groups := [2000])
  checkValid "model.created_owner" (wcr, mcr)
  let createdOf (op : Op) (p : AbsPath) : Option (UInt32 × UInt32) :=
    (step wcr mcr op .unit).bind fun (_, m') => m'.owners.get? p
  assertTrue "model.created_owner.sgid"
    (createdOf (.writeFile (b "/sg/f") (b "x")) (ap ["sg", "f"]) == some (1000, 2000) &&
      createdOf (.mkdir (b "/sg/d")) (ap ["sg", "d"]) == some (1000, 2000) &&
      createdOf (.symlink (b "t") (b "/sg/l")) (ap ["sg", "l"]) == some (1000, 2000))
  assertTrue "model.created_owner.plain"
    (createdOf (.writeFile (b "/pl/f") (b "x")) (ap ["pl", "f"]) == some (1000, 1000) &&
      createdOf (.mkdir (b "/pl/d")) (ap ["pl", "d"]) == some (1000, 1000) &&
      createdOf (.symlink (b "t") (b "/pl/l")) (ap ["pl", "l"]) == some (1000, 1000))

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
    env ← execExpect "bad.symlink" env (.symlink (b "t") bp) (.err .invalidInput)
    env ← execExpect "bad.readlink" env (.readLink bp) (.err .invalidInput)
    env ← execExpect "bad.chmod" env (.chmod bp 0o644) (.err .invalidInput)
  env ← execExpect "root.mkdir" env (.mkdir (b "/")) (.err .invalidInput)
  env ← execExpect "root.unlink" env (.unlink (b "/")) (.err .invalidInput)
  env ← execExpect "root.rmdir" env (.rmdir (b "/")) (.err .invalidInput)
  env ← execExpect "root.ren.s" env (.rename (b "/") (join sandbox (b "z"))) (.err .invalidInput)
  env ← execExpect "root.ren.d" env (.rename (join sandbox (b "z")) (b "/")) (.err .invalidInput)
  env ← execExpect "root.symlink" env (.symlink (b "t") (b "/")) (.err .invalidInput)
  execExpect "root.readlink" env (.readLink (b "/")) (.err .invalidInput)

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

private def runSymlinks (sandbox : ByteArray) (env0 : Env) (priv : Bool) : IO Env := do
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
  env ← execExpect "sym.td.s" env (.stat lTrailD) (.info (.dir (expectDirMode env sDir 0o755)))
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
  env ← execExpect "sym.rl.rel" env (.readLink lRel) (.bytes (b "./sub/../target"))
  env ← execExpect "sym.rl.abs" env (.readLink lAbs) (.bytes sFile)
  env ← execExpect "sym.rl.tf" env (.readLink lTrailF) (.bytes (b "target/"))
  env ← execExpect "sym.rl.dang" env (.readLink lDang) (.bytes (b "created_via_link"))
  env ← execExpect "sym.rl.self" env (.readLink lSelf) (.bytes (b "l_self"))
  env ← execExpect "sym.rl.file" env (.readLink sFile) (.err .invalidInput)
  env ← execExpect "sym.rl.dir" env (.readLink sSub) (.err .invalidInput)
  env ← execExpect "sym.rl.missing" env (.readLink (join sDir (b "no_such"))) (.err .notFound)
  env ← execExpect "sym.rl.notdir" env (.readLink (join sFile (b "x"))) (.err .notDir)
  env ← execExpect "sym.rl.loop" env (.readLink (join lSelf (b "x"))) (.err .symlinkLoop)
  let t300 := repByte 0x7a 300
  let t4095 := repByte 0x61 4095
  let tRaw : ByteArray := ⟨#[0x80, 0xff, 0x61]⟩
  let l300 := join sDir (b "l_300")
  let l4095 := join sDir (b "l_4095")
  let lRaw := join sDir (b "l_raw")
  let lBad := join sDir (b "l_bad")
  env ← execExpect "sym.300.mk" env (.symlink t300 l300) .unit
  env ← execExpect "sym.300.rl" env (.readLink l300) (.bytes t300)
  env ← execExpect "sym.4095.mk" env (.symlink t4095 l4095) .unit
  env ← execExpect "sym.4095.rl" env (.readLink l4095) (.bytes t4095)
  env ← execExpect "sym.raw.mk" env (.symlink tRaw lRaw) .unit
  env ← execExpect "sym.raw.rl" env (.readLink lRaw) (.bytes tRaw)
  env ← execExpect "sym.bad.empty" env (.symlink (b "") lBad) (.err .invalidInput)
  env ← execExpect "sym.bad.4096" env (.symlink (repByte 0x61 4096) lBad) (.err .invalidInput)
  env ← execExpect "sym.bad.nul" env (.symlink ⟨#[0x61, 0, 0x62]⟩ lBad) (.err .invalidInput)
  env ← execExpect "sym.err.notdir" env (.symlink (b "t") (join sFile (b "x"))) (.err .notDir)
  env ← execExpect "sym.err.missing" env
    (.symlink (b "t") (join (join sDir (b "no_par")) (b "x"))) (.err .notFound)
  env ← execExpect "sym.err.loop" env (.symlink (b "t") (join lSelf (b "x"))) (.err .symlinkLoop)
  let roSym := join sDir (b "ro555")
  let roF := join roSym (b "f")
  let roD := join roSym (b "d")
  let roDang := join roSym (b "dang")
  let roLoop := join roSym (b "loop")
  let roFifo := join roSym (b "fifo")
  env ← execExpect "sym.ro.mk" env (.mkdir roSym) .unit
  env ← execExpect "sym.ro.f" env (.writeFile roF (b "x")) .unit
  env ← execExpect "sym.ro.d" env (.mkdir roD) .unit
  env ← execExpect "sym.ro.dang" env (.symlink (b "nope") roDang) .unit
  env ← execExpect "sym.ro.loop" env (.symlink (b "loop") roLoop) .unit
  env ← setupFifo "sym.ro.fifo" env roFifo 0o644
  (env, _) ← setupChmod "sym.ro.555" env roSym 0o555
  env ← execExpect "sym.ro.dup.f" env (.symlink (b "t") roF) (.err .alreadyExists)
  env ← execExpect "sym.ro.dup.d" env (.symlink (b "t") roD) (.err .alreadyExists)
  env ← execExpect "sym.ro.dup.dang" env (.symlink (b "t") roDang) (.err .alreadyExists)
  env ← execExpect "sym.ro.dup.loop" env (.symlink (b "t") roLoop) (.err .alreadyExists)
  env ← execExpect "sym.ro.dup.fifo" env (.symlink (b "t") roFifo) (.err .alreadyExists)
  env ← execExpect "sym.ro.new" env (.symlink (b "t") (join roSym (b "new")))
    (if priv then .unit else .err .permissionDenied)
  (env, _) ← setupChmod "sym.ro.755" env roSym 0o755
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
  env ← execExpect "chain.41.ls" env (.lstat (join cDir (b "h41"))) (.info (.symlink 3))
  env ← execExpect "chain.41.rl" env (.readLink (join cDir (b "h41"))) (.bytes (b "h40"))
  execExpect "chain.41.rl_mid" env (.readLink (join (join cDir (b "h41")) (b "x")))
    (.err .symlinkLoop)

private def runPerms (sandbox : ByteArray) (env0 : Env) (priv : Bool) : IO Env := do
  let mut env := env0
  let pDir := join sandbox (b "perm")
  env ← execExpect "perm.mkdir" env (.mkdir pDir) .unit
  if !priv then
    let pf := join pDir (b "f")
    env ← execExpect "perm.wf" env (.writeFile pf (b "secret")) .unit
    (env, _) ← setupChmod "perm.f000" env pf 0o000
    env ← execExpect "perm.f000.r" env (.readFile pf) (.err .permissionDenied)
    env ← execExpect "perm.f000.w" env (.writeFile pf (b "z")) (.err .permissionDenied)
    env ← execExpect "perm.f000.s" env (.stat pf) (.info (.file 6 0o000))
    env ← execExpect "perm.f000.rl" env (.readLink pf) (.err .invalidInput)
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
    env ← execExpect "perm.000.rl_dir" env (.readLink roDir) (.err .invalidInput)
    env ← execExpect "perm.000.rl_child" env (.readLink roChild) (.err .permissionDenied)
    (env, _) ← setupChmod "perm.ro.755" env roDir 0o755
    let roLink := join roDir (b "sl")
    env ← execExpect "perm.ro.sl" env (.symlink (b "c") roLink) .unit
    (env, _) ← setupChmod "perm.ro.sl111" env roDir 0o111
    env ← execExpect "perm.111.rl" env (.readLink roLink) (.bytes (b "c"))
    (env, _) ← setupChmod "perm.ro.sl444" env roDir 0o444
    env ← execExpect "perm.444.rl" env (.readLink roLink) (.err .permissionDenied)
    (env, _) ← setupChmod "perm.ro.sl755" env roDir 0o755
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
  env ← execExpect "perm.sgsub.s" env (.stat sgSub) (.info (.dir wantMode))
  let sgGrpDir := join pDir (b "sggrp")
  env ← execExpect "perm.sggrp.mk" env (.mkdir sgGrpDir) .unit
  let some sgGrpAbs := parseCanonical? sgGrpDir
    | throw (IO.userError "perm.sggrp: bad path")
  let curGid := (ownerOf env.2 sgGrpAbs).2
  let sorted := env.2.groups.toArray.qsort (· < ·)
  let cands :=
    sorted.filter (fun g => g != env.2.egid && g != curGid) ++
    sorted.filter (fun g => g != env.2.egid && g == curGid)
  let mut chosen? : Option UInt32 := none
  for g in cands do
    if ← rawChgrp sgGrpDir g then
      chosen? := some g
      break
  if let some g := chosen? then
    let some (gm, guid, ggid) ← rawLstatMeta sgGrpDir
      | throw (IO.userError "perm.sggrp: lstat after chgrp")
    assertTrue "perm.sggrp.owner" (guid == env.2.euid && ggid == g)
    assertTrue "perm.sggrp.mode" (modeAt? env.1 env.2 sgGrpAbs == some gm)
    env := (env.1, { env.2 with owners := env.2.owners.insert sgGrpAbs (guid, ggid) })
    checkValid "perm.sggrp.chgrp" env
    (env, _) ← setupChmod "perm.sggrp.m" env sgGrpDir 0o2755
    env ← execExpect "perm.sggrp.sub" env (.mkdir (join sgGrpDir (b "sub"))) .unit
    env ← execExpect "perm.sggrp.f" env (.writeFile (join sgGrpDir (b "f")) (b "g")) .unit
    env ← execExpect "perm.sggrp.l" env (.symlink (b "f") (join sgGrpDir (b "l"))) .unit
    for name in [b "sub", b "f", b "l"] do
      let childAbs : AbsPath := ⟨sgGrpAbs.segments ++ [name]⟩
      assertTrue "perm.sggrp.child_owner"
        (env.2.owners.get? childAbs == some (env.2.euid, g))
  pure env

private def runFifoAndCwd (sandbox : ByteArray) (env0 : Env) (priv : Bool) : IO Env := do
  let mut env ← setupUmask env0 0o077
  let uFile := join sandbox (b "umask_f")
  let uDir := join sandbox (b "umask_d")
  env ← execExpect "umask.wf" env (.writeFile uFile (b "u")) .unit
  env ← execExpect "umask.sf" env (.stat uFile) (.info (.file 1 0o600))
  env ← execExpect "umask.md" env (.mkdir uDir) .unit
  env ← execExpect "umask.sd" env (.stat uDir) (.info (.dir (expectDirMode env sandbox 0o700)))
  env ← setupUmask env 0o022
  let fifo := join sandbox (b "pipe1")
  let fifo2 := join sandbox (b "pipe2")
  env ← setupFifo "fifo.mk" env fifo 0o644
  env ← execExpect "fifo.s" env (.stat fifo) (.info (.other 0o644))
  env ← execExpect "fifo.ls" env (.lstat fifo) (.info (.other 0o644))
  env ← execExpect "fifo.rl" env (.readLink fifo) (.err .invalidInput)
  env ← execExpect "fifo.w.nr" env (.writeFile fifo (b "abc")) (.err .invalidInput)
  env ← execExpect "fifo.r.nw" env (.readFile fifo) (.err .invalidInput)
  env ← execExpect "fifo.ld" env (.listDir fifo) (.err .notDir)
  env ← execExpect "fifo.rm" env (.rmdir fifo) (.err .notDir)
  let rfd ← rawOpenFifo fifo false
  try
    assertTrue "fifo.w.rd.pre_eof" (!(← rawReadEof rfd))
    env ← execExpect "fifo.w.rd" env (.writeFile fifo (b "abc")) (.err .invalidInput)
    assertTrue "fifo.w.rd.eof" (← rawReadEof rfd)
  finally
    rawCloseFd rfd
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
  env ← setupChdir "cwd.restore2" env sandbox
  let c0 := join sandbox (b "cwd_000")
  env ← execExpect "cwd.000.mk" env (.mkdir c0) .unit
  env ← setupChdir "cwd.000.cd" env c0
  try
    env ← execExpect "cwd.000.chmod" env (.chmod c0 0o000) .unit
    env ← execExpect "cwd.000.rm" env (.rmdir c0) .unit
    env ← execExpect "cwd.000.dead" env .cwd (.err .notFound)
    env ← setupChdir "cwd.000.restore" env sandbox
  finally
    discard <| rawChdir sandbox
    discard <| chmod c0 0o700
    discard <| rmdir c0
  if sandbox.size < 128 then
    let deepRoot := join sandbox (b "cwd_deep")
    let some deepRootAbs := parseCanonical? deepRoot
      | throw (IO.userError "cwd.deep: bad root path")
    let seg200 := repByte 0x64 200
    let s1 := join deepRoot (b "s1")
    let lowerPaths : Array ByteArray := Id.run do
      let mut ps : Array ByteArray := #[]
      let mut cur := deepRoot
      for _ in [:11] do
        cur := join cur seg200
        ps := ps.push cur
      return ps
    let upperPaths : Array ByteArray := Id.run do
      let mut ps : Array ByteArray := #[]
      let mut u := s1
      for _ in [:11] do
        u := join u seg200
        ps := ps.push u
      return ps
    let deepParent := upperPaths[9]!
    let deepLeaf := upperPaths[10]!
    let deepAbs : AbsPath := ⟨deepRootAbs.segments ++ List.replicate 22 seg200⟩
    let deepCanon := renderAbsPath deepAbs
    assertTrue "cwd.deep.len" (deepCanon.size >= 4096)
    try
      env ← execExpect "cwd.deep.root" env (.mkdir deepRoot) .unit
      for i in [:lowerPaths.size] do
        env ← execExpect s!"cwd.deep.lo.{i}" env (.mkdir lowerPaths[i]!) .unit
      env ← setupSymlink "cwd.deep.s1" env lowerPaths[10]! s1
      for i in [:upperPaths.size] do
        env ← execExpect s!"cwd.deep.hi.{i}" env (.mkdir upperPaths[i]!) .unit
      assertTrue "cwd.deep.cd" (← rawChdir deepLeaf)
      let some proc := env.1.procs.selfProc?
        | throw (IO.userError "cwd.deep.cd: missing self proc")
      let table' := env.1.procs.table.insert env.1.procs.self { proc with cwd := deepAbs }
      env := ({ env.1 with procs := { env.1.procs with table := table' } },
        { env.2 with cwd := .alive })
      checkValid "cwd.deep.cd" env
      let ancBlocked := (step env.1 env.2 .cwd (.err .permissionDenied)).isSome
      if ancBlocked then
        env ← execExpectAny "cwd.deep.live" env .cwd
          [.bytes deepCanon, .err .permissionDenied, .err .invalidInput]
      else
        env ← execExpect "cwd.deep.live" env .cwd (.bytes deepCanon)
      if !priv && !ancBlocked then
        env ← execExpect "cwd.deep.p444" env (.chmod deepParent 0o444) .unit
        assertTrue "cwd.deep.444.no_enoent" (step env.1 env.2 .cwd (.err .notFound)).isNone
        env ← execExpect "cwd.deep.444" env .cwd (.err .permissionDenied)
        env ← execExpect "cwd.deep.p755" env (.chmod deepParent 0o755) .unit
      env ← execExpect "cwd.deep.rmleaf" env (.rmdir deepLeaf) .unit
      env ← execExpect "cwd.deep.dead" env .cwd (.err .notFound)
      env ← setupChdir "cwd.deep.restore" env sandbox
      for i in [:10] do
        let idx := 9 - i
        env ← execExpect s!"cwd.deep.rmhi.{idx}" env (.rmdir upperPaths[idx]!) .unit
      env ← execExpect "cwd.deep.rms1" env (.unlink s1) .unit
      for i in [:lowerPaths.size] do
        let idx := lowerPaths.size - 1 - i
        env ← execExpect s!"cwd.deep.rmlo.{idx}" env (.rmdir lowerPaths[idx]!) .unit
      env ← execExpect "cwd.deep.rmroot" env (.rmdir deepRoot) .unit
    finally
      discard <| rawChdir sandbox
      discard <| chmod deepParent 0o755
      for p in upperPaths.reverse do
        discard <| rmdir p
      discard <| unlink s1
      for p in lowerPaths.reverse do
        discard <| rmdir p
      discard <| rmdir deepRoot
  pure env

private def runChmod (sandbox : ByteArray) (env0 : Env) (priv : Bool) : IO Env := do
  let mut env := env0
  let cDir := join sandbox (b "chmod")
  let f := join cDir (b "f")
  let d := join cDir (b "d")
  let fifo := join cDir (b "fifo")
  let lFile := join cDir (b "l_f")
  env ← execExpect "chmod.mkroot" env (.mkdir cDir) .unit
  env ← execExpect "chmod.wf" env (.writeFile f (b "x")) .unit
  env ← execExpect "chmod.f.600" env (.chmod f 0o600) .unit
  env ← execExpect "chmod.f.stat" env (.stat f) (.info (.file 1 0o600))
  env ← execExpect "chmod.md" env (.mkdir d) .unit
  env ← execExpect "chmod.d.700" env (.chmod d 0o700) .unit
  env ← execExpect "chmod.d.stat" env (.stat d) (.info (.dir 0o700))
  env ← setupFifo "chmod.fifo.mk" env fifo 0o644
  env ← execExpect "chmod.fifo.600" env (.chmod fifo 0o600) .unit
  env ← execExpect "chmod.fifo.stat" env (.stat fifo) (.info (.other 0o600))
  env ← setupSymlink "chmod.lf.mk" env (b "f") lFile
  env ← execExpect "chmod.lf.640" env (.chmod lFile 0o640) .unit
  env ← execExpect "chmod.lf.stat" env (.stat f) (.info (.file 1 0o640))
  let sg := join cDir (b "sg")
  env ← execExpect "chmod.sg.mk" env (.mkdir sg) .unit
  env ← execExpect "chmod.sg.set" env (.chmod sg 0o2755) .unit
  let (envSg, _) ← execStep "chmod.sg.stat1" env (.stat sg)
  env := envSg
  env ← execExpect "chmod.sg.clr" env (.chmod sg 0o0755) .unit
  env ← execExpect "chmod.sg.stat2" env (.stat sg) (.info (.dir 0o0755))
  env ← execExpect "chmod.bad.10000" env (.chmod f 0o10000) (.err .invalidInput)
  env ← execExpect "chmod.bad.100644" env (.chmod f 0o100644) (.err .invalidInput)
  env ← execExpect "chmod.bad.max" env (.chmod f 0xffffffff) (.err .invalidInput)
  env ← execExpect "chmod.bad.stat" env (.stat f) (.info (.file 1 0o640))
  let roPar := join cDir (b "ropar")
  let roF := join roPar (b "f")
  env ← execExpect "chmod.ropar.mk" env (.mkdir roPar) .unit
  env ← execExpect "chmod.ropar.wf" env (.writeFile roF (b "x")) .unit
  env ← execExpect "chmod.ropar.555" env (.chmod roPar 0o555) .unit
  env ← execExpect "chmod.ropar.chf" env (.chmod roF 0o600) .unit
  env ← execExpect "chmod.ropar.stat" env (.stat roF) (.info (.file 1 0o600))
  env ← execExpect "chmod.ropar.755" env (.chmod roPar 0o755) .unit
  let d000 := join cDir (b "d000")
  let lD0Trail := join cDir (b "l_d0_trail")
  let lD0Dot := join cDir (b "l_d0_dot")
  let lFileTrail := join cDir (b "l_f_trail")
  let lFifoTrail := join cDir (b "l_fifo_trail")
  let lDangTrail := join cDir (b "l_dang_trail")
  let lSelf := join cDir (b "l_self")
  let lSelfTrail := join cDir (b "l_self_trail")
  env ← execExpect "chmod.d0.mk" env (.mkdir d000) .unit
  env ← execExpect "chmod.d0.000" env (.chmod d000 0o000) .unit
  env ← setupSymlink "chmod.ld0t.mk" env (b "d000/") lD0Trail
  env ← setupSymlink "chmod.ld0d.mk" env (b "d000/.") lD0Dot
  env ← setupSymlink "chmod.lft.mk" env (b "f/") lFileTrail
  env ← setupSymlink "chmod.lfifot.mk" env (b "fifo/") lFifoTrail
  env ← setupSymlink "chmod.ldangt.mk" env (b "no_such/") lDangTrail
  env ← setupSymlink "chmod.lself.mk" env (b "l_self") lSelf
  env ← setupSymlink "chmod.lselft.mk" env (b "l_self/") lSelfTrail
  env ← execExpect "chmod.ld0t.400" env (.chmod lD0Trail 0o400) .unit
  env ← execExpect "chmod.ld0t.stat" env (.stat d000) (.info (.dir 0o400))
  env ← execExpect "chmod.ld0t.000" env (.chmod lD0Trail 0o000) .unit
  env ← execExpect "chmod.ld0d" env (.chmod lD0Dot 0o700)
    (if priv then .unit else .err .permissionDenied)
  env ← execExpect "chmod.d0.restore" env (.chmod d000 0o755) .unit
  env ← execExpect "chmod.lft" env (.chmod lFileTrail 0o600) (.err .notDir)
  env ← execExpect "chmod.lfifot" env (.chmod lFifoTrail 0o600) (.err .notDir)
  env ← execExpect "chmod.ldangt" env (.chmod lDangTrail 0o600) (.err .notFound)
  env ← execExpect "chmod.lselft" env (.chmod lSelfTrail 0o600) (.err .symlinkLoop)
  if !priv && !isOwned env.2 .root then
    if !(← rawIsRdonly (b "/")) then
      env ← execExpect "chmod.root" env (.chmod (b "/") 0o755) (.err .permissionDenied)
  let selfDir := join cDir (b "selfd")
  let selfLnk := join selfDir (b "lnk")
  env ← execExpect "chmod.selfd.mk" env (.mkdir selfDir) .unit
  env ← setupSymlink "chmod.selfd.lnk" env selfDir selfLnk
  env ← execExpect "chmod.selfd.drop" env (.chmod selfLnk 0o000) .unit
  env ← execExpect "chmod.selfd.stat0" env (.stat selfDir) (.info (.dir 0o000))
  env ← execExpect "chmod.selfd.restore" env (.chmod selfDir 0o700) .unit
  env ← execExpect "chmod.selfd.stat7" env (.stat selfDir) (.info (.dir 0o700))
  if sandbox.size < 128 then
    let deepRoot := join sandbox (b "chmod_deep")
    let seg200 := repByte 0x64 200
    let s1 := join deepRoot (b "s1")
    let s2 := join deepRoot (b "s2")
    env ← execExpect "chmod.deep.root" env (.mkdir deepRoot) .unit
    let mut cur := deepRoot
    for i in [:11] do
      cur := join cur seg200
      env ← execExpect s!"chmod.deep.lo.{i}" env (.mkdir cur) .unit
    env ← setupSymlink "chmod.deep.s1" env cur s1
    let upperPaths : Array ByteArray := Id.run do
      let mut ps : Array ByteArray := #[]
      let mut u := s1
      for _ in [:11] do
        u := join u seg200
        ps := ps.push u
      return ps
    let deepLeaf := upperPaths[10]!
    try
      for i in [:upperPaths.size] do
        env ← execExpect s!"chmod.deep.hi.{i}" env (.mkdir upperPaths[i]!) .unit
      env ← setupSymlink "chmod.deep.s2" env deepLeaf s2
      env ← execExpect "chmod.deep.set" env (.chmod s2 0o2755) .unit
      let (envDeep, _) ← execStep "chmod.deep.stat" env (.stat s2)
      env := envDeep
      for i in [:upperPaths.size] do
        let idx := upperPaths.size - 1 - i
        env ← execExpect s!"chmod.deep.rm.{idx}" env (.rmdir upperPaths[idx]!) .unit
    finally
      for p in upperPaths.reverse do
        discard <| rmdir p
  pure env

private def runDirected (sandbox : ByteArray) (env0 : Env) (priv : Bool) : IO Env := do
  let env1 ← runInvalidPaths sandbox env0
  let env2 ← runCoreOps sandbox env1
  let env3 ← runSymlinks sandbox env2 priv
  let env4 ← runPerms sandbox env3 priv
  let env5 ← runChmod sandbox env4 priv
  runFifoAndCwd sandbox env5 priv

private def fuzzNames : Array ByteArray := #[
  b "a", b "b", b "c", b "d", b "e", b "sub", b "lnk", b "fifo", b "...",
  ⟨#[0x80, 0xff, 0x61]⟩
]

private def fuzzModes : Array UInt32 := #[
  0o000, 0o111, 0o222, 0o444, 0o555, 0o644, 0o755, 0o1755, 0o2644, 0o2654, 0o2755, 0o4644, 0o7777
]

private def pickChmodMode (r : Rng) : UInt32 × Rng :=
  let (kind, r1) := r.nextNat 10
  if kind == 0 then
    r1.choose #[0o10000, 0o20000, 0o100644, 0xffffffff] 0o10000
  else
    r1.choose fuzzModes 0o644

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

private def pickSymTarget (r : Rng) (fuzzDir : ByteArray) (allowInvalid : Bool) :
    ByteArray × Rng :=
  let (kind, r1) := r.nextNat 10
  if allowInvalid && kind == 0 then
    let bads : Array ByteArray := #[b "", repByte 0x61 4096, ⟨#[0x61, 0, 0x62]⟩]
    r1.choose bads (b "")
  else
    let (tk, r2) := r1.nextNat 7
    let (nm, r3) := r2.choose fuzzNames (b "a")
    let target := match tk with
      | 0 => nm
      | 1 => nm.push 0x2f
      | 2 => b "../" ++ nm
      | 3 => join fuzzDir nm
      | 4 => b "/"
      | 5 => b "./" ++ nm ++ b "/x"
      | _ => repByte 0x7a 300
    (target, r3)

private def isSafeRead (env : Env) (sandbox : AbsPath) (raw : ByteArray)
    (followFinal : Bool) : Bool :=
  match parseCanonical? raw with
  | none => true
  | some p => staysInModeled env sandbox p followFinal

private def isSafeMut (env : Env) (sandbox root : AbsPath) (raw : ByteArray) : Bool :=
  match parseCanonical? raw with
  | none => true
  | some p =>
    match p.segments.reverse with
    | [] => true
    | base :: revPar =>
      let parSegs := revPar.reverse
      if !staysInModeled env sandbox ⟨parSegs⟩ true then false
      else match resolveParent env.1 env.2 parSegs base with
      | .err _ _ _ => true
      | .ok par _ _ _ _ => root.segments.isPrefixOf par.segments

private def isSafeList (env : Env) (sandbox root : AbsPath) (raw : ByteArray) : Bool :=
  match parseCanonical? raw with
  | none => true
  | some p =>
    if !staysInModeled env sandbox p true then false
    else match resolvePath env.1 env.2 p .followFinal with
    | .found target _ _ _ => root.segments.isPrefixOf target.segments
    | _ => true

private def isSafeWrite (env : Env) (sandbox root : AbsPath) (raw : ByteArray) : Bool :=
  match parseCanonical? raw with
  | none => true
  | some p =>
    if !staysInModeled env sandbox p true then false
    else match resolvePath env.1 env.2 p .followFinal with
    | .found target _ _ _ =>
      root.segments.length < target.segments.length && root.segments.isPrefixOf target.segments
    | .missing par _ _ _ _ => root.segments.isPrefixOf par.segments
    | .err _ _ _ _ => true

private def runRandom (seed : UInt64) (steps : Nat) (sandbox : ByteArray) (env0 : Env) :
    IO Env := do
  let some sbPath := parseCanonical? sandbox | throw (IO.userError "bad sandbox path")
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
      let (target, r4) := pickSymTarget r3 fuzzDir false
      rng := r4
      let lp : AbsPath := ⟨base.segments ++ [lnm]⟩
      let p := renderAbsPath lp
      if !existsAt env.1 env.2 lp then
        let (env', _) ← execStep s!"{tag}.setup_sym" env (.symlink target p)
        env := env'
    else if act < 12 then
      let (_, dirs, _) := collectInside env fRoot
      let (base, r2) := rng.choose (#[fRoot] ++ dirs) fRoot
      let (fnm, r3) := r2.choose fuzzNames (b "fifo")
      rng := r3
      let fp : AbsPath := ⟨base.segments ++ [fnm]⟩
      let p := renderAbsPath fp
      if !existsAt env.1 env.2 fp then
        if (← rawMkfifo p 0o644) then
          if let some (actual, uid, gid) ← rawLstatMeta p then
            env := (env.1, { env.2 with others := env.2.others.insert fp ⟨.fifo, actual⟩,
                                        owners := env.2.owners.insert fp (uid, gid) })
            checkValid s!"{tag}.setup_fifo" env
    else if act < 19 then
      let (_, _, chmodable) := collectInside env fRoot
      if !chmodable.isEmpty then
        let (p, r2) := rng.choose chmodable fRoot
        let (md, r3) := r2.choose fuzzModes 0o755
        rng := r3
        let raw := renderAbsPath p
        let (env', _) ← execStep s!"{tag}.setup_chmod" env (.chmod raw md)
        env := env'
    else if act < 23 then
      let (_, dirs, _) := collectInside env fRoot
      let cands := #[fRoot] ++ dirs
      let (d, r2) := rng.choose cands fRoot
      rng := r2
      if (← rawChdir (renderAbsPath d)) then
        if let some proc := env.1.procs.selfProc? then
          let tbl := env.1.procs.table.insert env.1.procs.self { proc with cwd := d }
          env := ({ env.1 with procs := { env.1.procs with table := tbl } },
            { env.2 with cwd := .alive })
          checkValid s!"{tag}.setup_chdir" env
    else if act < 25 then
      let (um, r2) := rng.choose #[0o022, 0o077, 0o002] 0o022
      rng := r2
      env ← setupUmask env um
    else
      let (opK, r2) := rng.nextNat 13
      rng := r2
      let op : Op ← match opK with
        | 0 => pure .cwd
        | 1 =>
          let (p, r3) := pickPath rng env fRoot true; rng := r3
          pure (if isSafeRead env sbPath p true then .readFile p else .stat fuzzDir)
        | 2 =>
          let (p, r3) := pickPath rng env fRoot true
          let (lenBkt, r4) := r3.nextNat 10
          let (len, r5) := if lenBkt == 0 then (0, r4)
            else if lenBkt < 9 then r4.nextRange 1 128
            else r4.nextRange 4096 9000
          let (data, r6) := r5.nextBytes len
          rng := r6
          pure (if isSafeWrite env sbPath fRoot p then .writeFile p data else .stat fuzzDir)
        | 3 =>
          let (p, r3) := pickPath rng env fRoot true; rng := r3
          pure (if isSafeMut env sbPath fRoot p then .mkdir p else .stat fuzzDir)
        | 4 =>
          let (p, r3) := pickPath rng env fRoot true; rng := r3
          pure (if isSafeMut env sbPath fRoot p then .unlink p else .lstat fuzzDir)
        | 5 =>
          let (p, r3) := pickPath rng env fRoot true; rng := r3
          pure (if isSafeMut env sbPath fRoot p then .rmdir p else .lstat fuzzDir)
        | 6 =>
          let (s, r3) := pickPath rng env fRoot true
          let (d, r4) := pickPath r3 env fRoot true
          rng := r4
          pure (if isSafeMut env sbPath fRoot s && isSafeMut env sbPath fRoot d then
            .rename s d else .stat fuzzDir)
        | 7 =>
          let (p, r3) := pickPath rng env fRoot true; rng := r3
          pure (if isSafeList env sbPath fRoot p then .listDir p else .stat fuzzDir)
        | 8 =>
          let (p, r3) := pickPath rng env fRoot true; rng := r3
          pure (if isSafeRead env sbPath p true then .stat p else .stat fuzzDir)
        | 9 =>
          let (p, r3) := pickPath rng env fRoot true; rng := r3
          pure (if isSafeRead env sbPath p false then .lstat p else .lstat fuzzDir)
        | 10 =>
          let (p, r3) := pickPath rng env fRoot true
          let (t, r4) := pickSymTarget r3 fuzzDir true
          rng := r4
          pure (if isSafeMut env sbPath fRoot p then .symlink t p else .lstat fuzzDir)
        | 11 =>
          let (p, r3) := pickPath rng env fRoot true; rng := r3
          pure (if isSafeRead env sbPath p false then .readLink p else .lstat fuzzDir)
        | _ =>
          let (p, r3) := pickPath rng env fRoot true
          let (md, r4) := pickChmodMode r3
          rng := r4
          pure (if isSafeWrite env sbPath fRoot p then .chmod p md else .stat fuzzDir)
      let (env', _) ← execStep tag env op
      env := env'
  pure env

private def syncMounted (tag : String) (env : Env) (p : ByteArray) (isDir : Bool) : IO Env := do
  let some abs := parseCanonical? p | throw (IO.userError s!"{tag}: bad mount path")
  let some (md, uid, gid) ← rawLstatMeta p | throw (IO.userError s!"{tag}: lstat mount")
  let node := if isDir then Node.dir md else Node.file ByteArray.empty md
  let w' := { env.1 with fs := { env.1.fs with nodes := env.1.fs.nodes.insert abs node } }
  let m' := { env.2 with
    mounts := env.2.mounts.insert abs
    owners := env.2.owners.insert abs (uid, gid) }
  checkValid tag (w', m')
  pure (w', m')

private def nsSkip (mode reason : String) : IO UInt32 := do
  IO.eprintln s!"fs ns {mode} skip: {reason}"
  pure 77

private def runNsMount (nsRoot : ByteArray) : IO UInt32 := do
  let some rootAbs := parseCanonical? nsRoot | throw (IO.userError "ns.mount: bad root path")
  discard <| rawSetUmask 0o022
  if !(← rawMountTmpfs nsRoot 0o755) then return ← nsSkip "mount" "tmpfs_root_denied"
  let env0 ← initEnv nsRoot 0o022 (← rawGetCreds)
  let mut env : Env := (env0.1, { env0.2 with mounts := env0.2.mounts.insert rootAbs })
  checkValid "ns.mount.init" env
  let m1 := join nsRoot (b "m1")
  let dEmpty := join nsRoot (b "d_empty")
  env ← execExpect "ns.mkdir.m1" env (.mkdir m1) .unit
  env ← execExpect "ns.mkdir.d_empty" env (.mkdir dEmpty) .unit
  if !(← rawMountTmpfs m1 0o755) then return ← nsSkip "mount" "tmpfs_m1_denied"
  env ← syncMounted "ns.m1" env m1 true
  let m1f := join m1 (b "f")
  let m1d := join m1 (b "d")
  env ← execExpect "ns.write.m1_f" env (.writeFile m1f (b "x")) .unit
  env ← execExpect "ns.mkdir.m1_d" env (.mkdir m1d) .unit
  let xf := join nsRoot (b "xf")
  let xd := join nsRoot (b "xd")
  env ← execExpect "ns.xdev.file" env (.rename m1f xf) (.err .crossDevice)
  env ← execExpect "ns.xdev.dir" env (.rename m1d xd) (.err .crossDevice)
  env ← execExpectAny "ns.xdev.missing" env (.rename (join m1 (b "missing")) xf)
    [.err .crossDevice, .err .notFound]
  env ← execExpectAny "ns.xdev.isdir" env (.rename m1f dEmpty)
    [.err .crossDevice, .err .isDir]
  env ← execExpect "ns.unlink.m1_f" env (.unlink m1f) .unit
  env ← execExpect "ns.rmdir.m1_d" env (.rmdir m1d) .unit
  env ← execExpect "ns.busy.rmdir_m1" env (.rmdir m1) (.err .busy)
  env ← execExpect "ns.busy.ren_m1_src" env (.rename m1 (join nsRoot (b "m1_new"))) (.err .busy)
  env ← execExpect "ns.busy.ren_m1_dst" env (.rename dEmpty m1) (.err .busy)
  env ← execExpectAny "ns.busy.ren_m1_self" env (.rename m1 m1) [.unit, .err .busy]
  let bfSrc := join nsRoot (b "bf_src")
  let bfDst := join nsRoot (b "bf_dst")
  let dFile := join nsRoot (b "d_file")
  env ← execExpect "ns.write.bf_src" env (.writeFile bfSrc ByteArray.empty) .unit
  env ← execExpect "ns.write.bf_dst" env (.writeFile bfDst ByteArray.empty) .unit
  env ← execExpect "ns.write.d_file" env (.writeFile dFile ByteArray.empty) .unit
  if !(← rawBindMount bfSrc bfDst) then return ← nsSkip "mount" "bind_mount_denied"
  env ← syncMounted "ns.bf" env bfDst false
  env ← execExpect "ns.busy.unlink_bf" env (.unlink bfDst) (.err .busy)
  env ← execExpect "ns.busy.ren_bf_src" env (.rename bfDst (join nsRoot (b "bf_new"))) (.err .busy)
  discard <| execExpect "ns.busy.ren_bf_dst" env (.rename dFile bfDst) (.err .busy)
  pure 0

private def parseDecNat? (tok : String) : Option Nat :=
  if !tok.isEmpty && tok.toList.all Char.isDigit then tok.toNat? else none

private def rangesCover (ranges : Array (Nat × Nat)) (maxId : Nat) : Bool := Id.run do
  let sorted := ranges.qsort fun a b => a.1 < b.1
  let mut covered : Nat := 0
  for (lo, len) in sorted do
    if len == 0 then continue
    if lo > covered then return false
    let hi := lo + len
    if hi > covered then
      covered := hi
      if covered > maxId then return true
  pure false

private def procEntryExists? (p : String) (follow : Bool := false) : IO (Option Bool) := do
  try
    discard <| if follow then System.FilePath.metadata p else System.FilePath.symlinkMetadata p
    pure (some true)
  catch
    | .noFileOrDirectory .. => pure (some false)
    | _ => pure none

private def idMapCovers (path : String) (maxId : Nat)
    (statusPath : String := "/proc/self/status")
    (userNsPath : String := "/proc/self/ns/user") : IO Bool := do
  let raw ← try
    IO.FS.readFile path
  catch
    | .noFileOrDirectory .. =>
      let missingMap := (← procEntryExists? path) == some false
      let hasStatus := (← procEntryExists? statusPath true) == some true
      let noUserNs := (← procEntryExists? userNsPath) == some false
      return missingMap && hasStatus && noUserNs && maxId < 4294967295
    | _ => return false
  let mut ranges : Array (Nat × Nat) := #[]
  for line in raw.splitOn "\n" do
    let toks := (((line.splitOn " ").flatMap (·.splitOn "\t")).flatMap (·.splitOn "\r")).filter
      (!·.isEmpty)
    if toks.isEmpty then continue
    match toks with
    | [sIn, sOut, sLen] =>
      let (some lo, some _, some len) := (parseDecNat? sIn, parseDecNat? sOut, parseDecNat? sLen)
        | return false
      ranges := ranges.push (lo, len)
    | _ => return false
  pure (rangesCover ranges maxId)

private inductive FixtureKind where
  | file (data : ByteArray) (mode : UInt32)
  | dir (mode : UInt32)
  | mountDir (mode : UInt32)
  | fifo (mode : UInt32)
  | symlink (target : ByteArray)

private structure FixtureSpec where
  rel : List String
  uid : UInt32
  gid : UInt32
  kind : FixtureKind

private def mkFixture (rootAbs : AbsPath) (spec : FixtureSpec) : IO Bool := do
  let abs : AbsPath := ⟨rootAbs.segments ++ spec.rel.map b⟩
  let p := renderAbsPath abs
  let tag := ".".intercalate spec.rel
  let expectOrDenied (opName : String) (res : Except FsError Unit) : IO Bool := do
    match res with
    | .ok () => pure true
    | .error .permissionDenied => pure false
    | .error e => throw (IO.userError s!"ns.mu.setup.{opName}.{tag}: {repr e}")
  let setMode (mode : UInt32) : IO Bool := do
    if !(← expectOrDenied "chmod" (← chmod p mode)) then return false
    if (mode &&& 0o6000) != 0 then
      match ← rawLstatMeta p with
      | some (md, _, _) => return md == mode
      | none => return false
    pure true
  match spec.kind with
  | .file data mode =>
    if !(← expectOrDenied "write" (← writeFile p data)) then return false
    if !(← rawLchown p spec.uid spec.gid) then return false
    if !(← setMode mode) then return false
  | .dir mode =>
    if !(← expectOrDenied "mkdir" (← mkdir p)) then return false
    if !(← rawLchown p spec.uid spec.gid) then return false
    if !(← setMode mode) then return false
  | .mountDir mode =>
    if !(← expectOrDenied "mkdir" (← mkdir p)) then return false
    if !(← rawMountTmpfs p mode) then return false
    if !(← rawLchown p spec.uid spec.gid) then return false
    if !(← setMode mode) then return false
  | .fifo mode =>
    assertTrue s!"ns.mu.setup.mkfifo.{tag}" (← rawMkfifo p mode)
    if !(← rawLchown p spec.uid spec.gid) then return false
    if !(← setMode mode) then return false
  | .symlink target =>
    if !(← expectOrDenied "symlink" (← symlink target p)) then return false
    if !(← rawLchown p spec.uid spec.gid) then return false
  pure true

private def runNsMultiUid (nsRoot : ByteArray) : IO UInt32 := do
  if !(← idMapCovers "/proc/self/uid_map" 2) then return ← nsSkip "multiuid" "uid_map_too_small"
  if !(← idMapCovers "/proc/self/gid_map" 3) then return ← nsSkip "multiuid" "gid_map_too_small"
  let some rootAbs := parseCanonical? nsRoot | throw (IO.userError "ns.mu: bad root path")
  if !(← rawMountTmpfs nsRoot 0o755) then return ← nsSkip "multiuid" "tmpfs_root_denied"
  assertTrue "ns.mu.cd0" (← rawChdir nsRoot)
  discard <| rawSetUmask 0o000
  let tgtF := join nsRoot (b "tgt_f")
  let tgtD := join nsRoot (b "tgt_d")
  let fixtures : List FixtureSpec := [
    ⟨["f_own_deny"], 1, 1, .file (b "a") 0o077⟩,
    ⟨["f_egrp_ok"], 2, 1, .file (b "b") 0o040⟩,
    ⟨["f_egrp_deny"], 2, 1, .file (b "c") 0o007⟩,
    ⟨["f_sgrp_ok"], 2, 3, .file (b "d") 0o040⟩,
    ⟨["f_sgrp_deny"], 2, 3, .file (b "e") 0o007⟩,
    ⟨["f_oth_ok"], 2, 2, .file (b "f") 0o004⟩,
    ⟨["f_oth_deny"], 2, 2, .file (b "g") 0o770⟩,
    ⟨["f_nonown_w"], 2, 1, .file (b "h") 0o666⟩,
    ⟨["d_sgrp_rx"], 2, 3, .dir 0o050⟩,
    ⟨["d_sgrp_rx", "x"], 2, 3, .file (b "x") 0o040⟩,
    ⟨["d_sgrp_rwx"], 2, 3, .dir 0o070⟩,
    ⟨["ch_fg_f"], 1, 2, .file ByteArray.empty 0o644⟩,
    ⟨["ch_fg_d"], 1, 2, .dir 0o755⟩,
    ⟨["ch_sg_f"], 1, 3, .file ByteArray.empty 0o644⟩,
    ⟨["ch_eg_f"], 1, 1, .file ByteArray.empty 0o644⟩,
    ⟨["sg_fg"], 2, 2, .dir 0o2777⟩,
    ⟨["tgt_f"], 0, 0, .file (b "hi") 0o644⟩,
    ⟨["tgt_d"], 0, 0, .dir 0o755⟩,
    ⟨["tgt_d", "c"], 0, 0, .file (b "hi") 0o644⟩,
    ⟨["st_ww"], 0, 0, .dir 0o1777⟩,
    ⟨["st_ww", "del_f2"], 2, 2, .file (b "u2") 0o666⟩,
    ⟨["st_ww", "del_d2"], 2, 2, .dir 0o777⟩,
    ⟨["st_ww", "del_s2"], 2, 2, .symlink tgtF⟩,
    ⟨["st_ww", "del_f1"], 1, 1, .file (b "u1") 0o666⟩,
    ⟨["st_ww", "ren_s1"], 1, 1, .file (b "r1") 0o666⟩,
    ⟨["st_ww", "mp_u2"], 2, 2, .mountDir 0o755⟩,
    ⟨["st_ww", "reg_u2"], 2, 2, .file (b "r2") 0o666⟩,
    ⟨["st_ww", "reg_u0"], 0, 0, .file (b "r0") 0o666⟩,
    ⟨["st_ww", "reg_u1"], 1, 1, .file (b "r1") 0o666⟩,
    ⟨["st_ww", "fifo_u2"], 2, 2, .fifo 0o666⟩,
    ⟨["st_ww", "fifo_u0"], 0, 0, .fifo 0o666⟩,
    ⟨["st_ww", "sym_u2"], 2, 2, .symlink tgtF⟩,
    ⟨["st_ww", "sym_u0"], 0, 0, .symlink tgtF⟩,
    ⟨["st_ww", "sym_u1"], 1, 1, .symlink tgtF⟩,
    ⟨["st_ww", "sym_d2"], 2, 2, .symlink tgtD⟩,
    ⟨["st_own"], 1, 1, .dir 0o1777⟩,
    ⟨["st_own", "f_u2"], 2, 2, .file (b "z") 0o666⟩,
    ⟨["st_own", "d_u2"], 2, 2, .dir 0o777⟩,
    ⟨["st_gw"], 0, 1, .dir 0o1770⟩,
    ⟨["st_gw", "reg_u2"], 2, 2, .file (b "g2") 0o666⟩,
    ⟨["st_gw", "fifo_u2"], 2, 2, .fifo 0o666⟩,
    ⟨["st_gw", "sym_u2"], 2, 2, .symlink tgtF⟩
  ]
  for spec in fixtures do
    if !(← mkFixture rootAbs spec) then return ← nsSkip "multiuid" "fixture_setup_denied"
  discard <| rawSetUmask 0o022
  if !(← rawDropCreds 1 1 #[3]) then return ← nsSkip "multiuid" "drop_creds_denied"
  if (← rawLstatMeta nsRoot).isNone then return ← nsSkip "multiuid" "root_unsearchable_after_drop"
  let creds ← rawGetCreds
  assertTrue s!"ns.mu.creds got {repr creds}" (creds == (1, 1, #[3]))
  let env0 ← initEnv nsRoot 0o022 creds
  let mut nodes := env0.1.fs.nodes
  let mut others := env0.2.others
  let mut owners := env0.2.owners
  let mut mounts := env0.2.mounts.insert rootAbs
  for spec in fixtures do
    let abs : AbsPath := ⟨rootAbs.segments ++ spec.rel.map b⟩
    let p := renderAbsPath abs
    let tag := ".".intercalate spec.rel
    let some (md, uid, gid) ← rawLstatMeta p
      | throw (IO.userError s!"ns.mu.meta.missing.{tag}")
    assertTrue s!"ns.mu.meta.owner.{tag} got ({uid},{gid}) want ({spec.uid},{spec.gid})"
      (uid == spec.uid && gid == spec.gid)
    owners := owners.insert abs (uid, gid)
    match spec.kind with
    | .file data mode =>
      assertTrue s!"ns.mu.meta.mode.{tag} got {md} want {mode}" (md == mode)
      nodes := nodes.insert abs (.file data mode)
    | .dir mode =>
      assertTrue s!"ns.mu.meta.mode.{tag} got {md} want {mode}" (md == mode)
      nodes := nodes.insert abs (.dir mode)
    | .mountDir mode =>
      assertTrue s!"ns.mu.meta.mode.{tag} got {md} want {mode}" (md == mode)
      nodes := nodes.insert abs (.dir mode)
      mounts := mounts.insert abs
    | .fifo mode =>
      assertTrue s!"ns.mu.meta.mode.{tag} got {md} want {mode}" (md == mode)
      others := others.insert abs ⟨.fifo, mode⟩
    | .symlink target =>
      nodes := nodes.insert abs (.symlink target)
  let mut env : Env := (
    { env0.1 with fs := { env0.1.fs with nodes } },
    { env0.2 with others, owners, mounts }
  )
  checkValid "ns.mu.init" env
  let rel (segs : List String) : ByteArray := renderAbsPath ⟨rootAbs.segments ++ segs.map b⟩
  env ← execExpect "ns.mu.dac.own_deny" env (.readFile (rel ["f_own_deny"])) (.err .permissionDenied)
  env ← execExpect "ns.mu.dac.egrp_ok" env (.readFile (rel ["f_egrp_ok"])) (.bytes (b "b"))
  env ← execExpect "ns.mu.dac.egrp_deny" env (.readFile (rel ["f_egrp_deny"])) (.err .permissionDenied)
  env ← execExpect "ns.mu.dac.sgrp_ok" env (.readFile (rel ["f_sgrp_ok"])) (.bytes (b "d"))
  env ← execExpect "ns.mu.dac.sgrp_deny" env (.readFile (rel ["f_sgrp_deny"])) (.err .permissionDenied)
  env ← execExpect "ns.mu.dac.oth_ok" env (.readFile (rel ["f_oth_ok"])) (.bytes (b "f"))
  env ← execExpect "ns.mu.dac.oth_deny" env (.readFile (rel ["f_oth_deny"])) (.err .permissionDenied)
  env ← execExpect "ns.mu.dac.chmod_nonown" env (.chmod (rel ["f_nonown_w"]) 0o600) (.err .permissionDenied)
  env ← execExpect "ns.mu.dac.sgrp_list" env (.listDir (rel ["d_sgrp_rx"])) (.entries #[b "x"])
  env ← execExpect "ns.mu.dac.sgrp_read" env (.readFile (rel ["d_sgrp_rx", "x"])) (.bytes (b "x"))
  env ← execExpect "ns.mu.dac.sgrp_w_deny" env (.writeFile (rel ["d_sgrp_rx", "n"]) (b "n")) (.err .permissionDenied)
  env ← execExpect "ns.mu.dac.sgrp_mk_deny" env (.mkdir (rel ["d_sgrp_rx", "nd"])) (.err .permissionDenied)
  env ← execExpect "ns.mu.dac.sgrp_w_ok" env (.writeFile (rel ["d_sgrp_rwx", "n"]) (b "n")) .unit
  env ← execExpect "ns.mu.dac.sgrp_mk_ok" env (.mkdir (rel ["d_sgrp_rwx", "nd"])) .unit
  env ← execExpect "ns.mu.sgid.ch_fg_f" env (.chmod (rel ["ch_fg_f"]) 0o2644) .unit
  env ← execExpect "ns.mu.sgid.st_fg_f" env (.stat (rel ["ch_fg_f"])) (.info (.file 0 0o644))
  env ← execExpect "ns.mu.sgid.ch_fg_d" env (.chmod (rel ["ch_fg_d"]) 0o2755) .unit
  env ← execExpect "ns.mu.sgid.st_fg_d" env (.stat (rel ["ch_fg_d"])) (.info (.dir 0o755))
  env ← execExpect "ns.mu.sgid.ch_sg_f" env (.chmod (rel ["ch_sg_f"]) 0o2644) .unit
  env ← execExpect "ns.mu.sgid.st_sg_f" env (.stat (rel ["ch_sg_f"])) (.info (.file 0 0o2644))
  env ← execExpect "ns.mu.sgid.ch_eg_f" env (.chmod (rel ["ch_eg_f"]) 0o2644) .unit
  env ← execExpect "ns.mu.sgid.st_eg_f" env (.stat (rel ["ch_eg_f"])) (.info (.file 0 0o2644))
  env ← execExpect "ns.mu.sgid.mk_file" env (.writeFile (rel ["sg_fg", "f"]) (b "k")) .unit
  env ← execExpect "ns.mu.sgid.mk_dir" env (.mkdir (rel ["sg_fg", "d"])) .unit
  env ← execExpect "ns.mu.sgid.mk_sym" env (.symlink (b "f") (rel ["sg_fg", "l"])) .unit
  env ← execExpect "ns.mu.sticky.ul_f2" env (.unlink (rel ["st_ww", "del_f2"])) (.err .permissionDenied)
  env ← execExpect "ns.mu.sticky.rm_d2" env (.rmdir (rel ["st_ww", "del_d2"])) (.err .permissionDenied)
  env ← execExpect "ns.mu.sticky.ul_s2" env (.unlink (rel ["st_ww", "del_s2"])) (.err .permissionDenied)
  env ← execExpect "ns.mu.sticky.ren_src" env (.rename (rel ["st_ww", "del_f2"]) (rel ["st_ww", "mv1"])) (.err .permissionDenied)
  env ← execExpect "ns.mu.sticky.ren_dst" env (.rename (rel ["st_ww", "ren_s1"]) (rel ["st_ww", "del_f2"])) (.err .permissionDenied)
  env ← execExpectAny "ns.mu.sticky.rm_mp" env (.rmdir (rel ["st_ww", "mp_u2"])) [.err .busy, .err .permissionDenied]
  env ← execExpect "ns.mu.sticky.ul_f1" env (.unlink (rel ["st_ww", "del_f1"])) .unit
  env ← execExpect "ns.mu.sticky.own_ul" env (.unlink (rel ["st_own", "f_u2"])) .unit
  env ← execExpect "ns.mu.sticky.own_rm" env (.rmdir (rel ["st_own", "d_u2"])) .unit
  env ← execExpect "ns.mu.prot.reg_ww_u2" env (.writeFile (rel ["st_ww", "reg_u2"]) (b "w"))
    (if env.2.protectedRegular >= 1 then .err .permissionDenied else .unit)
  env ← execExpect "ns.mu.prot.reg_gw_u2" env (.writeFile (rel ["st_gw", "reg_u2"]) (b "w"))
    (if env.2.protectedRegular >= 2 then .err .permissionDenied else .unit)
  env ← execExpect "ns.mu.prot.reg_ww_u0" env (.writeFile (rel ["st_ww", "reg_u0"]) (b "w")) .unit
  env ← execExpect "ns.mu.prot.reg_ww_u1" env (.writeFile (rel ["st_ww", "reg_u1"]) (b "w")) .unit
  for (tag, p, deny) in [
    ("fifo_ww_u2", rel ["st_ww", "fifo_u2"], decide (env.2.protectedFifos >= 1)),
    ("fifo_gw_u2", rel ["st_gw", "fifo_u2"], decide (env.2.protectedFifos >= 2)),
    ("fifo_ww_u0", rel ["st_ww", "fifo_u0"], false)
  ] do
    let rfd ← rawOpenFifo p false
    env ← try
      execExpect s!"ns.mu.prot.{tag}" env (.writeFile p (b "w"))
        (if deny then .err .permissionDenied else .err .invalidInput)
    finally
      rawCloseFd rfd
  env ← execExpect "ns.mu.prot.sym_lstat" env (.lstat (rel ["st_ww", "sym_u2"])) (.info (.symlink tgtF.size))
  env ← execExpect "ns.mu.prot.sym_rlink" env (.readLink (rel ["st_ww", "sym_u2"])) (.bytes tgtF)
  env ← execExpect "ns.mu.prot.sym_stat_u2" env (.stat (rel ["st_ww", "sym_u2"]))
    (if env.2.protectedSymlinks then .err .permissionDenied else .info (.file 2 0o644))
  env ← execExpect "ns.mu.prot.sym_read_u2" env (.readFile (rel ["st_ww", "sym_u2"]))
    (if env.2.protectedSymlinks then .err .permissionDenied else .bytes (b "hi"))
  env ← execExpect "ns.mu.prot.sym_stat_u0" env (.stat (rel ["st_ww", "sym_u0"])) (.info (.file 2 0o644))
  env ← execExpect "ns.mu.prot.sym_stat_u1" env (.stat (rel ["st_ww", "sym_u1"])) (.info (.file 2 0o644))
  env ← execExpect "ns.mu.prot.sym_stat_gw" env (.stat (rel ["st_gw", "sym_u2"])) (.info (.file 2 0o644))
  discard <| execExpectAny "ns.mu.prot.sym_dir_u2" env (.stat (rel ["st_ww", "sym_d2", "c"]))
    (if env.2.protectedSymlinks then [.err .permissionDenied, .info (.file 2 0o644)] else [.info (.file 2 0o644)])
  pure 0

def probeMain (args : List String) : IO UInt32 := do
  match args with
  | ["ping"] => pure 0
  | ["mount", rootStr] => runNsMount (b rootStr)
  | ["multiuid", rootStr] => runNsMultiUid (b rootStr)
  | _ => throw (IO.userError s!"unexpected fs probe args: {repr args}")

private def cLocaleEnv : Array (String × Option String) :=
  #[("LC_ALL", some "C"), ("LANGUAGE", none)]

private def fsRequireNs : IO Bool := do
  match ← IO.getEnv "LEANSWE_FS_REQUIRE_NS" with
  | none | some "" | some "0" => pure false
  | some "1" => pure true
  | some v => throw (IO.userError s!"invalid LEANSWE_FS_REQUIRE_NS value: {v}")

private def fmtProcOut (out : IO.Process.Output) : String :=
  let parts := [out.stderr.trimAscii.toString, out.stdout.trimAscii.toString].filter (!·.isEmpty)
  if parts.isEmpty then "(no output)" else " ".intercalate parts

private def pingSkipReason? (allowSubid : Bool) (out : IO.Process.Output) : Option String :=
  let skippable := out.exitCode == 1 ||
    (allowSubid && (out.exitCode == 126 || out.exitCode == 127))
  if !out.stdout.isEmpty || !skippable then
    none
  else
    let lines := (out.stderr.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    if lines.isEmpty then
      none
    else
      some ("; ".intercalate lines)

private structure NsCandidate where
  flags : Array String
  allowSubid : Bool

private inductive PingResult where
  | ok
  | noUnshare
  | skip (reason : String)

private def pingNs (probe mode : String) (cand : NsCandidate) : IO PingResult := do
  let out? ← try
    let out ← IO.Process.output {
      cmd := "unshare"
      args := cand.flags ++ #["--", probe, "ping"]
      env := cLocaleEnv
    }
    pure (some out)
  catch
    | .noFileOrDirectory .. => pure none
    | e => throw e
  let some out := out? | return .noUnshare
  if out.exitCode == 0 then
    pure .ok
  else if let some reason := pingSkipReason? cand.allowSubid out then
    pure (.skip reason)
  else
    throw (IO.userError s!"fs ns {mode} ping failed exit={out.exitCode}: {fmtProcOut out}")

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
          if r.exitCode == 0 then return true
          if r.exitCode == 77 then
            sawProbe77 := true
            reasons := reasons.push s!"probe exit 77 ({fmtProcOut r})"
          else
            throw (IO.userError s!"fs ns {mode} probe failed exit={r.exitCode}: {fmtProcOut r}")
      finally
        rawRmtree nsRoot
      if stopLoop then break
  let summary := if reasons.isEmpty then "no candidates" else " | ".intercalate reasons.toList
  if requireNs then
    throw (IO.userError s!"fs ns {mode} required but skipped: {summary}")
  IO.eprintln s!"fs ns {mode} skipped: {summary}"
  pure sawProbe77

private def runNsParent (requireNs : Bool) : IO Unit := do
  let probe := ((← IO.appDir) / "leanswe-fs-probe").toString
  let selfPing ← IO.Process.output { cmd := probe, args := #["ping"] }
  assertTrue s!"fs probe ping failed exit={selfPing.exitCode}" (selfPing.exitCode == 0)
  let (euid, _, _) ← rawGetCreds
  let mOnly : NsCandidate := ⟨#["-m", "--propagation", "private"], false⟩
  let rmUser : NsCandidate := ⟨#["-rm"], false⟩
  let rmAuto : NsCandidate := ⟨#["-rm", "--map-users=auto", "--map-groups=auto"], true⟩
  let mountCands := if euid == 0 then [mOnly, rmUser] else [rmUser]
  let multiCands ←
    if euid == 0 then
      let hasIds := (← idMapCovers "/proc/self/uid_map" 2) &&
        (← idMapCovers "/proc/self/gid_map" 3)
      pure (if hasIds then [mOnly, rmAuto] else [rmAuto])
    else
      pure [rmAuto]
  if ← runNsLayer probe "mount" mountCands requireNs then
    discard <| runNsLayer probe "multiuid" multiCands requireNs

private def runFs (seed : UInt64) (steps : Nat) : IO Unit := do
  let requireNs ← fsRequireNs
  checkModelRules
  let origCwd ← match ← cwd with
    | .ok bs => pure bs
    | .error e => throw (IO.userError s!"initial cwd failed: {repr e}")
  let origUmask ← rawSetUmask 0o022
  let sandbox ← rawMkdtemp
  try
    let creds ← rawGetCreds
    let priv := creds.1 == 0
    let env0 ← initEnv sandbox 0o022 creds
    let env1 ← runDirected sandbox env0 priv
    discard <| runRandom seed steps sandbox env1
  finally
    discard <| rawSetUmask origUmask
    discard <| rawChdir origCwd
    rawRmtree sandbox
  runNsParent requireNs

def suite : FuzzSuite := { name := "fs", run := runFs }

end Fuzz.Fs
