import Fuzz.Common.Rng
import Fuzz.Common.SigPump
import Fuzz.Common.Suite
import LeanSwe.Io.EnvVars.Interface
import LeanSwe.Io.Fs.Interface
import LeanSwe.Io.Process.Interface
import LeanSweProofs.Io.Process.Model

namespace Fuzz.Process

open Fuzz.Common LeanSwe.Io.Process LeanSweProofs LeanSweProofs.World LeanSweProofs.Io.Process.Model

private abbrev Gen := StateM Rng

private def b (s : String) : ByteArray := s.toUTF8
private def joinPath (dir name : ByteArray) : ByteArray := dir.push 0x2f ++ name
private def repByte (byte : UInt8) (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n byte)
private def repPat (pat : ByteArray) (n : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn fun (i : Fin n) => pat.get! (i.val % pat.size))

private def hasPfx (bs pfx : ByteArray) : Bool :=
  bs.size >= pfx.size && bs.extract 0 pfx.size == pfx

private def assertTrue (tag : String) (ok : Bool) : IO Unit := do
  if !ok then throw (IO.userError s!"process fuzz failed ({tag})")

private def fsOk {α : Type} (tag : String) (act : IO (Except LeanSwe.Io.Fs.FsError α)) : IO α := do
  match ← act with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"process fuzz fs error ({tag}): {repr e}")

private def parseAbsPath? (p : ByteArray) : Option AbsPath :=
  if !validateAbsPath p then none
  else if p.size == 1 then some .root
  else Id.run do
    let mut segs : Array ByteArray := #[]
    let mut i := 1
    let mut start := 1
    while i < p.size do
      if p.get! i == 0x2f then
        segs := segs.push (p.extract start i)
        i := i + 1
        start := i
      else
        i := i + 1
    segs := segs.push (p.extract start p.size)
    return some ⟨segs.toList⟩

private def ensureDirChain (fs : FsState) (p : AbsPath) (mode : UInt32 := 0o755) : FsState :=
  Id.run do
    let mut nodes := fs.nodes
    let mut pref : List ByteArray := []
    for seg in p.segments do
      pref := pref ++ [seg]
      let cur : AbsPath := ⟨pref⟩
      if !nodes.contains cur then
        nodes := nodes.insert cur (.dir mode)
    return { fs with nodes }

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

private def readCapEff : IO UInt64 := do
  let raw ← IO.FS.readFile "/proc/self/status"
  for line in raw.splitOn "\n" do
    if line.startsWith "CapEff:" then
      let rest := (line.drop 7).toString
      match parseHexU64? rest with
      | some v => return v
      | none => throw (IO.userError s!"malformed CapEff line: {line}")
  throw (IO.userError "missing CapEff in /proc/self/status")

private def makeTempDir (seed : UInt64) : IO ByteArray := do
  let pid ← IO.Process.getPID
  for attempt in [:128] do
    let s := s!"/tmp/leanswe-proc-{pid}-{seed}-{attempt}"
    let p := b s
    match ← LeanSwe.Io.Fs.mkdir p with
    | .ok () => return p
    | .error .alreadyExists => continue
    | .error e => throw (IO.userError s!"mkdir {s} failed: {repr e}")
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

private def makeExactLenPath (base : ByteArray) (targetLen : Nat) : ByteArray := Id.run do
  let mut cur := base
  while cur.size < targetLen do
    let rem := targetLen - cur.size - 1
    let segLen := min rem 200
    cur := cur.push 0x2f ++ repByte 0x61 segLen
  return cur

private def expectStep (tag : String) (oracle : ChildOracle) (w : World) (spec : RunSpec)
    (out : Except ProcessError RunResult) (w' : World := w) : IO Unit := do
  if !step oracle w spec out w' then
    let desc := match out with
      | .error e => s!".error {repr e}"
      | .ok r => s!".ok status={repr r.status} out={r.stdout.size} err={r.stderr.size}"
    throw (IO.userError s!"process model mismatch ({tag}): {desc}")

private def rejectOracle : ChildOracle :=
  fun _ _ _ _ _ _ _ => .exec fun _ _ => false

private def errOracle (allowed : List ProcessError) : ChildOracle :=
  fun _ _ _ _ _ _ _ => .preExecErr allowed

private def okExactOracle (res : RunResult) : ChildOracle :=
  fun _ _ _ _ _ _ _ => ExecPlan.exact res

private def checkPureModel : IO Unit := do
  let dPath : AbsPath := ⟨[b "tmp", b "d"]⟩
  let wNoPerm : World := {
    fs := { nodes := (ensureDirChain FsState.empty ⟨[b "tmp"]⟩).nodes.insert dPath (.dir 0o000) }
    procs := ProcsState.single 0 { cwd := dPath, env := #[⟨b "K", b "V"⟩] }
  }
  assertTrue "pure wNoPerm valid" wNoPerm.isValid
  let cwdOracle : ChildOracle := fun fs selfCwd _ _ cwd? _ _ =>
    match cwd? with
    | none => ExecPlan.exact { status := .exited 0, stdout := b "ok", stderr := ByteArray.empty }
    | some raw =>
      match parseAbsPath? raw with
      | some p =>
        match fs.nodes.get? p with
        | some (.dir mode) =>
          if (mode &&& 0o111) == 0 then .preExecErr [.permissionDenied]
          else ExecPlan.exact { status := .exited 0, stdout := b (toString selfCwd.segments.length), stderr := ByteArray.empty }
        | _ => .preExecErr [.notFound]
      | none => .preExecErr [.invalidInput]
  let okRes : RunResult := { status := .exited 0, stdout := b "ok", stderr := ByteArray.empty }
  assertTrue "pure cwd=none ok" <|
    step cwdOracle wNoPerm { program := b "/bin/p", cwd := none } (.ok okRes) wNoPerm
  assertTrue "pure cwd=some denied" <|
    step cwdOracle wNoPerm { program := b "/bin/p", cwd := some (b "/tmp/d") }
      (.error .permissionDenied) wNoPerm
  assertTrue "pure cwd=some rejects ok" <|
    !step cwdOracle wNoPerm { program := b "/bin/p", cwd := some (b "/tmp/d") } (.ok okRes) wNoPerm

  let wExplicitUnlocked : World := {
    wNoPerm with fs := { wNoPerm.fs with locks := wNoPerm.fs.locks.insert dPath .unlocked }
  }
  let wLocked : World := {
    wNoPerm with fs := { wNoPerm.fs with locks := wNoPerm.fs.locks.insert dPath (.exclusive 1) }
  }
  let badSpec : RunSpec := { program := b "relative" }
  assertTrue "pure unlocked==absent fwd" <|
    step rejectOracle wNoPerm badSpec (.error .invalidInput) wExplicitUnlocked
  assertTrue "pure unlocked==absent rev" <|
    step rejectOracle wExplicitUnlocked badSpec (.error .invalidInput) wNoPerm
  assertTrue "pure unlocked==absent preExec" <|
    step (errOracle [.notFound]) wNoPerm { program := b "/bin/missing" }
      (.error .notFound) wExplicitUnlocked
  assertTrue "pure exclusive!=absent" <|
    !step rejectOracle wNoPerm badSpec (.error .invalidInput) wLocked
  assertTrue "pure absent!=exclusive" <|
    !step rejectOracle wLocked badSpec (.error .invalidInput) wNoPerm

  let dirA : AbsPath := ⟨[b "tmp", b "a"]⟩
  let dirB : AbsPath := ⟨[b "tmp", b "b"]⟩
  let baseNodes := ((ensureDirChain FsState.empty ⟨[b "tmp"]⟩).nodes.insert dirA (.dir 0o755)).insert dirB (.dir 0o755)
  let wA : World := { fs := { nodes := baseNodes }, procs := ProcsState.single 0 { cwd := dirA, env := #[⟨b "A", b "1"⟩] } }
  let wB : World := { fs := { nodes := baseNodes }, procs := ProcsState.single 0 { cwd := dirB, env := #[⟨b "A", b "1"⟩] } }
  let wBadEnv : World := { wB with procs := ProcsState.single 0 { cwd := dirB, env := #[⟨b "A", b "2"⟩] } }
  assertTrue "pure dir swap passes externalStep" (World.externalStep wA wB)
  assertTrue "pure dir swap passes model" <|
    step (okExactOracle okRes) wA { program := b "/bin/swap" } (.ok okRes) wB
  assertTrue "pure env mutation rejected" <|
    !step (okExactOracle okRes) wA { program := b "/bin/swap" } (.ok okRes) wBadEnv

  let flagPath : AbsPath := ⟨[b "tmp", b "flag"]⟩
  let fsOracle : ChildOracle := fun fs _ _ _ _ _ _ =>
    if fs.nodes.contains flagPath then ExecPlan.exact okRes else .preExecErr [.notFound]
  let wWithFlag : World := { wA with fs := { nodes := baseNodes.insert flagPath (.file ByteArray.empty 0o600) } }
  assertTrue "pure multi-step before flag" <|
    step fsOracle wA { program := b "/bin/f" } (.error .notFound) wA
  assertTrue "pure multi-step before flag rejects ok" <|
    !step fsOracle wA { program := b "/bin/f" } (.ok okRes) wA
  assertTrue "pure multi-step after flag" <|
    step fsOracle wWithFlag { program := b "/bin/f" } (.ok okRes) wWithFlag
  assertTrue "pure multi-step after flag rejects err" <|
    !step fsOracle wWithFlag { program := b "/bin/f" } (.error .notFound) wWithFlag

private def checkDirected (seed : UInt64) (probe : ByteArray) (tmpDir noPermDir : ByteArray)
    (parentCwd : ByteArray) (w0 : World) (capEff : UInt64) : IO Unit := do
  let subDir := joinPath tmpDir (b "sub")
  let regFile := joinPath tmpDir (b "reg")
  let noExecFile := joinPath tmpDir (b "noexec")
  let emptyExecFile := joinPath tmpDir (b "empty_exec")
  let corruptElfFile := joinPath tmpDir (b "corrupt_elf")
  let loopA := joinPath tmpDir (b "loop_a")
  let loopB := joinPath tmpDir (b "loop_b")
  let probeLink := joinPath tmpDir (b "probe_link")
  let sinkFile := joinPath tmpDir (b "stdin_sink")
  let touchFile := joinPath tmpDir (b "touched")

  fsOk "mkdir sub" <| LeanSwe.Io.Fs.mkdir subDir
  fsOk "mkdir noperm" <| LeanSwe.Io.Fs.mkdir noPermDir
  fsOk "chmod noperm" <| LeanSwe.Io.Fs.chmod noPermDir 0o000
  fsOk "write reg" <| LeanSwe.Io.Fs.writeFile regFile (b "data")
  fsOk "write noexec" <| LeanSwe.Io.Fs.writeFile noExecFile (b "#!/bin/sh\n")
  fsOk "chmod noexec" <| LeanSwe.Io.Fs.chmod noExecFile 0o644
  fsOk "write empty_exec" <| LeanSwe.Io.Fs.writeFile emptyExecFile ByteArray.empty
  fsOk "chmod empty_exec" <| LeanSwe.Io.Fs.chmod emptyExecFile 0o755
  fsOk "write corrupt_elf" <| LeanSwe.Io.Fs.writeFile corruptElfFile ⟨#[0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00]⟩
  fsOk "chmod corrupt_elf" <| LeanSwe.Io.Fs.chmod corruptElfFile 0o755
  fsOk "symlink loopA" <| LeanSwe.Io.Fs.symlink loopB loopA
  fsOk "symlink loopB" <| LeanSwe.Io.Fs.symlink loopA loopB
  fsOk "symlink probeLink" <| LeanSwe.Io.Fs.symlink probe probeLink

  let path4096 := makeExactLenPath tmpDir 4096
  let path4095 := makeExactLenPath tmpDir 4095
  let seg256 := joinPath tmpDir (repByte 0x78 256)
  let seg255 := joinPath tmpDir (repByte 0x78 255)

  let badPaths : Array ByteArray := #[
    b "", b "rel", b "bin/true", b "/tmp/", b "/tmp//a", b "/tmp/.", b "/tmp/..",
    b "/tmp/./a", b "/tmp/../a", ⟨#[0x2f, 0x74, 0, 0x61]⟩, path4096, seg256
  ]
  for h : i in [0 : badPaths.size] do
    let bp := badPaths[i]
    let sp1 : RunSpec := { program := bp }
    expectStep s!"bad program[{i}]" rejectOracle w0 sp1 (← run sp1)
    let sp2 : RunSpec := { program := probe, args := #[b "pwd"], cwd := some bp }
    expectStep s!"bad cwd[{i}]" rejectOracle w0 sp2 (← run sp2)

  let badArgSpecs : Array (Array ByteArray) := #[
    #[⟨#[0]⟩],
    #[⟨#[0x61, 0, 0x62]⟩],
    #[b "echo", ⟨#[0x78, 0]⟩]
  ]
  for h : i in [0 : badArgSpecs.size] do
    let sp : RunSpec := { program := probe, args := badArgSpecs[i] }
    expectStep s!"bad args[{i}]" rejectOracle w0 sp (← run sp)

  let badEnvs : Array (Array (ByteArray × ByteArray)) := #[
    #[(b "", b "v")],
    #[(⟨#[0x41, 0, 0x42]⟩, b "v")],
    #[(b "A=B", b "v")],
    #[(b "A", ⟨#[0x76, 0, 0x77]⟩)],
    #[(b "OK", b "1"), (b "BAD=KEY", b "2")]
  ]
  for h : i in [0 : badEnvs.size] do
    let sp : RunSpec := { program := probe, args := #[b "env"], env := some badEnvs[i] }
    expectStep s!"bad env[{i}]" rejectOracle w0 sp (← run sp)

  let rootProg : RunSpec := { program := b "/" }
  expectStep "program=/" (errOracle [.permissionDenied]) w0 rootProg (← run rootProg)
  let p4095Spec : RunSpec := { program := path4095 }
  expectStep "program 4095" (errOracle [.notFound]) w0 p4095Spec (← run p4095Spec)
  let s255Spec : RunSpec := { program := seg255 }
  expectStep "program seg255" (errOracle [.notFound]) w0 s255Spec (← run s255Spec)

  let missProg : RunSpec := { program := joinPath tmpDir (b "missing") }
  expectStep "notFound" (errOracle [.notFound]) w0 missProg (← run missProg)
  let dirProg : RunSpec := { program := b "/tmp" }
  expectStep "dir /tmp" (errOracle [.permissionDenied]) w0 dirProg (← run dirProg)
  let noExecSpec : RunSpec := { program := noExecFile }
  expectStep "noexec 0644" (errOracle [.permissionDenied]) w0 noExecSpec (← run noExecSpec)
  let notDirSpec : RunSpec := { program := joinPath regFile (b "child") }
  expectStep "notDir prog" (errOracle [.notDir]) w0 notDirSpec (← run notDirSpec)
  let emptyExecSpec : RunSpec := { program := emptyExecFile }
  expectStep "empty +x" (errOracle [.notExecutable]) w0 emptyExecSpec (← run emptyExecSpec)
  let corruptElfSpec : RunSpec := { program := corruptElfFile }
  expectStep "corrupt elf" (errOracle [.notExecutable]) w0 corruptElfSpec (← run corruptElfSpec)
  let loopProgSpec : RunSpec := { program := loopA }
  expectStep "symlinkLoop prog" (errOracle [.symlinkLoop]) w0 loopProgSpec (← run loopProgSpec)

  let cwdMiss : RunSpec := { program := probe, args := #[b "pwd"], cwd := some (joinPath tmpDir (b "no_dir")) }
  expectStep "cwd notFound" (errOracle [.notFound]) w0 cwdMiss (← run cwdMiss)
  let cwdNotDir : RunSpec := { program := probe, args := #[b "pwd"], cwd := some regFile }
  expectStep "cwd notDir" (errOracle [.notDir]) w0 cwdNotDir (← run cwdNotDir)
  let cwdLoop : RunSpec := { program := probe, args := #[b "pwd"], cwd := some loopA }
  expectStep "cwd symlinkLoop" (errOracle [.symlinkLoop]) w0 cwdLoop (← run cwdLoop)
  if (capEff &&& 0x6) == 0 then
    let cwdDenied : RunSpec := { program := probe, args := #[b "pwd"], cwd := some noPermDir }
    expectStep "cwd permissionDenied" (errOracle [.permissionDenied]) w0 cwdDenied (← run cwdDenied)

  let e2bigSpec : RunSpec := { program := probe, args := #[b "echo", repByte 0x41 4194304] }
  expectStep "e2big 4MiB" (errOracle [.invalidInput]) w0 e2bigSpec (← run e2bigSpec)

  let argv0Spec : RunSpec := { program := probe, args := #[b "argv0"] }
  expectStep "argv0 direct"
    (okExactOracle { status := .exited 0, stdout := probe, stderr := ByteArray.empty })
    w0 argv0Spec (← run argv0Spec)
  let argv0LinkSpec : RunSpec := { program := probeLink, args := #[b "argv0"] }
  expectStep "argv0 symlink"
    (okExactOracle { status := .exited 0, stdout := probeLink, stderr := ByteArray.empty })
    w0 argv0LinkSpec (← run argv0LinkSpec)

  let sampleArgs : Array ByteArray := #[b "", b "hello", ⟨#[0x01, 0x7f, 0x80, 0xfe, 0xff]⟩, b ""]
  let argsSpec : RunSpec := { program := probe, args := #[b "args"] ++ sampleArgs }
  expectStep "args empty+binary"
    (okExactOracle { status := .exited 0, stdout := renderNullArgs sampleArgs, stderr := ByteArray.empty })
    w0 argsSpec (← run argsSpec)

  let pwdInhSpec : RunSpec := { program := probe, args := #[b "pwd"], cwd := none }
  expectStep "pwd inherit"
    (okExactOracle { status := .exited 0, stdout := parentCwd, stderr := ByteArray.empty })
    w0 pwdInhSpec (← run pwdInhSpec)
  let pwdSubSpec : RunSpec := { program := probe, args := #[b "pwd"], cwd := some subDir }
  expectStep "pwd explicit sub"
    (okExactOracle { status := .exited 0, stdout := subDir, stderr := ByteArray.empty })
    w0 pwdSubSpec (← run pwdSubSpec)
  let parentAfter ← fsOk "parent cwd unchanged" LeanSwe.Io.Fs.cwd
  assertTrue "parent cwd unchanged after sub" (parentAfter == parentCwd)
  let pwdRootSpec : RunSpec := { program := probe, args := #[b "pwd"], cwd := some (b "/") }
  expectStep "pwd root"
    (okExactOracle { status := .exited 0, stdout := b "/", stderr := ByteArray.empty })
    w0 pwdRootSpec (← run pwdRootSpec)
  let parentAfterRoot ← fsOk "parent cwd unchanged root" LeanSwe.Io.Fs.cwd
  assertTrue "parent cwd unchanged after root" (parentAfterRoot == parentCwd)

  let envOracle : ChildOracle := fun _ _ _ _ _ effEnv _ =>
    ExecPlan.exact { status := .exited 0, stdout := renderEnvEntries effEnv, stderr := ByteArray.empty }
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
  expectStep "env explicit+dup" envOracle w0 envExpSpec (← run envExpSpec)
  let envEmptySpec : RunSpec := { program := probe, args := #[b "env"], env := some #[] }
  expectStep "env empty" envOracle w0 envEmptySpec (← run envEmptySpec)
  let envInhSpec : RunSpec := { program := probe, args := #[b "env"], env := none }
  expectStep "env inherit" envOracle w0 envInhSpec (← run envInhSpec)

  let allBytes := ByteArray.mk (Array.ofFn fun (i : Fin 256) => i.val.toUInt8)
  let binStdin := repPat allBytes 4096
  let echoEmpty : RunSpec := { program := probe, args := #[b "echo"], stdin := ByteArray.empty }
  expectStep "echo empty"
    (okExactOracle { status := .exited 0, stdout := ByteArray.empty, stderr := ByteArray.empty })
    w0 echoEmpty (← run echoEmpty)
  let echoBin : RunSpec := { program := probe, args := #[b "echo"], stdin := binStdin }
  expectStep "echo binary NUL"
    (okExactOracle { status := .exited 0, stdout := binStdin, stderr := ByteArray.empty })
    w0 echoBin (← run echoBin)

  let (pat, _) := (Rng.seed (seed ^^^ 0x50524f43)).nextBytes 251
  let twoMiB := repPat pat 2097152

  let earlyCloseSpec : RunSpec := {
    program := probe
    args := #[b "close_stdin_sleep", b "10"]
    stdin := twoMiB
  }
  expectStep "2MiB close_stdin_sleep"
    (okExactOracle { status := .exited 0, stdout := ByteArray.empty, stderr := ByteArray.empty })
    w0 earlyCloseSpec (← run earlyCloseSpec)

  let closeOutSpec : RunSpec := {
    program := probe
    args := #[b "close_out_read_stdin", sinkFile]
    stdin := twoMiB
  }
  expectStep "2MiB close_out_read_stdin"
    (okExactOracle { status := .exited 0, stdout := ByteArray.empty, stderr := ByteArray.empty })
    w0 closeOutSpec (← run closeOutSpec)
  let sinkData ← fsOk "read sink" (LeanSwe.Io.Fs.readFile sinkFile)
  assertTrue "2MiB sink exact match" (sinkData == twoMiB)

  let floodSpec : RunSpec := {
    program := probe
    args := #[b "flood_while_stdin"]
    stdin := twoMiB
  }
  let floodOracle : ChildOracle := fun _ _ _ _ _ _ _ =>
    .exec fun r _ =>
      r.status == .exited 0 &&
        r.stderr == b "2097152" &&
        allByte r.stdout 0x46
  expectStep "2MiB flood_while_stdin" floodOracle w0 floodSpec (← run floodSpec)
  assertTrue "flood oracle accepts empty stdout" <|
    step floodOracle w0 floodSpec
      (.ok { status := .exited 0, stdout := ByteArray.empty, stderr := b "2097152" }) w0

  let dualSpec : RunSpec := {
    program := probe
    args := #[b "dual", b "2097152", b "2097152"]
  }
  let dualOracle : ChildOracle := fun _ _ _ _ _ _ _ =>
    .exec fun r _ =>
      r.status == .exited 0 &&
        checkDualPattern r.stdout 2097152 0 &&
        checkDualPattern r.stderr 2097152 127
  expectStep "dual 2MiB" dualOracle w0 dualSpec (← run dualSpec)

  for code in [:256] do
    let sp : RunSpec := { program := probe, args := #[b "exit", b (toString code)] }
    expectStep s!"exit {code}"
      (okExactOracle { status := .exited code.toUInt8, stdout := ByteArray.empty, stderr := ByteArray.empty })
      w0 sp (← run sp)

  for sig in #[10, 15] do
    let sp : RunSpec := { program := probe, args := #[b "sig", b (toString sig)] }
    expectStep s!"sig {sig}"
      (okExactOracle { status := .signaled sig.toUInt32, stdout := ByteArray.empty, stderr := ByteArray.empty })
      w0 sp (← run sp)

  let some targetAbs := parseAbsPath? touchFile
    | throw (IO.userError "touchFile not canonical")
  let touchSpec : RunSpec := { program := probe, args := #[b "touch", touchFile] }
  let touchOut ← run touchSpec
  let _ ← fsOk "stat touched" (LeanSwe.Io.Fs.stat touchFile)
  let fsBase := ensureDirChain w0.fs (targetAbs.parent?.getD .root)
  let wTouched : World := {
    w0 with fs := { fsBase with nodes := fsBase.nodes.insert targetAbs (.file ByteArray.empty 0o600) }
  }
  let touchOracle : ChildOracle := fun _ _ _ _ _ _ _ =>
    .exec fun r w' =>
      r == { status := .exited 0, stdout := ByteArray.empty, stderr := ByteArray.empty } &&
        w'.fs.nodes.contains targetAbs
  expectStep "touch accepts wTouched" touchOracle w0 touchSpec touchOut wTouched
  assertTrue "touch rejects w0" (!step touchOracle w0 touchSpec touchOut w0)
  assertTrue "touch rejects FsState.empty"
    (!step touchOracle w0 touchSpec touchOut { w0 with fs := FsState.empty })

private def genNonNulBytes (len : Nat) (allowEq : Bool) : Gen ByteArray := do
  let mut out := ByteArray.emptyWithCapacity len
  for _ in [:len] do
    let ascii ← modifyGet Rng.nextBool
    let v ← modifyGet fun r => if ascii then r.nextRange 0x20 0x7e else r.nextRange 0x01 0xff
    out := out.push (if !allowEq && v == 0x3d then 0x5f else v.toUInt8)
  return out

private def genEnvKey : Gen ByteArray := do
  let k ← genNonNulBytes (← modifyGet (·.nextRange 1 20)) false
  return if hasPfx k (b "LD_") || hasPfx k (b "GLIBC_") then b "X" ++ k else k

private def genEnvPairs : Gen (Array (ByteArray × ByteArray)) := do
  let cnt ← modifyGet (·.nextRange 0 12)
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
    let vlen ← modifyGet (·.nextRange 0 48)
    let v ← genNonNulBytes vlen true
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

private def runRandomStep (idx : Nat) (rng : Rng) (probe tmpDir subDir parentCwd : ByteArray)
    (w0 : World) : IO Rng := do
  let (kind, rng) := rng.nextNat 8
  match kind with
  | 0 =>
    let (n, rng) := rng.nextRange 0 8192
    let (data, rng) := rng.nextBytes n
    let sp : RunSpec := { program := probe, args := #[b "echo"], stdin := data }
    expectStep s!"rand[{idx}] echo"
      (okExactOracle { status := .exited 0, stdout := data, stderr := ByteArray.empty })
      w0 sp (← run sp)
    pure rng
  | 1 =>
    let (no, rng) := rng.nextRange 0 8192
    let (ne, rng) := rng.nextRange 0 8192
    let sp : RunSpec := { program := probe, args := #[b "dual", b (toString no), b (toString ne)] }
    let orc : ChildOracle := fun _ _ _ _ _ _ _ =>
      .exec fun r _ =>
        r.status == .exited 0 &&
          checkDualPattern r.stdout no 0 &&
          checkDualPattern r.stderr ne 127
    expectStep s!"rand[{idx}] dual" orc w0 sp (← run sp)
    pure rng
  | 2 =>
    let (inherit, rng) := rng.nextBool
    let (envOpt, rng) :=
      if inherit then (none, rng)
      else
        let (ps, r') := genEnvPairs.run rng
        (some ps, r')
    let sp : RunSpec := { program := probe, args := #[b "env"], env := envOpt }
    let orc : ChildOracle := fun _ _ _ _ _ effEnv _ =>
      ExecPlan.exact { status := .exited 0, stdout := renderEnvEntries effEnv, stderr := ByteArray.empty }
    expectStep s!"rand[{idx}] env" orc w0 sp (← run sp)
    pure rng
  | 3 =>
    let (pick, rng) := rng.nextNat 4
    let (cwdOpt, want) := match pick with
      | 0 => (none, parentCwd)
      | 1 => (some tmpDir, tmpDir)
      | 2 => (some subDir, subDir)
      | _ => (some (b "/"), b "/")
    let sp : RunSpec := { program := probe, args := #[b "pwd"], cwd := cwdOpt }
    expectStep s!"rand[{idx}] pwd"
      (okExactOracle { status := .exited 0, stdout := want, stderr := ByteArray.empty })
      w0 sp (← run sp)
    pure rng
  | 4 =>
    let (ac, rng) := rng.nextRange 0 8
    let (xs, rng) := (Id.run do
      let mut arr : Array ByteArray := #[]
      let mut cur := rng
      for _ in [:ac] do
        let (l, r1) := cur.nextRange 0 24
        let (a, r2) := (genNonNulBytes l true).run r1
        arr := arr.push a
        cur := r2
      return (arr, cur))
    let sp : RunSpec := { program := probe, args := #[b "args"] ++ xs }
    expectStep s!"rand[{idx}] args"
      (okExactOracle { status := .exited 0, stdout := renderNullArgs xs, stderr := ByteArray.empty })
      w0 sp (← run sp)
    pure rng
  | 5 =>
    let (code, rng) := rng.nextNat 256
    let sp : RunSpec := { program := probe, args := #[b "exit", b (toString code)] }
    expectStep s!"rand[{idx}] exit"
      (okExactOracle { status := .exited code.toUInt8, stdout := ByteArray.empty, stderr := ByteArray.empty })
      w0 sp (← run sp)
    pure rng
  | 6 =>
    let (isTerm, rng) := rng.nextBool
    let sig : Nat := if isTerm then 15 else 10
    let sp : RunSpec := { program := probe, args := #[b "sig", b (toString sig)] }
    expectStep s!"rand[{idx}] sig"
      (okExactOracle { status := .signaled sig.toUInt32, stdout := ByteArray.empty, stderr := ByteArray.empty })
      w0 sp (← run sp)
    pure rng
  | _ =>
    let (sp, rng) := (genRandInvalid probe).run rng
    expectStep s!"rand[{idx}] invalid" rejectOracle w0 sp (← run sp)
    pure rng

private def runProcess (seed : UInt64) (steps : Nat) : IO Unit := do
  checkPureModel
  let capEff ← readCapEff
  let probeReal ← IO.FS.realPath ((← IO.appDir) / "leanswe-process-probe")
  let probe := probeReal.toString.toUTF8
  assertTrue "probe path valid" (validateAbsPath probe)
  let parentCwd ← fsOk "parent cwd" LeanSwe.Io.Fs.cwd
  let some parentAbs := parseAbsPath? parentCwd
    | throw (IO.userError "parent cwd is not canonical")
  let inhEnv ← LeanSwe.Io.EnvVars.listEnv
  let w0 : World := {
    fs := ensureDirChain FsState.empty parentAbs
    procs := ProcsState.single 0 {
      cwd := parentAbs
      env := inhEnv.map fun (k, v) => ⟨k, v⟩
    }
  }
  assertTrue "w0 valid" w0.isValid

  let tmpDir ← makeTempDir seed
  let noPermDir := joinPath tmpDir (b "noperm")
  let subDir := joinPath tmpDir (b "sub")
  try
    checkDirected seed probe tmpDir noPermDir parentCwd w0 capEff
    let spawnSteps := (steps + 9) / 10
    let (_, hits) ← withSigalrm 200_000 do
      let warm : RunSpec := {
        program := probe
        args := #[b "close_stdin_sleep", b "10"]
        stdin := repByte 0x5a 1024
      }
      expectStep "sigalrm warm"
        (okExactOracle { status := .exited 0, stdout := ByteArray.empty, stderr := ByteArray.empty })
        w0 warm (← run warm)
      let mut rng := Rng.seed (seed ^^^ 0x9e3779b97f4a7c15)
      for idx in [:spawnSteps] do
        rng ← runRandomStep idx rng probe tmpDir subDir parentCwd w0
      for idx in [:steps] do
        let (sp, r') := (genRandInvalid probe).run rng
        rng := r'
        expectStep s!"rand_inv[{idx}]" rejectOracle w0 sp (← run sp)
    assertTrue s!"sigalrm fired (hits={hits})" (hits > 0)
  finally
    discard <| LeanSwe.Io.Fs.chmod noPermDir 0o700
    rmtreeBestEffort tmpDir

def suite : FuzzSuite := { name := "process", run := runProcess }

end Fuzz.Process
