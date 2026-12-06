import Fuzz.Common.Rng
import Fuzz.Common.SigPump
import Fuzz.Common.Suite
import LeanSwe.Io.EnvVars.Interface
import LeanSwe.Io.Fs.Interface
import LeanSwe.Io.Process.Interface
import LeanSweProofs.Io.Fs.Model
import LeanSweProofs.Io.Process.Model

namespace Fuzz.Process

open Fuzz.Common LeanSwe.Io.Process LeanSweProofs LeanSweProofs.World LeanSweProofs.Io
open LeanSweProofs.Io.Process.Model

@[extern "leanswe_fuzz_fs_get_creds"]
private opaque rawGetCreds : IO (UInt32 × UInt32 × Array UInt32)

@[extern "leanswe_fuzz_fs_lstat_meta"]
private opaque rawLstatMeta (path : @& ByteArray) : IO (Option (UInt32 × UInt32 × UInt32))

private abbrev Gen := StateM Rng
private abbrev Env := World × ExecMeta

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

private def splitTarget (target : ByteArray) : Bool × List ByteArray := Id.run do
  let isAbs := !target.isEmpty && target.get! 0 == 0x2f
  let mut out : Array ByteArray := #[]
  let mut i := 0
  let mut segStart := 0
  while i < target.size do
    if target.get! i == 0x2f then
      if i > segStart then
        out := out.push (target.extract segStart i)
      i := i + 1
      segStart := i
    else
      i := i + 1
  if target.size > segStart then
    out := out.push (target.extract segStart target.size)
  return (isAbs, out.toList)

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
            let (isAbs, tSegs) := splitTarget target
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

private def firstAsciiToken (s : String) : String :=
  let isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r'
  String.ofList ((s.toList.dropWhile isWs).takeWhile (!isWs ·))

private def readCapEff : IO UInt64 := do
  let raw ← IO.FS.readFile "/proc/self/status"
  for line in raw.splitOn "\n" do
    if line.startsWith "CapEff:" then
      let rest := (line.drop 7).toString
      match parseHexU64? rest with
      | some v => return v
      | none => throw (IO.userError s!"malformed CapEff line: {line}")
  throw (IO.userError "missing CapEff in /proc/self/status")

private def readProtectedSymlinks : IO Bool := do
  let path := "/proc/sys/fs/protected_symlinks"
  let raw ← try IO.FS.readFile path catch e =>
    throw (IO.userError s!"cannot read {path}: {e}")
  match raw.trimAscii.toString with
  | "0" => pure false
  | "1" => pure true
  | other => throw (IO.userError s!"unexpected value in {path}: {repr other}")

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

private def readRlimStack : IO (Option Nat) := do
  let raw ← IO.FS.readFile "/proc/self/limits"
  let pfx := "Max stack size "
  for line in raw.splitOn "\n" do
    if line.startsWith pfx then
      let soft := firstAsciiToken (line.drop pfx.length).toString
      if soft == "unlimited" then return none
      match parseDecNat? soft with
      | some n => return some n
      | none => throw (IO.userError s!"malformed Max stack size line: {line}")
  throw (IO.userError "missing Max stack size in /proc/self/limits")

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

private def expectStep (tag : String) (oracle : ChildOracle) (env : Env) (spec : RunSpec)
    (out : Except ProcessError RunResult) (w' : World := env.1) : IO Unit := do
  if !step oracle env.1 env.2 spec out w' then
    let desc := match out with
      | .error e => s!".error {repr e}"
      | .ok r => s!".ok status={repr r.status} out={r.stdout.size} err={r.stderr.size}"
    throw (IO.userError s!"process model mismatch ({tag}): {desc}")

private def rejectOracle : ChildOracle :=
  fun _ => .exec fun _ _ => false

private def errOracle (allowed : List ProcessError) : ChildOracle :=
  fun _ => .loadErr allowed

private def okExactOracle (res : RunResult) : ChildOracle :=
  fun _ => ExecPlan.exact res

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
  let cwdOracle : ChildOracle := fun call =>
    if call.childCwd == dPath && call.host.fs.cwd == .alive then ExecPlan.exact okRes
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
  let deadCwd : Fs.Model.CwdState := .dead 0o000 0 0 (.live .root)
  let emDead : ExecMeta := { envRecreated.2 with fs := { envRecreated.2.fs with cwd := deadCwd } }
  checkValid "pure recreated dead cwd" (envRecreated.1, emDead)
  let deadCheckOracle : ChildOracle := fun call =>
    if call.childCwd == dPath && call.host.fs.cwd == deadCwd then ExecPlan.exact okRes
    else .exec fun _ _ => false
  let aliveCheckOracle : ChildOracle := fun call =>
    if call.childCwd == dPath && call.host.fs.cwd == .alive then ExecPlan.exact okRes
    else .exec fun _ _ => false
  assertTrue "pure dead cwd preserved on cwd=none" <|
    step deadCheckOracle envRecreated.1 emDead { program := b "/bin/p", cwd := none }
      (.ok okRes) envRecreated.1
  assertTrue "pure dead cwd not alive on cwd=none" <|
    !step aliveCheckOracle envRecreated.1 emDead { program := b "/bin/p", cwd := none }
      (.ok okRes) envRecreated.1
  assertTrue "pure recreated cwd=some becomes alive" <|
    step aliveCheckOracle envRecreated.1 emDead { program := b "/bin/p", cwd := some (b "/tmp/d") }
      (.ok okRes) envRecreated.1
  assertTrue "pure recreated cwd=some not dead" <|
    !step deadCheckOracle envRecreated.1 emDead { program := b "/bin/p", cwd := some (b "/tmp/d") }
      (.ok okRes) envRecreated.1

  assertTrue "pure exec 0644 unpriv denied" <|
    step rejectOracle wNoPerm emNoPerm { program := b "/bin/noexec" }
      (.error .permissionDenied) wNoPerm
  assertTrue "pure exec 0644 unpriv rejects ok" <|
    !step (okExactOracle okRes) wNoPerm emNoPerm { program := b "/bin/noexec" } (.ok okRes) wNoPerm
  assertTrue "pure exec 0644 root denied" <|
    step rejectOracle wNoPerm emRoot { program := b "/bin/noexec" }
      (.error .permissionDenied) wNoPerm
  assertTrue "pure exec 0644 root rejects ok" <|
    !step (okExactOracle okRes) wNoPerm emRoot { program := b "/bin/noexec" } (.ok okRes) wNoPerm
  assertTrue "pure exec 0100 root ok" <|
    step (okExactOracle okRes) wNoPerm emRoot { program := b "/bin/ownerx" } (.ok okRes) wNoPerm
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
      others := envProt0.2.fs.others.insert fifoPath ⟨.fifo, 0o755⟩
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
    !step (okExactOracle okRes) wProt emProt { program := b "/tmp/sticky/lp" } (.ok okRes) wProt
  assertTrue "pure trailing symlink ok when unprotected" <|
    step (okExactOracle okRes) wProt emNoProt { program := b "/tmp/sticky/lp" } (.ok okRes) wProt
  assertTrue "pure non-trailing protected symlink allows ok" <|
    step (okExactOracle okRes) wProt emProt { program := b "/tmp/sticky/lb/p" } (.ok okRes) wProt
  assertTrue "pure non-trailing protected symlink allows denied" <|
    step (okExactOracle okRes) wProt emProt { program := b "/tmp/sticky/lb/p" }
      (.error .permissionDenied) wProt
  assertTrue "pure non-trailing protected symlink + trail allows notDir" <|
    step rejectOracle wProt emProt { program := b "/tmp/sticky/ld/pslash" }
      (.error .notDir) wProt
  assertTrue "pure non-trailing protected symlink + trail allows denied" <|
    step rejectOracle wProt emProt { program := b "/tmp/sticky/ld/pslash" }
      (.error .permissionDenied) wProt
  assertTrue "pure non-trailing protected symlink + trail rejects ok" <|
    !step (okExactOracle okRes) wProt emProt { program := b "/tmp/sticky/ld/pslash" }
      (.ok okRes) wProt
  assertTrue "pure non-trailing protected cwd allows denied on exec" <|
    step (okExactOracle okRes) wProt emProt
      { program := b "/bin/p", cwd := some (b "/tmp/sticky/ld/sub") }
      (.error .permissionDenied) wProt
  assertTrue "pure non-trailing protected cwd allows ok on exec" <|
    step (okExactOracle okRes) wProt emProt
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

  let emStack4k : ExecMeta := { emNoPerm with rlimStack := some 4096 }
  let emStack8k : ExecMeta := { emNoPerm with rlimStack := some 8192 }
  let emStack512k : ExecMeta := { emNoPerm with rlimStack := some 524288 }
  let emStack64m : ExecMeta := { emNoPerm with rlimStack := some 67108864 }
  let emStackInf : ExecMeta := { emNoPerm with rlimStack := none }
  let spec4088 : RunSpec := { program := b "/bin/p", args := #[repByte 0x61 4073], env := some #[] }
  let spec4089 : RunSpec := { program := b "/bin/p", args := #[repByte 0x61 4074], env := some #[] }
  let spec8184 : RunSpec := { program := b "/bin/p", args := #[repByte 0x61 8169], env := some #[] }
  let spec8185 : RunSpec := { program := b "/bin/p", args := #[repByte 0x61 8170], env := some #[] }
  assertTrue "pure isTooBig 4088 ok" (!isTooBig emStack4k spec4088 #[])
  assertTrue "pure isTooBig 4089 big" (isTooBig emStack4k spec4089 #[])
  assertTrue "pure step 4088 ok" <|
    step (okExactOracle okRes) wNoPerm emStack4k spec4088 (.ok okRes) wNoPerm
  assertTrue "pure step 4089 invalidInput" <|
    step rejectOracle wNoPerm emStack4k spec4089 (.error .invalidInput) wNoPerm
  assertTrue "pure isTooBig 8184 ok" (!isTooBig emStack8k spec8184 #[])
  assertTrue "pure isTooBig 8185 big" (isTooBig emStack8k spec8185 #[])
  assertTrue "pure isTooBig 8185 unlimited ok" (!isTooBig emStackInf spec8185 #[])
  let specMaxStrOk : RunSpec :=
    { program := b "/bin/p", args := #[repByte 0x61 131071], env := some #[] }
  let specMaxStrBig : RunSpec :=
    { program := b "/bin/p", args := #[repByte 0x61 131072], env := some #[] }
  assertTrue "pure isTooBig maxStr ok" (!isTooBig emNoPerm specMaxStrOk #[])
  assertTrue "pure isTooBig maxStr big" (isTooBig emNoPerm specMaxStrBig #[])
  let halfLim := repByte 0x61 65516
  let specLimOk : RunSpec :=
    { program := b "/bin/p", args := #[halfLim, halfLim], env := some #[] }
  let specLimBig : RunSpec :=
    { program := b "/bin/p", args := #[halfLim, repByte 0x61 65517], env := some #[] }
  assertTrue "pure isTooBig stackLimit ok" (!isTooBig emStack512k specLimOk #[])
  assertTrue "pure isTooBig stackLimit big" (isTooBig emStack512k specLimBig #[])
  let chunk := repByte 0x61 99999
  let baseChunks := Array.replicate 62 chunk
  let specCapOk : RunSpec :=
    { program := b "/bin/p", args := baseChunks.push (repByte 0x61 90929), env := some #[] }
  let specCapBig : RunSpec :=
    { program := b "/bin/p", args := baseChunks.push (repByte 0x61 90930), env := some #[] }
  assertTrue "pure isTooBig cap 64m ok" (!isTooBig emStack64m specCapOk #[])
  assertTrue "pure isTooBig cap 64m big" (isTooBig emStack64m specCapBig #[])
  assertTrue "pure isTooBig cap inf ok" (!isTooBig emStackInf specCapOk #[])
  assertTrue "pure isTooBig cap inf big" (isTooBig emStackInf specCapBig #[])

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
  assertTrue "pure unlocked==absent fwd" <|
    step rejectOracle wNoPerm emNoPerm badSpec (.error .invalidInput) wExplicitUnlocked
  assertTrue "pure unlocked==absent rev" <|
    step rejectOracle wExplicitUnlocked emNoPerm badSpec (.error .invalidInput) wNoPerm
  assertTrue "pure unlocked==absent preExec" <|
    step rejectOracle wNoPerm emNoPerm { program := b "/bin/missing" }
      (.error .notFound) wExplicitUnlocked
  assertTrue "pure exclusive!=absent" <|
    !step rejectOracle wNoPerm emNoPerm badSpec (.error .invalidInput) wLocked
  assertTrue "pure absent!=exclusive" <|
    !step rejectOracle wLocked emNoPerm badSpec (.error .invalidInput) wNoPerm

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
    step (okExactOracle okRes) wA emA { program := b "/bin/swap" } (.ok okRes) wB
  assertTrue "pure env mutation rejected" <|
    !step (okExactOracle okRes) wA emA { program := b "/bin/swap" } (.ok okRes) wBadEnv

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

private def checkDirected (seed : UInt64) (probe : ByteArray) (tmpDir noPermDir : ByteArray)
    (parentCwd : ByteArray) (env0 : Env) (capEff : UInt64) : IO Env := do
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

  let mut env := env0
  env ← trackMkdir "mkdir sub" env subDir
  env ← trackMkdir "mkdir noperm" env noPermDir
  env ← trackChmod "chmod noperm" env noPermDir 0o000
  env ← trackWriteFile "write reg" env regFile (b "data")
  env ← trackWriteFile "write noexec" env noExecFile (b "#!/bin/sh\n")
  env ← trackChmod "chmod noexec" env noExecFile 0o644
  env ← trackWriteFile "write empty_exec" env emptyExecFile ByteArray.empty
  env ← trackChmod "chmod empty_exec" env emptyExecFile 0o755
  env ← trackWriteFile "write corrupt_elf" env corruptElfFile
    ⟨#[0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00]⟩
  env ← trackChmod "chmod corrupt_elf" env corruptElfFile 0o755
  env ← trackSymlink "symlink loopA" env loopB loopA
  env ← trackSymlink "symlink loopB" env loopA loopB
  env ← trackSymlink "symlink probeLink" env probe probeLink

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
  let noExecSpec : RunSpec := { program := noExecFile }
  expectStep "noexec 0644" rejectOracle env noExecSpec (← run noExecSpec)
  let notDirSpec : RunSpec := { program := joinPath regFile (b "child") }
  expectStep "notDir prog" rejectOracle env notDirSpec (← run notDirSpec)
  let emptyExecSpec : RunSpec := { program := emptyExecFile }
  expectStep "empty +x" rejectOracle env emptyExecSpec (← run emptyExecSpec)
  let corruptElfSpec : RunSpec := { program := corruptElfFile }
  expectStep "corrupt elf" (errOracle [.notExecutable]) env corruptElfSpec (← run corruptElfSpec)
  let loopProgSpec : RunSpec := { program := loopA }
  expectStep "symlinkLoop prog" rejectOracle env loopProgSpec (← run loopProgSpec)

  let cwdMiss : RunSpec := { program := probe, args := #[b "pwd"], cwd := some (joinPath tmpDir (b "no_dir")) }
  expectStep "cwd notFound" rejectOracle env cwdMiss (← run cwdMiss)
  let cwdNotDir : RunSpec := { program := probe, args := #[b "pwd"], cwd := some regFile }
  expectStep "cwd notDir" rejectOracle env cwdNotDir (← run cwdNotDir)
  let cwdLoop : RunSpec := { program := probe, args := #[b "pwd"], cwd := some loopA }
  expectStep "cwd symlinkLoop" rejectOracle env cwdLoop (← run cwdLoop)
  let euid := env.2.fs.euid
  let dacMatch := (capEff &&& 0x6) == (if euid == 0 then 0x6 else 0)
  if dacMatch && euid != 0 then
    let cwdDenied : RunSpec := { program := probe, args := #[b "pwd"], cwd := some noPermDir }
    expectStep "cwd permissionDenied" rejectOracle env cwdDenied (← run cwdDenied)

  let e2bigSpec : RunSpec := { program := probe, args := #[b "echo", repByte 0x41 4194304] }
  expectStep "e2big 4MiB" rejectOracle env e2bigSpec (← run e2bigSpec)

  let argv0Spec : RunSpec := { program := probe, args := #[b "argv0"] }
  expectStep "argv0 direct"
    (okExactOracle { status := .exited 0, stdout := probe, stderr := ByteArray.empty })
    env argv0Spec (← run argv0Spec)
  let argv0LinkSpec : RunSpec := { program := probeLink, args := #[b "argv0"] }
  expectStep "argv0 symlink"
    (okExactOracle { status := .exited 0, stdout := probeLink, stderr := ByteArray.empty })
    env argv0LinkSpec (← run argv0LinkSpec)

  let sampleArgs : Array ByteArray := #[b "", b "hello", ⟨#[0x01, 0x7f, 0x80, 0xfe, 0xff]⟩, b ""]
  let argsSpec : RunSpec := { program := probe, args := #[b "args"] ++ sampleArgs }
  expectStep "args empty+binary"
    (okExactOracle { status := .exited 0, stdout := renderNullArgs sampleArgs, stderr := ByteArray.empty })
    env argsSpec (← run argsSpec)

  let pwdInhSpec : RunSpec := { program := probe, args := #[b "pwd"], cwd := none }
  expectStep "pwd inherit"
    (okExactOracle { status := .exited 0, stdout := parentCwd, stderr := ByteArray.empty })
    env pwdInhSpec (← run pwdInhSpec)
  let pwdSubSpec : RunSpec := { program := probe, args := #[b "pwd"], cwd := some subDir }
  expectStep "pwd explicit sub"
    (okExactOracle { status := .exited 0, stdout := subDir, stderr := ByteArray.empty })
    env pwdSubSpec (← run pwdSubSpec)
  let parentAfter ← fsOk "parent cwd unchanged" LeanSwe.Io.Fs.cwd
  assertTrue "parent cwd unchanged after sub" (parentAfter == parentCwd)
  let pwdRootSpec : RunSpec := { program := probe, args := #[b "pwd"], cwd := some (b "/") }
  expectStep "pwd root"
    (okExactOracle { status := .exited 0, stdout := b "/", stderr := ByteArray.empty })
    env pwdRootSpec (← run pwdRootSpec)
  let parentAfterRoot ← fsOk "parent cwd unchanged root" LeanSwe.Io.Fs.cwd
  assertTrue "parent cwd unchanged after root" (parentAfterRoot == parentCwd)

  let envOracle : ChildOracle := fun call =>
    ExecPlan.exact { status := .exited 0, stdout := renderEnvEntries call.env, stderr := ByteArray.empty }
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
  expectStep "env explicit+dup" envOracle env envExpSpec (← run envExpSpec)
  let envEmptySpec : RunSpec := { program := probe, args := #[b "env"], env := some #[] }
  expectStep "env empty" envOracle env envEmptySpec (← run envEmptySpec)
  let envInhSpec : RunSpec := { program := probe, args := #[b "env"], env := none }
  expectStep "env inherit" envOracle env envInhSpec (← run envInhSpec)

  let allBytes := ByteArray.mk (Array.ofFn fun (i : Fin 256) => i.val.toUInt8)
  let binStdin := repPat allBytes 4096
  let echoEmpty : RunSpec := { program := probe, args := #[b "echo"], stdin := ByteArray.empty }
  expectStep "echo empty"
    (okExactOracle { status := .exited 0, stdout := ByteArray.empty, stderr := ByteArray.empty })
    env echoEmpty (← run echoEmpty)
  let echoBin : RunSpec := { program := probe, args := #[b "echo"], stdin := binStdin }
  expectStep "echo binary NUL"
    (okExactOracle { status := .exited 0, stdout := binStdin, stderr := ByteArray.empty })
    env echoBin (← run echoBin)

  let (pat, _) := (Rng.seed (seed ^^^ 0x50524f43)).nextBytes 251
  let twoMiB := repPat pat 2097152

  let earlyCloseSpec : RunSpec := {
    program := probe
    args := #[b "close_stdin_sleep", b "10"]
    stdin := twoMiB
  }
  expectStep "2MiB close_stdin_sleep"
    (okExactOracle { status := .exited 0, stdout := ByteArray.empty, stderr := ByteArray.empty })
    env earlyCloseSpec (← run earlyCloseSpec)

  let closeOutSpec : RunSpec := {
    program := probe
    args := #[b "close_out_read_stdin", sinkFile]
    stdin := twoMiB
  }
  expectStep "2MiB close_out_read_stdin"
    (okExactOracle { status := .exited 0, stdout := ByteArray.empty, stderr := ByteArray.empty })
    env closeOutSpec (← run closeOutSpec)
  let sinkData ← fsOk "read sink" (LeanSwe.Io.Fs.readFile sinkFile)
  assertTrue "2MiB sink exact match" (sinkData == twoMiB)

  let floodSpec : RunSpec := {
    program := probe
    args := #[b "flood_while_stdin"]
    stdin := twoMiB
  }
  let floodOracle : ChildOracle := fun _ =>
    .exec fun r _ =>
      r.status == .exited 0 &&
        r.stderr == b "2097152" &&
        allByte r.stdout 0x46
  expectStep "2MiB flood_while_stdin" floodOracle env floodSpec (← run floodSpec)
  assertTrue "flood oracle accepts empty stdout" <|
    step floodOracle env.1 env.2 floodSpec
      (.ok { status := .exited 0, stdout := ByteArray.empty, stderr := b "2097152" }) env.1

  let dualSpec : RunSpec := {
    program := probe
    args := #[b "dual", b "2097152", b "2097152"]
  }
  let dualOracle : ChildOracle := fun _ =>
    .exec fun r _ =>
      r.status == .exited 0 &&
        checkDualPattern r.stdout 2097152 0 &&
        checkDualPattern r.stderr 2097152 127
  expectStep "dual 2MiB" dualOracle env dualSpec (← run dualSpec)

  for code in [:256] do
    let sp : RunSpec := { program := probe, args := #[b "exit", b (toString code)] }
    expectStep s!"exit {code}"
      (okExactOracle { status := .exited code.toUInt8, stdout := ByteArray.empty, stderr := ByteArray.empty })
      env sp (← run sp)

  for sig in #[10, 15] do
    let sp : RunSpec := { program := probe, args := #[b "sig", b (toString sig)] }
    expectStep s!"sig {sig}"
      (okExactOracle { status := .signaled sig.toUInt32, stdout := ByteArray.empty, stderr := ByteArray.empty })
      env sp (← run sp)

  let targetAbs ← requireCanonical "touchFile" touchFile
  let touchSpec : RunSpec := { program := probe, args := #[b "touch", touchFile] }
  let touchOut ← run touchSpec
  let _ ← fsOk "stat touched" (LeanSwe.Io.Fs.stat touchFile)
  let wTouched : World := {
    env.1 with fs := { env.1.fs with nodes := env.1.fs.nodes.insert targetAbs (.file ByteArray.empty 0o600) }
  }
  let touchOracle : ChildOracle := fun _ =>
    .exec fun r w' =>
      r == { status := .exited 0, stdout := ByteArray.empty, stderr := ByteArray.empty } &&
        w'.fs.nodes.contains targetAbs
  expectStep "touch accepts wTouched" touchOracle env touchSpec touchOut wTouched
  assertTrue "touch rejects w0" (!step touchOracle env.1 env.2 touchSpec touchOut env.1)
  assertTrue "touch rejects FsState.empty"
    (!step touchOracle env.1 env.2 touchSpec touchOut { env.1 with fs := FsState.empty })
  pure env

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
    (env : Env) : IO Rng := do
  let (kind, rng) := rng.nextNat 8
  match kind with
  | 0 =>
    let (n, rng) := rng.nextRange 0 8192
    let (data, rng) := rng.nextBytes n
    let sp : RunSpec := { program := probe, args := #[b "echo"], stdin := data }
    expectStep s!"rand[{idx}] echo"
      (okExactOracle { status := .exited 0, stdout := data, stderr := ByteArray.empty })
      env sp (← run sp)
    pure rng
  | 1 =>
    let (no, rng) := rng.nextRange 0 8192
    let (ne, rng) := rng.nextRange 0 8192
    let sp : RunSpec := { program := probe, args := #[b "dual", b (toString no), b (toString ne)] }
    let orc : ChildOracle := fun _ =>
      .exec fun r _ =>
        r.status == .exited 0 &&
          checkDualPattern r.stdout no 0 &&
          checkDualPattern r.stderr ne 127
    expectStep s!"rand[{idx}] dual" orc env sp (← run sp)
    pure rng
  | 2 =>
    let (inherit, rng) := rng.nextBool
    let (envOpt, rng) :=
      if inherit then (none, rng)
      else
        let (ps, r') := genEnvPairs.run rng
        (some ps, r')
    let sp : RunSpec := { program := probe, args := #[b "env"], env := envOpt }
    let orc : ChildOracle := fun call =>
      ExecPlan.exact { status := .exited 0, stdout := renderEnvEntries call.env, stderr := ByteArray.empty }
    expectStep s!"rand[{idx}] env" orc env sp (← run sp)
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
      env sp (← run sp)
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
      env sp (← run sp)
    pure rng
  | 5 =>
    let (code, rng) := rng.nextNat 256
    let sp : RunSpec := { program := probe, args := #[b "exit", b (toString code)] }
    expectStep s!"rand[{idx}] exit"
      (okExactOracle { status := .exited code.toUInt8, stdout := ByteArray.empty, stderr := ByteArray.empty })
      env sp (← run sp)
    pure rng
  | 6 =>
    let (isTerm, rng) := rng.nextBool
    let sig : Nat := if isTerm then 15 else 10
    let sp : RunSpec := { program := probe, args := #[b "sig", b (toString sig)] }
    expectStep s!"rand[{idx}] sig"
      (okExactOracle { status := .signaled sig.toUInt32, stdout := ByteArray.empty, stderr := ByteArray.empty })
      env sp (← run sp)
    pure rng
  | _ =>
    let (sp, rng) := (genRandInvalid probe).run rng
    expectStep s!"rand[{idx}] invalid" rejectOracle env sp (← run sp)
    pure rng

private def runProcess (seed : UInt64) (steps : Nat) : IO Unit := do
  checkPureModel
  let capEff ← readCapEff
  let (euid, egid, grpArr) ← rawGetCreds
  let groups := grpArr.foldl (init := ({} : Std.HashSet UInt32)) (·.insert ·)
  let protectedSymlinks ← readProtectedSymlinks
  let pageSize ← readPageSize
  let rlimStack ← readRlimStack
  let probeReal ← IO.FS.realPath ((← IO.appDir) / "leanswe-process-probe")
  let probe := probeReal.toString.toUTF8
  assertTrue "probe path valid" (validateAbsPath probe)
  let probeAbs ← requireCanonical "probe" probe
  let probeBytes ← IO.FS.readBinFile probeReal
  let (probeMode, probeUid, probeGid) ← requireLstatMeta "probe" probe
  let parentCwd ← fsOk "parent cwd" LeanSwe.Io.Fs.cwd
  let parentAbs ← requireCanonical "parent cwd" parentCwd
  let inhEnv ← LeanSwe.Io.EnvVars.listEnv
  let wInit : World := {
    fs := FsState.empty
    procs := ProcsState.single 0 {
      cwd := parentAbs
      env := inhEnv.map fun (k, v) => ⟨k, v⟩
    }
  }
  let emInit : ExecMeta := {
    fs := { euid, egid, groups, protectedSymlinks, cwd := .alive }
    pageSize
    rlimStack
  }
  let mut env : Env := (wInit, emInit)
  env ← recordDirChain env parentAbs
  env ← recordDirChain env (probeAbs.parent?.getD .root)
  env := setNode env probeAbs (.file probeBytes probeMode) (probeUid, probeGid)
  let (envAfterTmp, realTmpAbs) ← recordPathWithSymlinks env (b "/tmp")
  env := envAfterTmp
  checkValid "init" env

  let (envWithDir, tmpDir) ← makeTempDir env realTmpAbs seed
  env := envWithDir
  let noPermDir := joinPath tmpDir (b "noperm")
  let subDir := joinPath tmpDir (b "sub")
  try
    env ← checkDirected seed probe tmpDir noPermDir parentCwd env capEff
    let spawnSteps := (steps + 9) / 10
    let (_, hits) ← withSigalrm 200_000 do
      let warm : RunSpec := {
        program := probe
        args := #[b "close_stdin_sleep", b "10"]
        stdin := repByte 0x5a 1024
      }
      expectStep "sigalrm warm"
        (okExactOracle { status := .exited 0, stdout := ByteArray.empty, stderr := ByteArray.empty })
        env warm (← run warm)
      let mut rng := Rng.seed (seed ^^^ 0x9e3779b97f4a7c15)
      for idx in [:spawnSteps] do
        rng ← runRandomStep idx rng probe tmpDir subDir parentCwd env
      for idx in [:steps] do
        let (sp, r') := (genRandInvalid probe).run rng
        rng := r'
        expectStep s!"rand_inv[{idx}]" rejectOracle env sp (← run sp)
    assertTrue s!"sigalrm fired (hits={hits})" (hits > 0)
  finally
    discard <| LeanSwe.Io.Fs.chmod noPermDir 0o700
    rmtreeBestEffort tmpDir

def suite : FuzzSuite := { name := "process", run := runProcess }

end Fuzz.Process
