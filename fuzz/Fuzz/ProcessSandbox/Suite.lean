import Fuzz.Common.Rng
import Fuzz.Common.Suite
import LeanSwe.Io.Fs.Interface
import LeanSwe.Io.Fs.Types
import LeanSwe.Io.ProcessSandbox.Interface
import LeanSwe.Io.ProcessSandbox.Types
import LeanSweProofs.Io.ProcessSandbox.Model

namespace Fuzz.ProcessSandbox

open Fuzz.Common
open LeanSwe.Io.Fs
open LeanSwe.Io.ProcessSandbox
open LeanSweProofs.Io.ProcessSandbox.Model

private def b (s : String) : ByteArray := s.toUTF8

private def join (dir name : ByteArray) : ByteArray :=
  if dir == b "/" then dir ++ name else dir.push 0x2f ++ name

private def repByte (byte : UInt8) (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n byte)

private def byteAt (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs[i] else 0

private def fail {α : Type} (tag : String) : IO α :=
  throw (IO.userError s!"processsandbox fuzz failed ({tag})")

private def assertTrue (tag : String) (ok : Bool) : IO Unit := do
  if !ok then fail tag

private def exceptEq {ε α : Type} [BEq ε] [BEq α] : Except ε α → Except ε α → Bool
  | .error e1, .error e2 => e1 == e2
  | .ok a1, .ok a2 => a1 == a2
  | _, _ => false

private def requireNs : IO Bool := do
  match ← IO.getEnv "LEANSWE_FS_REQUIRE_NS" with
  | none | some "" | some "0" => pure false
  | some "1" => pure true
  | some v => throw (IO.userError s!"invalid LEANSWE_FS_REQUIRE_NS value: {v}")

private def mustFs {α : Type} (tag : String) (act : IO (Except FsError α)) : IO α := do
  match ← act with
  | .ok v => pure v
  | .error e => fail s!"{tag}: fs error {repr e}"

private def snapshotAux (path : ByteArray) (fs : HostFs) : Nat → IO HostFs
  | 0 => fail "snapshotAux fuel exhausted"
  | fuel + 1 => do
    match ← lstat path with
    | .error .notFound => pure fs
    | .error e => fail s!"lstat failed during snapshot: {repr e}"
    | .ok (.file _ _) =>
      match ← readFile path with
      | .ok data => pure (fs.insert path (.file data))
      | .error .permissionDenied => pure (fs.insert path (.file ByteArray.empty))
      | .error e => fail s!"readFile failed during snapshot: {repr e}"
    | .ok (.symlink _) =>
      let target ← mustFs "readLink snapshot" (readLink path)
      pure (fs.insert path (.symlink target))
    | .ok (.other _) => pure (fs.insert path .other)
    | .ok (.dir _) =>
      let traversable ← match ← lstat (join path (b "x")) with
        | .error .permissionDenied => pure false
        | _ => pure true
      if !traversable then
        pure (fs.insert path (.dir false))
      else
        match ← listDir path with
        | .error .permissionDenied => pure (fs.insert path (.dir true))
        | .error e => fail s!"listDir failed during snapshot: {repr e}"
        | .ok names =>
          let mut acc := fs.insert path (.dir true)
          for name in names do
            acc ← snapshotAux (join path name) acc fuel
          pure acc

private def seedAncestors (root : ByteArray) : IO HostFs := do
  let some segs := parseCanonicalAbsPath root | fail "temp root is not canonical"
  let mut fs : HostFs := ({} : HostFs).insert (b "/") (.dir true)
  let mut cur : List ByteArray := []
  for seg in segs do
    cur := cur ++ [seg]
    fs := fs.insert (formatAbsSegs cur) (.dir true)
  pure fs

private def snapshotWorld (root : ByteArray) : IO WorldState := do
  let base ← seedAncestors root
  let fs ← snapshotAux root base 2048
  pure { fs }

private def minimalWorld : WorldState :=
  { fs := ({} : HostFs).insert (b "/") (.dir true) }

private def parseHexNat (s : String) : Option Nat :=
  s.toList.foldlM (init := 0) fun acc c =>
    let d? :=
      if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
      else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
      else none
    d?.map fun d => acc * 16 + d

private def canEnforceDac : IO Bool := do
  let raw ← IO.FS.readFile "/proc/self/status"
  let mut euid? : Option Nat := none
  let mut capEff? : Option Nat := none
  for line in raw.splitOn "\n" do
    if line.startsWith "Uid:" then
      let parts := (line.drop 4).toString.splitOn "\t" |>.filter (!·.isEmpty)
      if let _ :: eff :: _ := parts then
        euid? := eff.trimAscii.toString.toNat?
    else if line.startsWith "CapEff:" then
      capEff? := parseHexNat (line.drop 7).trimAscii.toString
  match euid?, capEff? with
  | some euid, some caps => pure (euid != 0 && (caps &&& 0x6) == 0)
  | _, _ => pure false

private def findByte (bs : ByteArray) (target : UInt8) (start : Nat) : Option Nat :=
  let rec go (i : Nat) : Nat → Option Nat
    | 0 => none
    | rem + 1 => if byteAt bs i == target then some i else go (i + 1) rem
  go start (bs.size - start)

private def splitByte (raw : ByteArray) (sep : UInt8) : Array ByteArray :=
  let rec go (start : Nat) (acc : Array ByteArray) : Nat → Array ByteArray
    | 0 => acc
    | rem + 1 =>
      if start ≥ raw.size then acc
      else match findByte raw sep start with
        | none => acc.push (raw.extract start raw.size)
        | some idx => go (idx + 1) (acc.push (raw.extract start idx)) rem
  go 0 #[] (raw.size + 1)

private def parseEnv (tag : String) (raw : ByteArray) (skipShellVars : Bool := false) :
    IO (Array (ByteArray × ByteArray)) := do
  let mut out : Array (ByteArray × ByteArray) := #[]
  for entry in splitByte raw 0x00 do
    match findByte entry 0x3d 0 with
    | none => fail s!"{tag}: env entry missing '='"
    | some eqIdx =>
      let k := entry.extract 0 eqIdx
      -- `/bin/sh` (when backed by bash) synthesizes `SHLVL` and `_`; `runRandomEnv` checks raw `env` unfiltered.
      if !skipShellVars || (k != b "SHLVL" && k != b "_") then
        out := out.push (k, entry.extract (eqIdx + 1) entry.size)
  pure out

private def assertEnvEq (tag : String) (expected actual : Array (ByteArray × ByteArray)) :
    IO Unit := do
  let exp := expected.toList
  let act := actual.toList
  let rec distinctKeys : List ByteArray → Bool
    | [] => true
    | k :: ks => !ks.contains k && distinctKeys ks
  let ok := act.length == exp.length && distinctKeys (act.map Prod.fst) &&
    exp.all fun (k, v) => act.any fun (ak, av) => ak == k && av == v
  assertTrue tag ok

private structure HostMountOrigin where
  dev : String
  fsRoot : String
  mountPoint : String

private def isOctDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '7'

private def octVal (c : Char) : Nat :=
  c.toNat - '0'.toNat

private def unescapeMountInfo (s : String) : String :=
  let rec go (acc : List Char) : List Char → String
    | '\\' :: c1 :: c2 :: c3 :: rest =>
      if isOctDigit c1 && isOctDigit c2 && isOctDigit c3 then
        go (Char.ofNat (octVal c1 * 64 + octVal c2 * 8 + octVal c3) :: acc) rest
      else
        go ('\\' :: acc) (c1 :: c2 :: c3 :: rest)
    | c :: rest => go (c :: acc) rest
    | [] => String.ofList acc.reverse
  go [] s.toList

private def parseMountLine (tag line : String) :
    IO (String × String × String × List String × String) := do
  let fields := line.splitOn " "
  let some sepIdx := fields.findIdx? (· == "-") | fail s!"{tag}: mountinfo missing separator"
  match fields[2]?, fields[3]?, fields[4]?, fields[5]?, fields[sepIdx + 1]? with
  | some dev, some fsRoot, some mp, some opts, some fsType =>
    pure (dev, unescapeMountInfo fsRoot, unescapeMountInfo mp, opts.splitOn ",", fsType)
  | _, _, _, _, _ => fail s!"{tag}: truncated mountinfo line"

private def pathHasPrefix (path pfx : String) : Bool :=
  pfx == "/" || path == pfx || path.startsWith (pfx ++ "/")

private def isReservedMountPoint (mp : String) : Bool :=
  mp == "/" ||
    ["/usr", "/bin", "/sbin", "/lib", "/lib64", "/etc", "/dev", "/proc"].any (pathHasPrefix mp)

private def findHostMountOrigin (root : ByteArray) : IO HostMountOrigin := do
  let rootStr := String.fromUTF8! root
  let raw ← IO.FS.readFile "/proc/self/mountinfo"
  let mut best : Option HostMountOrigin := none
  for line in raw.splitOn "\n" do
    if line.isEmpty then continue
    let (dev, fsRoot, mp, _, _) ← parseMountLine "host-mountinfo" line
    if pathHasPrefix rootStr mp then
      if best.all (mp.length ≥ ·.mountPoint.length) then
        best := some { dev, fsRoot, mountPoint := mp }
  match best with
  | some origin => pure origin
  | none => fail s!"no host mountinfo entry covers {rootStr}"

private def resolveHostPath (tag : String) (origin : HostMountOrigin) (fsRoot : String) :
    IO ByteArray := do
  let rel ←
    if origin.fsRoot == "/" then pure fsRoot
    else if fsRoot == origin.fsRoot then pure ""
    else if fsRoot.startsWith (origin.fsRoot ++ "/") then
      pure (fsRoot.drop origin.fsRoot.length).toString
    else
      fail s!"{tag}: mount root {fsRoot} outside {origin.fsRoot}"
  if origin.mountPoint == "/" then
    pure (b (if rel.isEmpty then "/" else rel))
  else
    pure (b (origin.mountPoint ++ rel))

private def parseGuestMounts (tag : String) (origin : HostMountOrigin) (raw : ByteArray) :
    IO (Array VisibleMount) := do
  let mut out : Array VisibleMount := #[]
  for line in (String.fromUTF8! raw).splitOn "\n" do
    if line.isEmpty then continue
    let (dev, fsRoot, mp, opts, fsType) ← parseMountLine tag line
    if isReservedMountPoint mp then continue
    let backing ←
      if dev == origin.dev then
        let hp ← resolveHostPath tag origin fsRoot
        let mode : AccessMode := if opts.contains "ro" then .readOnly else .readWrite
        pure (MountBacking.host hp mode)
      else if fsType == "tmpfs" && fsRoot == "/" && opts.contains "rw" then
        pure MountBacking.scratch
      else
        fail s!"{tag}: unexpected guest mount {mp} dev={dev} fs={fsType}"
    out := out.push { boxPath := b mp, backing }
  pure out

private def assertMountSetEq (tag : String) (expected actual : Array VisibleMount) : IO Unit := do
  let exp := expected.toList
  let act := actual.toList
  let rec allDistinct : List VisibleMount → Bool
    | [] => true
    | m :: ms => !ms.contains m && allDistinct ms
  let ok := act.length == exp.length && allDistinct act && exp.all act.contains
  assertTrue tag ok

private def parseGuestObservation (tag : String) (origin : HostMountOrigin) (raw : ByteArray)
    (network : NetworkMode) (writes : Array (ByteArray × Option HostEntry))
    (skipShellVars : Bool := false) : IO GuestObservation := do
  let some sep1 := findByte raw 0x00 0 | fail s!"{tag}: missing cwd terminator"
  let some sep2 := findByte raw 0x00 (sep1 + 1) | fail s!"{tag}: missing mountinfo terminator"
  let cwdObs := raw.extract 0 sep1
  let mountsObs ← parseGuestMounts tag origin (raw.extract (sep1 + 1) sep2)
  let envObs ← parseEnv tag (raw.extract (sep2 + 1) raw.size) skipShellVars
  pure { env := envObs, cwd := cwdObs, mounts := mountsObs, network, writes }

private def checkStep (tag : String) (env : Env) (w : WorldState) (op : Op) (out : Outcome)
    (w' : WorldState) : IO Unit := do
  if !step env w op out w' then
    fail s!"{tag}: model rejected transition"

private def runChecked (tag : String) (root : ByteArray) (env : Env) (spec : BoxSpec)
    (mkObs : SandboxResult → WorldState → IO (Option GuestObservation) := fun _ _ => pure none) :
    IO (Except SandboxError SandboxResult) := do
  let w ← snapshotWorld root
  let res ← LeanSwe.Io.ProcessSandbox.run spec
  let w' ← snapshotWorld root
  let obs? ← match res with
    | .ok r => mkObs r w'
    | .error _ => pure none
  checkStep tag env w (.run spec) (.runResult res obs?) w'
  pure res

private def assertInvalid (tag : String) (root : ByteArray) (avail : Bool) (spec : BoxSpec) :
    IO Unit := do
  let res ← runChecked tag root { available := avail } spec
  assertTrue tag (exceptEq res (.error .invalidInput))

private def assertError (tag : String) (root : ByteArray) (expected : SandboxError)
    (spec : BoxSpec) : IO Unit := do
  let res ← runChecked tag root { available := true } spec
  assertTrue s!"{tag}: expected {repr expected}, got {repr (res.map (·.outcome))}"
    (exceptEq res (.error expected))

private def checkInvalidDirected (root : ByteArray) (avail : Bool) : IO Unit := do
  let okDir := join root (b "ok")
  assertInvalid "empty-program" root avail { program := b "" }
  assertInvalid "nul-program" root avail { program := b "/bin/tr" ++ ⟨#[0]⟩ ++ b "ue" }
  assertInvalid "long-program" root avail { program := b "/" ++ repByte 0x61 4095 }
  assertInvalid "abs-program-double-slash" root avail { program := b "/bin//true" }
  assertInvalid "abs-program-trailing-slash" root avail { program := b "/bin/" }
  assertInvalid "abs-program-dot" root avail { program := b "/bin/./true" }
  assertInvalid "abs-program-dotdot" root avail { program := b "/bin/../bin/true" }
  assertInvalid "nul-arg" root avail { program := b "/bin/true", args := #[b "a" ++ ⟨#[0]⟩] }
  assertInvalid "empty-env-key" root avail { program := b "/bin/true", env := #[(b "", b "v")] }
  assertInvalid "eq-env-key" root avail { program := b "/bin/true", env := #[(b "A=B", b "v")] }
  assertInvalid "nul-env-key" root avail
    { program := b "/bin/true", env := #[(b "A" ++ ⟨#[0]⟩, b "v")] }
  assertInvalid "nul-env-val" root avail
    { program := b "/bin/true", env := #[(b "A", b "v" ++ ⟨#[0]⟩)] }
  assertInvalid "rel-cwd" root avail { program := b "/bin/true", cwd := some (b "tmp") }
  assertInvalid "trailing-cwd" root avail { program := b "/bin/true", cwd := some (b "/tmp/") }
  assertInvalid "dot-cwd" root avail { program := b "/bin/true", cwd := some (b "/tmp/.") }
  assertInvalid "dotdot-cwd" root avail { program := b "/bin/true", cwd := some (b "/tmp/../tmp") }
  assertInvalid "double-slash-cwd" root avail { program := b "/bin/true", cwd := some (b "/a//b") }
  assertInvalid "long-seg-cwd" root avail
    { program := b "/bin/true", cwd := some (b "/" ++ repByte 0x78 256) }
  assertInvalid "nul-cwd" root avail
    { program := b "/bin/true", cwd := some (b "/tmp" ++ ⟨#[0]⟩) }
  assertInvalid "rel-host-mount" root avail
    { program := b "/bin/true", mounts := #[.readOnly (b "rel") (b "/work")] }
  assertInvalid "dotdot-host-mount" root avail
    { program := b "/bin/true", mounts := #[.readWrite (b "/tmp/../tmp") (b "/work")] }
  assertInvalid "trailing-box-mount" root avail
    { program := b "/bin/true", mounts := #[.readOnly okDir (b "/work/")] }
  assertInvalid "rel-scratch-mount" root avail
    { program := b "/bin/true", mounts := #[.scratch (b "scratch")] }
  for resPath in ["/", "/usr", "/usr/local", "/bin", "/sbin", "/lib", "/lib64", "/etc",
      "/etc/foo", "/dev", "/proc"] do
    assertInvalid s!"reserved-{resPath}" root avail
      { program := b "/bin/true", mounts := #[.scratch (b resPath)] }
    assertInvalid s!"reserved-ro-{resPath}" root avail
      { program := b "/bin/true", mounts := #[.readOnly okDir (b resPath)] }
  assertInvalid "dup-box-path" root avail
    { program := b "/bin/true", mounts := #[.readOnly okDir (b "/dup"), .scratch (b "/dup")] }

private def osRootArgs : IO (Array String) := do
  let mut args : Array String := #[]
  for p in ["/usr", "/bin", "/sbin", "/lib", "/lib64"] do
    match ← lstat (b p) with
    | .ok (.symlink _) =>
      if let .ok target := ← readLink (b p) then
        args := args ++ #["--symlink", String.fromUTF8! target, p]
    | .ok (.dir _) =>
      args := args ++ #["--ro-bind", p, p]
    | _ => pure ()
  pure args

private def probeBwrapDirect : IO Bool := do
  let args := (← osRootArgs) ++ #[
    "--proc", "/proc", "--dev", "/dev",
    "--perms", "1777", "--tmpfs", "/tmp",
    "--remount-ro", "/", "--unshare-all", "--unshare-user", "--disable-userns", "--cap-drop", "ALL",
    "--die-with-parent", "--new-session", "--clearenv",
    "--setenv", "PATH", "/usr/bin:/bin",
    "--chdir", "/tmp", "--", "true"
  ]
  try
    let out ← IO.Process.output { cmd := "/usr/bin/bwrap", args, cwd := some "/" }
    pure (out.exitCode == 0)
  catch _ =>
    pure false

private def checkEnvProbe : IO Unit := do
  let probe := ((← IO.appDir) / "leanswe-processsandbox-probe").toString
  let out ← IO.Process.output {
    cmd := probe
    args := #[]
    env := #[("LEANSWE_SANDBOX_SECRET", some "leak")]
  }
  if out.exitCode != 0 || !out.stderr.isEmpty then
    fail s!"env-probe failed rc={out.exitCode} stderr={out.stderr} stdout={out.stdout}"

private def checkUnavailableProbe : IO Unit := do
  let probePath ← IO.FS.realPath ((← IO.appDir) / "leanswe-processsandbox-probe")
  let probe := probePath.toString
  let args := (← osRootArgs) ++ #[
    "--proc", "/proc", "--dev", "/dev",
    "--perms", "1777", "--tmpfs", "/tmp",
    "--ro-bind", probe, probe,
    "--ro-bind", "/dev/null", "/usr/bin/bwrap",
    "--unshare-user-try", "--die-with-parent",
    "--", probe, "--unavailable"
  ]
  let out ← IO.Process.output {
    cmd := "/usr/bin/bwrap"
    args
    env := #[("TMPDIR", some "/tmp")]
  }
  if out.exitCode != 0 || !out.stderr.isEmpty then
    fail s!"unavailable-probe failed rc={out.exitCode} stderr={out.stderr} stdout={out.stdout}"

private def checkLoopbackIsolation (root : ByteArray) : IO Unit := do
  let serverCode :=
    "import socket; s=socket.socket(); s.bind(('127.0.0.1',0)); s.listen(4); " ++
    "print(s.getsockname()[1],flush=True); c,_=s.accept(); c.sendall(b'pong'); c.close()"
  let child ← IO.Process.spawn {
    cmd := "/usr/bin/python3"
    args := #["-u", "-c", serverCode]
    stdin := .null
    stdout := .piped
    stderr := .null
  }
  try
    let portLine ← child.stdout.getLine
    let portStr := portLine.trimAscii.toString
    assertTrue "loopback-port-valid" portStr.toNat?.isSome
    let clientCode :=
      s!"import socket, sys; c=socket.create_connection(('127.0.0.1',{portStr}),timeout=1.0); " ++
      "sys.stdout.buffer.write(c.recv(16)); c.close()"
    let closedRes ← runChecked "net-closed" root { available := true } {
      program := b "/usr/bin/python3"
      args := #[b "-c", b clientCode]
      network := .closed
      timeoutMs := some 5000
    }
    match closedRes with
    | .ok r =>
      assertTrue "net-closed-blocked" (r.outcome != .exited 0 && r.stdout.isEmpty)
    | .error e => fail s!"net-closed unexpected error: {repr e}"
    let openRes ← runChecked "net-open" root { available := true } {
      program := b "/usr/bin/python3"
      args := #[b "-c", b clientCode]
      network := .open
      timeoutMs := some 5000
    }
    match openRes with
    | .ok r =>
      assertTrue "net-open-connected" (r.outcome == .exited 0 && r.stdout == b "pong")
    | .error e => fail s!"net-open unexpected error: {repr e}"
  finally
    try child.kill catch _ => pure ()
    let _ ← child.wait

private def checkIsolationDirected (root : ByteArray) (origin : HostMountOrigin) : IO Unit := do
  let sentinel := join root (b "sentinel.txt")
  let roDir := join root (b "ro")
  let roFile := join roDir (b "data.txt")
  let roRwSub := join roDir (b "rw_sub")
  let rwDir := join root (b "rw")
  let rwKeep := join rwDir (b "keep.txt")
  let rwRoSub := join rwDir (b "ro_sub")
  let rwAliasSecret := join rwRoSub (b "secret.txt")
  let innerRoDir := join root (b "inner_ro")
  let innerRoFile := join innerRoDir (b "pinned.txt")
  let innerRwDir := join root (b "inner_rw")
  let rwOtherSub := join rwDir (b "other_ro")
  let fileHost := join root (b "single.txt")
  let symLeaf := join root (b "sym_leaf")
  let symNested := join rwDir (b "sym_nested")
  let cwdSym := join rwDir (b "cwd_link")
  let cwdTarget := join rwDir (b "cwd_real")
  mustFs "write sentinel" (writeFile sentinel (b "host-only"))
  mustFs "mkdir ro" (mkdir roDir)
  mustFs "write roFile" (writeFile roFile (b "readonly-bytes"))
  mustFs "mkdir roRwSub" (mkdir roRwSub)
  mustFs "mkdir rw" (mkdir rwDir)
  mustFs "write rwKeep" (writeFile rwKeep (b "stay"))
  mustFs "mkdir rwRoSub" (mkdir rwRoSub)
  mustFs "write rwAliasSecret" (writeFile rwAliasSecret (b "alias-pinned"))
  mustFs "mkdir innerRoDir" (mkdir innerRoDir)
  mustFs "write innerRoFile" (writeFile innerRoFile (b "distinct-pinned"))
  mustFs "mkdir innerRwDir" (mkdir innerRwDir)
  mustFs "mkdir rwOtherSub" (mkdir rwOtherSub)
  mustFs "write fileHost" (writeFile fileHost (b "file-body"))
  mustFs "symlink symLeaf" (symlink roDir symLeaf)
  mustFs "symlink symNested" (symlink innerRoDir symNested)
  mustFs "mkdir cwdTarget" (mkdir cwdTarget)
  mustFs "symlink cwdSym" (symlink (b "cwd_real") cwdSym)

  let sentinelStr := String.fromUTF8! sentinel
  let script :=
    "import errno, os, pathlib, sys\n" ++
    "def expect_err(fn, code, label):\n" ++
    "    try:\n" ++
    "        fn()\n" ++
    "    except OSError as e:\n" ++
    "        assert e.errno == code, (label, e.errno, code)\n" ++
    "        return\n" ++
    "    raise AssertionError(label + ': succeeded unexpectedly')\n" ++
    s!"expect_err(lambda: open({repr sentinelStr}, 'rb'), errno.ENOENT, 'sentinel')\n" ++
    "assert pathlib.Path('/ro/data.txt').read_bytes() == b'readonly-bytes'\n" ++
    "assert pathlib.Path('/rw/ro_sub/secret.txt').read_bytes() == b'alias-pinned'\n" ++
    "assert pathlib.Path('/rw/other_ro/pinned.txt').read_bytes() == b'distinct-pinned'\n" ++
    "expect_err(lambda: open('/root_probe', 'wb'), errno.EROFS, 'root-ro')\n" ++
    "expect_err(lambda: open('/etc/etc_probe', 'wb'), errno.EROFS, 'etc-ro')\n" ++
    "expect_err(lambda: open('/ro/x', 'wb'), errno.EROFS, 'ro-dir')\n" ++
    "expect_err(lambda: open('/rw/ro_sub/x', 'wb'), errno.EROFS, 'rw-alias-ro')\n" ++
    "expect_err(lambda: open('/rw/other_ro/x', 'wb'), errno.EROFS, 'rw-other-ro')\n" ++
    "pathlib.Path('/rw/created.txt').write_bytes(b'persisted')\n" ++
    "pathlib.Path('/ro/rw_sub/nested.txt').write_bytes(b'nested-ok')\n" ++
    "pathlib.Path('/tmp/ephem.txt').write_bytes(b'tmp-only')\n" ++
    "pathlib.Path('/sc/ephem.txt').write_bytes(b'scratch-only')\n" ++
    "assert pathlib.Path('/tmp/ephem.txt').read_bytes() == b'tmp-only'\n" ++
    "assert pathlib.Path('/sc/ephem.txt').read_bytes() == b'scratch-only'\n" ++
    "status = dict(line.split(':\\t', 1) for line in pathlib.Path('/proc/self/status').read_text().splitlines() if ':\\t' in line)\n" ++
    "for cap_key in ('CapEff', 'CapPrm', 'CapBnd'):\n" ++
    "    assert int(status[cap_key].strip(), 16) == 0, (cap_key, status[cap_key])\n" ++
    "out = sys.stdout.buffer\n" ++
    "out.write(os.getcwd().encode('utf-8', 'surrogateescape') + b'\\0')\n" ++
    "out.write(pathlib.Path('/proc/self/mountinfo').read_bytes() + b'\\0')\n" ++
    "for k, v in os.environb.items():\n" ++
    "    out.write(k + b'=' + v + b'\\0')\n"
  let mounts : Array SandboxMount := #[
    .readOnly rwRoSub (b "/rw/ro_sub"),
    .readOnly innerRoDir (b "/rw/other_ro"),
    .readWrite innerRwDir (b "/ro/rw_sub"),
    .scratch (b "/sc"),
    .readWrite rwDir (b "/rw"),
    .readOnly roDir (b "/ro")
  ]
  let spec : BoxSpec := {
    program := b "/usr/bin/python3"
    args := #[b "-c", b script]
    env := #[(b "PYTHONCOERCECLOCALE", b "0")]
    mounts
  }
  let createdHost := join rwDir (b "created.txt")
  let nestedHost := join innerRwDir (b "nested.txt")
  let res ← runChecked "isolation-mounts" root { available := true } spec fun r _ => do
    let obs ← parseGuestObservation "isolation-mounts" origin r.stdout .closed
      #[(createdHost, some (.file (b "persisted"))),
        (nestedHost, some (.file (b "nested-ok")))]
    pure (some obs)
  match res with
  | .ok r =>
    assertTrue s!"isolation-exit: {repr r.outcome} {String.fromUTF8! r.stderr}"
      (r.outcome == .exited 0)
  | .error e => fail s!"isolation unexpected error: {repr e}"

  let ephemRes ← runChecked "ephemeral-reset" root { available := true } {
    program := b "/bin/sh"
    args := #[b "-c", b "test ! -e /tmp/ephem.txt && test ! -e /sc/ephem.txt"]
    mounts := #[.scratch (b "/sc")]
  }
  assertTrue "ephemeral-reset-ok"
    (exceptEq ephemRes (.ok { outcome := .exited 0, stdout := .empty, stderr := .empty }))

  let cwdObsScript :=
    "import os, pathlib, sys\n" ++
    "out = sys.stdout.buffer\n" ++
    "out.write(os.getcwd().encode('utf-8', 'surrogateescape') + b'\\0')\n" ++
    "out.write(pathlib.Path('/proc/self/mountinfo').read_bytes() + b'\\0')\n" ++
    "for k, v in os.environb.items():\n" ++
    "    out.write(k + b'=' + v + b'\\0')\n"
  let cwdSymSpec : BoxSpec := {
    program := b "/usr/bin/python3"
    args := #[b "-c", b cwdObsScript]
    env := #[(b "PYTHONCOERCECLOCALE", b "0")]
    cwd := some (b "/rw/cwd_link")
    mounts := #[.readWrite rwDir (b "/rw")]
  }
  let cwdSymRes ← runChecked "cwd-symlink" root { available := true } cwdSymSpec fun r _ => do
    let obs ← parseGuestObservation "cwd-symlink" origin r.stdout .closed #[]
    assertTrue "cwd-symlink-physical" (obs.cwd == b "/rw/cwd_real")
    assertTrue "cwd-symlink-pwd"
      (obs.env.any fun kv => kv.1 == b "PWD" && kv.2 == b "/rw/cwd_link")
    pure (some obs)
  match cwdSymRes with
  | .ok r =>
    assertTrue s!"cwd-symlink-exit: {repr r.outcome} {String.fromUTF8! r.stderr}"
      (r.outcome == .exited 0 && r.stderr.isEmpty)
  | .error e => fail s!"cwd-symlink unexpected error: {repr e}"

  for presetCwd in ["/bin", "/sbin", "/lib", "/lib64"] do
    match ← stat (b presetCwd) with
    | .ok (.dir _) =>
      let presetSpec : BoxSpec := {
        program := b "/usr/bin/python3"
        args := #[b "-c", b cwdObsScript]
        env := #[(b "PYTHONCOERCECLOCALE", b "0")]
        cwd := some (b presetCwd)
      }
      let presetRes ← runChecked s!"cwd-preset-{presetCwd}" root { available := true } presetSpec
        fun r _ => some <$> parseGuestObservation s!"cwd-preset-{presetCwd}" origin r.stdout .closed #[]
      match presetRes with
      | .ok r =>
        assertTrue s!"cwd-preset-{presetCwd}-exit: {repr r.outcome} {String.fromUTF8! r.stderr}"
          (r.outcome == .exited 0 && r.stderr.isEmpty)
      | .error e => fail s!"cwd-preset-{presetCwd} unexpected error: {repr e}"
    | _ => pure ()

  let modelFs : HostFs :=
    (({} : HostFs).insert (b "/") (.dir true)).insert (b "/h") (.dir true)
      |>.insert (b "/h/to_sc") (.symlink (b "/sc"))
  let modelWorld : WorldState := { fs := modelFs }
  let cwdStepOk (mounts : Array SandboxMount) (cwd obsCwd : String) : Bool :=
    let spec : BoxSpec := { program := b "/bin/true", cwd := some (b cwd), mounts }
    let obs : GuestObservation := {
      env := effectiveEnvWithPwd spec
      cwd := b obsCwd
      mounts := visibleMounts (effectiveMounts spec)
      network := .closed
    }
    step { available := true } modelWorld (.run spec)
      (.runResult (.ok { outcome := .exited 0, stdout := .empty, stderr := .empty }) (some obs))
      modelWorld
  let scratchNested : Array SandboxMount := #[.scratch (b "/sc"), .readOnly (b "/h") (b "/sc/a/ro")]
  let rootNested : Array SandboxMount := #[.readOnly (b "/h") (b "/a/ro")]
  let symToScratch : Array SandboxMount := #[.readOnly (b "/h") (b "/rw"), .scratch (b "/sc")]
  assertTrue "model-cwd-preset-symlink" (cwdStepOk #[] "/bin" "/usr/bin")
  assertTrue "model-cwd-preset-noncanonical" (!cwdStepOk #[] "/bin" "usr/bin")
  assertTrue "model-cwd-root-exact" (cwdStepOk #[] "/" "/" && !cwdStepOk #[] "/" "/tmp")
  assertTrue "model-cwd-root-ancestor-exact"
    (cwdStepOk rootNested "/a" "/a" && !cwdStepOk rootNested "/a" "/other")
  assertTrue "model-cwd-scratch-root-exact"
    (cwdStepOk #[.scratch (b "/sc")] "/sc" "/sc" && !cwdStepOk #[.scratch (b "/sc")] "/sc" "/other")
  assertTrue "model-cwd-scratch-ancestor-exact"
    (cwdStepOk scratchNested "/sc/a" "/sc/a" && !cwdStepOk scratchNested "/sc/a" "/other")
  assertTrue "model-cwd-scratch-sub-unmodeled"
    (cwdStepOk #[.scratch (b "/sc")] "/sc/sub" "/sc/real" &&
      !cwdStepOk #[.scratch (b "/sc")] "/sc/sub" "sc/real")
  assertTrue "model-cwd-symlink-to-scratch-root-exact"
    (cwdStepOk symToScratch "/rw/to_sc" "/sc" && !cwdStepOk symToScratch "/rw/to_sc" "/other")

  let dashEnvSpec : BoxSpec := {
    program := b "/usr/bin/env"
    args := #[b "-0"]
    env := #[(b "--foo", b "--bar")]
  }
  let dashEnvRes ← runChecked "dash-env" root { available := true } dashEnvSpec
  match dashEnvRes with
  | .ok r =>
    assertTrue "dash-env-exit" (r.outcome == .exited 0 && r.stderr.isEmpty)
    assertEnvEq "dash-env-match" (effectiveEnvWithPwd dashEnvSpec) (← parseEnv "dash-env" r.stdout)
  | .error e => fail s!"dash-env unexpected error: {repr e}"

  let bareRes ← runChecked "bare-program-true" root { available := true } {
    program := b "true"
  }
  assertTrue "bare-program-true-ok"
    (exceptEq bareRes (.ok { outcome := .exited 0, stdout := .empty, stderr := .empty }))

  let roTmpRes ← runChecked "ro-tmp-override" root { available := true } {
    program := b "/bin/sh"
    args := #[b "-c", b "test \"$(cat /tmp/data.txt)\" = readonly-bytes && ! (: > /tmp/nope) 2>/dev/null"]
    mounts := #[.readOnly roDir (b "/tmp")]
  }
  assertTrue "ro-tmp-override-ok"
    (exceptEq roTmpRes (.ok { outcome := .exited 0, stdout := .empty, stderr := .empty }))

  let fileRwHost := join root (b "single_rw.txt")
  mustFs "write fileRwHost" (writeFile fileRwHost (b "before"))
  let singleFileRes ← runChecked "single-file-mounts" root { available := true } {
    program := b "/bin/sh"
    args := #[b "-c", b "test \"$(cat /ro_file)\" = file-body && ! (printf x > /ro_file) 2>/dev/null && printf after > /rw_file"]
    mounts := #[.readOnly fileHost (b "/ro_file"), .readWrite fileRwHost (b "/rw_file")]
  }
  assertTrue "single-file-mounts-ok"
    (exceptEq singleFileRes (.ok { outcome := .exited 0, stdout := .empty, stderr := .empty }))
  assertTrue "single-file-rw-persisted"
    ((← mustFs "read fileRwHost" (readFile fileRwHost)) == b "after")

  let dashRes ← runChecked "dash-program" root { available := true } {
    program := b "--unshare-user"
  }
  match dashRes with
  | .ok r =>
    let errStr := String.fromUTF8! r.stderr
    assertTrue s!"dash-program-execvp: {repr r.outcome} {errStr}"
      (r.outcome == .exited 1 && (errStr.splitOn "execvp --unshare-user:").length > 1 &&
        (errStr.splitOn "Unknown option").length == 1)
  | .error e => fail s!"dash-program unexpected error: {repr e}"

  let fifoHost := join root (b "pipe.fifo")
  let mkfifoOut ← IO.Process.output { cmd := "/usr/bin/mkfifo", args := #[String.fromUTF8! fifoHost] }
  assertTrue s!"mkfifo failed: {mkfifoOut.stderr}" (mkfifoOut.exitCode == 0)
  assertError "fifo-host-source" root .permissionDenied
    { program := b "/bin/true", mounts := #[.readOnly fifoHost (b "/m")] }
  assertError "fifo-host-source-rw" root .permissionDenied
    { program := b "/bin/true", mounts := #[.readWrite fifoHost (b "/m")] }

  assertError "missing-host-mount" root .notFound
    { program := b "/bin/true", mounts := #[.readOnly (join root (b "absent")) (b "/m")] }
  assertError "missing-nested-mountpoint" root .notFound
    { program := b "/bin/true", mounts := #[.readWrite rwDir (b "/rw"), .scratch (b "/rw/missing_sub")] }
  assertError "kind-mismatch-file-over-dir" root .notFound
    { program := b "/bin/true", mounts := #[.readWrite rwDir (b "/rw"), .readOnly fileHost (b "/rw/ro_sub")] }
  assertError "kind-mismatch-dir-over-file" root .notFound
    { program := b "/bin/true", mounts := #[.readWrite rwDir (b "/rw"), .readOnly innerRoDir (b "/rw/keep.txt")] }
  assertError "symlink-host-source" root .permissionDenied
    { program := b "/bin/true", mounts := #[.readOnly symLeaf (b "/m")] }
  assertError "symlink-host-intermediate" root .permissionDenied
    { program := b "/bin/true", mounts := #[.readOnly (join symLeaf (b "data.txt")) (b "/m")] }
  assertError "symlink-nested-target" root .permissionDenied
    { program := b "/bin/true", mounts := #[.readWrite rwDir (b "/rw"), .scratch (b "/rw/sym_nested")] }
  assertError "missing-cwd-in-host-mount" root .notFound
    { program := b "/bin/true", cwd := some (b "/ro/no_such_dir"), mounts := #[.readOnly roDir (b "/ro")] }
  assertError "file-cwd-mount" root .notFound
    { program := b "/bin/true", cwd := some (b "/f"), mounts := #[.readOnly fileHost (b "/f")] }

  if ← canEnforceDac then
    let locked := join root (b "locked")
    let lockedChild := join locked (b "child")
    let lockedCwd := join roDir (b "locked")
    mustFs "mkdir locked" (mkdir locked)
    mustFs "mkdir lockedChild" (mkdir lockedChild)
    mustFs "mkdir lockedCwd" (mkdir lockedCwd)
    mustFs "chmod locked 0" (chmod locked 0o000)
    mustFs "chmod lockedCwd 0" (chmod lockedCwd 0o000)
    try
      assertError "unreadable-parent-mount" root .permissionDenied
        { program := b "/bin/true", mounts := #[.readOnly lockedChild (b "/m")] }
      let lockedCwdRes ← runChecked "locked-final-cwd" root { available := true } {
        program := b "/bin/true"
        cwd := some (b "/ro/locked")
        mounts := #[.readOnly roDir (b "/ro")]
      }
      match lockedCwdRes with
      | .ok r => assertTrue s!"locked-final-cwd-exit: {repr r.outcome}" (r.outcome == .exited 1)
      | .error e => fail s!"locked-final-cwd unexpected error: {repr e}"
    finally
      let _ ← chmod locked 0o700
      let _ ← chmod lockedCwd 0o700

private def mkDirs (paths : List ByteArray) : IO Unit := do
  for p in paths do
    IO.FS.createDirAll (String.fromUTF8! p)

private def checkDeepNestedPinning (root : ByteArray) (origin : HostMountOrigin) : IO Unit := do
  let c1 := join root (b "pin_case1")
  let rw := join c1 (b "rw")
  let roMnt := join rw (b "ro_a/ro_b/mnt")
  let scMnt := join rw (b "sc_a/sc_b/sc")
  let rwInner := join rw (b "rw_a/rw_b/inner")
  let extRw := join c1 (b "ext_rw")
  let fileDir := join rw (b "f_a/f_b")
  let fileTarget := join fileDir (b "target.txt")
  let overlayFile := join c1 (b "overlay.txt")
  let swapDir := join rw (b "swap_dir")
  mkDirs [roMnt, scMnt, rwInner, extRw, fileDir, swapDir]
  mustFs "pin1 ro secret" (writeFile (join roMnt (b "secret.txt")) (b "ro-secret"))
  mustFs "pin1 scratch under" (writeFile (join scMnt (b "under.txt")) (b "under-scratch"))
  mustFs "pin1 rw hidden" (writeFile (join rwInner (b "hidden.txt")) (b "under-rw"))
  mustFs "pin1 file target" (writeFile fileTarget (b "orig-file"))
  mustFs "pin1 file overlay" (writeFile overlayFile (b "overlay-file"))

  let script1 :=
    "import ctypes, errno, os, pathlib, sys\n" ++
    "def expect_err(fn, code, label):\n" ++
    "    try:\n" ++
    "        fn()\n" ++
    "    except OSError as e:\n" ++
    "        assert e.errno == code, (label, e.errno, code)\n" ++
    "        return\n" ++
    "    raise AssertionError(label + ': succeeded unexpectedly')\n" ++
    "for p in ('/rw/ro_a', '/rw/ro_a/ro_b', '/rw/sc_a', '/rw/sc_a/sc_b',\n" ++
    "          '/rw/rw_a', '/rw/rw_a/rw_b', '/rw/f_a', '/rw/f_a/f_b'):\n" ++
    "    expect_err(lambda p=p: os.rename(p, p + '_moved'), errno.EBUSY, 'rename:' + p)\n" ++
    "    expect_err(lambda p=p: os.rmdir(p), errno.EBUSY, 'rmdir:' + p)\n" ++
    "    swap = os.path.join(os.path.dirname(p), '_swap')\n" ++
    "    os.mkdir(swap)\n" ++
    "    try:\n" ++
    "        expect_err(lambda s=swap, p=p: os.replace(s, p), errno.EBUSY, 'replace:' + p)\n" ++
    "    finally:\n" ++
    "        os.rmdir(swap)\n" ++
    "libc = ctypes.CDLL(None, use_errno=True)\n" ++
    "if hasattr(libc, 'renameat2'):\n" ++
    "    rc = libc.renameat2(-100, b'/rw/ro_a', -100, b'/rw/swap_dir', 2)\n" ++
    "    assert rc == -1 and ctypes.get_errno() == errno.EBUSY, (rc, ctypes.get_errno())\n" ++
    "for p in ('/rw/ro_a/ro_b/mnt', '/rw/sc_a/sc_b/sc', '/rw/rw_a/rw_b/inner', '/rw/f_a/f_b/target.txt'):\n" ++
    "    expect_err(lambda p=p: os.rename(p, p + '_moved'), errno.EBUSY, 'leaf-rename:' + p)\n" ++
    "expect_err(lambda: os.unlink('/rw/f_a/f_b/target.txt'), errno.EBUSY, 'leaf-unlink')\n" ++
    "assert pathlib.Path('/rw/ro_a/ro_b/mnt/secret.txt').read_bytes() == b'ro-secret'\n" ++
    "expect_err(lambda: open('/rw/ro_a/ro_b/mnt/x', 'wb'), errno.EROFS, 'ro-leaf-write')\n" ++
    "assert not pathlib.Path('/rw/sc_a/sc_b/sc/under.txt').exists()\n" ++
    "pathlib.Path('/rw/sc_a/sc_b/sc/tmp.txt').write_bytes(b'ephem')\n" ++
    "assert not pathlib.Path('/rw/rw_a/rw_b/inner/hidden.txt').exists()\n" ++
    "pathlib.Path('/rw/rw_a/rw_b/inner/out.txt').write_bytes(b'ext-out')\n" ++
    "assert pathlib.Path('/rw/f_a/f_b/target.txt').read_bytes() == b'overlay-file'\n" ++
    "expect_err(lambda: open('/rw/f_a/f_b/target.txt', 'wb'), errno.EROFS, 'file-leaf-write')\n" ++
    "pathlib.Path('/rw/ro_a/sib.txt').write_bytes(b's1')\n" ++
    "pathlib.Path('/rw/ro_a/ro_b/sib.txt').write_bytes(b's2')\n" ++
    "pathlib.Path('/rw/f_a/f_b/sib.txt').write_bytes(b's3')\n" ++
    "out = sys.stdout.buffer\n" ++
    "out.write(os.getcwd().encode('utf-8', 'surrogateescape') + b'\\0')\n" ++
    "out.write(pathlib.Path('/proc/self/mountinfo').read_bytes() + b'\\0')\n" ++
    "for k, v in os.environb.items():\n" ++
    "    out.write(k + b'=' + v + b'\\0')\n"
  let spec1 : BoxSpec := {
    program := b "/usr/bin/python3"
    args := #[b "-c", b script1]
    env := #[(b "PYTHONCOERCECLOCALE", b "0")]
    mounts := #[
      .readOnly roMnt (b "/rw/ro_a/ro_b/mnt"),
      .scratch (b "/rw/sc_a/sc_b/sc"),
      .readWrite extRw (b "/rw/rw_a/rw_b/inner"),
      .readOnly overlayFile (b "/rw/f_a/f_b/target.txt"),
      .readWrite rw (b "/rw")
    ]
  }
  let expectedRaw1 : Array VisibleMount := #[
    { boxPath := b "/tmp", backing := .scratch },
    { boxPath := b "/rw", backing := .host rw .readWrite },
    { boxPath := b "/rw/ro_a", backing := .host (join rw (b "ro_a")) .readWrite },
    { boxPath := b "/rw/ro_a/ro_b", backing := .host (join rw (b "ro_a/ro_b")) .readWrite },
    { boxPath := b "/rw/ro_a/ro_b/mnt", backing := .host roMnt .readOnly },
    { boxPath := b "/rw/sc_a", backing := .host (join rw (b "sc_a")) .readWrite },
    { boxPath := b "/rw/sc_a/sc_b", backing := .host (join rw (b "sc_a/sc_b")) .readWrite },
    { boxPath := b "/rw/sc_a/sc_b/sc", backing := .scratch },
    { boxPath := b "/rw/rw_a", backing := .host (join rw (b "rw_a")) .readWrite },
    { boxPath := b "/rw/rw_a/rw_b", backing := .host (join rw (b "rw_a/rw_b")) .readWrite },
    { boxPath := b "/rw/rw_a/rw_b/inner", backing := .host extRw .readWrite },
    { boxPath := b "/rw/f_a", backing := .host (join rw (b "f_a")) .readWrite },
    { boxPath := b "/rw/f_a/f_b", backing := .host (join rw (b "f_a/f_b")) .readWrite },
    { boxPath := b "/rw/f_a/f_b/target.txt", backing := .host overlayFile .readOnly }
  ]
  let res1 ← runChecked "deep-nested-pins" root { available := true } spec1 fun r _ => do
    assertTrue s!"deep-nested-pins-exit: {repr r.outcome} {String.fromUTF8! r.stderr}"
      (r.outcome == .exited 0 && r.stderr.isEmpty)
    let obs ← parseGuestObservation "deep-nested-pins" origin r.stdout
      .closed #[
        (join extRw (b "out.txt"), some (.file (b "ext-out"))),
        (join rw (b "ro_a/sib.txt"), some (.file (b "s1"))),
        (join rw (b "ro_a/ro_b/sib.txt"), some (.file (b "s2"))),
        (join fileDir (b "sib.txt"), some (.file (b "s3")))
      ]
    assertMountSetEq "deep-nested-pins-raw-mounts" expectedRaw1 obs.mounts
    pure (some obs)
  assertTrue "deep-nested-pins-ok" (res1 matches .ok _)
  assertTrue "pin1-ro-preserved"
    ((← mustFs "read pin1 ro" (readFile (join roMnt (b "secret.txt")))) == b "ro-secret")
  assertTrue "pin1-sc-preserved"
    ((← mustFs "read pin1 sc" (readFile (join scMnt (b "under.txt")))) == b "under-scratch")
  assertTrue "pin1-sc-ephem"
    (exceptEq (← lstat (join scMnt (b "tmp.txt"))) (.error .notFound))
  assertTrue "pin1-rw-preserved"
    ((← mustFs "read pin1 rw" (readFile (join rwInner (b "hidden.txt")))) == b "under-rw")
  assertTrue "pin1-file-preserved"
    ((← mustFs "read pin1 file" (readFile fileTarget)) == b "orig-file")

  let c2 := join root (b "pin_case2")
  let rw2 := join c2 (b "rw")
  let altRw := join c2 (b "alt_rw")
  let sameRw := join rw2 (b "same_rw")
  let expRo := join c2 (b "exp_ro")
  let leaf1 := join c2 (b "leaf1")
  let leaf2 := join c2 (b "leaf2")
  mkDirs [
    join rw2 (b "shared/mid/one"),
    join rw2 (b "shared/mid/two"),
    join rw2 (b "shared/three"),
    join rw2 (b "exp_rw/sub"),
    join altRw (b "sub/leaf"),
    join sameRw (b "sub/sc"),
    join rw2 (b "ro_wrap/mid"),
    join expRo (b "inner/leaf"),
    join rw2 (b "sc_wrap"),
    leaf1,
    leaf2
  ]
  let script2 :=
    "import errno, os, pathlib, sys\n" ++
    "def expect_err(fn, code, label):\n" ++
    "    try:\n" ++
    "        fn()\n" ++
    "    except OSError as e:\n" ++
    "        assert e.errno == code, (label, e.errno, code)\n" ++
    "        return\n" ++
    "    raise AssertionError(label + ': succeeded unexpectedly')\n" ++
    "for p in ('/rw/shared', '/rw/shared/mid', '/rw/exp_rw', '/rw/exp_rw/sub',\n" ++
    "          '/rw/same_rw', '/rw/same_rw/sub', '/rw/ro_wrap', '/rw/ro_wrap/mid'):\n" ++
    "    expect_err(lambda p=p: os.rename(p, p + '_moved'), errno.EBUSY, 'rename:' + p)\n" ++
    "expect_err(lambda: open('/rw/ro_wrap/mid/inner/nope.txt', 'wb'), errno.EROFS, 'ro-wrap-write')\n" ++
    "expect_err(lambda: os.rename('/rw/ro_wrap/mid/inner', '/rw/ro_wrap/mid/moved'), errno.EROFS, 'ro-wrap-rename')\n" ++
    "pathlib.Path('/rw/exp_rw/sub/sib.txt').write_bytes(b'alt-sib')\n" ++
    "out = sys.stdout.buffer\n" ++
    "out.write(os.getcwd().encode('utf-8', 'surrogateescape') + b'\\0')\n" ++
    "out.write(pathlib.Path('/proc/self/mountinfo').read_bytes() + b'\\0')\n" ++
    "for k, v in os.environb.items():\n" ++
    "    out.write(k + b'=' + v + b'\\0')\n"
  let spec2 : BoxSpec := {
    program := b "/usr/bin/python3"
    args := #[b "-c", b script2]
    env := #[(b "PYTHONCOERCECLOCALE", b "0")]
    mounts := #[
      .readOnly leaf1 (b "/rw/shared/mid/one"),
      .readOnly leaf2 (b "/rw/shared/mid/two"),
      .scratch (b "/rw/shared/three"),
      .readOnly leaf1 (b "/rw/exp_rw/sub/leaf"),
      .readWrite altRw (b "/rw/exp_rw"),
      .scratch (b "/rw/same_rw/sub/sc"),
      .readWrite sameRw (b "/rw/same_rw"),
      .readOnly leaf2 (b "/rw/ro_wrap/mid/inner/leaf"),
      .readOnly expRo (b "/rw/ro_wrap/mid"),
      .readOnly leaf1 (b "/rw/sc_wrap/inner/leaf"),
      .scratch (b "/rw/sc_wrap"),
      .readWrite rw2 (b "/rw")
    ]
  }
  let expectedRaw2 : Array VisibleMount := #[
    { boxPath := b "/tmp", backing := .scratch },
    { boxPath := b "/rw", backing := .host rw2 .readWrite },
    { boxPath := b "/rw/shared", backing := .host (join rw2 (b "shared")) .readWrite },
    { boxPath := b "/rw/shared/mid", backing := .host (join rw2 (b "shared/mid")) .readWrite },
    { boxPath := b "/rw/shared/mid/one", backing := .host leaf1 .readOnly },
    { boxPath := b "/rw/shared/mid/two", backing := .host leaf2 .readOnly },
    { boxPath := b "/rw/shared/three", backing := .scratch },
    { boxPath := b "/rw/exp_rw", backing := .host altRw .readWrite },
    { boxPath := b "/rw/exp_rw/sub", backing := .host (join altRw (b "sub")) .readWrite },
    { boxPath := b "/rw/exp_rw/sub/leaf", backing := .host leaf1 .readOnly },
    { boxPath := b "/rw/same_rw", backing := .host sameRw .readWrite },
    { boxPath := b "/rw/same_rw/sub", backing := .host (join sameRw (b "sub")) .readWrite },
    { boxPath := b "/rw/same_rw/sub/sc", backing := .scratch },
    { boxPath := b "/rw/ro_wrap", backing := .host (join rw2 (b "ro_wrap")) .readWrite },
    { boxPath := b "/rw/ro_wrap/mid", backing := .host expRo .readOnly },
    { boxPath := b "/rw/ro_wrap/mid/inner", backing := .host (join expRo (b "inner")) .readOnly },
    { boxPath := b "/rw/ro_wrap/mid/inner/leaf", backing := .host leaf2 .readOnly },
    { boxPath := b "/rw/sc_wrap", backing := .scratch },
    { boxPath := b "/rw/sc_wrap/inner/leaf", backing := .host leaf1 .readOnly }
  ]
  let res2 ← runChecked "shared-and-explicit-ancestors" root { available := true } spec2 fun r _ => do
    assertTrue s!"shared-and-explicit-ancestors-exit: {repr r.outcome} {String.fromUTF8! r.stderr}"
      (r.outcome == .exited 0 && r.stderr.isEmpty)
    let obs ← parseGuestObservation "shared-and-explicit-ancestors" origin
      r.stdout .closed #[(join altRw (b "sub/sib.txt"), some (.file (b "alt-sib")))]
    assertMountSetEq "shared-and-explicit-ancestors-raw-mounts" expectedRaw2 obs.mounts
    pure (some obs)
  assertTrue "shared-and-explicit-ancestors-ok" (res2 matches .ok _)
  assertTrue "exp-rw-outer-untouched"
    (exceptEq (← lstat (join rw2 (b "exp_rw/sub/sib.txt"))) (.error .notFound))

  let c3 := join root (b "pin_case3")
  let rw3 := join c3 (b "rw")
  let leafA := join c3 (b "leaf_a")
  let leafB := join c3 (b "leaf_b")
  let aliasSub := join rw3 (b "sub")
  mkDirs [
    join rw3 (b "a/b/secret"),
    join aliasSub (b "inner/leaf"),
    join rw3 (b "ro_wrap/mid"),
    leafA,
    leafB
  ]
  mustFs "pin3 underA" (writeFile (join rw3 (b "a/b/secret/f.txt")) (b "under-a"))
  mustFs "pin3 underB" (writeFile (join aliasSub (b "inner/leaf/f.txt")) (b "under-b"))
  mustFs "pin3 leafA" (writeFile (join leafA (b "f.txt")) (b "leaf-a-secret"))
  mustFs "pin3 leafB" (writeFile (join leafB (b "f.txt")) (b "leaf-b-secret"))
  let script3 :=
    "import errno, os, pathlib, sys\n" ++
    "def expect_err(fn, code, label):\n" ++
    "    try:\n" ++
    "        fn()\n" ++
    "    except OSError as e:\n" ++
    "        assert e.errno == code, (label, e.errno, code)\n" ++
    "        return\n" ++
    "    raise AssertionError(label + ': succeeded unexpectedly')\n" ++
    "for p in ('/rw/a', '/rw/a/b', '/rw/a/b/secret',\n" ++
    "          '/rw/ro_wrap', '/rw/ro_wrap/mid', '/rw/sub/inner', '/rw/sub/inner/leaf'):\n" ++
    "    expect_err(lambda p=p: os.rename(p, p + '_moved'), errno.EBUSY, 'rename:' + p)\n" ++
    "    expect_err(lambda p=p: os.rmdir(p), errno.EBUSY, 'rmdir:' + p)\n" ++
    "    swap = os.path.join(os.path.dirname(p), '_swap')\n" ++
    "    os.mkdir(swap)\n" ++
    "    try:\n" ++
    "        expect_err(lambda s=swap, p=p: os.replace(s, p), errno.EBUSY, 'replace:' + p)\n" ++
    "    finally:\n" ++
    "        os.rmdir(swap)\n" ++
    "expect_err(lambda: open('/ro/a/nope.txt', 'wb'), errno.EROFS, 'ro-alias-write')\n" ++
    "expect_err(lambda: open('/rw/ro_wrap/mid/inner/nope.txt', 'wb'), errno.EROFS, 'nested-ro-alias-write')\n" ++
    "assert pathlib.Path('/ro/a/b/secret/f.txt').read_bytes() == b'leaf-a-secret'\n" ++
    "assert pathlib.Path('/rw/ro_wrap/mid/inner/leaf/f.txt').read_bytes() == b'leaf-b-secret'\n" ++
    "pathlib.Path('/rw/a/sib.txt').write_bytes(b'alias-sib')\n" ++
    "out = sys.stdout.buffer\n" ++
    "out.write(os.getcwd().encode('utf-8', 'surrogateescape') + b'\\0')\n" ++
    "out.write(pathlib.Path('/proc/self/mountinfo').read_bytes() + b'\\0')\n" ++
    "for k, v in os.environb.items():\n" ++
    "    out.write(k + b'=' + v + b'\\0')\n"
  let spec3 : BoxSpec := {
    program := b "/usr/bin/python3"
    args := #[b "-c", b script3]
    env := #[(b "PYTHONCOERCECLOCALE", b "0")]
    mounts := #[
      .readWrite rw3 (b "/rw"),
      .readOnly rw3 (b "/ro"),
      .readOnly leafA (b "/ro/a/b/secret"),
      .readOnly aliasSub (b "/rw/ro_wrap/mid"),
      .readOnly leafB (b "/rw/ro_wrap/mid/inner/leaf")
    ]
  }
  let expectedRaw3 : Array VisibleMount := #[
    { boxPath := b "/tmp", backing := .scratch },
    { boxPath := b "/rw", backing := .host rw3 .readWrite },
    { boxPath := b "/ro", backing := .host rw3 .readOnly },
    { boxPath := b "/ro/a", backing := .host (join rw3 (b "a")) .readOnly },
    { boxPath := b "/ro/a/b", backing := .host (join rw3 (b "a/b")) .readOnly },
    { boxPath := b "/ro/a/b/secret", backing := .host leafA .readOnly },
    { boxPath := b "/rw/ro_wrap", backing := .host (join rw3 (b "ro_wrap")) .readWrite },
    { boxPath := b "/rw/ro_wrap/mid", backing := .host aliasSub .readOnly },
    { boxPath := b "/rw/ro_wrap/mid/inner", backing := .host (join aliasSub (b "inner")) .readOnly },
    { boxPath := b "/rw/ro_wrap/mid/inner/leaf", backing := .host leafB .readOnly }
  ]
  let res3 ← runChecked "overlapping-ro-alias-pins" root { available := true } spec3 fun r _ => do
    assertTrue s!"overlapping-ro-alias-pins-exit: {repr r.outcome} {String.fromUTF8! r.stderr}"
      (r.outcome == .exited 0 && r.stderr.isEmpty)
    let obs ← parseGuestObservation "overlapping-ro-alias-pins" origin r.stdout .closed
      #[(join rw3 (b "a/sib.txt"), some (.file (b "alias-sib")))]
    assertMountSetEq "overlapping-ro-alias-pins-raw-mounts" expectedRaw3 obs.mounts
    pure (some obs)
  assertTrue "overlapping-ro-alias-pins-ok" (res3 matches .ok _)

  let eff3 := effectiveMounts spec3
  let w3 ← snapshotWorld c3
  for pinned in [join rw3 (b "a"), join rw3 (b "a/b"), join rw3 (b "ro_wrap")] do
    assertTrue "model-pin-no-remove" (!hostWriteAllowed w3.fs eff3 pinned none)
    assertTrue "model-pin-no-file" (!hostWriteAllowed w3.fs eff3 pinned (some (.file (b "x"))))
    assertTrue "model-pin-no-symlink" (!hostWriteAllowed w3.fs eff3 pinned (some (.symlink (b "/x"))))
    assertTrue "model-pin-dir-kind" (hostWriteAllowed w3.fs eff3 pinned (some (.dir false)))
  assertTrue "model-movable-sub-remove-ok"
    (hostWriteAllowed w3.fs eff3 (join aliasSub (b "inner")) none)
  assertTrue "model-movable-sub-file-ok"
    (hostWriteAllowed w3.fs eff3 (join aliasSub (b "inner")) (some (.file (b "x"))))
  let coveredSubMounts : List SandboxMount := [
    .readWrite rw3 (b "/rw"),
    .readOnly aliasSub (b "/rw/sub"),
    .readWrite aliasSub (b "/rw_sub"),
    .readOnly leafB (b "/rw/sub/inner/leaf")
  ]
  let coveredPin := join aliasSub (b "inner")
  assertTrue "model-covered-sub-no-remove" (!hostWriteAllowed w3.fs coveredSubMounts coveredPin none)
  assertTrue "model-covered-sub-no-file"
    (!hostWriteAllowed w3.fs coveredSubMounts coveredPin (some (.file (b "x"))))
  assertTrue "model-covered-sub-no-symlink"
    (!hostWriteAllowed w3.fs coveredSubMounts coveredPin (some (.symlink (b "/x"))))
  assertTrue "model-covered-sub-dir-kind"
    (hostWriteAllowed w3.fs coveredSubMounts coveredPin (some (.dir false)))
  let checkMovableAlias (tag subRel aliasBox renameSrc renameDst : String)
      (rwAlias recreateFile : Bool) : IO Unit := do
    let dir := join root (b tag)
    let rwDir := join dir (b "rw")
    let subDir := join rwDir (b subRel)
    let leafDir := join dir (b "leaf")
    mkDirs [join subDir (b "inner/leaf"), join rwDir (b "ro_wrap/mid"), leafDir]
    mustFs s!"{tag} leaf" (writeFile (join leafDir (b "f.txt")) (b "leaf-secret"))
    let aliasMount :=
      if rwAlias then SandboxMount.readWrite subDir (b aliasBox)
      else .readOnly subDir (b aliasBox)
    let recreate :=
      if recreateFile then
        s!"os.mkdir({repr renameSrc})\npathlib.Path({repr (renameSrc ++ "/inner")}).write_bytes(b'f')\n"
      else ""
    let py :=
      "import os, pathlib\n" ++
      s!"os.rename({repr renameSrc}, {repr renameDst})\n" ++
      recreate ++
      s!"assert pathlib.Path({repr (aliasBox ++ "/inner/leaf/f.txt")}).read_bytes() == b'leaf-secret'\n"
    let res ← runChecked tag dir { available := true } {
      program := b "/usr/bin/python3"
      args := #[b "-c", b py]
      env := #[(b "PYTHONCOERCECLOCALE", b "0")]
      mounts := #[.readWrite rwDir (b "/rw"), aliasMount, .readOnly leafDir (b (aliasBox ++ "/inner/leaf"))]
    }
    match res with
    | .ok r =>
      assertTrue s!"{tag}-exit: {repr r.outcome} {String.fromUTF8! r.stderr}"
        (r.outcome == .exited 0 && r.stderr.isEmpty)
    | .error e => fail s!"{tag} unexpected error: {repr e}"
  checkMovableAlias "pin_move_ro" "sub" "/rw/ro_wrap/mid" "/rw/sub" "/rw/sub_moved" false false
  checkMovableAlias "pin_move_ro_replace" "sub" "/ro" "/rw/sub" "/rw/sub_moved" false true
  checkMovableAlias "pin_move_rw" "sub" "/rw2" "/rw/sub" "/rw/sub_moved" true false
  checkMovableAlias "pin_move_deep" "d1/d2/sub" "/ro" "/rw/d1" "/rw/d1_moved" false false
  assertTrue "model-pin-sibling-allowed"
    (hostWriteAllowed w3.fs eff3 (join rw3 (b "a/other.txt")) (some (.file (b "ok"))))
  let roOnlyMounts : List SandboxMount := [.readOnly expRo (b "/ro"), .readOnly leaf2 (b "/ro/inner/leaf")]
  let w2 ← snapshotWorld c2
  assertTrue "model-ro-pin-not-writable"
    (!hostWriteAllowed w2.fs roOnlyMounts (join expRo (b "inner")) (some (.dir false)))
  let mountsStepOk (obsMounts : Array VisibleMount) : Bool :=
    let obs : GuestObservation := {
      env := effectiveEnvWithPwd spec3
      cwd := b "/tmp"
      mounts := obsMounts
      network := .closed
    }
    step { available := true } w3 (.run spec3)
      (.runResult (.ok { outcome := .exited 0, stdout := .empty, stderr := .empty }) (some obs))
      w3
  let base3 := visibleMounts eff3
  assertTrue "model-mounts-no-pins-ok" (mountsStepOk base3)
  assertTrue "model-mounts-all-pins-ok" (mountsStepOk expectedRaw3)
  assertTrue "model-mounts-wrong-mode-rejected"
    (!mountsStepOk (base3.push { boxPath := b "/ro/a", backing := .host (join rw3 (b "a")) .readWrite }))
  assertTrue "model-mounts-wrong-host-rejected"
    (!mountsStepOk (base3.push { boxPath := b "/ro/a", backing := .host leafA .readOnly }))
  assertTrue "model-mounts-dup-pin-rejected"
    (!mountsStepOk (expectedRaw3.push { boxPath := b "/ro/a", backing := .host (join rw3 (b "a")) .readOnly }))
  assertTrue "model-mounts-stray-rejected"
    (!mountsStepOk (base3.push { boxPath := b "/stray", backing := .scratch }))
  let eff2 := effectiveMounts spec2
  let base2 := visibleMounts eff2
  let scPinObs : GuestObservation := {
    env := effectiveEnvWithPwd spec2
    cwd := b "/tmp"
    mounts := base2.push { boxPath := b "/rw/sc_wrap/inner", backing := .scratch }
    network := .closed
  }
  assertTrue "model-mounts-scratch-pin-rejected"
    (!step { available := true } w2 (.run spec2)
      (.runResult (.ok { outcome := .exited 0, stdout := .empty, stderr := .empty }) (some scPinObs))
      w2)

  let c4 := join root (b "pin_case4")
  let rw4 := join c4 (b "rw")
  let roLeaf4 := join rw4 (b "a/b/mnt")
  mkDirs [roLeaf4]
  mustFs "pin4 ro secret" (writeFile (join roLeaf4 (b "secret.txt")) (b "ro-secret"))
  let script4 :=
    "import ctypes, errno, os\n" ++
    "CLONE_NEWNS = 0x00020000\n" ++
    "CLONE_NEWUSER = 0x10000000\n" ++
    "MNT_DETACH = 2\n" ++
    "SYS_PIVOT_ROOT = 155 if os.uname().machine == 'x86_64' else 41\n" ++
    "libc = ctypes.CDLL(None, use_errno=True)\n" ++
    "libc.unshare.argtypes = [ctypes.c_int]\n" ++
    "libc.unshare.restype = ctypes.c_int\n" ++
    "libc.syscall.argtypes = [ctypes.c_long, ctypes.c_char_p, ctypes.c_char_p]\n" ++
    "libc.syscall.restype = ctypes.c_long\n" ++
    "libc.mount.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_ulong, ctypes.c_void_p]\n" ++
    "libc.mount.restype = ctypes.c_int\n" ++
    "libc.umount2.argtypes = [ctypes.c_char_p, ctypes.c_int]\n" ++
    "libc.umount2.restype = ctypes.c_int\n" ++
    "rw_fd = os.open('/rw', os.O_RDONLY | os.O_DIRECTORY)\n" ++
    "try:\n" ++
    "    os.rename('a', 'a_direct', src_dir_fd=rw_fd, dst_dir_fd=rw_fd)\n" ++
    "    raise AssertionError('direct rename succeeded')\n" ++
    "except OSError as e:\n" ++
    "    assert e.errno == errno.EBUSY, e.errno\n" ++
    "os.mkdir('/tmp/newroot')\n" ++
    "if libc.unshare(CLONE_NEWUSER | CLONE_NEWNS) == 0:\n" ++
    "    assert libc.mount(b'tmpfs', b'/tmp/newroot', b'tmpfs', 0, None) == 0, ctypes.get_errno()\n" ++
    "    os.chdir('/tmp/newroot')\n" ++
    "    assert libc.syscall(SYS_PIVOT_ROOT, b'.', b'.') == 0, ctypes.get_errno()\n" ++
    "    assert libc.umount2(b'.', MNT_DETACH) == 0, ctypes.get_errno()\n" ++
    "    os.rename('a', 'a_moved', src_dir_fd=rw_fd, dst_dir_fd=rw_fd)\n" ++
    "    raise AssertionError('nested mount namespace detached ancestor pin')\n" ++
    "both_err = ctypes.get_errno()\n" ++
    "assert both_err in (errno.ENOSPC, errno.EPERM), both_err\n" ++
    "assert libc.unshare(CLONE_NEWUSER) == -1 and ctypes.get_errno() in (errno.ENOSPC, errno.EPERM)\n" ++
    "assert libc.unshare(CLONE_NEWNS) == -1 and ctypes.get_errno() == errno.EPERM\n"
  let res4 ← runChecked "nested-userns-pin-detach" c4 { available := true } {
    program := b "/usr/bin/python3"
    args := #[b "-c", b script4]
    env := #[(b "PYTHONCOERCECLOCALE", b "0")]
    mounts := #[
      .readWrite rw4 (b "/rw"),
      .readOnly roLeaf4 (b "/rw/a/b/mnt")
    ]
  }
  match res4 with
  | .ok r =>
    assertTrue s!"nested-userns-pin-detach-exit: {repr r.outcome} {String.fromUTF8! r.stderr}"
      (r.outcome == .exited 0 && r.stderr.isEmpty)
  | .error e => fail s!"nested-userns-pin-detach unexpected error: {repr e}"
  assertTrue "pin4-ro-preserved"
    ((← mustFs "read pin4 ro" (readFile (join roLeaf4 (b "secret.txt")))) == b "ro-secret")
  assertTrue "pin4-not-moved"
    (exceptEq (← lstat (join rw4 (b "a_moved"))) (.error .notFound))

private def checkStreamsExitAndLimits (root : ByteArray) : IO Unit := do
  for code in ([0, 42, 97, 98, 125, 126, 127] : List UInt8) do
    let res ← runChecked s!"exit-{code}" root { available := true } {
      program := b "/bin/sh"
      args := #[b "-c", b s!"exit {code}"]
    }
    assertTrue s!"exit-{code}-exact"
      (exceptEq res (.ok { outcome := .exited code, stdout := .empty, stderr := .empty }))

  let termRes ← runChecked "pid2-sigterm" root { available := true } {
    program := b "/bin/sh"
    args := #[b "-c", b "kill -TERM $$"]
  }
  match termRes with
  | .ok r => assertTrue s!"pid2-sigterm-143: {repr r.outcome}" (r.outcome == .exited 143)
  | .error e => fail s!"pid2-sigterm unexpected error: {repr e}"

  let abrtRes ← runChecked "pid2-sigabrt" root { available := true } {
    program := b "/bin/sh"
    args := #[b "-c", b "kill -ABRT $$"]
  }
  match abrtRes with
  | .ok r => assertTrue s!"pid2-sigabrt-134: {repr r.outcome}" (r.outcome == .exited 134)
  | .error e => fail s!"pid2-sigabrt unexpected error: {repr e}"

  let rawIn : ByteArray := ⟨#[0x00, 0x01, 0x0a, 0x7f, 0x80, 0xfe, 0xff]⟩
  let wantErr : ByteArray := ⟨#[0xff, 0x00, 0x80]⟩
  let ioRes ← runChecked "raw-stdio" root { available := true } {
    program := b "/bin/sh"
    args := #[b "-c", b "cat; printf '\\377\\000\\200' >&2"]
    stdin := rawIn
  }
  assertTrue "raw-stdio-exact"
    (exceptEq ioRes (.ok { outcome := .exited 0, stdout := rawIn, stderr := wantErr }))

  let capSilent ← runChecked "cap-zero-silent" root { available := true } {
    program := b "/bin/true"
    maxOutputBytes := some 0
  }
  assertTrue "cap-zero-silent-ok"
    (exceptEq capSilent (.ok { outcome := .exited 0, stdout := .empty, stderr := .empty }))

  let capZeroHit ← runChecked "cap-zero-hit" root { available := true, outputLimitHit := true } {
    program := b "/bin/sh"
    args := #[b "-c", b "printf x"]
    maxOutputBytes := some 0
  }
  assertTrue "cap-zero-hit-ok"
    (exceptEq capZeroHit (.ok { outcome := .outputTooLarge, stdout := .empty, stderr := .empty }))

  let capExact ← runChecked "cap-16-exact" root { available := true } {
    program := b "/bin/sh"
    args := #[b "-c", b "printf '12345678'; printf 'abcdefgh' >&2"]
    maxOutputBytes := some 16
  }
  assertTrue "cap-16-exact-ok"
    (exceptEq capExact (.ok { outcome := .exited 0, stdout := b "12345678", stderr := b "abcdefgh" }))

  let capOver ← runChecked "cap-16-over" root { available := true, outputLimitHit := true } {
    program := b "/bin/sh"
    args := #[b "-c", b "printf '123456789'; printf 'abcdefgh' >&2"]
    maxOutputBytes := some 16
  }
  assertTrue "cap-16-over-ok"
    (exceptEq capOver (.ok { outcome := .outputTooLarge, stdout := .empty, stderr := .empty }))

  let tmoZero ← runChecked "timeout-zero" root { available := true, timedOut := true } {
    program := b "/bin/true"
    timeoutMs := some 0
  }
  assertTrue "timeout-zero-ok"
    (exceptEq tmoZero (.ok { outcome := .timedOut, stdout := .empty, stderr := .empty }))

  let tmoDir := join root (b "tmo_rw")
  mustFs "mkdir tmoDir" (mkdir tmoDir)
  let tmoRes ← runChecked "timeout-reap" root { available := true, timedOut := true } {
    program := b "/bin/sh"
    args := #[b "-c", b "(echo ready > /rw/ready; sleep 0.45; echo leaked > /rw/after) & exec sleep 5"]
    mounts := #[.readWrite tmoDir (b "/rw")]
    timeoutMs := some 250
  }
  assertTrue "timeout-reap-ok"
    (exceptEq tmoRes (.ok { outcome := .timedOut, stdout := .empty, stderr := .empty }))
  let readyStat ← lstat (join tmoDir (b "ready"))
  assertTrue "timeout-grandchild-started" (readyStat matches .ok (.file _ _))
  IO.sleep 550
  let afterStat ← lstat (join tmoDir (b "after"))
  assertTrue "timeout-no-survivor" (exceptEq afterStat (.error .notFound))

private def envKeys : Array String := #["ALPHA", "BETA", "GAMMA", "DELTA", "DUP"]
private def rawEnvKeys : Array String := #["ALPHA", "BETA", "DUP", "SHLVL", "_", "PWD"]
private def envVals : Array String := #["", "one", "two", "v_3", "x:y", "a\nb", "42"]
private def exitPool : Array UInt8 := #[0, 0, 0, 0, 1, 7, 42, 97, 98, 125, 126, 127]
private def reservedPool : Array String :=
  #["/", "/usr", "/usr/x", "/bin", "/sbin", "/lib", "/lib64", "/etc", "/etc/x", "/dev", "/proc"]

private def genEnvWith (keys : Array String) (allowEmptyPath : Bool) (r0 : Rng) :
    Array (ByteArray × ByteArray) × Rng := Id.run do
  let (count, r1) := r0.nextRange 0 5
  let mut r := r1
  let mut out : Array (ByteArray × ByteArray) := #[]
  for _ in [:count] do
    let (k, r') := r.choose keys "ALPHA"
    let (v, r'') := r'.choose envVals ""
    out := out.push (b k, b v)
    r := r''
  let (setPath, r') := r.nextNat (if allowEmptyPath then 6 else 5)
  r := r'
  if setPath == 0 then
    out := out.push (b "PATH", b "/usr/bin:/bin")
  else if setPath == 1 then
    out := out.push (b "PATH", b "/usr/bin")
  else if allowEmptyPath && setPath == 2 then
    out := out.push (b "PATH", b "")
  return (out, r)

private def genEnv (r0 : Rng) : Array (ByteArray × ByteArray) × Rng :=
  genEnvWith envKeys false r0

private def runRandomInvalid (stepIdx : Nat) (root : ByteArray) (r0 : Rng) : IO Rng := do
  let okDir := join root (b "ro")
  let (kind, r1) := r0.nextNat 8
  let (spec, r2) : BoxSpec × Rng := match kind with
    | 0 => ({ program := b "" }, r1)
    | 1 =>
      let (n, r') := r1.nextRange 0 4
      ({ program := repByte 0x61 n ++ ⟨#[0]⟩ }, r')
    | 2 =>
      let (p, r') := r1.choose #["/bin//sh", "/bin/", "/bin/./sh", "/bin/../bin/sh"] "/bin//sh"
      ({ program := b p }, r')
    | 3 => ({ program := b "/bin/true", args := #[b "ok", ⟨#[0x78, 0x00, 0x79]⟩] }, r1)
    | 4 =>
      let (badK, r') := r1.choose #[b "", b "A=B", ⟨#[0x4b, 0x00]⟩] (b "")
      ({ program := b "/bin/true", env := #[(badK, b "v")] }, r')
    | 5 =>
      let (badCwd, r') := r1.choose #["tmp", "/tmp/", "/tmp/.", "/tmp/../x", "/a//b"] "tmp"
      ({ program := b "/bin/true", cwd := some (b badCwd) }, r')
    | 6 =>
      let (rp, r') := r1.choose reservedPool "/etc"
      ({ program := b "/bin/true", mounts := #[.readOnly okDir (b rp)] }, r')
    | _ =>
      let (bp, r') := r1.choose #["/m", "/work", "/tmp"] "/m"
      ({ program := b "/bin/true", mounts := #[.readOnly okDir (b bp), .scratch (b bp)] }, r')
  assertInvalid s!"rand-invalid-{stepIdx}-{kind}" root true spec
  pure r2

private def runRandomPrecheck (stepIdx : Nat) (root : ByteArray) (dac : Bool) (r0 : Rng) :
    IO Rng := do
  let roDir := join root (b "ro")
  let rwDir := join root (b "rw")
  let fileHost := join root (b "file.txt")
  let symHost := join root (b "sym")
  let (kind, r1) := r0.nextNat (if dac then 6 else 5)
  match kind with
  | 0 =>
    assertError s!"rand-pre-missing-{stepIdx}" root .notFound
      { program := b "/bin/true", mounts := #[.readOnly (join root (b s!"miss_{stepIdx}")) (b "/m")] }
  | 1 =>
    assertError s!"rand-pre-nested-miss-{stepIdx}" root .notFound
      { program := b "/bin/true", mounts := #[.readWrite rwDir (b "/rw"), .scratch (b "/rw/none")] }
  | 2 =>
    assertError s!"rand-pre-mismatch-{stepIdx}" root .notFound
      { program := b "/bin/true", mounts := #[.readWrite rwDir (b "/rw"), .readOnly fileHost (b "/rw/sub")] }
  | 3 =>
    assertError s!"rand-pre-sym-{stepIdx}" root .permissionDenied
      { program := b "/bin/true", mounts := #[.readOnly symHost (b "/m")] }
  | 4 =>
    assertError s!"rand-pre-cwd-{stepIdx}" root .notFound
      { program := b "/bin/true", cwd := some (b "/ro/absent"), mounts := #[.readOnly roDir (b "/ro")] }
  | _ =>
    let locked := join root (b "locked")
    assertError s!"rand-pre-dac-{stepIdx}" root .permissionDenied
      { program := b "/bin/true", mounts := #[.readOnly (join locked (b "child")) (b "/m")] }
  pure r1

private def runRandomBox (stepIdx : Nat) (root : ByteArray) (origin : HostMountOrigin) (r0 : Rng) :
    IO Rng := do
  let roDir := join root (b "ro")
  let rwDir := join root (b "rw")
  let rwSub := join rwDir (b "sub")
  let (envPairs, r1) := genEnv r0
  let (code, r2) := r1.choose exitPool 0
  let (useNest, r3) := r2.nextBool
  let (reverseOrder, r4) := r3.nextBool
  let (useScratch, r5) := r4.nextBool
  let (useOpenNet, r6) := r5.nextNat 4
  let (cwdChoice, r7) := r6.nextNat 3
  let baseMounts : Array SandboxMount :=
    #[.readOnly roDir (b "/ro"), .readWrite rwDir (b "/rw")] ++
    (if useNest then #[.readOnly rwSub (b "/rw/sub")] else #[]) ++
    (if useScratch then #[.scratch (b "/sc")] else #[])
  let mounts := if reverseOrder then baseMounts.reverse else baseMounts
  let cwd : Option ByteArray := match cwdChoice with
    | 0 => none
    | 1 => some (b "/tmp")
    | _ => some (b "/rw")
  let network : NetworkMode := if useOpenNet == 0 then .open else .closed
  let payload := s!"step-{stepIdx}"
  let cmd :=
    s!"printf '%s' '{payload}' > /rw/out.txt; " ++
    "(printf bad > /ro/out.txt) 2>/dev/null || true; " ++
    "(printf bad > /rw/sub/out.txt) 2>/dev/null || true; " ++
    s!"printf '%s\\0' \"$(pwd)\"; cat /proc/self/mountinfo; printf '\\0'; /usr/bin/env -0; exit {code}"
  let spec : BoxSpec := {
    program := b "/bin/sh"
    args := #[b "-c", b cmd]
    env := envPairs
    cwd
    mounts
    network
  }
  let outHost := join rwDir (b "out.txt")
  let res ← runChecked s!"rand-box-{stepIdx}" root { available := true } spec fun r _ => do
    let obs ← parseGuestObservation s!"rand-box-{stepIdx}" origin r.stdout network
      #[(outHost, some (.file (b payload)))] true
    pure (some obs)
  match res with
  | .ok r =>
    assertTrue s!"rand-box-{stepIdx}-exit" (r.outcome == .exited code)
    if !useNest then
      let _ ← unlink (join rwSub (b "out.txt"))
  | .error e => fail s!"rand-box-{stepIdx}: unexpected error {repr e}"
  pure r7

private def runRandomEnv (stepIdx : Nat) (root : ByteArray) (r0 : Rng) : IO Rng := do
  let rwDir := join root (b "rw")
  let (envPairs, r1) := genEnvWith rawEnvKeys true r0
  let (cwdChoice, r2) := r1.nextNat 3
  let (cwd, mounts) : Option ByteArray × Array SandboxMount := match cwdChoice with
    | 0 => (none, #[])
    | 1 => (some (b "/tmp"), #[])
    | _ => (some (b "/rw"), #[.readOnly rwDir (b "/rw")])
  let spec : BoxSpec := {
    program := b "/usr/bin/env"
    args := #[b "-0"]
    env := envPairs
    cwd
    mounts
  }
  let res ← runChecked s!"rand-env-{stepIdx}" root { available := true } spec
  match res with
  | .ok r =>
    assertTrue s!"rand-env-{stepIdx}-exit" (r.outcome == .exited 0 && r.stderr.isEmpty)
    assertEnvEq s!"rand-env-{stepIdx}-env" (effectiveEnvWithPwd spec)
      (← parseEnv s!"rand-env-{stepIdx}" r.stdout)
  | .error e => fail s!"rand-env-{stepIdx}: unexpected error {repr e}"
  pure r2

private def runRandomCap (stepIdx : Nat) (root : ByteArray) (r0 : Rng) : IO Rng := do
  let (cap, r1) := r0.nextRange 0 24
  let (outLen, r2) := r1.nextRange 0 20
  let (errLen, r3) := r2.nextRange 0 20
  let outStr := String.ofList (List.replicate outLen 'o')
  let errStr := String.ofList (List.replicate errLen 'e')
  let exceeds := outLen + errLen > cap
  let spec : BoxSpec := {
    program := b "/bin/sh"
    args := #[b "-c", b s!"printf '{outStr}'; printf '{errStr}' >&2"]
    maxOutputBytes := some cap.toUInt64
  }
  let res ← runChecked s!"rand-cap-{stepIdx}" root { available := true, outputLimitHit := exceeds } spec
  if exceeds then
    assertTrue s!"rand-cap-{stepIdx}-hit"
      (exceptEq res (.ok { outcome := .outputTooLarge, stdout := .empty, stderr := .empty }))
  else
    assertTrue s!"rand-cap-{stepIdx}-fit"
      (exceptEq res (.ok { outcome := .exited 0, stdout := b outStr, stderr := b errStr }))
  pure r3

def probeMain (args : List String) : IO UInt32 := do
  if args == ["--unavailable"] then
    let rawTmp ← IO.FS.createTempDir
    let tmpPath ← IO.FS.realPath rawTmp
    let root := b tmpPath.toString
    try
      let expectedAvail ← probeBwrapDirect
      assertTrue "unavail-probe-direct-false" (!expectedAvail)
      let w0 ← snapshotWorld root
      let avail ← LeanSwe.Io.ProcessSandbox.isAvailable
      let w1 ← snapshotWorld root
      checkStep "unavail-probe-isAvailable" { available := expectedAvail } w0 .isAvailable
        (.available avail) w1
      assertTrue "unavail-probe-false" (!avail)
      let res ← runChecked "unavail-probe-run" root { available := expectedAvail }
        { program := b "/bin/true" }
      assertTrue "unavail-probe-run-error" (exceptEq res (.error .unavailable))
      return 0
    finally
      IO.FS.removeDirAll tmpPath
  assertTrue "probe-secret-present" ((← IO.getEnv "LEANSWE_SANDBOX_SECRET") == some "leak")
  let w := minimalWorld
  let cases : List (String × BoxSpec) := [
    ("default-path-dedup", {
      program := b "/usr/bin/env"
      args := #[b "-0"]
      env := #[(b "DUP", b "first"), (b "KEEP", b "yes"), (b "DUP", b "second")]
    }),
    ("explicit-path-and-pwd", {
      program := b "/usr/bin/env"
      args := #[b "-0"]
      env := #[(b "PATH", b "/usr/bin"), (b "EMPTY", b ""), (b "PWD", b "/ignored")]
      cwd := some (b "/tmp")
    }),
    ("explicit-empty-path", {
      program := b "/usr/bin/env"
      args := #[b "-0"]
      env := #[(b "PATH", b "")]
    })
  ]
  for (tag, spec) in cases do
    let res ← LeanSwe.Io.ProcessSandbox.run spec
    match res with
    | .error e => fail s!"probe-{tag}: unexpected error {repr e}"
    | .ok r =>
      assertTrue s!"probe-{tag}-exit" (r.outcome == .exited 0 && r.stderr.isEmpty)
      let parsed ← parseEnv s!"probe-{tag}" r.stdout
      assertTrue s!"probe-{tag}-no-secret" (!parsed.any (fun kv => kv.1 == b "LEANSWE_SANDBOX_SECRET"))
      assertEnvEq s!"probe-{tag}-env" (effectiveEnvWithPwd spec) parsed
      checkStep s!"probe-{tag}" { available := true } w (.run spec) (.runResult (.ok r) none) w
  pure 0

private def runSuite (seed : UInt64) (steps : Nat) : IO Unit := do
  let rawTmp ← IO.FS.createTempDir
  let tmpPath ← IO.FS.realPath rawTmp
  let root := b tmpPath.toString
  let locked := join root (b "rand/locked")
  try
    let expectedAvail ← probeBwrapDirect
    let wBefore ← snapshotWorld root
    let avail ← LeanSwe.Io.ProcessSandbox.isAvailable
    let wAfter ← snapshotWorld root
    checkStep "isAvailable" { available := expectedAvail } wBefore .isAvailable
      (.available avail) wAfter
    let dirRoot := join root (b "directed")
    mustFs "mkdir directed" (mkdir dirRoot)
    checkInvalidDirected dirRoot avail
    if !avail then
      let unavailRes ← runChecked "unavailable-run" dirRoot { available := expectedAvail }
        { program := b "/bin/true" }
      assertTrue "unavailable-run-error" (exceptEq unavailRes (.error .unavailable))
      if ← requireNs then
        fail "bwrap sandbox unavailable while LEANSWE_FS_REQUIRE_NS=1"
      return
    let origin ← findHostMountOrigin root
    checkEnvProbe
    checkUnavailableProbe
    checkIsolationDirected dirRoot origin
    checkDeepNestedPinning dirRoot origin
    checkStreamsExitAndLimits dirRoot
    checkLoopbackIsolation dirRoot

    let randRoot := join root (b "rand")
    let roDir := join randRoot (b "ro")
    let rwDir := join randRoot (b "rw")
    let rwSub := join rwDir (b "sub")
    let fileHost := join randRoot (b "file.txt")
    let symHost := join randRoot (b "sym")
    mustFs "mkdir rand" (mkdir randRoot)
    mustFs "mkdir rand/ro" (mkdir roDir)
    mustFs "write rand/ro/in" (writeFile (join roDir (b "in.txt")) (b "seed"))
    mustFs "mkdir rand/rw" (mkdir rwDir)
    mustFs "mkdir rand/rw/sub" (mkdir rwSub)
    mustFs "write rand/rw/sub/pin" (writeFile (join rwSub (b "pin.txt")) (b "pin"))
    mustFs "write rand/file" (writeFile fileHost (b "f"))
    mustFs "symlink rand/sym" (symlink roDir symHost)
    let dac ← canEnforceDac
    if dac then
      mustFs "mkdir rand/locked" (mkdir locked)
      mustFs "mkdir rand/locked/child" (mkdir (join locked (b "child")))
      mustFs "chmod rand/locked 0" (chmod locked 0o000)

    let mut rng := Rng.seed seed
    for i in [:steps] do
      let (bucket, nextRng) := rng.nextNat 100
      if bucket < 25 then
        rng ← runRandomInvalid i randRoot nextRng
      else if bucket < 48 then
        rng ← runRandomPrecheck i randRoot dac nextRng
      else if bucket < 70 then
        rng ← runRandomBox i randRoot origin nextRng
      else if bucket < 86 then
        rng ← runRandomEnv i randRoot nextRng
      else if bucket < 98 then
        rng ← runRandomCap i randRoot nextRng
      else
        let expectedOk ← probeBwrapDirect
        let w ← snapshotWorld randRoot
        let ok ← LeanSwe.Io.ProcessSandbox.isAvailable
        let w' ← snapshotWorld randRoot
        checkStep s!"rand-avail-{i}" { available := expectedOk } w .isAvailable (.available ok) w'
        assertTrue s!"rand-avail-{i}-true" ok
        rng := nextRng
  finally
    let _ ← chmod locked 0o700
    let _ ← chmod (join root (b "directed/locked")) 0o700
    let _ ← chmod (join root (b "directed/ro/locked")) 0o700
    IO.FS.removeDirAll tmpPath

def suite : FuzzSuite :=
  { name := "processsandbox", run := runSuite }

end Fuzz.ProcessSandbox
