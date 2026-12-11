import LeanSwe.Io.Fs.Types
import LeanSwe.Io.Process.Types
import LeanSwe.Io.ProcessSandbox.Types
import Std.Data.HashSet.Basic

namespace LeanSwe.Io.ProcessSandbox.Impl

open LeanSwe.Io.Fs (EntryInfo FsError)
open LeanSwe.Io.Process (RunResult RunSpec)

private def slashByte : UInt8 := 0x2f
private def eqByte : UInt8 := 0x3d
private def pathLimit : Nat := 4096
private def segLimit : Nat := 255
private def dotSeg : ByteArray := ⟨#[0x2e]⟩
private def dotDotSeg : ByteArray := ⟨#[0x2e, 0x2e]⟩
private def tmpSeg : ByteArray := "tmp".toUTF8
private def tmpPath : ByteArray := "/tmp".toUTF8
private def pathKey : ByteArray := "PATH".toUTF8
private def defaultPath : ByteArray := "/usr/bin:/bin".toUTF8
private def probeProgram : ByteArray := "true".toUTF8
private def probeTimeoutMs : UInt64 := 5000
private def probeMaxOutputBytes : UInt64 := 4096

private def bwrapPath : ByteArray := "/usr/bin/bwrap".toUTF8
private def rootPath : ByteArray := "/".toUTF8

def osRootPaths : List ByteArray :=
  ["/usr", "/bin", "/sbin", "/lib", "/lib64"].map String.toUTF8

def etcEntryPaths : List ByteArray :=
  [ "/etc/ld.so.cache",
    "/etc/passwd",
    "/etc/group",
    "/etc/nsswitch.conf",
    "/etc/localtime",
    "/etc/os-release",
    "/etc/alternatives",
    "/etc/ssl/certs",
    "/etc/ssl/openssl.cnf"
  ].map String.toUTF8

private def reservedTopDirs : List ByteArray :=
  ["usr", "bin", "sbin", "lib", "lib64", "etc", "dev", "proc"].map String.toUTF8

structure ValidMount where
  mount : SandboxMount
  hostSegs? : Option (List ByteArray)
  boxSegs : List ByteArray

structure ValidSpec where
  program : ByteArray
  args : Array ByteArray
  env : List (ByteArray × ByteArray)
  cwd : ByteArray
  cwdSegs : List ByteArray
  stdin : ByteArray
  mounts : List ValidMount
  network : NetworkMode
  timeoutMs : Option UInt64
  maxOutputBytes : Option UInt64

private def byteAt (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs[i] else 0

private def hasByte (bs : ByteArray) (target : UInt8) : Bool :=
  let rec go (i : Nat) : Nat → Bool
    | 0 => false
    | rem + 1 => byteAt bs i == target || go (i + 1) rem
  go 0 bs.size

private def isValidSeg (seg : ByteArray) : Bool :=
  1 ≤ seg.size && seg.size ≤ segLimit && seg != dotSeg && seg != dotDotSeg

private def parseCanonicalAbsPath (p : ByteArray) : Option (List ByteArray) :=
  let n := p.size
  if n == 0 || n ≥ pathLimit || byteAt p 0 != slashByte || hasByte p 0 then
    none
  else if n == 1 then
    some []
  else
    let rec go (i segStart : Nat) (acc : List ByteArray) : Nat → Option (List ByteArray)
      | 0 =>
        let seg := p.extract segStart n
        if isValidSeg seg then some (seg :: acc).reverse else none
      | rem + 1 =>
        if byteAt p i == slashByte then
          let seg := p.extract segStart i
          if isValidSeg seg then go (i + 1) (i + 1) (seg :: acc) rem else none
        else
          go (i + 1) segStart acc rem
    go 1 1 [] (n - 1)

def formatAbsSegs : List ByteArray → ByteArray
  | [] => rootPath
  | segs => segs.foldl (init := ByteArray.empty) fun acc seg => acc.push slashByte ++ seg

private def isValidProgram (p : ByteArray) : Bool :=
  if p.isEmpty || p.size ≥ pathLimit || hasByte p 0 then
    false
  else if byteAt p 0 == slashByte then
    (parseCanonicalAbsPath p).isSome
  else
    true

private def isValidEnvPair (kv : ByteArray × ByteArray) : Bool :=
  !kv.1.isEmpty && !hasByte kv.1 0 && !hasByte kv.1 eqByte && !hasByte kv.2 0

private def dedupEnvLastWins (kvs : List (ByteArray × ByteArray)) : List (ByteArray × ByteArray) :=
  let rec go (seen : Std.HashSet ByteArray) (acc : List (ByteArray × ByteArray)) :
      List (ByteArray × ByteArray) → List (ByteArray × ByteArray)
    | [] => acc
    | kv :: rest =>
      if seen.contains kv.1 then go seen acc rest
      else go (seen.insert kv.1) (kv :: acc) rest
  go {} [] kvs.reverse

private def isReservedBoxSegs : List ByteArray → Bool
  | [] => true
  | top :: _ => reservedTopDirs.contains top

private def validateHostMount (m : SandboxMount) (hp bp : ByteArray) : Option ValidMount := do
  let hSegs ← parseCanonicalAbsPath hp
  let bSegs ← parseCanonicalAbsPath bp
  if isReservedBoxSegs bSegs then none
  else some { mount := m, hostSegs? := some hSegs, boxSegs := bSegs }

private def validateMount (m : SandboxMount) : Option ValidMount :=
  match m with
  | .readOnly hp bp => validateHostMount m hp bp
  | .readWrite hp bp => validateHostMount m hp bp
  | .scratch bp => do
    let bSegs ← parseCanonicalAbsPath bp
    if isReservedBoxSegs bSegs then none
    else some { mount := m, hostSegs? := none, boxSegs := bSegs }

private def allDistinctBoxSegs (mounts : List ValidMount) : Bool :=
  let rec go (seen : Std.HashSet (List ByteArray)) : List ValidMount → Bool
    | [] => true
    | m :: rest =>
      if seen.contains m.boxSegs then false
      else go (seen.insert m.boxSegs) rest
  go {} mounts

private def isPrefixOfSegs : List ByteArray → List ByteArray → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x == y && isPrefixOfSegs xs ys

private def deepestMatch (strict : Bool) (mounts : List ValidMount) (targetSegs : List ByteArray) :
    Option ValidMount :=
  mounts.foldl (init := (none : Option ValidMount)) (fun best m =>
    let lenOk :=
      if strict then m.boxSegs.length < targetSegs.length
      else m.boxSegs.length ≤ targetSegs.length
    if lenOk && isPrefixOfSegs m.boxSegs targetSegs then
      match best with
      | none => some m
      | some cur => if m.boxSegs.length ≥ cur.boxSegs.length then some m else best
    else
      best)

def deepestProperAncestor (mounts : List ValidMount) (childSegs : List ByteArray) :
    Option ValidMount :=
  deepestMatch true mounts childSegs

def deepestCoveringMount (mounts : List ValidMount) (targetSegs : List ByteArray) :
    Option ValidMount :=
  deepestMatch false mounts targetSegs

private def sortMountsByDepth (mounts : List ValidMount) : List ValidMount :=
  mounts.mergeSort (fun a b => a.boxSegs.length ≤ b.boxSegs.length)

def validateSpec (spec : BoxSpec) : Option ValidSpec :=
  if !isValidProgram spec.program then none
  else if spec.args.toList.any (hasByte · 0) then none
  else if !spec.env.toList.all isValidEnvPair then none
  else do
    let (cwd, cwdSegs) ← match spec.cwd with
      | none => some (tmpPath, [tmpSeg])
      | some p => (parseCanonicalAbsPath p).map (fun segs => (p, segs))
    let parsedMounts ← spec.mounts.toList.mapM validateMount
    if !allDistinctBoxSegs parsedMounts then none
    else
      let withTmp :=
        if parsedMounts.any (fun m => m.boxSegs == [tmpSeg]) then parsedMounts
        else { mount := .scratch tmpPath, hostSegs? := none, boxSegs := [tmpSeg] } :: parsedMounts
      let sortedMounts := sortMountsByDepth withTmp
      let deduped := dedupEnvLastWins spec.env.toList
      let cleanEnv :=
        if deduped.any (fun kv => kv.1 == pathKey) then deduped
        else deduped ++ [(pathKey, defaultPath)]
      some {
        program := spec.program
        args := spec.args
        env := cleanEnv
        cwd
        cwdSegs
        stdin := spec.stdin
        mounts := sortedMounts
        network := spec.network
        timeoutMs := spec.timeoutMs
        maxOutputBytes := spec.maxOutputBytes
      }

def mapFsPrecheckError : FsError → SandboxError
  | .notFound | .notDir => .notFound
  | .permissionDenied => .permissionDenied
  | _ => .ioError

private def flag (s : String) : ByteArray := s.toUTF8

def presetEntryFlags (path : ByteArray) (entry : EntryInfo) (allowFile : Bool)
    (linkTarget? : Option ByteArray) : List ByteArray :=
  match entry, linkTarget? with
  | .symlink _, some target => [flag "--symlink", target, path]
  | .dir _, none => [flag "--ro-bind", path, path]
  | .file _ _, none => if allowFile then [flag "--ro-bind", path, path] else []
  | _, _ => []

private def mountFlags : SandboxMount → List ByteArray
  | .readOnly hp bp => [flag "--ro-bind", hp, bp]
  | .readWrite hp bp => [flag "--bind", hp, bp]
  | .scratch bp => [flag "--perms", flag "1777", flag "--tmpfs", bp]

private def envFlags (kvs : List (ByteArray × ByteArray)) : List ByteArray :=
  let rec go (acc : List ByteArray) : List (ByteArray × ByteArray) → List ByteArray
    | [] => acc
    | (k, v) :: rest => go (flag "--setenv" :: k :: v :: acc) rest
  go [] kvs.reverse

private def networkFlags : NetworkMode → List ByteArray
  | .closed => []
  | .open => [flag "--share-net"]

private def commonIsolationFlags : List ByteArray :=
  [flag "--remount-ro", rootPath, flag "--unshare-all", flag "--unshare-user",
   flag "--disable-userns", flag "--cap-drop", flag "ALL"]

private def commonSessionFlags : List ByteArray :=
  [flag "--die-with-parent", flag "--new-session", flag "--clearenv"]

def mkProbeRequest (presetArgs : List ByteArray) : RunSpec :=
  let args :=
    presetArgs ++
      [flag "--proc", flag "/proc", flag "--dev", flag "/dev",
       flag "--perms", flag "1777", flag "--tmpfs", tmpPath] ++
      commonIsolationFlags ++
      commonSessionFlags ++
      [flag "--setenv", pathKey, defaultPath, flag "--chdir", tmpPath, flag "--", probeProgram]
  { program := bwrapPath
    args := args.toArray
    cwd := some rootPath
    env := some #[]
    stdin := ByteArray.empty
    maxOutputBytes := some probeMaxOutputBytes
    timeoutMs := some probeTimeoutMs }

private def addAncestorPins (mkMount : ByteArray → ByteArray → SandboxMount)
    (seen : Std.HashSet (List ByteArray)) (acc : List ValidMount)
    (hostBase boxBase : List ByteArray) :
    List ByteArray → Std.HashSet (List ByteArray) × List ValidMount
  | [] | [_] => (seen, acc)
  | seg :: rest =>
    let nextHost := hostBase ++ [seg]
    let nextBox := boxBase ++ [seg]
    let (seen', acc') :=
      if seen.contains nextBox then
        (seen, acc)
      else
        let pin : ValidMount := {
          mount := mkMount (formatAbsSegs nextHost) (formatAbsSegs nextBox)
          hostSegs? := some nextHost
          boxSegs := nextBox
        }
        (seen.insert nextBox, pin :: acc)
    addAncestorPins mkMount seen' acc' nextHost nextBox rest

-- Bind each intermediate directory strictly under a host-backed mount onto itself matching the
-- parent's access mode so Linux rejects renames or removals (`EBUSY`), including via overlapping
-- writable aliases, that would relocate a deeper nested mount.
private def withPinnedAncestors (sorted : List ValidMount) : List ValidMount :=
  let initSeen := sorted.foldl (init := ({} : Std.HashSet (List ByteArray)))
    fun s m => s.insert m.boxSegs
  let (_, pinsRev) := sorted.foldl (init := (initSeen, ([] : List ValidMount)))
    fun (seen, acc) m =>
      match deepestProperAncestor sorted m.boxSegs with
      | some parent =>
        let rel := m.boxSegs.drop parent.boxSegs.length
        match parent.mount, parent.hostSegs? with
        | .readWrite _ _, some phpSegs =>
          addAncestorPins .readWrite seen acc phpSegs parent.boxSegs rel
        | .readOnly _ _, some phpSegs =>
          addAncestorPins .readOnly seen acc phpSegs parent.boxSegs rel
        | _, _ => (seen, acc)
      | none => (seen, acc)
  if pinsRev.isEmpty then sorted
  else sortMountsByDepth (sorted ++ pinsRev.reverse)

def mkBwrapRequest (presetArgs : List ByteArray) (valid : ValidSpec) : RunSpec :=
  let mountArgs := (withPinnedAncestors valid.mounts).flatMap (fun m => mountFlags m.mount)
  let args :=
    presetArgs ++
      [flag "--proc", flag "/proc", flag "--dev", flag "/dev"] ++
      mountArgs ++
      commonIsolationFlags ++
      networkFlags valid.network ++
      commonSessionFlags ++
      envFlags valid.env ++
      [flag "--chdir", valid.cwd, flag "--", valid.program] ++
      valid.args.toList
  { program := bwrapPath
    args := args.toArray
    cwd := some rootPath
    env := some #[]
    stdin := valid.stdin
    maxOutputBytes := valid.maxOutputBytes
    timeoutMs := valid.timeoutMs }

def classifyRunOutcome (res : RunResult) : SandboxResult :=
  let outcome := match res.status with
    | .exited code => .exited code
    | .signaled sig => .signaled sig
  { outcome, stdout := res.stdout, stderr := res.stderr }

end LeanSwe.Io.ProcessSandbox.Impl
