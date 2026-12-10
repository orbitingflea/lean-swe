import LeanSwe.Io.ProcessSandbox.Types
import Std.Data.HashMap.Basic

/-!
Implementation-agnostic behavioral model for `LeanSwe.Io.ProcessSandbox`.

Constrains specification validation, symlink-free regular-file and directory mount prechecks,
host-backed `cwd` ancestor prechecks (allowing an untraversable final `cwd` directory through
precheck), optional `.ioError` when a joined nested host path reaches `4096` bytes, availability
reporting, last-write-wins environment shaping with default `PATH` and logical `PWD` matching
`effectiveCwd`, unordered visible mount set equality, output-cap bounds, and host filesystem frame
preservation outside uncovered `.readWrite` targets. Optional `Env.guestLaunchError` permits direct
`.notFound` or `.permissionDenied` failure with unchanged host state for backends that surface guest
exec or unmounted `cwd` rejection before returning an exit status. Kernel-internal namespace and
network enforcement, PID semantics, preset contents, pre-existing hard-link aliases, concurrent
TOCTOU races, and opaque guest exit codes or stream contents remain outside the model.
-/

namespace LeanSweProofs.Io.ProcessSandbox.Model

open LeanSwe.Io.ProcessSandbox

inductive HostEntry where
  | dir (traversable : Bool := true)
  | file (data : ByteArray)
  | symlink (target : ByteArray)
  | other
  deriving BEq, DecidableEq, Inhabited

abbrev HostFs := Std.HashMap ByteArray HostEntry

structure WorldState where
  fs : HostFs := {}
  deriving Inhabited

structure Env where
  available : Bool := true
  timedOut : Bool := false
  outputLimitHit : Bool := false
  hostFailure : Bool := false
  guestLaunchError : Bool := false
  deriving BEq, DecidableEq, Inhabited

inductive AccessMode where
  | readOnly
  | readWrite
  deriving BEq, DecidableEq, Repr, Inhabited

inductive MountBacking where
  | host (hostPath : ByteArray) (mode : AccessMode)
  | scratch
  deriving BEq, DecidableEq, Inhabited

structure VisibleMount where
  boxPath : ByteArray
  backing : MountBacking
  deriving BEq, DecidableEq, Inhabited

structure GuestObservation where
  env : Array (ByteArray × ByteArray)
  cwd : ByteArray
  mounts : Array VisibleMount
  network : NetworkMode
  writes : Array (ByteArray × Option HostEntry) := #[]
  deriving BEq, DecidableEq, Inhabited

inductive Op where
  | isAvailable
  | run (spec : BoxSpec)
  deriving BEq, DecidableEq

inductive Outcome where
  | available (ok : Bool)
  | runResult (res : Except SandboxError SandboxResult)
      (obs? : Option GuestObservation := none)

private def slashByte : UInt8 := 0x2f
private def eqByte : UInt8 := 0x3d
private def pathLimit : Nat := 4096
private def segLimit : Nat := 255
private def dotSeg : ByteArray := ⟨#[0x2e]⟩
private def dotDotSeg : ByteArray := ⟨#[0x2e, 0x2e]⟩
private def rootPath : ByteArray := "/".toUTF8
private def tmpPath : ByteArray := "/tmp".toUTF8
private def pathKey : ByteArray := "PATH".toUTF8
private def pwdKey : ByteArray := "PWD".toUTF8
private def defaultPath : ByteArray := "/usr/bin:/bin".toUTF8

private def reservedTopDirs : List ByteArray :=
  ["usr", "bin", "sbin", "lib", "lib64", "etc", "dev", "proc"].map String.toUTF8

private def byteAt (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs[i] else 0

private def hasByte (bs : ByteArray) (target : UInt8) : Bool :=
  let rec go (i : Nat) : Nat → Bool
    | 0 => false
    | rem + 1 => byteAt bs i == target || go (i + 1) rem
  go 0 bs.size

private def isValidSeg (seg : ByteArray) : Bool :=
  1 ≤ seg.size && seg.size ≤ segLimit && seg != dotSeg && seg != dotDotSeg

def parseCanonicalAbsPath (p : ByteArray) : Option (List ByteArray) :=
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

private def isPrefixOfSegs : List ByteArray → List ByteArray → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x == y && isPrefixOfSegs xs ys

private def mountBoxPath : SandboxMount → ByteArray
  | .readOnly _ bp | .readWrite _ bp | .scratch bp => bp

private def mountHostPath? : SandboxMount → Option ByteArray
  | .readOnly hp _ | .readWrite hp _ => some hp
  | .scratch _ => none

private def isReservedBoxPath (bp : ByteArray) : Bool :=
  match parseCanonicalAbsPath bp with
  | none | some [] => true
  | some (top :: _) => reservedTopDirs.contains top

private def isValidProgram (p : ByteArray) : Bool :=
  if p.isEmpty || p.size ≥ pathLimit || hasByte p 0 then
    false
  else if byteAt p 0 == slashByte then
    (parseCanonicalAbsPath p).isSome
  else
    true

private def isValidEnvPair (kv : ByteArray × ByteArray) : Bool :=
  !kv.1.isEmpty && !hasByte kv.1 0 && !hasByte kv.1 eqByte && !hasByte kv.2 0

private def isValidMount : SandboxMount → Bool
  | .readOnly hp bp | .readWrite hp bp =>
    (parseCanonicalAbsPath hp).isSome && !isReservedBoxPath bp
  | .scratch bp => !isReservedBoxPath bp

private def allDistinct {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinct xs

private def isValidSpec (spec : BoxSpec) : Bool :=
  isValidProgram spec.program &&
    !spec.args.toList.any (hasByte · 0) &&
    spec.env.toList.all isValidEnvPair &&
    spec.cwd.all (fun p => (parseCanonicalAbsPath p).isSome) &&
    spec.mounts.toList.all isValidMount &&
    allDistinct (spec.mounts.toList.map mountBoxPath)

private def dedupEnvLastWins : List (ByteArray × ByteArray) → List (ByteArray × ByteArray)
  | [] => []
  | kv :: rest =>
    let tail := dedupEnvLastWins rest
    if tail.any (fun p => p.1 == kv.1) then tail else kv :: tail

private def setEnvPair (kvs : List (ByteArray × ByteArray)) (key val : ByteArray) :
    List (ByteArray × ByteArray) :=
  if kvs.any (fun p => p.1 == key) then
    kvs.map fun p => if p.1 == key then (key, val) else p
  else
    kvs ++ [(key, val)]

def effectiveCwd (spec : BoxSpec) : ByteArray :=
  spec.cwd.getD tmpPath

def effectiveEnv (spec : BoxSpec) : Array (ByteArray × ByteArray) :=
  let deduped := dedupEnvLastWins spec.env.toList
  let withPath :=
    if deduped.any (fun kv => kv.1 == pathKey) then deduped
    else deduped ++ [(pathKey, defaultPath)]
  (setEnvPair withPath pwdKey (effectiveCwd spec)).toArray

private def mountDepth (m : SandboxMount) : Nat :=
  match parseCanonicalAbsPath (mountBoxPath m) with
  | some segs => segs.length
  | none => 0

def effectiveMounts (spec : BoxSpec) : List SandboxMount :=
  let base := spec.mounts.toList
  let withTmp :=
    if base.any (fun m => mountBoxPath m == tmpPath) then base
    else .scratch tmpPath :: base
  withTmp.mergeSort (fun a b => mountDepth a ≤ mountDepth b)

def visibleMounts (mounts : List SandboxMount) : Array VisibleMount :=
  (mounts.map fun
    | .readOnly hp bp => { boxPath := bp, backing := .host hp .readOnly }
    | .readWrite hp bp => { boxPath := bp, backing := .host hp .readWrite }
    | .scratch bp => { boxPath := bp, backing := .scratch }).toArray

private def resolveBoxMount (strict : Bool) (mounts : List SandboxMount) (boxSegs : List ByteArray) :
    Option SandboxMount :=
  mounts.foldl (init := (none : Option (Nat × SandboxMount))) (fun best m =>
    match parseCanonicalAbsPath (mountBoxPath m) with
    | none => best
    | some pSegs =>
      let lenOk := if strict then pSegs.length < boxSegs.length else pSegs.length ≤ boxSegs.length
      if lenOk && isPrefixOfSegs pSegs boxSegs then
        match best with
        | none => some (pSegs.length, m)
        | some (bestLen, _) => if pSegs.length ≥ bestLen then some (pSegs.length, m) else best
      else
        best)
  |>.map Prod.snd

private def walkNoSymlinkLeaf (fs : HostFs) (segs : List ByteArray) :
    Except SandboxError Bool × Bool :=
  let p := formatAbsSegs segs
  let long := p.size ≥ pathLimit
  let res := match fs.get? p with
    | none => .error .notFound
    | some (.dir _) => .ok true
    | some (.file _) => .ok false
    | some (.symlink _) | some .other => .error .permissionDenied
  (res, long)

private def walkNoSymlink (fs : HostFs) (baseSegs : List ByteArray) :
    List ByteArray → Except SandboxError Bool × Bool
  | [] => walkNoSymlinkLeaf fs baseSegs
  | [last] => walkNoSymlinkLeaf fs (baseSegs ++ [last])
  | seg :: rest =>
    let nextBase := baseSegs ++ [seg]
    let p := formatAbsSegs nextBase
    let long := p.size ≥ pathLimit
    match fs.get? p with
    | none => (.error .notFound, long)
    | some (.symlink _) | some (.dir false) => (.error .permissionDenied, long)
    | some (.dir true) =>
      let (res, restLong) := walkNoSymlink fs nextBase rest
      (res, long || restLong)
    | some _ => (.error .notFound, long)

private def walkDirLeafOrSymlink (fs : HostFs) (segs : List ByteArray) :
    Option SandboxError × Bool :=
  let p := formatAbsSegs segs
  let long := p.size ≥ pathLimit
  let err? := match fs.get? p with
    | some (.symlink _) | some (.dir _) => none
    | _ => some .notFound
  (err?, long)

private def walkDirStopAtSymlink (fs : HostFs) (baseSegs : List ByteArray) :
    List ByteArray → Option SandboxError × Bool
  | [] => walkDirLeafOrSymlink fs baseSegs
  | [last] => walkDirLeafOrSymlink fs (baseSegs ++ [last])
  | seg :: rest =>
    let nextBase := baseSegs ++ [seg]
    let p := formatAbsSegs nextBase
    let long := p.size ≥ pathLimit
    match fs.get? p with
    | some (.symlink _) => (none, long)
    | some (.dir false) => (some .permissionDenied, long)
    | some (.dir true) =>
      let (err?, restLong) := walkDirStopAtSymlink fs nextBase rest
      (err?, long || restLong)
    | _ => (some .notFound, long)

private def checkRootTraversable (fs : HostFs) (segs : List ByteArray) : Option SandboxError :=
  match segs with
  | [] => none
  | _ :: _ =>
    match fs.get? rootPath with
    | none => some .notFound
    | some (.dir true) => none
    | some (.dir false) | some (.symlink _) => some .permissionDenied
    | some _ => some .notFound

private def mountPrecheck (fs : HostFs) (mounts : List SandboxMount) (m : SandboxMount) :
    Option SandboxError × Bool :=
  let (srcRes, srcLong) : Except SandboxError Bool × Bool := match mountHostPath? m with
    | none => (.ok true, false)
    | some hp => match parseCanonicalAbsPath hp with
      | none => (.error .invalidInput, false)
      | some hpSegs =>
        match checkRootTraversable fs hpSegs with
        | some e => (.error e, false)
        | none => walkNoSymlink fs [] hpSegs
  match srcRes with
  | .error e => (some e, srcLong)
  | .ok srcIsDir =>
    match parseCanonicalAbsPath (mountBoxPath m) with
    | none => (some .invalidInput, srcLong)
    | some cSegs =>
      match resolveBoxMount true mounts cSegs with
      | some parent =>
        match mountHostPath? parent, parseCanonicalAbsPath (mountBoxPath parent) with
        | some php, some pbpSegs =>
          match parseCanonicalAbsPath php with
          | none => (some .invalidInput, srcLong)
          | some phpSegs =>
            let rel := cSegs.drop pbpSegs.length
            let (dstRes, dstLong) := match fs.get? php with
              | some (.dir true) => walkNoSymlink fs phpSegs rel
              | some (.dir false) | some (.symlink _) => (.error .permissionDenied, false)
              | _ => (.error .notFound, false)
            let anyLong := srcLong || dstLong
            match dstRes with
            | .error e => (some e, anyLong)
            | .ok dstIsDir => (if dstIsDir != srcIsDir then some .notFound else none, anyLong)
        | _, _ => (none, srcLong)
      | none => (none, srcLong)

private def cwdPrecheck (fs : HostFs) (mounts : List SandboxMount) (cwd : ByteArray) :
    Option SandboxError × Bool :=
  match parseCanonicalAbsPath cwd with
  | none => (some .invalidInput, false)
  | some cwdSegs =>
    match resolveBoxMount false mounts cwdSegs with
    | some parent =>
      match mountHostPath? parent, parseCanonicalAbsPath (mountBoxPath parent) with
      | some php, some pbpSegs =>
        match parseCanonicalAbsPath php with
        | none => (some .invalidInput, false)
        | some phpSegs =>
          let rel := cwdSegs.drop pbpSegs.length
          if rel.isEmpty then walkDirStopAtSymlink fs phpSegs []
          else match fs.get? php with
            | some (.dir true) => walkDirStopAtSymlink fs phpSegs rel
            | some (.dir false) => (some .permissionDenied, false)
            | some (.symlink _) => (none, false)
            | _ => (some .notFound, false)
      | _, _ => (none, false)
    | none => (none, false)

private def precheckSummary (fs : HostFs) (mounts : List SandboxMount) (cwd : ByteArray) :
    List SandboxError × Bool :=
  let mRes := mounts.map (mountPrecheck fs mounts)
  let (cErr?, cLong) := cwdPrecheck fs mounts cwd
  (mRes.filterMap Prod.fst ++ cErr?.toList, mRes.any Prod.snd || cLong)

def hostPathWritable (fs : HostFs) (mounts : List SandboxMount) (hostPath : ByteArray) : Bool :=
  match parseCanonicalAbsPath hostPath with
  | none => false
  | some hostSegs =>
    mounts.any fun
      | .readWrite hp bp =>
        match parseCanonicalAbsPath hp, parseCanonicalAbsPath bp with
        | some hpSegs, some bpSegs =>
          let matchesHost := match fs.get? hp with
            | some (.file _) => hostSegs == hpSegs
            | _ => isPrefixOfSegs hpSegs hostSegs
          if matchesHost then
            let boxSegs := bpSegs ++ hostSegs.drop hpSegs.length
            (resolveBoxMount false mounts boxSegs).map mountBoxPath == some bp
          else
            false
        | _, _ => false
      | .readOnly _ _ | .scratch _ => false

private def fsEq (a b : HostFs) : Bool :=
  a.size == b.size &&
    a.fold (init := true) fun acc k va => acc && b.get? k == some va

def framePreserved (mounts : List SandboxMount) (before after : HostFs) : Bool :=
  let checkHalf (src dst : HostFs) :=
    src.fold (init := true) fun acc k v =>
      acc && (hostPathWritable before mounts k || dst.get? k == some v)
  checkHalf before after && checkHalf after before

private def envMatches (expected actual : Array (ByteArray × ByteArray)) : Bool :=
  let expList := expected.toList
  let actList := actual.toList
  actList.length == expList.length &&
    allDistinct (actList.map Prod.fst) &&
    expList.all fun (k, v) => actList.any fun (ak, av) => ak == k && av == v

private def mountsMatch (expected actual : Array VisibleMount) : Bool :=
  let expList := expected.toList
  let actList := actual.toList
  actList.length == expList.length &&
    allDistinct actList &&
    expList.all actList.contains

private def withinOutputCap (cap? : Option UInt64) (r : SandboxResult) : Bool :=
  cap?.all fun cap => r.stdout.size + r.stderr.size ≤ cap.toNat

def step (env : Env) (w : WorldState) (op : Op) (out : Outcome) (w' : WorldState) : Bool :=
  match op, out with
  | .isAvailable, .available ok =>
    ok == env.available && fsEq w.fs w'.fs
  | .run spec, .runResult res obs? =>
    if !isValidSpec spec then
      (res matches .error .invalidInput) && obs?.isNone && fsEq w.fs w'.fs
    else
      let mounts := effectiveMounts spec
      let cwd := effectiveCwd spec
      let (errs, allowPathLimitIo) := precheckSummary w.fs mounts cwd
      if !errs.isEmpty then
        let errOk := match res with
          | .error .unavailable => !env.available
          | .error .ioError => allowPathLimitIo
          | .error e => errs.contains e
          | .ok _ => false
        errOk && obs?.isNone && fsEq w.fs w'.fs
      else if !env.available then
        let errOk := match res with
          | .error .unavailable => true
          | .error .ioError => allowPathLimitIo
          | _ => false
        errOk && obs?.isNone && fsEq w.fs w'.fs
      else
        match res with
        | .error .ioError => (env.hostFailure || allowPathLimitIo) && obs?.isNone && fsEq w.fs w'.fs
        | .error .notFound | .error .permissionDenied =>
          env.guestLaunchError && obs?.isNone && fsEq w.fs w'.fs
        | .error _ => false
        | .ok r =>
          let obsOk := match obs? with
            | none => true
            | some obs =>
              envMatches (effectiveEnv spec) obs.env &&
                obs.cwd == cwd &&
                mountsMatch (visibleMounts mounts) obs.mounts &&
                obs.network == spec.network &&
                obs.writes.all fun (p, v?) => hostPathWritable w.fs mounts p && w'.fs.get? p == v?
          let outcomeOk := match r.outcome with
            | .exited _ => withinOutputCap spec.maxOutputBytes r
            | .signaled sig => 1 ≤ sig && sig ≤ 64 && withinOutputCap spec.maxOutputBytes r
            | .timedOut => spec.timeoutMs.isSome && env.timedOut && withinOutputCap spec.maxOutputBytes r
            | .outputTooLarge =>
              spec.maxOutputBytes.isSome && env.outputLimitHit && withinOutputCap spec.maxOutputBytes r
          framePreserved mounts w.fs w'.fs && obsOk && outcomeOk
  | _, _ => false

end LeanSweProofs.Io.ProcessSandbox.Model
