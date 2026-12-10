import LeanSwe.Io.ProcessSandbox.Types
import Std.Data.HashMap.Basic

/-!
Implementation-agnostic behavioral model for `LeanSwe.Io.ProcessSandbox`.

Constrains specification validation, symlink-free regular-file and directory mount prechecks
(allowing `.notFound` or `.invalidInput` on nested mount kind mismatches without imposing
source-before-destination ordering), host-backed `cwd` ancestor prechecks (allowing non-zero guest
termination with unchanged host state when only `cwd` precheck fails and direct `.permissionDenied`
when the final host-backed `cwd` entry is untraversable), optional `.ioError` when a joined nested
host path reaches `4096` bytes, availability reporting, last-write-wins environment shaping with
default `PATH` (with or without `PWD` set to `effectiveCwd`), physically resolved canonical `cwd`
across `/`, `.scratch` mountpoints, synthetic mount ancestors, and modeled host-backed mounts
(falling back to canonical absolute syntax when resolution enters an unmodeled path such as a
runtime preset entry or a non-ancestor subpath beneath `.scratch`, or when step fuel runs out),
distinct visible mounts containing every entry of `visibleMounts` with any extra entries drawn from
`optionalAncestorPins` (strict intermediate ancestor directories beneath host-backed deepest proper
ancestors, matching host path and access mode), output-cap bounds, and host filesystem frame
preservation outside uncovered `.readWrite` targets (preserving existence and entry kind at
`.readWrite` mountpoint endpoints and at canonical host paths backing those strict intermediate
ancestor directories, including through overlapping `.readWrite` mounts, whenever no `.readWrite`
directory mount exposes an uncovered path strictly beneath its `hostPath` up through (inclusive
of) the pinning parent mount's `hostPath`). Optional
`Env.guestLaunchError` permits direct `.notFound` or `.permissionDenied` failure with unchanged host
state for backends that surface guest exec or unmounted `cwd` rejection before returning an exit
status. Kernel-internal namespace and network enforcement, PID semantics, preset contents,
pre-existing hard-link aliases, concurrent TOCTOU races, and opaque guest exit codes or stream
contents remain outside the model.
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
private def maxCwdSymlinks : Nat := 40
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

private def parseCanonicalAbsSegs (enforceLimit : Bool) (p : ByteArray) :
    Option (List ByteArray) :=
  let n := p.size
  if n == 0 || (enforceLimit && n ≥ pathLimit) || byteAt p 0 != slashByte || hasByte p 0 then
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

def parseCanonicalAbsPath (p : ByteArray) : Option (List ByteArray) :=
  parseCanonicalAbsSegs true p

def formatAbsSegs : List ByteArray → ByteArray
  | [] => rootPath
  | segs => segs.foldl (init := ByteArray.empty) fun acc seg => acc.push slashByte ++ seg

private def isPrefixOfSegs : List ByteArray → List ByteArray → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x == y && isPrefixOfSegs xs ys

private def isStrictPrefixOfSegs (xs ys : List ByteArray) : Bool :=
  xs.length < ys.length && isPrefixOfSegs xs ys

private def mountBoxPath : SandboxMount → ByteArray
  | .readOnly _ bp | .readWrite _ bp | .scratch bp => bp

private def mountHostBacking? : SandboxMount → Option (ByteArray × AccessMode)
  | .readOnly hp _ => some (hp, .readOnly)
  | .readWrite hp _ => some (hp, .readWrite)
  | .scratch _ => none

private def mountHostPath? (m : SandboxMount) : Option ByteArray :=
  (mountHostBacking? m).map Prod.fst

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
  withPath.toArray

def effectiveEnvWithPwd (spec : BoxSpec) : Array (ByteArray × ByteArray) :=
  (setEnvPair (effectiveEnv spec).toList pwdKey (effectiveCwd spec)).toArray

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

def optionalAncestorPins (mounts : List SandboxMount) : List VisibleMount :=
  let explicitBoxPaths := mounts.map mountBoxPath
  let rec addPins (mode : AccessMode) (acc : List VisibleMount) (hostBase boxBase : List ByteArray) :
      List ByteArray → List VisibleMount
    | [] | [_] => acc
    | seg :: rest =>
      let nextHost := hostBase ++ [seg]
      let nextBox := boxBase ++ [seg]
      let boxPath := formatAbsSegs nextBox
      let pin : VisibleMount := {
        boxPath
        backing := .host (formatAbsSegs nextHost) mode
      }
      let acc' :=
        if explicitBoxPaths.contains boxPath || acc.any (fun p => p.boxPath == boxPath) then
          acc
        else
          acc ++ [pin]
      addPins mode acc' nextHost nextBox rest
  mounts.foldl (init := []) fun acc m =>
    match parseCanonicalAbsPath (mountBoxPath m) with
    | none => acc
    | some bSegs =>
      match resolveBoxMount true mounts bSegs with
      | none => acc
      | some parent =>
        match mountHostBacking? parent, parseCanonicalAbsPath (mountBoxPath parent) with
        | some (php, mode), some pbpSegs =>
          match parseCanonicalAbsPath php with
          | some phpSegs => addPins mode acc phpSegs pbpSegs (bSegs.drop pbpSegs.length)
          | none => acc
        | _, _ => acc

private def nextSegTooLong (baseSegs : List ByteArray) : List ByteArray → Bool
  | [] => false
  | seg :: _ => (formatAbsSegs (baseSegs ++ [seg])).size ≥ pathLimit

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
    | some (.symlink _) => (.error .permissionDenied, long)
    | some (.dir false) => (.error .permissionDenied, long || nextSegTooLong nextBase rest)
    | some (.dir true) =>
      let (res, restLong) := walkNoSymlink fs nextBase rest
      (res, long || restLong)
    | some (.file _) => (.error .notFound, long || nextSegTooLong nextBase rest)
    | some .other => (.error .notFound, long)

private def walkDirLeafOrSymlink (fs : HostFs) (segs : List ByteArray) :
    Option SandboxError × Bool × Bool :=
  let p := formatAbsSegs segs
  let long := p.size ≥ pathLimit
  match fs.get? p with
  | some (.dir false) => (none, long, true)
  | some (.symlink _) | some (.dir true) => (none, long, false)
  | _ => (some .notFound, long, false)

private def walkDirStopAtSymlink (fs : HostFs) (baseSegs : List ByteArray) :
    List ByteArray → Option SandboxError × Bool × Bool
  | [] => walkDirLeafOrSymlink fs baseSegs
  | [last] => walkDirLeafOrSymlink fs (baseSegs ++ [last])
  | seg :: rest =>
    let nextBase := baseSegs ++ [seg]
    let p := formatAbsSegs nextBase
    let long := p.size ≥ pathLimit
    match fs.get? p with
    | some (.symlink _) => (none, long, false)
    | some (.dir false) => (some .permissionDenied, long || nextSegTooLong nextBase rest, false)
    | some (.dir true) =>
      let (err?, restLong, finalUntrav) := walkDirStopAtSymlink fs nextBase rest
      (err?, long || restLong, finalUntrav)
    | some (.file _) => (some .notFound, long || nextSegTooLong nextBase rest, false)
    | _ => (some .notFound, long, false)

private def checkRootTraversable (fs : HostFs) (segs : List ByteArray) : Option SandboxError :=
  match segs with
  | [] => none
  | _ :: _ =>
    match fs.get? rootPath with
    | none => some .notFound
    | some (.dir true) => none
    | some (.dir false) | some (.symlink _) => some .permissionDenied
    | some _ => some .notFound

private def walkProperAncestors (fs : HostFs) (baseSegs : List ByteArray) :
    List ByteArray → Option SandboxError
  | [] | [_] => none
  | seg :: rest =>
    let nextBase := baseSegs ++ [seg]
    match fs.get? (formatAbsSegs nextBase) with
    | some (.dir true) => walkProperAncestors fs nextBase rest
    | some (.dir false) | some (.symlink _) => some .permissionDenied
    | _ => some .notFound

private def resolveHostEntry (fs : HostFs) (segs : List ByteArray) :
    Except SandboxError HostEntry :=
  match checkRootTraversable fs segs with
  | some e => .error e
  | none =>
    match walkProperAncestors fs [] segs with
    | some e => .error e
    | none =>
      match fs.get? (formatAbsSegs segs) with
      | none => .error .notFound
      | some entry => .ok entry

private def mountPrecheck (fs : HostFs) (mounts : List SandboxMount) (m : SandboxMount) :
    List SandboxError × Bool :=
  let (srcRes, srcLong) : Except SandboxError Bool × Bool := match mountHostPath? m with
    | none => (.ok true, false)
    | some hp => match parseCanonicalAbsPath hp with
      | none => (.error .invalidInput, false)
      | some hpSegs =>
        match checkRootTraversable fs hpSegs with
        | some e => (.error e, false)
        | none => walkNoSymlink fs [] hpSegs
  let srcErrs := match srcRes with
    | .error e => [e]
    | .ok _ => []
  let (dstErrs, dstLong) : List SandboxError × Bool :=
    match parseCanonicalAbsPath (mountBoxPath m) with
    | none => ([.invalidInput], false)
    | some cSegs =>
      match resolveBoxMount true mounts cSegs with
      | none => ([], false)
      | some parent =>
        match mountHostPath? parent, parseCanonicalAbsPath (mountBoxPath parent) with
        | some php, some pbpSegs =>
          match parseCanonicalAbsPath php with
          | none => ([.invalidInput], false)
          | some phpSegs =>
            let rel := cSegs.drop pbpSegs.length
            let (dstRes, dLong) : Except SandboxError Bool × Bool :=
              match resolveHostEntry fs phpSegs with
              | .error e => (.error e, false)
              | .ok (.dir true) => walkNoSymlink fs phpSegs rel
              | .ok (.dir false) => (.error .permissionDenied, nextSegTooLong phpSegs rel)
              | .ok (.symlink _) => (.error .permissionDenied, false)
              | .ok (.file _) => (.error .notFound, nextSegTooLong phpSegs rel)
              | .ok .other => (.error .notFound, false)
            let errs := match dstRes, srcRes with
              | .error e, _ => [e]
              | .ok dstIsDir, .ok srcIsDir =>
                if dstIsDir != srcIsDir then [.notFound, .invalidInput] else []
              | .ok _, .error _ => []
            (errs, dLong)
        | _, _ => ([], false)
  (srcErrs ++ dstErrs, srcLong || dstLong)

private def cwdPrecheck (fs : HostFs) (mounts : List SandboxMount) (cwd : ByteArray) :
    Option SandboxError × Bool × Bool :=
  match parseCanonicalAbsPath cwd with
  | none => (some .invalidInput, false, false)
  | some cwdSegs =>
    match resolveBoxMount false mounts cwdSegs with
    | some parent =>
      match mountHostPath? parent, parseCanonicalAbsPath (mountBoxPath parent) with
      | some php, some pbpSegs =>
        match parseCanonicalAbsPath php with
        | none => (some .invalidInput, false, false)
        | some phpSegs =>
          let rel := cwdSegs.drop pbpSegs.length
          match resolveHostEntry fs phpSegs with
          | .error e => (some e, false, false)
          | .ok entry =>
            if rel.isEmpty then
              match entry with
              | .dir true => (none, false, false)
              | .dir false => (none, false, true)
              | .symlink _ => (none, false, false)
              | .file _ | .other => (some .notFound, false, false)
            else
              match entry with
              | .dir true => walkDirStopAtSymlink fs phpSegs rel
              | .dir false => (some .permissionDenied, nextSegTooLong phpSegs rel, false)
              | .symlink _ => (none, false, false)
              | .file _ => (some .notFound, nextSegTooLong phpSegs rel, false)
              | .other => (some .notFound, false, false)
      | _, _ => (none, false, false)
    | none => (none, false, false)

private structure PrecheckSummary where
  mountErrs : List SandboxError
  cwdErr? : Option SandboxError
  allowPathLimitIo : Bool
  cwdFinalUntraversable : Bool

private def precheckSummary (fs : HostFs) (mounts : List SandboxMount) (cwd : ByteArray) :
    PrecheckSummary :=
  let mRes := mounts.map (mountPrecheck fs mounts)
  let (cwdErr?, cLong, cwdFinalUntraversable) := cwdPrecheck fs mounts cwd
  { mountErrs := mRes.flatMap Prod.fst
    cwdErr?
    allowPathLimitIo := mRes.any Prod.snd || cLong
    cwdFinalUntraversable }

private def splitLinkTarget (target : ByteArray) : Option (Bool × List ByteArray) :=
  let n := target.size
  if n == 0 || hasByte target 0 then
    none
  else
    let isAbs := byteAt target 0 == slashByte
    let rec go (i segStart : Nat) (acc : List ByteArray) : Nat → List ByteArray
      | 0 =>
        let seg := target.extract segStart n
        (if seg.isEmpty then acc else seg :: acc).reverse
      | rem + 1 =>
        if byteAt target i == slashByte then
          let seg := target.extract segStart i
          go (i + 1) (i + 1) (if seg.isEmpty then acc else seg :: acc) rem
        else
          go (i + 1) segStart acc rem
    let start := if isAbs then 1 else 0
    some (isAbs, go start start [] (n - start))

private inductive ResolvedCwd where
  | exact (path : ByteArray)
  | unmodeled
  | invalid

private def isMountAncestor (mounts : List SandboxMount) (segs : List ByteArray) : Bool :=
  mounts.any fun m => (parseCanonicalAbsPath (mountBoxPath m)).any (isStrictPrefixOfSegs segs)

private def resolveBoxCwd (fs : HostFs) (mounts : List SandboxMount) (cwdSegs : List ByteArray) :
    ResolvedCwd :=
  let rec go (linksLeft : Nat) (resolvedRev pending : List ByteArray) :
      Nat → ResolvedCwd
    | 0 => .unmodeled
    | fuel + 1 =>
      match pending with
      | [] => .exact (formatAbsSegs resolvedRev.reverse)
      | seg :: rest =>
        if seg == dotSeg then
          go linksLeft resolvedRev rest fuel
        else if seg == dotDotSeg then
          go linksLeft (resolvedRev.drop 1) rest fuel
        else
          let nextRev := seg :: resolvedRev
          let nextSegs := nextRev.reverse
          match resolveBoxMount false mounts nextSegs with
          | some parent =>
            match mountHostPath? parent, parseCanonicalAbsPath (mountBoxPath parent) with
            | some php, some pbpSegs =>
              match parseCanonicalAbsPath php with
              | none => .invalid
              | some phpSegs =>
                let hostSegs := phpSegs ++ nextSegs.drop pbpSegs.length
                match fs.get? (formatAbsSegs hostSegs) with
                | some (.dir _) => go linksLeft nextRev rest fuel
                | some (.symlink target) =>
                  match linksLeft, splitLinkTarget target with
                  | l + 1, some (isAbs, targetSegs) =>
                    let baseRev := if isAbs then [] else resolvedRev
                    go l baseRev (targetSegs ++ rest) fuel
                  | _, _ => .invalid
                | _ => .invalid
            | none, some pbpSegs =>
              if nextSegs == pbpSegs || isMountAncestor mounts nextSegs then
                go linksLeft nextRev rest fuel
              else
                .unmodeled
            | _, _ => .invalid
          | none =>
            if isMountAncestor mounts nextSegs then
              go linksLeft nextRev rest fuel
            else
              .unmodeled
  go maxCwdSymlinks [] cwdSegs (pathLimit + cwdSegs.length)

private def cwdMatches (fs : HostFs) (mounts : List SandboxMount) (cwd obsCwd : ByteArray) : Bool :=
  match parseCanonicalAbsPath cwd with
  | none => obsCwd == cwd
  | some cwdSegs =>
    match resolveBoxCwd fs mounts cwdSegs with
    | .exact resolved => obsCwd == resolved
    | .unmodeled => (parseCanonicalAbsSegs false obsCwd).isSome
    | .invalid => false

private def sameMutableKind : Option HostEntry → Option HostEntry → Bool
  | some (.file _), some (.file _) => true
  | some (.dir _), some (.dir _) => true
  | _, _ => false

private def isUncoveredBoxSegs (mounts : List SandboxMount) (bp : ByteArray)
    (boxSegs : List ByteArray) : Bool :=
  (resolveBoxMount false mounts boxSegs).map mountBoxPath == some bp

private def hasUncoveredSubpath (mounts : List SandboxMount) (bp : ByteArray)
    (boxBase : List ByteArray) : List ByteArray → Bool
  | [] => false
  | seg :: rest =>
    let nextBox := boxBase ++ [seg]
    isUncoveredBoxSegs mounts bp nextBox || hasUncoveredSubpath mounts bp nextBox rest

private def isHostPrefixMovable (before : HostFs) (mounts : List SandboxMount)
    (targetSegs : List ByteArray) : Bool :=
  mounts.any fun
    | .readWrite hp bp =>
      match parseCanonicalAbsPath hp, parseCanonicalAbsPath bp with
      | some hpSegs, some bpSegs =>
        isStrictPrefixOfSegs hpSegs targetSegs &&
          (before.get? hp matches some (.dir _)) &&
          hasUncoveredSubpath mounts bp bpSegs (targetSegs.drop hpSegs.length)
      | _, _ => false
    | .readOnly _ _ | .scratch _ => false

private def isPinnedAncestorHostPath (before : HostFs) (mounts : List SandboxMount)
    (hostPath : ByteArray) : Bool :=
  (optionalAncestorPins mounts).any fun pin =>
    match pin.backing, parseCanonicalAbsPath pin.boxPath with
    | .host hp _, some pinBoxSegs =>
      hp == hostPath &&
        match resolveBoxMount true mounts pinBoxSegs >>= mountHostPath? >>= parseCanonicalAbsPath with
        | some parentHpSegs => !isHostPrefixMovable before mounts parentHpSegs
        | none => false
    | _, _ => false

def hostWriteAllowed (before : HostFs) (mounts : List SandboxMount) (hostPath : ByteArray)
    (afterVal? : Option HostEntry) : Bool :=
  match parseCanonicalAbsSegs false hostPath with
  | none => false
  | some hostSegs =>
    let beforeVal? := before.get? hostPath
    let pinnedAncestor := isPinnedAncestorHostPath before mounts hostPath
    mounts.any fun
      | .readWrite hp bp =>
        match parseCanonicalAbsPath hp, parseCanonicalAbsPath bp with
        | some hpSegs, some bpSegs =>
          let inMount :=
            hostSegs == hpSegs ||
              (isStrictPrefixOfSegs hpSegs hostSegs && (before.get? hp matches some (.dir _)))
          let boxSegs := bpSegs ++ hostSegs.drop hpSegs.length
          let uncovered := isUncoveredBoxSegs mounts bp boxSegs
          if !inMount || !uncovered then
            false
          else if hostSegs == hpSegs || pinnedAncestor then
            sameMutableKind beforeVal? afterVal?
          else
            true
        | _, _ => false
      | .readOnly _ _ | .scratch _ => false

private def fsEq (a b : HostFs) : Bool :=
  a.size == b.size &&
    a.fold (init := true) fun acc k va => acc && b.get? k == some va

def framePreserved (mounts : List SandboxMount) (before after : HostFs) : Bool :=
  let checkKey (k : ByteArray) :=
    let afterVal? := after.get? k
    before.get? k == afterVal? || hostWriteAllowed before mounts k afterVal?
  before.fold (init := true) (fun acc k _ => acc && checkKey k) &&
    after.fold (init := true) (fun acc k _ => acc && checkKey k)

private def envMatches (expected actual : Array (ByteArray × ByteArray)) : Bool :=
  let expList := expected.toList
  let actList := actual.toList
  actList.length == expList.length &&
    allDistinct (actList.map Prod.fst) &&
    expList.all fun (k, v) => actList.any fun (ak, av) => ak == k && av == v

private def mountsMatch (expected : Array VisibleMount) (optional : List VisibleMount)
    (actual : Array VisibleMount) : Bool :=
  let expList := expected.toList
  let actList := actual.toList
  allDistinct actList &&
    expList.all actList.contains &&
    actList.all fun m => expList.contains m || optional.contains m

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
      let pre := precheckSummary w.fs mounts cwd
      let outcomeOk (r : SandboxResult) : Bool := match r.outcome with
        | .exited _ => withinOutputCap spec.maxOutputBytes r
        | .signaled sig => 1 ≤ sig && sig ≤ 64 && withinOutputCap spec.maxOutputBytes r
        | .timedOut => spec.timeoutMs.isSome && env.timedOut && withinOutputCap spec.maxOutputBytes r
        | .outputTooLarge =>
          spec.maxOutputBytes.isSome && env.outputLimitHit && withinOutputCap spec.maxOutputBytes r
      if !pre.mountErrs.isEmpty then
        let errOk := match res with
          | .error .unavailable => !env.available
          | .error .ioError => pre.allowPathLimitIo
          | .error e =>
            pre.mountErrs.contains e || pre.cwdErr? == some e ||
              (pre.cwdFinalUntraversable && e == .permissionDenied)
          | .ok _ => false
        errOk && obs?.isNone && fsEq w.fs w'.fs
      else if let some cwdErr := pre.cwdErr? then
        let ok := match res with
          | .error .unavailable => !env.available
          | .error .ioError => pre.allowPathLimitIo
          | .error e => e == cwdErr
          | .ok r => env.available && !(r.outcome matches .exited 0) && outcomeOk r
        ok && obs?.isNone && fsEq w.fs w'.fs
      else if !env.available then
        let errOk := match res with
          | .error .unavailable => true
          | .error .ioError => pre.allowPathLimitIo
          | .error .permissionDenied => pre.cwdFinalUntraversable
          | _ => false
        errOk && obs?.isNone && fsEq w.fs w'.fs
      else
        match res with
        | .error .ioError =>
          (env.hostFailure || pre.allowPathLimitIo) && obs?.isNone && fsEq w.fs w'.fs
        | .error .notFound => env.guestLaunchError && obs?.isNone && fsEq w.fs w'.fs
        | .error .permissionDenied =>
          (env.guestLaunchError || pre.cwdFinalUntraversable) && obs?.isNone && fsEq w.fs w'.fs
        | .error _ => false
        | .ok r =>
          let obsOk := match obs? with
            | none => true
            | some obs =>
              (envMatches (effectiveEnv spec) obs.env ||
                  envMatches (effectiveEnvWithPwd spec) obs.env) &&
                cwdMatches w.fs mounts cwd obs.cwd &&
                mountsMatch (visibleMounts mounts) (optionalAncestorPins mounts) obs.mounts &&
                obs.network == spec.network &&
                obs.writes.all fun (p, v?) => hostWriteAllowed w.fs mounts p v? && w'.fs.get? p == v?
          framePreserved mounts w.fs w'.fs && obsOk && outcomeOk r
  | _, _ => false

end LeanSweProofs.Io.ProcessSandbox.Model
