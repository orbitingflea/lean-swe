import LeanSwe.Io.SlotPool.Types
import LeanSweProofs.Io.Fs.Model
import LeanSweProofs.World
import Std.Data.HashSet.Basic

namespace LeanSweProofs.Io.SlotPool.Model

open LeanSwe.Io.Fs LeanSwe.Io.SlotPool LeanSweProofs.World LeanSweProofs.Io

def validateAbsPath (p : ByteArray) : Bool :=
  Fs.Model.validateAbsPath p

/-- Filesystem entry kind tracked for pool-owned artifacts. -/
inductive EntryKind where
  | file
  | dir
  | symlink
  | other
  deriving BEq, DecidableEq

/-- Returns the filesystem entry kind present at `p`, if any. -/
def entryKindAt (w : World) (m : Fs.Model.HostMeta) (p : AbsPath) : Option EntryKind :=
  match w.fs.nodes.get? p with
  | some (.file _ _) => some .file
  | some (.dir _) => some .dir
  | some (.symlink _) => some .symlink
  | none => if m.others.contains p then some .other else none

/-- Keeps entries of `artifacts` whose path still has the same `EntryKind` in `(w, m)`. -/
def pruneArtifacts (artifacts : Std.HashMap AbsPath EntryKind) (w : World)
    (m : Fs.Model.HostMeta) : Std.HashMap AbsPath EntryKind :=
  artifacts.fold (init := {}) fun acc k kind =>
    if entryKindAt w m k == some kind then acc.insert k kind else acc

structure State where
  world : World := {}
  host : Fs.Model.HostMeta := {}
  held : Std.HashSet (ByteArray × Nat) := {}
  poolArtifacts : Std.HashMap AbsPath EntryKind := {}
  deriving Inhabited

structure ActionTrace (α ε : Type) where
  calls : Nat
  slot? : Option Nat
  pre? : Option State
  post : State
  result? : Option (Except ε α)

structure Env where
  lockingSupported : Bool := true
  alwaysBusy : Std.HashSet Nat := {}
  sometimesBusy : Std.HashSet Nat := {}
  freeAtNs : Option Nat := none
  timeoutSlackNs : Nat := 10_000_000_000
  maxWorkNs : Option Nat := some 0
  deriving Inhabited

inductive Outcome (α ε : Type) where
  | leased (slotIndex : Nat) (value : α)
  | threw (slotIndex : Nat) (err : ε)
  | noSlot
  | err (e : SlotPoolError)
  deriving BEq, DecidableEq

def mustRejectConfig (cfg : PoolConfig) : Bool :=
  !validateAbsPath cfg.poolDir || cfg.totalSlots == 0 || cfg.pollIntervalMs == 0

def mayRejectConfig (cfg : PoolConfig) : Bool :=
  cfg.totalSlots >= UInt64.size

def allSlotsPossiblyBusy (totalSlots : Nat) (held alwaysBusy sometimesBusy : Std.HashSet Nat) :
    Bool :=
  let limit := held.size + alwaysBusy.size + sometimesBusy.size + 1
  if totalSlots >= limit then
    false
  else
    (List.range totalSlots).all fun i =>
      held.contains i || alwaysBusy.contains i || sometimesBusy.contains i

private def pushErr (xs : List SlotPoolError) (e : SlotPoolError) : List SlotPoolError :=
  if xs.contains e then xs else xs ++ [e]

private def mergeErrs (a b : List SlotPoolError) : List SlotPoolError :=
  b.foldl pushErr a

private def mapFsErrs (es : List FsError) : List SlotPoolError :=
  es.foldl (init := []) fun acc e =>
    match e with
    | .invalidInput => pushErr acc .invalidInput
    | .notFound => pushErr acc .notFound
    | .permissionDenied => pushErr acc .permissionDenied
    | .notDir => pushErr acc .notDir
    | .symlinkLoop => pushErr acc .symlinkLoop
    | _ => acc

private def mayProtErrs (mayProt : Bool) : List SlotPoolError :=
  if mayProt then [.permissionDenied] else []

private def setEq {κ : Type} [BEq κ] [Hashable κ] (a b : Std.HashSet κ) : Bool :=
  a.size == b.size && a.fold (init := true) fun acc x => acc && b.contains x

private def mapEq {κ α : Type} [BEq κ] [Hashable κ] [BEq α] (a b : Std.HashMap κ α) : Bool :=
  a.size == b.size &&
    a.fold (init := true) fun acc k va =>
      acc && b.get? k == some va

private def procsEq (a b : ProcsState) : Bool :=
  a.self == b.self && mapEq a.table b.table

private def hostBaseEq (a b : Fs.Model.HostMeta)
    (expectedDeadCwds : Std.HashSet Pid := a.deadCwds) : Bool :=
  a.umask == b.umask &&
    a.euid == b.euid &&
    a.egid == b.egid &&
    setEq a.groups b.groups &&
    a.protectedSymlinks == b.protectedSymlinks &&
    a.protectedRegular == b.protectedRegular &&
    a.protectedFifos == b.protectedFifos &&
    setEq a.mounts b.mounts &&
    setEq expectedDeadCwds b.deadCwds

private def mapAll {α : Type} (mp : Std.HashMap AbsPath α) (p : AbsPath → α → Bool) : Bool :=
  mp.fold (init := true) fun acc k v => acc && p k v

private def keysAll (w : World) (m : Fs.Model.HostMeta) (p : AbsPath → Bool) : Bool :=
  mapAll w.fs.nodes (fun k _ => p k) && mapAll m.others (fun k _ => p k)

private def stateValid (s : State) : Bool :=
  s.world.isValid && s.host.isValid s.world &&
    mapAll s.poolArtifacts fun k kind => entryKindAt s.world s.host k == some kind

private def stateEq (a b : State) : Bool :=
  mapEq a.world.fs.nodes b.world.fs.nodes &&
    procsEq a.world.procs b.world.procs &&
    hostBaseEq a.host b.host &&
    mapEq a.host.owners b.host.owners &&
    mapEq a.host.others b.host.others &&
    setEq a.held b.held &&
    mapEq a.poolArtifacts b.poolArtifacts

private def isStrictDesc (root p : AbsPath) : Bool :=
  root.segments.length < p.segments.length && root.segments.isPrefixOf p.segments

/-- Projects `prev` pool-owned artifacts from `(wBefore, mBefore)` to `(wAfter, mAfter)` for strict
descendants of `poolRoot?` outside `created`. -/
def nextArtifacts (poolRoot? : Option AbsPath) (created : List AbsPath)
    (prev : Std.HashMap AbsPath EntryKind) (wBefore : World) (mBefore : Fs.Model.HostMeta)
    (wAfter : World) (mAfter : Fs.Model.HostMeta) : Std.HashMap AbsPath EntryKind :=
  match poolRoot? with
  | none => prev
  | some root =>
    let inScope (k : AbsPath) : Bool := isStrictDesc root k && !created.contains k
    let kept := prev.fold (init := {}) fun acc k kind =>
      if inScope k then
        match entryKindAt wAfter mAfter k with
        | some kind' => acc.insert k kind'
        | none => acc
      else
        acc.insert k kind
    let addNew (acc : Std.HashMap AbsPath EntryKind) (k : AbsPath) (kind : EntryKind) :=
      if inScope k && !Fs.Model.existsAt wBefore mBefore k then acc.insert k kind else acc
    let withNodes := wAfter.fs.nodes.fold (init := kept) fun acc k v =>
      let kind := match v with
        | .file _ _ => .file
        | .dir _ => .dir
        | .symlink _ => .symlink
      addNew acc k kind
    mAfter.others.fold (init := withNodes) fun acc k _ => addNew acc k .other

private def inGroup (m : Fs.Model.HostMeta) (gid : UInt32) : Bool :=
  gid == m.egid || m.groups.contains gid

private def createdOwnerOk (mAfter : Fs.Model.HostMeta) (par : AbsPath) (ancGid : UInt32)
    (k : AbsPath) : Bool :=
  match mAfter.owners.get? k with
  | none => false
  | some (uid, gid) =>
    Fs.Model.isPrivileged mAfter ||
      (uid == mAfter.euid &&
        (inGroup mAfter gid || gid == (Fs.Model.ownerOf mAfter par).2 || gid == ancGid))

private def ownerChangeOk (mBefore mAfter : Fs.Model.HostMeta) (k : AbsPath) : Bool :=
  match mBefore.owners.get? k, mAfter.owners.get? k with
  | some (u0, g0), some (u1, g1) =>
    (u0, g0) == (u1, g1) ||
      Fs.Model.isPrivileged mBefore ||
      (u0 == mBefore.euid && u1 == mBefore.euid && inGroup mBefore g1)
  | _, _ => false

private def sameEntryAt (a b : State) (k : AbsPath) : Bool :=
  a.world.fs.nodes.get? k == b.world.fs.nodes.get? k &&
    a.host.others.get? k == b.host.others.get? k &&
    a.host.owners.get? k == b.host.owners.get? k

private def pathSearchableFrom (w : World) (m : Fs.Model.HostMeta) (root p : AbsPath) : Bool :=
  go root.segments (p.segments.drop root.segments.length)
where
  go (cur : List ByteArray) : List ByteArray → Bool
    | [] | [_] => true
    | seg :: rest =>
      let nextSegs := cur ++ [seg]
      let next : AbsPath := ⟨nextSegs⟩
      match w.fs.nodes.get? next with
      | some (.dir mode) => !Fs.Model.permDenied m next mode 1 && go nextSegs rest
      | _ => false

private def parentRemovable (root : AbsPath) (w : World) (m : Fs.Model.HostMeta)
    (k : AbsPath) : Bool :=
  isStrictDesc root k &&
    match k.parent? with
    | none => false
    | some par =>
      match w.fs.nodes.get? par with
      | some (.dir parMode) =>
        !Fs.Model.permDenied m par parMode 3 &&
          !m.mounts.contains k &&
          (Fs.Model.isPrivileged m ||
            (parMode &&& 0o1000) == 0 ||
            Fs.Model.isOwned m par ||
            Fs.Model.isOwned m k)
      | _ => false

private def dirEmptyable (root : AbsPath) (s : State) (dir : AbsPath) : Bool :=
  keysAll s.world s.host fun c =>
    !isStrictDesc dir c || (s.poolArtifacts.contains c && parentRemovable root s.world s.host c)

private def validNewPoolEntry (root : AbsPath) (created : List AbsPath) (wSim : World)
    (mSim : Fs.Model.HostMeta) (before after : State) (k : AbsPath) : Bool :=
  isStrictDesc root k &&
    match k.parent?, wSim.fs.nodes.get? root with
    | some par, some (.dir rootMode) =>
      !Fs.Model.permDenied mSim root rootMode 1 &&
        let rec goInter (cur : List ByteArray) : List ByteArray → Bool
          | [] | [_] => true
          | seg :: more =>
            let nextSegs := cur ++ [seg]
            let mid : AbsPath := ⟨nextSegs⟩
            let midOk :=
              !Fs.Model.existsAt before.world before.host mid ||
                (before.poolArtifacts.get? mid).any (· != .dir)
            midOk && (after.world.fs.nodes.get? mid matches some (.dir _)) &&
              goInter nextSegs more
        let rec checkAnc (ancSegs : List ByteArray) : List ByteArray → Bool
          | [] => false
          | last :: rest =>
            let anc : AbsPath := ⟨ancSegs⟩
            let segs := last :: rest
            let hereOk :=
              (Fs.Model.existsAt before.world before.host anc || created.contains anc) &&
                (after.world.fs.nodes.get? anc matches some (.dir _)) &&
                (match wSim.fs.nodes.get? anc with
                  | some (.dir ancMode) => !Fs.Model.permDenied mSim anc ancMode 3
                  | _ => false) &&
                pathSearchableFrom wSim mSim root anc &&
                goInter ancSegs segs &&
                segs.all (·.size <= 255) &&
                createdOwnerOk after.host par (Fs.Model.ownerOf mSim anc).2 k
            hereOk ||
              match rest with
              | [] => false
              | _ => checkAnc (ancSegs ++ [last]) rest
        checkAnc root.segments (k.segments.drop root.segments.length)
    | _, _ => false

private def validReleaseReplace (beforeRel after : State) (k : AbsPath) : Bool :=
  match k.parent?, k.segments.getLast? with
  | some par, some base =>
    base.size <= 255 && createdOwnerOk after.host par (Fs.Model.ownerOf beforeRel.host par).2 k
  | _, _ => false

private def artifactTransitionOk (root : AbsPath) (validCreate : AbsPath → Bool)
    (before after : State) (k : AbsPath) (kBefore : EntryKind) : Bool :=
  sameEntryAt before after k ||
    let replaceOk :=
      parentRemovable root before.world before.host k &&
        (kBefore != .dir || dirEmptyable root before k) &&
        validCreate k
    match entryKindAt after.world after.host k with
    | none => parentRemovable root before.world before.host k
    | some kAfter =>
      if kAfter == kBefore then
        let contentOk := match kBefore with
          | .symlink => before.world.fs.nodes.get? k == after.world.fs.nodes.get? k
          | _ => true
        (contentOk && ownerChangeOk before.host after.host k) || replaceOk
      else
        replaceOk

private def expectedDeadCwds (before after : State) : Std.HashSet Pid :=
  before.world.procs.table.fold (init := before.host.deadCwds) fun dc pid p =>
    if (before.world.fs.nodes.get? p.cwd matches some (.dir _)) &&
        (!(after.world.fs.nodes.get? p.cwd matches some (.dir _)) ||
          !ownerChangeOk before.host after.host p.cwd) then
      dc.insert pid
    else dc

private def framedWorld (poolRoot? : Option AbsPath) (created : List AbsPath)
    (wSim : World) (mSim : Fs.Model.HostMeta) (allowNew : Bool)
    (validCreate : AbsPath → Bool) (before after : State) : Bool :=
  let inScope (k : AbsPath) : Bool :=
    poolRoot?.any fun root => isStrictDesc root k && !created.contains k
  let beforeOk (k : AbsPath) : Bool :=
    match poolRoot? with
    | some root =>
      if isStrictDesc root k && !created.contains k then
        match before.poolArtifacts.get? k with
        | some kBefore => artifactTransitionOk root validCreate before after k kBefore
        | none => sameEntryAt before after k
      else sameEntryAt before after k
    | none => sameEntryAt before after k
  let afterOk (k : AbsPath) : Bool :=
    Fs.Model.existsAt before.world before.host k ||
      (created.contains k &&
        after.world.fs.nodes.get? k == wSim.fs.nodes.get? k &&
        after.host.others.get? k == mSim.others.get? k &&
        after.host.owners.get? k == mSim.owners.get? k) ||
      (allowNew && inScope k && validCreate k)
  procsEq before.world.procs after.world.procs &&
    hostBaseEq before.host after.host (expectedDeadCwds before after) &&
    keysAll before.world before.host beforeOk &&
    keysAll after.world after.host afterOk &&
    mapEq after.poolArtifacts
      (nextArtifacts poolRoot? created before.poolArtifacts before.world before.host
        after.world after.host)

private def fsFramed (poolRoot? : Option AbsPath) (created : List AbsPath)
    (wSim : World) (mSim : Fs.Model.HostMeta) (before after : State) : Bool :=
  let validCreate (k : AbsPath) : Bool :=
    poolRoot?.any fun root => validNewPoolEntry root created wSim mSim before after k
  framedWorld poolRoot? created wSim mSim true validCreate before after

private def acquireWorldFramed (resolvedDir : AbsPath) (created : List AbsPath)
    (wSim : World) (mSim : Fs.Model.HostMeta) (before after : State) : Bool :=
  fsFramed (some resolvedDir) created wSim mSim before after &&
    (after.world.fs.nodes.get? resolvedDir matches some (.dir _)) &&
    created.all fun k => after.world.fs.nodes.get? k matches some (.dir _)

private def releaseWorldFramed (resolvedDir : AbsPath) (beforeRel after : State) : Bool :=
  framedWorld (some resolvedDir) [] beforeRel.world beforeRel.host false
    (validReleaseReplace beforeRel after) beforeRel after

private def actionArtifactsOk (pre tracePost : State) : Bool :=
  mapAll pre.poolArtifacts (fun k kind =>
    match tracePost.poolArtifacts.get? k with
    | some kind' => kind' == kind
    | none => true) &&
    mapAll tracePost.poolArtifacts fun k _ =>
      pre.poolArtifacts.contains k || !sameEntryAt pre tracePost k

private inductive PoolPrep where
  | ready (resolved : AbsPath) (dirMode : UInt32) (wAfter : World) (mAfter : Fs.Model.HostMeta)
      (created : List AbsPath) (may : List SlotPoolError)
  | failed (must may : List SlotPoolError) (wAfter : World) (mAfter : Fs.Model.HostMeta)
      (created : List AbsPath)

private def classifyResolved (w : World) (m : Fs.Model.HostMeta) (dir : AbsPath)
    (created : List AbsPath) (may : List SlotPoolError) : PoolPrep :=
  match w.fs.nodes.get? dir with
  | some (.dir mode) => .ready dir mode w m created may
  | some (.symlink _) => .failed [.symlinkLoop] may w m created
  | _ => .failed [if Fs.Model.existsAt w m dir then .notDir else .notFound] may w m created

private def simMkdirP (poolPath : AbsPath) (w0 : World) (m0 : Fs.Model.HostMeta)
    (may0 : List SlotPoolError) : PoolPrep :=
  go [] poolPath.segments w0 m0 [] may0
where
  go (parSegs rest : List ByteArray) (w : World) (m : Fs.Model.HostMeta)
      (created : List AbsPath) (may : List SlotPoolError) : PoolPrep :=
    match rest with
    | [] =>
      match Fs.Model.resolvePath w m poolPath .followFinal with
      | .found dir _ mp => classifyResolved w m dir created (mergeErrs may (mayProtErrs mp))
      | .missing _ _ _ mp => .failed [.notFound] (mergeErrs may (mayProtErrs mp)) w m created
      | .err errs _ mp => .failed (mapFsErrs errs) (mergeErrs may (mayProtErrs mp)) w m created
    | seg :: tail =>
      let curSegs := parSegs ++ [seg]
      match Fs.Model.resolveParent w m parSegs seg with
      | .err errs mp => .failed (mapFsErrs errs) (mergeErrs may (mayProtErrs mp)) w m created
      | .ok par parMode name mp =>
        let may' := mergeErrs may (mayProtErrs mp)
        let child : AbsPath := ⟨par.segments ++ [name]⟩
        if Fs.Model.existsAt w m child then
          go curSegs tail w m created may'
        else
          match Fs.Model.step w m (.mkdir (Fs.Model.renderAbsPath ⟨curSegs⟩)) .unit with
          | some (w', m') => go curSegs tail w' m' (created ++ [child]) may'
          | none =>
            let err :=
              if Fs.Model.permDenied m par parMode 2 then .permissionDenied else .invalidInput
            .failed [err] may' w m created

private def preparePool (w : World) (m : Fs.Model.HostMeta) (poolPath : AbsPath) : PoolPrep :=
  match Fs.Model.resolvePath w m poolPath .followFinal with
  | .found dir _ mp => classifyResolved w m dir [] (mayProtErrs mp)
  | .missing _ _ _ mp => simMkdirP poolPath w m (mayProtErrs mp)
  | .err errs _ mp =>
    let may := mayProtErrs mp
    if errs.contains .notFound then simMkdirP poolPath w m may
    else .failed (mapFsErrs errs) may w m []

/-- Returns the `(resolvedPoolDir?, createdDirs)` scope used by `nextArtifacts` for `cfg`. -/
def poolArtifactScope (cfg : PoolConfig) (w : World) (m : Fs.Model.HostMeta) :
    Option AbsPath × List AbsPath :=
  if mustRejectConfig cfg then (none, [])
  else match Fs.Model.parseCanonical? cfg.poolDir with
    | none => (none, [])
    | some poolPath =>
      match preparePool w m poolPath with
      | .ready resolvedDir _ _ _ created _ => (some resolvedDir, created)
      | .failed .. => (none, [])

private def stickyRegDenied (m : Fs.Model.HostMeta) (dir : AbsPath) (dirMode : UInt32)
    (entry : AbsPath) : Bool :=
  let uid := (Fs.Model.ownerOf m entry).1
  (dirMode &&& 0o1000) != 0 &&
    uid != m.euid &&
    uid != (Fs.Model.ownerOf m dir).1 &&
    m.protectedRegular > 0 &&
    ((dirMode &&& 0o002) != 0 || (m.protectedRegular >= 2 && (dirMode &&& 0o020) != 0))

private def slotErrors (env : Env) (w : World) (m : Fs.Model.HostMeta) (dir : AbsPath)
    (dirMode : UInt32) (baseMay : List SlotPoolError) :
    List SlotPoolError × List SlotPoolError :=
  let withLockErr (xs : List SlotPoolError) : List SlotPoolError :=
    if !env.lockingSupported then pushErr xs .unsupported else xs
  if Fs.Model.permDenied m dir dirMode 1 then
    (withLockErr [.permissionDenied], baseMay)
  else
    let (hasUsableLockTarget, hasUnwritableReg, hasNonReg0) :=
      w.fs.nodes.fold (init := (false, false, false)) fun (ut, uw, nr) k v =>
        let isDirect := k.parent? == some dir
        if isStrictDesc dir k && pathSearchableFrom w m dir k then
          match v with
          | .file _ fMode =>
            let usable := !Fs.Model.permDenied m k fMode 4 || !Fs.Model.permDenied m k fMode 2
            let sticky := match k.parent? with
              | some par =>
                match w.fs.nodes.get? par with
                | some (.dir parMode) => stickyRegDenied m par parMode k
                | _ => false
              | none => false
            let unwritable := Fs.Model.permDenied m k fMode 6 || sticky
            (ut || usable, uw || unwritable, nr)
          | .dir subMode =>
            let usable :=
              !Fs.Model.permDenied m k subMode 3 || !Fs.Model.permDenied m k subMode 4
            (ut || usable, uw || Fs.Model.permDenied m k subMode 3, nr || isDirect)
          | .symlink _ => (ut, uw, nr || isDirect)
        else (ut, uw, nr)
    let hasNonReg := m.others.fold (init := hasNonReg0) fun nr k _ =>
      nr || k.parent? == some dir
    let noDirWrite := Fs.Model.permDenied m dir dirMode 2
    let must0 :=
      if noDirWrite && !hasUsableLockTarget then
        if hasNonReg then [.permissionDenied, .invalidInput] else [.permissionDenied]
      else []
    let must := withLockErr must0
    let may0 :=
      if noDirWrite && hasUsableLockTarget then pushErr baseMay .permissionDenied else baseMay
    let may1 := if hasUnwritableReg then pushErr may0 .permissionDenied else may0
    let may2 := if hasNonReg then pushErr may1 .invalidInput else may1
    (must, may2)

private def heldForPool (held : Std.HashSet (ByteArray × Nat)) (poolKey : ByteArray) :
    Std.HashSet Nat :=
  held.fold (init := {}) fun acc (dir, idx) => if dir == poolKey then acc.insert idx else acc

private def disjoint (a b : Std.HashSet Nat) : Bool :=
  a.fold (init := true) fun acc x => acc && !b.contains x

private def initialPoolKey (w : World) (m : Fs.Model.HostMeta) (raw : ByteArray) : ByteArray :=
  match Fs.Model.parseCanonical? raw with
  | none => raw
  | some ap =>
    match Fs.Model.resolvePath w m ap .followFinal with
    | .found dir _ _ => Fs.Model.renderAbsPath dir
    | _ => raw

private def exceptOptEq {α ε : Type} [BEq α] [BEq ε] : Option (Except ε α) → Except ε α → Bool
  | some (.ok a), .ok b => a == b
  | some (.error a), .error b => a == b
  | _, _ => false

private def minTimeoutNs (ms : Nat) : Nat :=
  min ms (UInt64.size - 1) * 1_000_000

private def exactTimeoutNs (ms : Nat) : Nat :=
  ms * 1_000_000

private def withinWork (elapsedNs timeoutSlackNs : Nat) (maxWorkNs : Option Nat) : Bool :=
  maxWorkNs.all (elapsedNs <= · + timeoutSlackNs)

private def noSlotTimingOk (policy : WaitPolicy) (pollMs acquireElapsedNs timeoutSlackNs : Nat)
    (maxWorkNs freeAtNs : Option Nat) : Bool :=
  match policy with
  | .noWait => withinWork acquireElapsedNs timeoutSlackNs maxWorkNs
  | .waitUpTo ms =>
    let minNs := minTimeoutNs ms
    let maxNs := exactTimeoutNs ms
    let pollNs := pollMs * 1_000_000
    let mustHaveAcquired := match freeAtNs, maxWorkNs with
      | some t, some w => t + pollNs + w + timeoutSlackNs < minNs
      | _, _ => false
    !mustHaveAcquired &&
      minNs <= acquireElapsedNs &&
      maxWorkNs.all (acquireElapsedNs <= maxNs + · + timeoutSlackNs)
  | .waitForever => false

private def acquireTimingOk (possiblyFull : Bool) (policy : WaitPolicy)
    (pollMs acquireElapsedNs timeoutSlackNs : Nat) (maxWorkNs freeAtNs : Option Nat) : Bool :=
  if !possiblyFull then
    withinWork acquireElapsedNs timeoutSlackNs maxWorkNs
  else
    let pollNs := pollMs * 1_000_000
    let releaseOk := match freeAtNs with
      | some t => maxWorkNs.all (acquireElapsedNs <= t + pollNs + · + timeoutSlackNs)
      | none => true
    match policy with
    | .noWait => withinWork acquireElapsedNs timeoutSlackNs maxWorkNs
    | .waitUpTo ms =>
      releaseOk && maxWorkNs.all (acquireElapsedNs <= exactTimeoutNs ms + · + timeoutSlackNs)
    | .waitForever => releaseOk

/-- Logical behavioral transition for `LeanSwe.Io.SlotPool.withSlot`, independent of slot file
naming, scan order, and underlying lock mechanism.

Path syntax, symlink resolution, top-down missing directory creation preconditions, credentials, and
permission checks are derived directly from `State.world` and `State.host` via
`LeanSweProofs.Io.Fs.Model`. `State.held` tracks active in-process leases keyed by
`(resolvedPoolDir, slotIndex)` after resolving symbolic links on `cfg.poolDir`, so symlink aliases
targeting the same directory share one lease set and distinct directories do not collide; the
resolved pool's held set must be disjoint from `env.alwaysBusy`. Configurations satisfying
`mustRejectConfig` must return `.err .invalidInput`; configurations satisfying `mayRejectConfig`
(`totalSlots >= UInt64.size`) may either return `.err .invalidInput` or proceed against the
filesystem state. Rejected configurations leave `world`, `host`, `held`, and `poolArtifacts`
unchanged and satisfy `maxWorkNs + timeoutSlackNs`. `State.poolArtifacts` tracks ghost ownership of
pool-created entries by mapping each artifact path to its `EntryKind`, and every state checked by
`step` requires each tracked pair to match `entryKindAt`.

For accepted configurations, pool resolution follows symbolic links via `Fs.Model.resolvePath` and
simulates top-down creation of missing prefixes via `Fs.Model.step` `.mkdir` only on `.notFound`.
Slot-level checks inspect `resolvedDir` permissions and reachable descendants without assuming
internal lock file names. On a searchable, non-writable `resolvedDir`, any reachable regular file
granting read or write access (regardless of `fs.protected_regular`, which is evaluated against
each file's parent directory without a privilege exemption and kept in the optional error set
alongside missing read-write access) or any reachable subdirectory granting read access or both
write and search access allows acquisition or `.noSlot` instead of forcing failure. Any reachable
subdirectory lacking write or search access adds `.permissionDenied` to the optional error set.
Setting `env.lockingSupported = false` requires `.err .unsupported` (or an applicable slot-level
error, including when `resolvedDir` is not searchable), and a clean ready directory with
`env.lockingSupported = true` forbids every `.err` outcome. Every pre-existing non-artifact node,
special file, and owner remains unchanged everywhere across acquisition, error, and `.noSlot`
transitions, including strict descendants of `resolvedDir` and intermediate entries along
`cfg.poolDir`. Newly created directories in the simulated missing prefix chain stay outside
`poolArtifacts` and must match the mode and ownership produced by `Fs.Model.step` `.mkdir`. When
`resolvedDir` is searchable, acquisition, `.noSlot`, and ready error transitions may add new
`.file` (arbitrary bytes), `.dir`, `.symlink`, or `host.others` entries strictly beneath
`resolvedDir` below a pre-existing or simulated-created ancestor that is reachable, searchable, and
writable in the simulated post-`mkdir` state, with each intermediate path absent beforehand (or a
non-directory pool artifact replaced by a directory) and a directory afterward, each newly added
path segment at most 255 bytes, and creation ownership either privileged or having `uid = euid` and
`gid` equal to `egid`, a supplementary group, the immediate parent's post-transition `gid`, or that
ancestor's simulated `gid`. Tracked `poolArtifacts` strictly beneath `resolvedDir` outside the
simulated missing prefix chain may be kept unchanged, updated in place with the same `EntryKind`
(obeying POSIX `chown` owner-change rules, with symlink targets immutable unless replaced),
removed when the immediate parent in the pre-transition world is a searchable writable directory
satisfying mount and sticky-directory removal rules, or replaced when both that removal check (plus
emptiability for same-kind directory replacement) and creation constraints hold. Release adds no
entries outside `trace.post.poolArtifacts`, preserves all non-artifact entries (including caller
entries created by `action`), and permits the same keep, in-place update, removal, and replacement
transitions on tracked strict descendants of `resolvedDir`, validating replacement basename length
(`<= 255` bytes) and creation ownership against the immediate parent without requiring ancestors
above that parent to stay searchable. Both acquisition-side and release transitions update
`host.deadCwds` for every process whose pre-transition directory `cwd` stops being a directory or
changes owner outside in-place `chown` rules, and project `poolArtifacts` deterministically via
`nextArtifacts`. Across `action`, `trace.post` must remain valid, keep any retained
`pre.poolArtifacts` path at its prior `EntryKind`, and not add entries that were absent from
`pre.poolArtifacts` and unchanged in `nodes`, `others`, and `owners`.

`acquireElapsedNs` is the monotonic duration in nanoseconds spent inside `withSlot` prior to
entering `action` (for `.leased` and `.threw`) or prior to returning (for `.noSlot` and `.err`).
`env.maxWorkNs` fails closed at `some 0` by default. For `.waitUpTo ms`, the upper bound uses the
unbounded `ms * 1_000_000` nanoseconds while the `.noSlot` lower bound uses
`min ms (UInt64.size - 1) * 1_000_000` nanoseconds, enforcing the exact bound for every
`ms < UInt64.size` while admitting both `uint64_t`-saturating connectors and unbounded-`Nat`
implementations above that threshold. When `env.freeAtNs = some t`, at least one slot outside
`held ∪ alwaysBusy` must exist and remain continuously free from `t` onward, rejecting `.noSlot`
under `.waitUpTo ms` when `t + cfg.pollIntervalMs * 1_000_000 + w + timeoutSlackNs` lies strictly
below the lower timeout bound and bounding `.leased` and `.threw` wakeup duration under `.waitUpTo`
and `.waitForever` by `t + cfg.pollIntervalMs * 1_000_000 + w + timeoutSlackNs`. `.noSlot` is also
rejected under `.waitForever` and whenever the pigeonhole bound guarantees a free slot outside
`held ∪ alwaysBusy ∪ sometimesBusy`. On `.leased` or `.threw`, `action` executes exactly once with a
slot below `cfg.totalSlots` outside `held ∪ alwaysBusy`, enters and leaves `action` with exact lease
set `s.held.insert (resolvedPoolDir, slot)`, and returns the matching value or thrown error, while
`post` restores `s.held`. -/
def step {α ε : Type} [BEq α] [BEq ε] (env : Env) (s : State) (acquireElapsedNs : Nat)
    (cfg : PoolConfig) (policy : WaitPolicy) (trace : ActionTrace α ε) (out : Outcome α ε)
    (post : State) : Option State := do
  let initHeld := heldForPool s.held (initialPoolKey s.world s.host cfg.poolDir)
  guard (stateValid s && stateValid post && disjoint initHeld env.alwaysBusy)
  let workOk := withinWork acquireElapsedNs env.timeoutSlackNs env.maxWorkNs
  let cleanTrace :=
    trace.calls == 0 && trace.slot?.isNone && trace.pre?.isNone &&
      trace.result?.isNone && stateEq trace.post s
  if mustRejectConfig cfg then
    guard ((out matches .err .invalidInput) && cleanTrace && workOk && stateEq post s)
    return post
  if mayRejectConfig cfg && (out matches .err .invalidInput) then
    guard (cleanTrace && workOk && stateEq post s)
    return post
  let some poolPath := Fs.Model.parseCanonical? cfg.poolDir | none
  match preparePool s.world s.host poolPath with
  | .failed must may wSim mSim created =>
    match out with
    | .err actual =>
      guard ((must.contains actual || may.contains actual) && cleanTrace && workOk &&
        fsFramed none created wSim mSim s post && setEq post.held s.held)
      return post
    | _ => none
  | .ready resolvedDir dirMode wDir mDir created baseMay =>
    let resolvedKey := Fs.Model.renderAbsPath resolvedDir
    let poolHeld := heldForPool s.held resolvedKey
    let hasEventuallyFree := !allSlotsPossiblyBusy cfg.totalSlots poolHeld env.alwaysBusy {}
    guard (disjoint poolHeld env.alwaysBusy && (env.freeAtNs.isNone || hasEventuallyFree))
    let (must, may) := slotErrors env wDir mDir resolvedDir dirMode baseMay
    let acqFramed := acquireWorldFramed resolvedDir created wDir mDir s
    let possiblyFull :=
      allSlotsPossiblyBusy cfg.totalSlots poolHeld env.alwaysBusy env.sometimesBusy
    let checkAcquired (slot : Nat) (expected : Except ε α) : Option State := do
      let expectedHeld := s.held.insert (resolvedKey, slot)
      let some pre := trace.pre? | none
      guard (must.isEmpty && slot < cfg.totalSlots &&
        !poolHeld.contains slot && !env.alwaysBusy.contains slot)
      guard (acquireTimingOk possiblyFull policy cfg.pollIntervalMs acquireElapsedNs
        env.timeoutSlackNs env.maxWorkNs env.freeAtNs)
      guard (trace.calls == 1 && trace.slot? == some slot)
      guard (stateValid pre && stateValid trace.post && actionArtifactsOk pre trace.post)
      guard (acqFramed pre && setEq pre.held expectedHeld)
      guard (setEq trace.post.held expectedHeld && exceptOptEq trace.result? expected)
      guard (releaseWorldFramed resolvedDir trace.post post && setEq post.held s.held)
      return post
    match out with
    | .err actual =>
      guard ((must.contains actual || may.contains actual) && cleanTrace && workOk &&
        fsFramed (some resolvedDir) created wDir mDir s post &&
        setEq post.held s.held)
      return post
    | .noSlot =>
      guard (must.isEmpty && possiblyFull &&
        noSlotTimingOk policy cfg.pollIntervalMs acquireElapsedNs env.timeoutSlackNs
          env.maxWorkNs env.freeAtNs &&
        cleanTrace && acqFramed post && setEq post.held s.held)
      return post
    | .leased slot value => checkAcquired slot (.ok value)
    | .threw slot err => checkAcquired slot (.error err)

end LeanSweProofs.Io.SlotPool.Model
