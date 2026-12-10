import LeanSwe.Io.SlotPool.Types
import LeanSweProofs.Io.Fs.Model
import LeanSweProofs.World
import Std.Data.HashSet.Basic

namespace LeanSweProofs.Io.SlotPool.Model

open LeanSwe.Io.Fs LeanSwe.Io.SlotPool LeanSweProofs.World LeanSweProofs.Io

def validateAbsPath (p : ByteArray) : Bool :=
  Fs.Model.validateAbsPath p

structure State where
  world : World := {}
  host : Fs.Model.HostMeta := {}
  held : Std.HashSet (ByteArray × Nat) := {}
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

private def stateValid (s : State) : Bool :=
  s.world.isValid && s.host.isValid s.world

private def stateEq (a b : State) : Bool :=
  mapEq a.world.fs.nodes b.world.fs.nodes &&
    procsEq a.world.procs b.world.procs &&
    hostBaseEq a.host b.host &&
    mapEq a.host.owners b.host.owners &&
    mapEq a.host.others b.host.others &&
    setEq a.held b.held

private def isStrictDesc (root p : AbsPath) : Bool :=
  root.segments.length < p.segments.length && root.segments.isPrefixOf p.segments

private def expectedOwner (m : Fs.Model.HostMeta) (par : AbsPath) (parMode : UInt32) :
    UInt32 × UInt32 :=
  (m.euid, if (parMode &&& 0o2000) != 0 then (Fs.Model.ownerOf m par).2 else m.egid)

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

private def writableParent? (root : AbsPath) (w : World) (m : Fs.Model.HostMeta)
    (k : AbsPath) : Option (AbsPath × UInt32) := do
  guard (isStrictDesc root k)
  let some (.dir rootMode) := w.fs.nodes.get? root | none
  guard (!Fs.Model.permDenied m root rootMode 1 && pathSearchableFrom w m root k)
  let par ← k.parent?
  let some (.dir parMode) := w.fs.nodes.get? par | none
  guard (!Fs.Model.permDenied m par parMode 3)
  return (par, parMode)

private def validNewPoolNode (root : AbsPath) (w : World) (m : Fs.Model.HostMeta) (k : AbsPath)
    (v : Node) : Bool :=
  match writableParent? root w m k with
  | none => false
  | some (par, parMode) =>
    m.owners.get? k == some (expectedOwner m par parMode) &&
      match v with
      | .file data mode =>
        data.isEmpty && (mode &&& 0o7000) == 0 && (mode &&& m.umask) == 0
      | .dir mode =>
        (mode &&& 0o5000) == 0 &&
          (mode &&& 0o2000) == (parMode &&& 0o2000) &&
          (mode &&& m.umask) == 0
      | .symlink _ => false

private def fsFramed (poolRoot? : Option AbsPath) (created : List AbsPath)
    (wSim : World) (mSim : Fs.Model.HostMeta) (before after : State) : Bool :=
  let validPoolNew (k : AbsPath) : Bool :=
    poolRoot?.any fun root =>
      match after.world.fs.nodes.get? k with
      | some v => validNewPoolNode root after.world after.host k v
      | none => false
  procsEq before.world.procs after.world.procs &&
    hostBaseEq before.host after.host &&
    before.world.fs.nodes.fold (init := true) (fun acc k v =>
      acc && after.world.fs.nodes.get? k == some v) &&
    after.world.fs.nodes.fold (init := true) (fun acc k v =>
      acc && (before.world.fs.nodes.contains k ||
        (created.contains k && wSim.fs.nodes.get? k == some v) ||
        validPoolNew k)) &&
    mapEq before.host.others after.host.others &&
    before.host.owners.fold (init := true) (fun acc k v =>
      acc && after.host.owners.get? k == some v) &&
    after.host.owners.fold (init := true) fun acc k v =>
      acc && (before.host.owners.contains k ||
        (created.contains k && mSim.owners.get? k == some v) ||
        validPoolNew k)

private def resolvesToDir (s : State) (poolPath resolvedDir : AbsPath) : Bool :=
  match Fs.Model.resolvePath s.world s.host poolPath .followFinal with
  | .found dir _ _ => dir == resolvedDir
  | _ => false

private def acquireWorldFramed (poolPath resolvedDir : AbsPath) (created : List AbsPath)
    (wSim : World) (mSim : Fs.Model.HostMeta) (before after : State) : Bool :=
  fsFramed (some resolvedDir) created wSim mSim before after &&
    resolvesToDir after poolPath resolvedDir &&
    (after.world.fs.nodes.get? resolvedDir matches some (.dir _)) &&
    created.all fun k => after.world.fs.nodes.get? k matches some (.dir _)

private def releaseRemovable (root : AbsPath) (beforeAcq preAcq beforeRel : State)
    (k : AbsPath) : Bool :=
  !beforeAcq.world.fs.nodes.contains k &&
    preAcq.world.fs.nodes.contains k &&
    preAcq.world.fs.nodes.get? k == beforeRel.world.fs.nodes.get? k &&
    preAcq.host.owners.get? k == beforeRel.host.owners.get? k &&
    match writableParent? root beforeRel.world beforeRel.host k with
    | none => false
    | some (par, parMode) =>
      !beforeRel.host.mounts.contains k &&
        (Fs.Model.isPrivileged beforeRel.host ||
          (parMode &&& 0o1000) == 0 ||
          Fs.Model.isOwned beforeRel.host par ||
          Fs.Model.isOwned beforeRel.host k)

private def releaseWorldFramed (poolPath resolvedDir : AbsPath)
    (beforeAcq preAcq beforeRel after : State) : Bool :=
  let removable (k : AbsPath) : Bool :=
    releaseRemovable resolvedDir beforeAcq preAcq beforeRel k
  let expectedDeadCwds := beforeRel.world.procs.table.fold (init := beforeRel.host.deadCwds)
    fun dc pid p =>
      if (beforeRel.world.fs.nodes.get? p.cwd matches some (.dir _)) &&
          !after.world.fs.nodes.contains p.cwd then
        dc.insert pid
      else dc
  procsEq beforeRel.world.procs after.world.procs &&
    hostBaseEq beforeRel.host after.host expectedDeadCwds &&
    beforeRel.world.fs.nodes.fold (init := true) (fun acc k v =>
      acc && match after.world.fs.nodes.get? k with
        | some va => va == v
        | none => removable k) &&
    after.world.fs.nodes.fold (init := true) (fun acc k v =>
      acc && beforeRel.world.fs.nodes.get? k == some v) &&
    mapEq beforeRel.host.others after.host.others &&
    beforeRel.host.owners.fold (init := true) (fun acc k v =>
      acc && match after.host.owners.get? k with
        | some va => va == v
        | none => removable k) &&
    after.host.owners.fold (init := true) (fun acc k v =>
      acc && beforeRel.host.owners.get? k == some v) &&
    (!resolvesToDir beforeRel poolPath resolvedDir ||
      resolvesToDir after poolPath resolvedDir)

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
            (ut || !Fs.Model.permDenied m k subMode 3, uw, nr || isDirect)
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
filesystem state. Rejected configurations leave `world`, `host`, and `held` unchanged and satisfy
`maxWorkNs + timeoutSlackNs`.

For accepted configurations, pool resolution follows symbolic links via `Fs.Model.resolvePath` and
simulates top-down creation of missing prefixes via `Fs.Model.step` `.mkdir` only on `.notFound`.
Slot-level checks inspect `resolvedDir` permissions and reachable descendants without assuming
internal lock file names. On a searchable, non-writable `resolvedDir`, any reachable regular file
granting read or write access (regardless of `fs.protected_regular`, which is evaluated against
each file's parent directory without a privilege exemption and kept in the optional error set
alongside missing read-write access) or any reachable searchable writable subdirectory allows
acquisition or `.noSlot` instead of forcing failure. Setting `env.lockingSupported = false`
requires `.err .unsupported` (or an applicable slot-level error, including when `resolvedDir` is
not searchable), and a clean ready directory with `env.lockingSupported = true` forbids every
`.err` outcome. Every pre-existing node, special file, and owner remains unchanged across
acquisition, error, and `.noSlot` transitions, including strict descendants of `resolvedDir` and
every intermediate entry along `cfg.poolDir`. Newly created directories in the simulated missing
prefix chain must match the mode and ownership produced by `Fs.Model.step` `.mkdir`. When
`resolvedDir` is searchable, acquisition, `.noSlot`, and error transitions may also add only new
empty regular files or directories beneath `resolvedDir` inside reachable searchable writable
parents with matching creation ownership, `umask`-cleared permissions, and directory setgid
inheritance. Release leaves other nodes, special files, and owners unchanged, adds no entries, may
remove only strict descendants of `resolvedDir` created during acquisition that stayed unchanged
across `action` in reachable removable parents, records in `host.deadCwds` every process whose
directory `cwd` release removes, and preserves `cfg.poolDir` resolution when it resolved to
`resolvedDir` after `action`.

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
    let acqFramed := acquireWorldFramed poolPath resolvedDir created wDir mDir s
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
      guard (stateValid pre && stateValid trace.post)
      guard (acqFramed pre && setEq pre.held expectedHeld)
      guard (setEq trace.post.held expectedHeld && exceptOptEq trace.result? expected)
      guard (releaseWorldFramed poolPath resolvedDir s pre trace.post post && setEq post.held s.held)
      return post
    match out with
    | .err actual =>
      guard ((must.contains actual || may.contains actual) && cleanTrace && workOk &&
        fsFramed (some resolvedDir) created wDir mDir s post &&
        (!resolvesToDir s poolPath resolvedDir || resolvesToDir post poolPath resolvedDir) &&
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
