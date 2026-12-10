import LeanSwe.Io.SlotPool.Types
import LeanSweProofs.Io.Fs.Model
import LeanSweProofs.World
import Std.Data.HashSet.Basic

namespace LeanSweProofs.Io.SlotPool.Model

open LeanSwe.Io.SlotPool LeanSweProofs.World LeanSweProofs.Io

def validateAbsPath (p : ByteArray) : Bool :=
  Fs.Model.validateAbsPath p

inductive PoolStatus where
  | ready
  | err (allowed : List SlotPoolError)
  deriving BEq, DecidableEq, Repr, Inhabited

structure State where
  world : World := {}
  held : Std.HashSet (ByteArray × Nat) := {}
  deriving Inhabited

structure ActionTrace (α ε : Type) where
  calls : Nat
  slot? : Option Nat
  pre? : Option State
  post : State
  result? : Option (Except ε α)

structure Env where
  status : PoolStatus := .ready
  alwaysBusy : Std.HashSet Nat := {}
  sometimesBusy : Std.HashSet Nat := {}
  resolvedPoolDir? : Option ByteArray := none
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

private def setEq {κ : Type} [BEq κ] [Hashable κ] (a b : Std.HashSet κ) : Bool :=
  a.size == b.size && a.fold (init := true) fun acc x => acc && b.contains x

private def mapEq {κ α : Type} [BEq κ] [Hashable κ] [BEq α] (a b : Std.HashMap κ α) : Bool :=
  a.size == b.size &&
    a.fold (init := true) fun acc k va =>
      acc && b.get? k == some va

private def procsEq (a b : ProcsState) : Bool :=
  a.self == b.self && mapEq a.table b.table

private def worldEq (a b : World) : Bool :=
  mapEq a.fs.nodes b.fs.nodes && procsEq a.procs b.procs

private def stateEq (a b : State) : Bool :=
  worldEq a.world b.world && setEq a.held b.held

private def isInSubtree (root p : AbsPath) : Bool :=
  root.segments.isPrefixOf p.segments

private def isProperPrefix (a b : AbsPath) : Bool :=
  a.segments.length < b.segments.length && a.segments.isPrefixOf b.segments

private def fsOutsidePoolEq (pool : AbsPath) (resolved? : Option AbsPath)
    (before after : FsState) : Bool :=
  let inPool (k : AbsPath) : Bool := isInSubtree pool k || resolved?.any (isInSubtree · k)
  let newAncestor (k : AbsPath) : Bool :=
    !before.nodes.contains k && (isProperPrefix k pool || resolved?.any (isProperPrefix k ·))
  before.nodes.fold (init := true) (fun acc k v =>
    acc && (inPool k || after.nodes.get? k == some v)) &&
  after.nodes.fold (init := true) fun acc k v =>
    acc && (inPool k || (if newAncestor k then v matches .dir _ else before.nodes.get? k == some v))

private def worldFramed (pool : AbsPath) (resolved? : Option AbsPath) (before after : World) :
    Bool :=
  procsEq before.procs after.procs && fsOutsidePoolEq pool resolved? before.fs after.fs

private def heldForPool (held : Std.HashSet (ByteArray × Nat)) (poolDir : ByteArray) :
    Std.HashSet Nat :=
  held.fold (init := {}) fun acc (dir, idx) => if dir == poolDir then acc.insert idx else acc

private def disjoint (a b : Std.HashSet Nat) : Bool :=
  a.fold (init := true) fun acc x => acc && !b.contains x

private def exceptOptEq {α ε : Type} [BEq α] [BEq ε] : Option (Except ε α) → Except ε α → Bool
  | some (.ok a), .ok b => a == b
  | some (.error a), .error b => a == b
  | _, _ => false

private def modeledTimeoutNs (ms : Nat) : Nat :=
  min ms (UInt64.size - 1) * 1_000_000

private def withinWork (elapsedNs timeoutSlackNs : Nat) (maxWorkNs : Option Nat) : Bool :=
  maxWorkNs.all (elapsedNs <= · + timeoutSlackNs)

private def noSlotTimingOk (policy : WaitPolicy) (acquireElapsedNs timeoutSlackNs : Nat)
    (maxWorkNs : Option Nat) : Bool :=
  match policy with
  | .noWait => withinWork acquireElapsedNs timeoutSlackNs maxWorkNs
  | .waitUpTo ms =>
    let baseNs := modeledTimeoutNs ms
    baseNs <= acquireElapsedNs &&
      maxWorkNs.all (acquireElapsedNs <= baseNs + · + timeoutSlackNs)
  | .waitForever => false

private def acquireTimingOk (possiblyFull : Bool) (policy : WaitPolicy)
    (acquireElapsedNs timeoutSlackNs : Nat) (maxWorkNs : Option Nat) : Bool :=
  if !possiblyFull then
    withinWork acquireElapsedNs timeoutSlackNs maxWorkNs
  else match policy with
  | .noWait => withinWork acquireElapsedNs timeoutSlackNs maxWorkNs
  | .waitUpTo ms => maxWorkNs.all (acquireElapsedNs <= modeledTimeoutNs ms + · + timeoutSlackNs)
  | .waitForever => true

/-- Logical behavioral transition for `LeanSwe.Io.SlotPool.withSlot`, independent of slot file
naming, scan order, and underlying lock mechanism.

`State.held` tracks active in-process leases keyed by `(poolDir, slotIndex)` so nested leases in
distinct pool directories do not collide; the subset for `cfg.poolDir` must be disjoint from
`env.alwaysBusy`. Path syntax reuses `LeanSweProofs.Io.Fs.Model.validateAbsPath`. Configurations
satisfying `mustRejectConfig` must return `.err .invalidInput`; configurations satisfying
`mayRejectConfig` (`totalSlots >= UInt64.size`) may either return `.err .invalidInput` or proceed
normally against `env.status`. Rejected configurations leave both `World` and `held` unchanged and
satisfy `maxWorkNs + timeoutSlackNs`.

For accepted configurations, filesystem entries strictly outside `cfg.poolDir` (and outside
`env.resolvedPoolDir?` when supplied for a symlinked pool path) remain unchanged across acquisition,
error, `.noSlot`, and release transitions, except that missing proper-prefix ancestor directories of
the pool path may be created as directories, and process state is preserved; internal entries under
the pool directory stay abstract. `PoolStatus.err allowed` accepts any error listed in `allowed`
within `maxWorkNs + timeoutSlackNs`.

`acquireElapsedNs` is the monotonic duration in nanoseconds spent inside `withSlot` prior to
entering `action` (for `.leased` and `.threw`) or prior to returning (for `.noSlot` and `.err`).
`env.maxWorkNs` fails closed at `some 0` by default, and `.waitUpTo ms` saturates `ms` to
`UInt64.size - 1` milliseconds (subject to Linux `ktime_t` saturation below `2^63` nanoseconds when
sleeping toward distant absolute deadlines). `.noSlot` is rejected under `.waitForever` and whenever
the pigeonhole bound guarantees at least one free slot outside `held ∪ alwaysBusy ∪ sometimesBusy`.
When a slot is guaranteed free, `.leased` and `.threw` are bounded by `maxWorkNs + timeoutSlackNs`
even for `.waitUpTo` and `.waitForever`. On `.leased` or `.threw`, `action` executes exactly once
with a slot below `cfg.totalSlots` outside `held ∪ alwaysBusy`, enters and leaves `action` with
exact lease set `s.held.insert (cfg.poolDir, slot)`, and returns the matching value or thrown error,
while the observed post-exit state `post` must restore `s.held`. -/
def step {α ε : Type} [BEq α] [BEq ε] (env : Env) (s : State) (acquireElapsedNs : Nat)
    (cfg : PoolConfig) (policy : WaitPolicy) (trace : ActionTrace α ε) (out : Outcome α ε)
    (post : State) : Option State := do
  let poolHeld := heldForPool s.held cfg.poolDir
  guard (s.world.isValid && post.world.isValid && disjoint poolHeld env.alwaysBusy)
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
  let resolved? ← match env.resolvedPoolDir? with
    | none => some none
    | some raw => (Fs.Model.parseCanonical? raw).map some
  let framed := worldFramed poolPath resolved?
  let possiblyFull := allSlotsPossiblyBusy cfg.totalSlots poolHeld env.alwaysBusy env.sometimesBusy
  let checkAcquired (slot : Nat) (expected : Except ε α) : Option State := do
    let expectedHeld := s.held.insert (cfg.poolDir, slot)
    let some pre := trace.pre? | none
    guard (slot < cfg.totalSlots && !poolHeld.contains slot && !env.alwaysBusy.contains slot)
    guard (acquireTimingOk possiblyFull policy acquireElapsedNs env.timeoutSlackNs env.maxWorkNs)
    guard (trace.calls == 1 && trace.slot? == some slot)
    guard (pre.world.isValid && trace.post.world.isValid)
    guard (framed s.world pre.world && setEq pre.held expectedHeld)
    guard (setEq trace.post.held expectedHeld && exceptOptEq trace.result? expected)
    guard (framed trace.post.world post.world && setEq post.held s.held)
    return post
  match env.status with
  | .err allowed =>
    match out with
    | .err actual =>
      guard (allowed.contains actual && cleanTrace && workOk &&
        framed s.world post.world && setEq post.held s.held)
      return post
    | _ => none
  | .ready =>
    match out with
    | .noSlot =>
      guard (possiblyFull &&
        noSlotTimingOk policy acquireElapsedNs env.timeoutSlackNs env.maxWorkNs &&
        cleanTrace && framed s.world post.world && setEq post.held s.held)
      return post
    | .leased slot value => checkAcquired slot (.ok value)
    | .threw slot err => checkAcquired slot (.error err)
    | .err _ => none

end LeanSweProofs.Io.SlotPool.Model
