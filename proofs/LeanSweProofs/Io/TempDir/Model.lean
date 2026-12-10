import LeanSwe.Io.Fs.Types
import LeanSweProofs.Io.EnvVars.Model
import LeanSweProofs.Io.Fs.Model
import LeanSweProofs.World

/-!
Logical behavioral model for `LeanSwe.Io.TempDir`.

`stepCreate` leaves suffix encoding, exact suffix width (at least `12` bytes), and retry limit
unconstrained while requiring canonical prefixes up to `223` bytes to be accepted whenever joining
`root`, the prefix, and `32` bytes of suffix fits strictly under `4096` bytes, rejecting prefixes
that leave fewer than `12` bytes of suffix room, requiring generated suffixes to be at least `12`
bytes long, and tracking previously emitted suffixes in `usedSuffixes` so generated suffixes never
repeat. Spontaneous collision exhaustion (`.err .alreadyExists`) on finite directories is excluded
from the model under the repository's `12`-byte entropy uniqueness assumption, matching
`LeanSweProofs.Io.Random.Model.uniqueThreshold`.

`stepRemove` resolves the parent directory of the canonical non-root target once, modeling
descriptor-relative traversal with no `4096`-byte bound on descendants below the resolved target.
Empty directories require only parent deletion permission rather than directory read permission,
symbolic links at the target or any descendant are unlinked without traversal, and mount points are
neither removed nor descended into. When deletion fails, any removed strict descendant must belong
to the statically removable set and no unremovable entry or entry outside the target subtree may be
altered.

`step` for `Op.withTempDir` links the single observed invocation of `action` through `ActionTrace`,
requiring no invocation on creation failure, matching the argument, pre-state, return value or
thrown error on success, preserving monotonicity of `usedSuffixes` across nested calls, and running
best-effort `stepRemove` cleanup while ignoring any cleanup error.
-/

namespace LeanSweProofs.Io.TempDir.Model

open LeanSwe.Io.Fs LeanSweProofs.World LeanSweProofs.Io

private def slashByte : UInt8 := 0x2f
private def rootPath : ByteArray := ⟨#[slashByte]⟩
private def placeholderSeg : ByteArray := ⟨#[0x78]⟩
private def tmpDirKey : ByteArray := "TMPDIR".toUTF8
private def defaultTmpDir : ByteArray := "/tmp".toUTF8
private def pathLimit : Nat := 4096
private def segLimit : Nat := 255
private def minSuffixLen : Nat := 12
private def guaranteedPrefixLimit : Nat := 223
private def guaranteedSuffixRoom : Nat := 32

private def allFsErrors : List FsError :=
  [.invalidInput, .notFound, .alreadyExists, .notDir, .isDir, .notEmpty, .permissionDenied,
    .symlinkLoop, .crossDevice, .busy]

structure State where
  world : World := {}
  host : Fs.Model.HostMeta := {}
  usedSuffixes : Std.HashSet ByteArray := {}
  deriving Inhabited

private def segsBounded {α : Type} (mp : Std.HashMap AbsPath α) : Bool :=
  mp.fold (init := true) fun acc p _ => acc && p.segments.all (·.size <= segLimit)

def State.isValid (s : State) : Bool :=
  s.world.isValid && s.host.isValid s.world &&
    segsBounded s.world.fs.nodes && segsBounded s.host.others

structure ActionTrace (α ε : Type) where
  calls : Nat
  arg? : Option ByteArray
  pre? : Option State
  post : State
  result? : Option (Except ε α)

inductive Op (α ε : Type) where
  | createTempDir (root? : Option ByteArray) (dirPrefix : ByteArray)
  | removeTree (path : ByteArray)
  | withTempDir (root? : Option ByteArray) (dirPrefix : ByteArray) (trace : ActionTrace α ε)

inductive Outcome (α ε : Type) where
  | created (path : ByteArray)
  | removed
  | bracketOk (path : ByteArray) (value : α)
  | bracketThrew (path : ByteArray) (err : ε)
  | err (e : FsError)
  deriving BEq, DecidableEq

def resolveRoot (env : Array EnvEntry) (root? : Option ByteArray) : ByteArray :=
  match root? with
  | some r => r
  | none =>
    match EnvVars.lookupEnv env tmpDirKey with
    | some v => if v.isEmpty then defaultTmpDir else v
    | none => defaultTmpDir

private def baseLenOf (root : ByteArray) : Nat :=
  if root == rootPath then 0 else root.size

private def mustRejectPrefix (root dirPrefix : ByteArray) : Bool :=
  dirPrefix.data.contains 0 || dirPrefix.data.contains slashByte ||
    dirPrefix.size + minSuffixLen > segLimit ||
    baseLenOf root + 1 + dirPrefix.size + minSuffixLen >= pathLimit

private def mayRejectPrefix (root dirPrefix : ByteArray) : Bool :=
  dirPrefix.size > guaranteedPrefixLimit ||
    baseLenOf root + 1 + dirPrefix.size + guaranteedSuffixRoom >= pathLimit

private def joinPath (dir name : ByteArray) : ByteArray :=
  if dir == rootPath then dir ++ name else dir.push slashByte ++ name

private def splitParentBase? (p : AbsPath) : Option (List ByteArray × ByteArray) :=
  match p.segments.reverse with
  | [] => none
  | base :: revPar => some (revPar.reverse, base)

private def isInSubtree (root p : AbsPath) : Bool :=
  root.segments.isPrefixOf p.segments

private def pushErr (xs : List FsError) (e : FsError) : List FsError :=
  if xs.contains e then xs else xs ++ [e]

private def mergeErrs (a b : List FsError) : List FsError :=
  b.foldl pushErr a

private def mayOf (mayProt : Bool) : List FsError :=
  if mayProt then [.permissionDenied] else []

private def mapEq {κ α : Type} [BEq κ] [Hashable κ] (eq : α → α → Bool)
    (a b : Std.HashMap κ α) : Bool :=
  a.size == b.size &&
    a.fold (init := true) fun acc k va =>
      acc && match b.get? k with
        | some vb => eq va vb
        | none => false

private def setEq {κ : Type} [BEq κ] [Hashable κ] (a b : Std.HashSet κ) : Bool :=
  a.size == b.size && a.fold (init := true) fun acc k => acc && b.contains k

private def suffixesSubset (sub sup : Std.HashSet ByteArray) : Bool :=
  sub.fold (init := true) fun acc k => acc && sup.contains k

private def hostBaseEq (a b : Fs.Model.HostMeta) : Bool :=
  a.umask == b.umask && a.euid == b.euid && a.egid == b.egid &&
    setEq a.groups b.groups && setEq a.mounts b.mounts &&
    a.protectedSymlinks == b.protectedSymlinks &&
    a.protectedRegular == b.protectedRegular &&
    a.protectedFifos == b.protectedFifos

private def statePairEq (a b : World × Fs.Model.HostMeta) : Bool :=
  mapEq (· == ·) a.1.fs.nodes b.1.fs.nodes &&
    a.1.procs.self == b.1.procs.self &&
    mapEq (· == ·) a.1.procs.table b.1.procs.table &&
    hostBaseEq a.2 b.2 &&
    mapEq (· == ·) a.2.owners b.2.owners &&
    mapEq (· == ·) a.2.others b.2.others &&
    setEq a.2.deadCwds b.2.deadCwds

private def stateEq (a b : State) : Bool :=
  statePairEq (a.world, a.host) (b.world, b.host) && setEq a.usedSuffixes b.usedSuffixes

private def isPartialMap {α : Type} [BEq α] (removable : Std.HashSet AbsPath)
    (before after : Std.HashMap AbsPath α) : Bool :=
  before.fold (init := true) (fun acc k v =>
    acc && match after.get? k with
      | some v' => v == v'
      | none => removable.contains k) &&
  after.fold (init := true) fun acc k _ =>
    acc && before.contains k

private def isPartialSubtreeRemoval (target : AbsPath) (removable : Std.HashSet AbsPath)
    (before after : World × Fs.Model.HostMeta) : Bool :=
  let (w, m) := before
  let (w', m') := after
  let deadCwds' := w.procs.table.fold (init := m.deadCwds) fun dc pid p =>
    if removable.contains p.cwd && !w'.fs.nodes.contains p.cwd then dc.insert pid else dc
  w'.isValid && m'.isValid w' &&
    segsBounded w'.fs.nodes && segsBounded m'.others &&
    w'.fs.nodes.contains target &&
    w.procs.self == w'.procs.self &&
    mapEq (· == ·) w.procs.table w'.procs.table &&
    hostBaseEq m m' &&
    isPartialMap removable w.fs.nodes w'.fs.nodes &&
    isPartialMap removable m.others m'.others &&
    isPartialMap removable m.owners m'.owners &&
    setEq m'.deadCwds deadCwds'

private def eraseSubtree (w : World) (m : Fs.Model.HostMeta) (target : AbsPath) :
    World × Fs.Model.HostMeta :=
  let drop {α : Type} (mp : Std.HashMap AbsPath α) : Std.HashMap AbsPath α :=
    mp.fold (init := ({} : Std.HashMap AbsPath α)) fun acc k v =>
      if isInSubtree target k then acc else acc.insert k v
  let deadCwds' := w.procs.table.fold (init := m.deadCwds) fun dc pid p =>
    if isInSubtree target p.cwd then dc.insert pid else dc
  ({ w with fs := { nodes := drop w.fs.nodes } },
    { m with others := drop m.others, owners := drop m.owners, deadCwds := deadCwds' })

private def immediateChildren (w : World) (m : Fs.Model.HostMeta) (dir : AbsPath) :
    List AbsPath :=
  let addFrom {α : Type} (init : List AbsPath) (mp : Std.HashMap AbsPath α) :=
    mp.fold (init := init) fun acc k _ => if k.parent? == some dir then k :: acc else acc
  addFrom (addFrom [] w.fs.nodes) m.others

private def directDeleteErrs (m : Fs.Model.HostMeta) (dir : AbsPath) (dirMode : UInt32)
    (entry : AbsPath) : List FsError × List FsError :=
  let (e1, m1) :=
    if !Fs.Model.isPrivileged m && (dirMode &&& 0o1000) != 0 && !Fs.Model.isOwned m dir then
      if m.mounts.contains entry then ([], [.permissionDenied])
      else if !Fs.Model.isOwned m entry then ([.permissionDenied], [])
      else ([], [])
    else ([], [])
  let e2 := if m.mounts.contains entry then pushErr e1 .busy else e1
  let e3 := if Fs.Model.permDenied m dir dirMode 2 then pushErr e2 .permissionDenied else e2
  (e3, m1)

private def analyzeSubtree : Nat → World → Fs.Model.HostMeta → AbsPath →
    Std.HashSet AbsPath × List FsError × List FsError
  | 0, _, _, _ => ({}, [.invalidInput], [])
  | fuel + 1, w, m, dir =>
    if m.mounts.contains dir then
      ({}, [], [])
    else match w.fs.nodes.get? dir with
    | some (.dir dirMode) =>
      let kids := immediateChildren w m dir
      if kids.isEmpty then
        ({}, [], [])
      else if Fs.Model.permDenied m dir dirMode 4 || Fs.Model.permDenied m dir dirMode 1 then
        ({}, [.permissionDenied], [])
      else
        kids.foldl (init := ({}, [], [])) fun (rem, errs, may) child =>
          let (ce, cm) := directDeleteErrs m dir dirMode child
          if w.fs.nodes.get? child matches some (.dir _) then
            let (subRem, subErrs, subMay) :=
              if m.mounts.contains child then ({}, [], [])
              else analyzeSubtree fuel w m child
            let rem1 := subRem.fold (init := rem) (·.insert ·)
            let errs1 := mergeErrs (mergeErrs errs ce) subErrs
            let may1 := mergeErrs (mergeErrs may cm) subMay
            let rem2 := if ce.isEmpty && subErrs.isEmpty then rem1.insert child else rem1
            (rem2, errs1, may1)
          else
            let rem1 := if ce.isEmpty then rem.insert child else rem
            (rem1, mergeErrs errs ce, mergeErrs may cm)
    | _ => ({}, [.notDir], [])

private def checkPost (expected : World × Fs.Model.HostMeta)
    (post? : Option (World × Fs.Model.HostMeta)) : Option (World × Fs.Model.HostMeta) :=
  if post?.all (statePairEq · expected) then some expected else none

private def stepCreate {α ε : Type} (s : State) (root? : Option ByteArray)
    (dirPrefix : ByteArray) (out : Outcome α ε)
    (post? : Option (World × Fs.Model.HostMeta)) : Option State := do
  let env ← s.world.procs.selfEnv?
  let root := resolveRoot env root?
  if !Fs.Model.validateAbsPath root || mustRejectPrefix root dirPrefix then
    guard (out matches .err .invalidInput)
    let _ ← checkPost (s.world, s.host) post?
    return s
  if mayRejectPrefix root dirPrefix && (out matches .err .invalidInput) then
    let _ ← checkPost (s.world, s.host) post?
    return s
  let masked := { s.host with umask := s.host.umask ||| 0o077 }
  match out with
  | .created path =>
    let some ap := Fs.Model.parseCanonical? path | none
    guard (path.size < pathLimit)
    let some seg := ap.segments.getLast? | none
    guard (path == joinPath root seg)
    guard (seg.size >= dirPrefix.size + minSuffixLen && seg.extract 0 dirPrefix.size == dirPrefix)
    let suffix := seg.extract dirPrefix.size seg.size
    guard (!s.usedSuffixes.contains suffix)
    let (w', m') ← Fs.Model.step s.world masked (.mkdir path) .unit
    let restored := (w', { m' with umask := s.host.umask })
    let _ ← checkPost restored post?
    return { world := restored.1, host := restored.2, usedSuffixes := s.usedSuffixes.insert suffix }
  | .err e =>
    guard (e != .alreadyExists)
    let some rp := Fs.Model.parseCanonical? root | none
    let (errs, may) := match Fs.Model.resolveParent s.world masked rp.segments placeholderSeg with
      | .err es mayProt => (es, mayOf mayProt)
      | .ok par parMode _ mayProt =>
        (if Fs.Model.permDenied masked par parMode 2 then [.permissionDenied] else [], mayOf mayProt)
    guard (errs.contains e || may.contains e)
    let _ ← checkPost (s.world, s.host) post?
    return s
  | _ => none

private def stepRemove {α ε : Type} (s : State) (raw : ByteArray) (out : Outcome α ε)
    (post? : Option (World × Fs.Model.HostMeta)) : Option State := do
  let some (parSegs, base) := Fs.Model.parseCanonical? raw |>.bind splitParentBase?
    | guard (out matches .err .invalidInput)
      let _ ← checkPost (s.world, s.host) post?
      return s
  match Fs.Model.resolveParent s.world s.host parSegs base with
  | .err errs mayProt =>
    match out with
    | .err e =>
      guard (errs.contains e || (mayProt && e == .permissionDenied))
      let _ ← checkPost (s.world, s.host) post?
      return s
    | _ => none
  | .ok par parMode name mayProt =>
    let target : AbsPath := ⟨par.segments ++ [name]⟩
    if !Fs.Model.existsAt s.world s.host target then
      match out with
      | .err e =>
        let errs :=
          if Fs.Model.permDenied s.host par parMode 2 then [.notFound, .permissionDenied]
          else [.notFound]
        guard (errs.contains e || (mayProt && e == .permissionDenied))
        let _ ← checkPost (s.world, s.host) post?
        return s
      | _ => none
    else match s.world.fs.nodes.get? target with
    | some (.dir _) =>
      let fuel := s.world.fs.nodes.size + s.host.others.size + 1
      let (subRem, subErrs, subMay) := analyzeSubtree fuel s.world s.host target
      let (rootErrs, rootMay) := directDeleteErrs s.host par parMode target
      let allErrs := mergeErrs rootErrs subErrs
      let allMay := mergeErrs rootMay subMay
      match out with
      | .removed =>
        guard allErrs.isEmpty
        let cleared := eraseSubtree s.world s.host target
        let _ ← checkPost cleared post?
        return { s with world := cleared.1, host := cleared.2 }
      | .err e =>
        if !allErrs.isEmpty && (allErrs.contains e || allMay.contains e) then
          let pm := post?.getD (s.world, s.host)
          guard (isPartialSubtreeRemoval target subRem (s.world, s.host) pm)
          return { s with world := pm.1, host := pm.2 }
        else if mayProt && e == .permissionDenied then
          let _ ← checkPost (s.world, s.host) post?
          return s
        else
          none
      | _ => none
    | _ =>
      let (errs, may) := directDeleteErrs s.host par parMode target
      let mayAll := mergeErrs may (mayOf mayProt)
      match out with
      | .removed =>
        guard errs.isEmpty
        let res : World × Fs.Model.HostMeta :=
          ({ s.world with fs := { nodes := s.world.fs.nodes.erase target } },
            { s.host with others := s.host.others.erase target, owners := s.host.owners.erase target })
        let _ ← checkPost res post?
        return { s with world := res.1, host := res.2 }
      | .err e =>
        guard (errs.contains e || mayAll.contains e)
        let _ ← checkPost (s.world, s.host) post?
        return s
      | _ => none

private def exceptOptEq {ε α : Type} [BEq ε] [BEq α] : Option (Except ε α) → Except ε α → Bool
  | some (.ok a), .ok b => a == b
  | some (.error a), .error b => a == b
  | _, _ => false

private def stepWithTempDir {α ε : Type} [BEq α] [BEq ε] (s : State)
    (root? : Option ByteArray) (dirPrefix : ByteArray) (trace : ActionTrace α ε)
    (path : ByteArray) (expected : Except ε α)
    (post? : Option (World × Fs.Model.HostMeta)) : Option State := do
  let sCreated ← stepCreate (α := Unit) (ε := Unit) s root? dirPrefix (.created path) none
  guard (trace.calls == 1)
  guard (trace.arg? == some path)
  let some pre := trace.pre? | none
  guard (stateEq pre sCreated)
  guard (exceptOptEq trace.result? expected)
  guard trace.post.isValid
  guard (suffixesSubset sCreated.usedSuffixes trace.post.usedSuffixes)
  match stepRemove (α := Unit) (ε := Unit) trace.post path .removed post? with
  | some sClean => some sClean
  | none =>
    allFsErrors.findSome? fun e => stepRemove (α := Unit) (ε := Unit) trace.post path (.err e) post?

/-- Advance the `LeanSwe.Io.TempDir` state transition for `op` and observed `out`. When `post?` is
`some`, it is enforced against the resulting `(World, HostMeta)` on every deterministic branch and
pins the post-state when an unspecified deletion order permits partial removal of entries in the
removable subset after a failing `removeTree`. When `post?` is `none`, deterministic branches accept
the computed state and partial-removal failure branches check against the unchanged pre-removal
state (`(s.world, s.host)` for `removeTree`, or `trace.post` for `withTempDir` cleanup). -/
def step {α ε : Type} [BEq α] [BEq ε] (s : State) (op : Op α ε) (out : Outcome α ε)
    (post? : Option (World × Fs.Model.HostMeta) := none) : Option State := do
  guard s.isValid
  match op with
  | .createTempDir root? dirPrefix => stepCreate s root? dirPrefix out post?
  | .removeTree path => stepRemove s path out post?
  | .withTempDir root? dirPrefix trace =>
    match out with
    | .err e =>
      guard (trace.calls == 0 && trace.arg?.isNone && trace.pre?.isNone &&
        trace.result?.isNone && stateEq trace.post s)
      stepCreate (α := Unit) (ε := Unit) s root? dirPrefix (.err e) post?
    | .bracketOk path value => stepWithTempDir s root? dirPrefix trace path (.ok value) post?
    | .bracketThrew path err => stepWithTempDir s root? dirPrefix trace path (.error err) post?
    | _ => none

end LeanSweProofs.Io.TempDir.Model
