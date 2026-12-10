import LeanSwe.Io.Fs.Types
import LeanSweProofs.Io.EnvVars.Model
import LeanSweProofs.Io.Fs.Model
import LeanSweProofs.Io.Random.Model
import LeanSweProofs.World

namespace LeanSweProofs.Io.TempDir.Model

open LeanSwe.Io.Fs LeanSweProofs.World LeanSweProofs.Io

structure State where
  world : World := {}
  host : Fs.Model.HostMeta := {}
  rand : Random.Model.State := {}
  deriving Inhabited

def State.isValid (s : State) : Bool :=
  s.world.isValid && s.host.isValid s.world

inductive ActionResult where
  | returned
  | threw
  deriving BEq, DecidableEq, Repr

inductive Op where
  | createTempDir (root? : Option ByteArray) (dirPrefix : ByteArray)
  | removeTree (path : ByteArray)
  | withTempDir (root? : Option ByteArray) (dirPrefix : ByteArray)
      (afterAction : World × Fs.Model.HostMeta) (actionResult : ActionResult)

inductive Outcome where
  | created (path : ByteArray)
  | removed
  | bracketOk (path : ByteArray)
  | bracketThrew (path : ByteArray)
  | err (e : FsError)
  deriving BEq, DecidableEq

private def slashByte : UInt8 := 0x2f
private def rootPath : ByteArray := ⟨#[slashByte]⟩
private def tmpDirKey : ByteArray := "TMPDIR".toUTF8
private def defaultTmpDir : ByteArray := "/tmp".toUTF8
private def pathLimit : Nat := 4096
private def nonceBytes : Nat := 16
private def nonceHexLen : Nat := 32
private def maxPrefixLen : Nat := 223
private def maxCreateAttempts : Nat := 16

private def allFsErrors : List FsError :=
  [.invalidInput, .notFound, .alreadyExists, .notDir, .isDir, .notEmpty, .permissionDenied,
    .symlinkLoop, .crossDevice, .busy]

def resolveRoot (env : Array EnvEntry) (root? : Option ByteArray) : ByteArray :=
  match root? with
  | some r => r
  | none =>
    match EnvVars.lookupEnv env tmpDirKey with
    | some v => if v.isEmpty then defaultTmpDir else v
    | none => defaultTmpDir

def validateCreateArgs (root dirPrefix : ByteArray) : Bool :=
  let baseLen := if root == rootPath then 0 else root.size
  Fs.Model.validateAbsPath root &&
    dirPrefix.size <= maxPrefixLen &&
    !dirPrefix.data.contains 0 &&
    !dirPrefix.data.contains slashByte &&
    baseLen + 1 + dirPrefix.size + nonceHexLen < pathLimit

private def joinPath (dir name : ByteArray) : ByteArray :=
  if dir == rootPath then dir ++ name else dir.push slashByte ++ name

private def decodeHexNibble (b : UInt8) : Option UInt8 :=
  if 0x30 <= b && b <= 0x39 then some (b - 0x30)
  else if 0x61 <= b && b <= 0x66 then some (b - 0x61 + 10)
  else none

def decodeLowerHex16? (bs : ByteArray) : Option ByteArray := Id.run do
  if bs.size != nonceHexLen then return none
  let mut out := ByteArray.emptyWithCapacity nonceBytes
  for i in [:nonceBytes] do
    let some hi := bs.data[2 * i]?.bind decodeHexNibble | return none
    let some lo := bs.data[2 * i + 1]?.bind decodeHexNibble | return none
    out := out.push ((hi <<< 4) ||| lo)
  return some out

private def encodeHex16 (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity nonceHexLen
  for i in [:nonceHexLen] do
    let shift := (nonceHexLen - 1 - i) * 4
    let d := ((n >>> shift) &&& 0xf).toUInt8
    out := out.push (if d < 10 then 0x30 + d else 0x61 + (d - 10))
  return out

private def hasMatchingEntry (seg dirPrefix : ByteArray) : Bool :=
  seg.size == dirPrefix.size + nonceHexLen &&
    seg.extract 0 dirPrefix.size == dirPrefix &&
    (decodeLowerHex16? (seg.extract dirPrefix.size seg.size)).isSome

private def findExhaustedMatching? (w : World) (m : Fs.Model.HostMeta)
    (root dirPrefix : ByteArray) (par : AbsPath) : Option ByteArray :=
  let scan {α : Type} (init : Std.HashSet ByteArray × Option ByteArray)
      (mp : Std.HashMap AbsPath α) : Std.HashSet ByteArray × Option ByteArray :=
    mp.fold (init := init) fun (seen, first?) k _ =>
      if k.parent? == some par then
        match k.segments.getLast? with
        | some seg =>
          if hasMatchingEntry seg dirPrefix then
            (seen.insert seg, first?.orElse fun _ => some (joinPath root seg))
          else (seen, first?)
        | none => (seen, first?)
      else (seen, first?)
  let (seen, first?) := scan (scan ({}, none) w.fs.nodes) m.others
  if seen.size >= maxCreateAttempts then first? else none

private def findFreshCandidate (w : World) (m : Fs.Model.HostMeta)
    (root dirPrefix : ByteArray) (par : AbsPath) : ByteArray := Id.run do
  let limit := w.fs.nodes.size + m.others.size + 1
  for i in [:limit] do
    let seg := dirPrefix ++ encodeHex16 i
    if !Fs.Model.existsAt w m ⟨par.segments ++ [seg]⟩ then
      return joinPath root seg
  return joinPath root (dirPrefix ++ encodeHex16 limit)

private def isInSubtree (root p : AbsPath) : Bool :=
  root.segments.isPrefixOf p.segments

private def isStrictDescendant (root p : AbsPath) : Bool :=
  root.segments.length < p.segments.length && root.segments.isPrefixOf p.segments

private def pushErr (xs : List FsError) (e : FsError) : List FsError :=
  if xs.contains e then xs else xs ++ [e]

private def mergeErrs (a b : List FsError) : List FsError :=
  b.foldl pushErr a

private def mapEq {κ α : Type} [BEq κ] [Hashable κ] (eq : α → α → Bool)
    (a b : Std.HashMap κ α) : Bool :=
  a.size == b.size &&
    a.fold (init := true) fun acc k va =>
      acc && match b.get? k with
        | some vb => eq va vb
        | none => false

private def setEq {κ : Type} [BEq κ] [Hashable κ] (a b : Std.HashSet κ) : Bool :=
  a.size == b.size && a.fold (init := true) fun acc k => acc && b.contains k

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

private def isPartialMap {α : Type} [BEq α] (target : AbsPath)
    (before after : Std.HashMap AbsPath α) : Bool :=
  before.fold (init := true) (fun acc k v =>
    acc && if isInSubtree target k then true else after.get? k == some v) &&
  after.fold (init := true) fun acc k v =>
    acc && before.get? k == some v

private def isPartialSubtreeRemoval (target : AbsPath)
    (before after : World × Fs.Model.HostMeta) : Bool :=
  let (w, m) := before
  let (w', m') := after
  let deadCwds' := w.procs.table.fold (init := m.deadCwds) fun dc pid p =>
    if isInSubtree target p.cwd && !w'.fs.nodes.contains p.cwd then dc.insert pid else dc
  w'.isValid && m'.isValid w' &&
    w'.fs.nodes.contains target &&
    w.procs.self == w'.procs.self &&
    mapEq (· == ·) w.procs.table w'.procs.table &&
    hostBaseEq m m' &&
    isPartialMap target w.fs.nodes w'.fs.nodes &&
    isPartialMap target m.others m'.others &&
    isPartialMap target m.owners m'.owners &&
    setEq m'.deadCwds deadCwds'

private def eraseStrictDescendants (w : World) (m : Fs.Model.HostMeta) (target : AbsPath) :
    World × Fs.Model.HostMeta :=
  let drop {α : Type} (mp : Std.HashMap AbsPath α) : Std.HashMap AbsPath α :=
    mp.fold (init := ({} : Std.HashMap AbsPath α)) fun acc k v =>
      if isStrictDescendant target k then acc else acc.insert k v
  let deadCwds' := w.procs.table.fold (init := m.deadCwds) fun dc pid p =>
    if isStrictDescendant target p.cwd then dc.insert pid else dc
  ({ w with fs := { nodes := drop w.fs.nodes } },
    { m with others := drop m.others, owners := drop m.owners, deadCwds := deadCwds' })

private def immediateChildren (w : World) (m : Fs.Model.HostMeta) (dir : AbsPath) :
    List (ByteArray × AbsPath) :=
  let addFrom {α : Type} (init : List (ByteArray × AbsPath)) (mp : Std.HashMap AbsPath α) :=
    mp.fold (init := init) fun acc k _ =>
      if k.parent? == some dir then
        match k.segments.getLast? with
        | some name => (name, k) :: acc
        | none => acc
      else acc
  addFrom (addFrom [] w.fs.nodes) m.others

private def deleteEntryErrs (m : Fs.Model.HostMeta) (dir : AbsPath) (dirMode : UInt32)
    (entry : AbsPath) (errs may : List FsError) : List FsError × List FsError :=
  let (e1, m1) :=
    if !Fs.Model.isPrivileged m && (dirMode &&& 0o1000) != 0 && !Fs.Model.isOwned m dir then
      if m.mounts.contains entry then (errs, pushErr may .permissionDenied)
      else if !Fs.Model.isOwned m entry then (pushErr errs .permissionDenied, may)
      else (errs, may)
    else (errs, may)
  let e2 := if m.mounts.contains entry then pushErr e1 .busy else e1
  let e3 := if Fs.Model.permDenied m dir dirMode 2 then pushErr e2 .permissionDenied else e2
  (e3, m1)

private def treeErrs : Nat → World → Fs.Model.HostMeta → Nat → AbsPath →
    List FsError × List FsError × Bool × Bool
  | 0, _, _, _, _ => ([.invalidInput], [], false, false)
  | fuel + 1, w, m, rawLen, dir =>
    match w.fs.nodes.get? dir with
    | some (.dir dirMode) =>
      if Fs.Model.permDenied m dir dirMode 4 then
        ([.permissionDenied], [], false, false)
      else
        let kids := immediateChildren w m dir
        if kids.isEmpty then
          ([], [], false, false)
        else if Fs.Model.permDenied m dir dirMode 1 then
          let es := kids.foldl (init := []) fun errs (name, _) =>
            let childLen := rawLen + 1 + name.size
            pushErr errs (if childLen >= pathLimit then .invalidInput else .permissionDenied)
          (es, [], true, false)
        else
          let (es, ms) := kids.foldl (init := ([], [])) fun (errs, may) (name, child) =>
            let childLen := rawLen + 1 + name.size
            if childLen >= pathLimit then
              (pushErr errs .invalidInput, may)
            else if w.fs.nodes.get? child matches some (.dir _) then
              let (ce, cm, _, _) := treeErrs fuel w m childLen child
              let (errs1, may1) := (mergeErrs errs ce, mergeErrs may cm)
              if ce.isEmpty then deleteEntryErrs m dir dirMode child errs1 may1
              else (errs1, may1)
            else
              deleteEntryErrs m dir dirMode child errs may
          (es, ms, true, true)
    | _ => ([.notDir], [], false, false)

private def checkPost (expected : World × Fs.Model.HostMeta)
    (post? : Option (World × Fs.Model.HostMeta)) : Option (World × Fs.Model.HostMeta) :=
  if post?.all (statePairEq · expected) then some expected else none

private def stepCreate (s : State) (root? : Option ByteArray) (dirPrefix : ByteArray)
    (out : Outcome) (post? : Option (World × Fs.Model.HostMeta)) : Option State := do
  let env ← s.world.procs.selfEnv?
  let root := resolveRoot env root?
  if !validateCreateArgs root dirPrefix then
    guard (out == .err .invalidInput)
    let _ ← checkPost (s.world, s.host) post?
    return s
  let masked := { s.host with umask := s.host.umask ||| 0o077 }
  match out with
  | .created path =>
    let pfx := joinPath root dirPrefix
    guard (path.size == pfx.size + nonceHexLen && path.extract 0 pfx.size == pfx)
    let nonce ← decodeLowerHex16? (path.extract pfx.size path.size)
    let rand' ← Random.Model.step s.rand nonceBytes (.ok nonce)
    let (w', m') ← Fs.Model.step s.world masked (.mkdir path) .unit
    let restored := (w', { m' with umask := s.host.umask })
    let _ ← checkPost restored post?
    return { world := restored.1, host := restored.2, rand := rand' }
  | .err e =>
    let some rp := Fs.Model.parseCanonical? root | none
    let fallback := joinPath root (dirPrefix ++ encodeHex16 0)
    let probe ← match Fs.Model.resolveParent s.world masked rp.segments (dirPrefix ++ encodeHex16 0) with
      | .err _ _ => some fallback
      | .ok par _ _ _ =>
        if e == .alreadyExists then
          findExhaustedMatching? s.world masked root dirPrefix par
        else
          some (findFreshCandidate s.world masked root dirPrefix par)
    let _ ← Fs.Model.step s.world masked (.mkdir probe) (.err e)
    let _ ← checkPost (s.world, s.host) post?
    return s
  | _ => none

private def stepRemove (s : State) (raw : ByteArray) (out : Outcome)
    (post? : Option (World × Fs.Model.HostMeta)) : Option State := do
  let some p := (if raw.size > 1 then Fs.Model.parseCanonical? raw else none)
    | guard (out == .err .invalidInput)
      let _ ← checkPost (s.world, s.host) post?
      return s
  match Fs.Model.resolvePath s.world s.host p .nofollow with
  | .err _ _ _ | .missing _ _ _ _ =>
    match out with
    | .err e =>
      let _ ← Fs.Model.step s.world s.host (.lstat raw) (.err e)
      let _ ← checkPost (s.world, s.host) post?
      return s
    | _ => none
  | .found target _ mayProt =>
    match s.world.fs.nodes.get? target with
    | some (.dir _) =>
      let fuel := s.world.fs.nodes.size + s.host.others.size + 1
      let (subErrs, subMay, hasKids, canDescend) := treeErrs fuel s.world s.host raw.size target
      let emptied := eraseStrictDescendants s.world s.host target
      match out with
      | .removed =>
        guard subErrs.isEmpty
        let res ← Fs.Model.step emptied.1 emptied.2 (.rmdir raw) .unit
        let _ ← checkPost res post?
        return { s with world := res.1, host := res.2 }
      | .err e =>
        if subErrs.isEmpty then
          let rmdirOk := (Fs.Model.step emptied.1 emptied.2 (.rmdir raw) (.err e)).isSome
          let mayHit := subMay.contains e || (mayProt && e == .permissionDenied)
          guard (rmdirOk || mayHit)
          if !hasKids then
            let _ ← checkPost (s.world, s.host) post?
            return s
          else if !mayHit then
            let _ ← checkPost emptied post?
            return { s with world := emptied.1, host := emptied.2 }
          else
            let pm := post?.getD (s.world, s.host)
            guard (isPartialSubtreeRemoval target (s.world, s.host) pm)
            return { s with world := pm.1, host := pm.2 }
        else
          guard (subErrs.contains e || subMay.contains e || (mayProt && e == .permissionDenied))
          if !canDescend then
            let _ ← checkPost (s.world, s.host) post?
            return s
          else
            let pm := post?.getD (s.world, s.host)
            guard (isPartialSubtreeRemoval target (s.world, s.host) pm)
            return { s with world := pm.1, host := pm.2 }
      | _ => none
    | _ =>
      let fsOut? : Option Fs.Model.Outcome := match out with
        | .removed => some .unit
        | .err e => some (.err e)
        | _ => none
      let fsOut ← fsOut?
      let res ← Fs.Model.step s.world s.host (.unlink raw) fsOut
      let _ ← checkPost res post?
      return { s with world := res.1, host := res.2 }

/-- Advance the `LeanSwe.Io.TempDir` state transition for `op` and observed `out`. When `post?` is
`some`, it is enforced against the resulting `(World, HostMeta)` on every deterministic branch and
pins the post-state when an unspecified deletion order permits partial removal after a mid-traversal
`removeTree` failure. When `post?` is `none`, deterministic branches accept the computed state and
partial-removal failure branches check against the unchanged pre-removal state (`(s.world, s.host)`
for `removeTree`, or `afterAction` for `withTempDir` cleanup). -/
def step (s : State) (op : Op) (out : Outcome)
    (post? : Option (World × Fs.Model.HostMeta) := none) : Option State := do
  guard s.isValid
  match op with
  | .createTempDir root? dirPrefix => stepCreate s root? dirPrefix out post?
  | .removeTree path => stepRemove s path out post?
  | .withTempDir root? dirPrefix afterAction actionResult =>
    match out, actionResult with
    | .err e, _ => stepCreate s root? dirPrefix (.err e) post?
    | .bracketOk path, .returned | .bracketThrew path, .threw =>
      let sCreated ← stepCreate s root? dirPrefix (.created path) none
      let sAfter : State := { world := afterAction.1, host := afterAction.2, rand := sCreated.rand }
      guard sAfter.isValid
      match stepRemove sAfter path .removed post? with
      | some sClean => some sClean
      | none => allFsErrors.findSome? fun e => stepRemove sAfter path (.err e) post?
    | _, _ => none

end LeanSweProofs.Io.TempDir.Model
