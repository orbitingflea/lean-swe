import LeanSwe.Io.Fs.Types
import LeanSweProofs.World

namespace LeanSweProofs.Io.Fs.Model

open LeanSwe.Io.Fs LeanSweProofs.World

inductive OtherKind where
  | fifo
  | special
  deriving BEq, DecidableEq, Inhabited

structure OtherEntry where
  kind : OtherKind
  mode : UInt32
  deriving BEq, DecidableEq, Inhabited

structure HostMeta where
  umask : UInt32 := 0o022
  euid : UInt32 := 1000
  egid : UInt32 := 1000
  groups : Std.HashSet UInt32 := {}
  owners : Std.HashMap AbsPath (UInt32 × UInt32) :=
    ({} : Std.HashMap AbsPath (UInt32 × UInt32)).insert .root (0, 0)
  protectedSymlinks : Bool := true
  protectedRegular : UInt8 := 2
  protectedFifos : UInt8 := 2
  mounts : Std.HashSet AbsPath := ({} : Std.HashSet AbsPath).insert .root
  others : Std.HashMap AbsPath OtherEntry := {}
  deadCwds : Std.HashSet Pid := {}
  deriving Inhabited

inductive Op where
  | cwd
  | readFile (path : ByteArray)
  | writeFile (path data : ByteArray)
  | mkdir (path : ByteArray)
  | unlink (path : ByteArray)
  | rmdir (path : ByteArray)
  | rename (src dst : ByteArray)
  | listDir (path : ByteArray)
  | stat (path : ByteArray)
  | lstat (path : ByteArray)
  | symlink (target linkPath : ByteArray)
  | readLink (path : ByteArray)
  | chmod (path : ByteArray) (mode : UInt32)
  deriving BEq, DecidableEq

inductive Outcome where
  | err (e : FsError)
  | bytes (data : ByteArray)
  | unit
  | entries (names : Array ByteArray)
  | info (entry : EntryInfo)
  deriving BEq, DecidableEq

private def slashByte : UInt8 := 0x2f
private def dotSeg : ByteArray := ⟨#[0x2e]⟩
private def dotDotSeg : ByteArray := ⟨#[0x2e, 0x2e]⟩
private def pathLimit : Nat := 4096
private def segLimit : Nat := 255

private def splitSlash (p : ByteArray) (start : Nat) : List ByteArray := Id.run do
  let mut out : Array ByteArray := #[]
  let mut i := start
  let mut segStart := start
  while i < p.size do
    if p.get! i == slashByte then
      out := out.push (p.extract segStart i)
      i := i + 1
      segStart := i
    else
      i := i + 1
  out := out.push (p.extract segStart p.size)
  return out.toList

def validateAbsPath (p : ByteArray) : Bool :=
  if p.isEmpty || p.get! 0 != slashByte || p.size >= pathLimit || p.data.contains 0 then false
  else if p.size == 1 then true
  else if p.get! (p.size - 1) == slashByte then false
  else (splitSlash p 1).all fun seg =>
    !seg.isEmpty && seg.size <= segLimit && seg != dotSeg && seg != dotDotSeg

private def validateSymlinkTarget (t : ByteArray) : Bool :=
  !t.isEmpty && t.size < pathLimit && !t.data.contains 0

def parseCanonical? (p : ByteArray) : Option AbsPath :=
  if !validateAbsPath p then none
  else if p.size == 1 then some .root
  else some ⟨splitSlash p 1⟩

def renderAbsPath (p : AbsPath) : ByteArray :=
  match p.segments with
  | [] => ⟨#[slashByte]⟩
  | segs => segs.foldl (init := ByteArray.empty) fun acc seg => acc.push slashByte ++ seg

def parseTarget (target : ByteArray) : Bool × List ByteArray × Bool :=
  let tAbs := !target.isEmpty && target.get! 0 == slashByte
  let tTrail := !target.isEmpty && target.get! (target.size - 1) == slashByte
  let tSegs := (splitSlash target 0).filter (!·.isEmpty)
  (tAbs, tSegs, tTrail)

private def splitParentBase? (p : AbsPath) : Option (List ByteArray × ByteArray) :=
  match p.segments.reverse with
  | [] => none
  | base :: revPar => some (revPar.reverse, base)

private def childPath (p : AbsPath) (seg : ByteArray) : AbsPath :=
  ⟨p.segments ++ [seg]⟩

private def isProperPrefix (a b : AbsPath) : Bool :=
  a.segments.length < b.segments.length && a.segments.isPrefixOf b.segments

private def pushErr (xs : List FsError) (e : FsError) : List FsError :=
  if xs.contains e then xs else xs ++ [e]

private def mergeErrs (a b : List FsError) : List FsError :=
  b.foldl pushErr a

def isPrivileged (m : HostMeta) : Bool :=
  m.euid == 0

private def inGroup (m : HostMeta) (gid : UInt32) : Bool :=
  gid == m.egid || m.groups.contains gid

def ownerOf (m : HostMeta) (p : AbsPath) : UInt32 × UInt32 :=
  m.owners.getD p (0, 0)

def isOwned (m : HostMeta) (p : AbsPath) : Bool :=
  (ownerOf m p).1 == m.euid

private def createdOwner (m : HostMeta) (par : AbsPath) (parMode : UInt32) : UInt32 × UInt32 :=
  (m.euid, if (parMode &&& 0o2000) != 0 then (ownerOf m par).2 else m.egid)

def existsAt (w : World) (m : HostMeta) (p : AbsPath) : Bool :=
  w.fs.nodes.contains p || m.others.contains p

def modeAt? (w : World) (m : HostMeta) (p : AbsPath) : Option UInt32 :=
  match w.fs.nodes.get? p with
  | some (.file _ mode) | some (.dir mode) => some mode
  | some (.symlink _) => none
  | none => (m.others.get? p).map (·.mode)

private def hasChild (w : World) (m : HostMeta) (p : AbsPath) : Bool :=
  let inMap {α : Type} (mp : Std.HashMap AbsPath α) :=
    mp.fold (init := false) fun acc k _ => acc || k.parent? == some p
  inMap w.fs.nodes || inMap m.others

private def mountOf (m : HostMeta) (p : AbsPath) : AbsPath :=
  go p.segments
where
  go : List ByteArray → AbsPath
    | [] => .root
    | s :: rest =>
      let segs := s :: rest
      let cur : AbsPath := ⟨segs⟩
      if m.mounts.contains cur then cur else go segs.dropLast
  termination_by segs => segs.length
  decreasing_by simp

private def rewritePrefix (src dst p : AbsPath) : AbsPath :=
  ⟨dst.segments ++ p.segments.drop src.segments.length⟩

private def rewriteSubtreeMap {α : Type} (src dst : AbsPath) (mp : Std.HashMap AbsPath α) :
    Std.HashMap AbsPath α :=
  let kept := mp.fold (init := {}) fun acc k v =>
    if src.segments.isPrefixOf k.segments then acc else acc.insert k v
  mp.fold (init := kept) fun acc k v =>
    if src.segments.isPrefixOf k.segments then acc.insert (rewritePrefix src dst k) v else acc

private def rewriteSubtreeSet (src dst : AbsPath) (s : Std.HashSet AbsPath) : Std.HashSet AbsPath :=
  let kept := s.fold (init := {}) fun acc k =>
    if src.segments.isPrefixOf k.segments then acc else acc.insert k
  s.fold (init := kept) fun acc k =>
    if src.segments.isPrefixOf k.segments then acc.insert (rewritePrefix src dst k) else acc

def HostMeta.isValid (w : World) (m : HostMeta) : Bool :=
  let umaskOk := m.umask <= 0o777
  let sysctlOk := m.protectedRegular <= 2 && m.protectedFifos <= 2
  let mountsOk := m.mounts.contains .root &&
    m.mounts.fold (init := true) fun acc mp => acc && mp.isValid && existsAt w m mp
  let ownersOk :=
    m.owners.fold (init := true) (fun acc p _ => acc && p.isValid && existsAt w m p) &&
    w.fs.nodes.fold (init := true) (fun acc p _ => acc && m.owners.contains p) &&
    m.others.fold (init := true) (fun acc p _ => acc && m.owners.contains p)
  let cwdOk := w.procs.selfProc?.isSome &&
    m.deadCwds.fold (init := true) (fun acc pid => acc && w.procs.table.contains pid) &&
    w.procs.table.fold (init := true) fun acc pid p =>
      acc && (m.deadCwds.contains pid || (w.fs.nodes.get? p.cwd matches some (.dir _)))
  let othersOk := m.others.fold (init := true) fun acc p oe =>
    acc && p.isValid && oe.mode <= modeBitsMask && !w.fs.nodes.contains p &&
      match p.parent? with
      | some par => (w.fs.nodes.get? par matches some (.dir _))
      | none => false
  umaskOk && sysctlOk && mountsOk && ownersOk && cwdOk && othersOk

def permDenied (m : HostMeta) (p : AbsPath) (mode bits : UInt32) : Bool :=
  if isPrivileged m then false
  else
    let (uid, gid) := ownerOf m p
    let shift : UInt32 :=
      if uid == m.euid then 6
      else if inGroup m gid then 3
      else 0
    ((mode >>> shift) &&& bits) != bits

private def pathPermDenied (w : World) (m : HostMeta) (p : AbsPath) (mask : UInt32) : Bool :=
  match modeAt? w m p with
  | some mode => permDenied m p mode mask
  | none => false

private def pushDeny (w : World) (m : HostMeta) (p : AbsPath) (bit : UInt32)
    (errs : List FsError) : List FsError :=
  if pathPermDenied w m p bit then pushErr errs .permissionDenied else errs

private def stickyDelete (m : HostMeta) (par : AbsPath) (parMode : UInt32) (entry : AbsPath)
    (errs mayErrs : List FsError) : List FsError × List FsError :=
  if !isPrivileged m && (parMode &&& 0o1000) != 0 && !isOwned m par then
    if m.mounts.contains entry then (errs, pushErr mayErrs .permissionDenied)
    else if !isOwned m entry then (pushErr errs .permissionDenied, mayErrs)
    else (errs, mayErrs)
  else (errs, mayErrs)

private def pushStickyDeny (w : World) (m : HostMeta) (entry : AbsPath) (level : UInt8)
    (errs : List FsError) : List FsError :=
  match entry.parent? with
  | none => errs
  | some par =>
    match modeAt? w m par with
    | none => errs
    | some parMode =>
      let uid := (ownerOf m entry).1
      let sticky := (parMode &&& 0o1000) != 0 && uid != m.euid && uid != (ownerOf m par).1
      let denied := level > 0 && ((parMode &&& 0o002) != 0 || (level >= 2 && (parMode &&& 0o020) != 0))
      if sticky && denied then pushErr errs .permissionDenied else errs

private def protectedSymlinkDenied (m : HostMeta) (cur : AbsPath) (curMode : UInt32)
    (link : AbsPath) : Bool :=
  let symUid := (ownerOf m link).1
  m.protectedSymlinks && (curMode &&& 0o1002) == 0o1002 &&
    symUid != m.euid && symUid != (ownerOf m cur).1

inductive ExpectDirRes where
  | ok (mode : UInt32)
  | err (e : FsError)

def expectDir (w : World) (m : HostMeta) (p : AbsPath) : ExpectDirRes :=
  if !existsAt w m p then .err .notFound
  else match w.fs.nodes.get? p with
    | some (.dir mode) =>
      if permDenied m p mode 1 then .err .permissionDenied
      else .ok mode
    | _ => .err .notDir

inductive FollowMode where
  | nofollow
  | followParent
  | followFinal
  deriving BEq, DecidableEq

inductive ResolveRes where
  | found (path : AbsPath) (trail : Bool) (mayProt : Bool)
  | missing (par child : AbsPath) (trail : Bool) (mayProt : Bool)
  | err (errs : List FsError) (trail : Bool) (mayProt : Bool)

private def mayOf (mayProt : Bool) : List FsError :=
  if mayProt then [.permissionDenied] else []

def resolvePath (w : World) (m : HostMeta) (path : AbsPath) (fm : FollowMode) : ResolveRes :=
  go 40 .root path.segments false false
where
  go (fuel : Nat) (cur : AbsPath) (segs : List ByteArray) (trail : Bool)
      (mayProt : Bool) : ResolveRes :=
    match segs with
    | [] => .found cur trail mayProt
    | seg :: rest =>
      match expectDir w m cur with
      | .err e => .err [e] trail mayProt
      | .ok curMode =>
        if seg == dotSeg then
          go fuel cur rest trail mayProt
        else if seg == dotDotSeg then
          go fuel (cur.parent?.getD .root) rest trail mayProt
        else if seg.size > segLimit then
          .err [.invalidInput] trail mayProt
        else
          let child := childPath cur seg
          match w.fs.nodes.get? child with
          | some (.symlink target) =>
            if !rest.isEmpty || fm != .nofollow then
              let isTrailing := rest.isEmpty && fm == .followFinal
              let hitProt := protectedSymlinkDenied m cur curMode child
              let protDeny := isTrailing && hitProt
              let mayProt' := mayProt || (!isTrailing && hitProt)
              match fuel with
              | 0 =>
                .err (if protDeny then [.symlinkLoop, .permissionDenied] else [.symlinkLoop])
                  trail mayProt'
              | fuel' + 1 =>
                if protDeny then .err [.permissionDenied] trail mayProt
                else
                  let (tAbs, tSegs, tTrail) := parseTarget target
                  let trail' := if rest.isEmpty then trail || tTrail else trail
                  let nextCur := if tAbs then .root else cur
                  go fuel' nextCur (tSegs ++ rest) trail' mayProt'
            else .found child trail mayProt
          | _ =>
            if !rest.isEmpty then
              if !existsAt w m child then .err [.notFound] trail mayProt
              else go fuel child rest trail mayProt
            else if existsAt w m child then .found child trail mayProt
            else .missing cur child trail mayProt
  termination_by (fuel, segs.length)

inductive ResolveParentRes where
  | ok (par : AbsPath) (parMode : UInt32) (base : ByteArray) (mayProt : Bool)
  | err (errs : List FsError) (mayProt : Bool)

private def ResolveParentRes.mayProt : ResolveParentRes → Bool
  | .ok _ _ _ mp | .err _ mp => mp

def resolveParent (w : World) (m : HostMeta) (parSegs : List ByteArray) (base : ByteArray) :
    ResolveParentRes :=
  match resolvePath w m ⟨parSegs⟩ .followParent with
  | .err errs _ mayProt => .err errs mayProt
  | .missing _ _ _ mayProt => .err [.notFound] mayProt
  | .found par _ mayProt =>
    match expectDir w m par with
    | .err e => .err [e] mayProt
    | .ok parMode => .ok par parMode base mayProt

def writeFileModeOk (privileged : Bool) (oldMode newMode : UInt32) : Bool :=
  newMode <= modeBitsMask &&
  (newMode &&& ~~~oldMode) == 0 &&
  (newMode &&& 0o1777) == (oldMode &&& 0o1777) &&
  if privileged then true
  else (newMode &&& 0o4000) == 0 && ((oldMode &&& 0o0010) == 0 || (newMode &&& 0o2000) == 0)

private def defaultChmodMode (m : HostMeta) (target : AbsPath) (req : UInt32) : UInt32 :=
  if !isPrivileged m && !inGroup m (ownerOf m target).2 then req &&& ~~~0o2000 else req

def chmodModeOk (m : HostMeta) (target : AbsPath) (req actual : UInt32) : Bool :=
  req <= modeBitsMask && actual == defaultChmodMode m target req

private def defaultWriteMode (privileged : Bool) (oldMode : UInt32) : UInt32 :=
  if privileged then oldMode
  else
    let clearMask : UInt32 := if (oldMode &&& 0o0010) != 0 then 0o6000 else 0o4000
    oldMode &&& ~~~clearMask

private def immediateNames (w : World) (m : HostMeta) (dir : AbsPath) : Std.HashSet ByteArray :=
  let addFrom {α : Type} (init : Std.HashSet ByteArray) (mp : Std.HashMap AbsPath α) :=
    mp.fold (init := init) fun acc k _ =>
      if k.parent? == some dir then
        match k.segments.getLast? with
        | some name => acc.insert name
        | none => acc
      else acc
  addFrom (addFrom {} w.fs.nodes) m.others

private def isPermOfSet (got : Array ByteArray) (expected : Std.HashSet ByteArray) : Bool :=
  if got.size != expected.size then false
  else
    let seen := got.foldl (init := ({} : Std.HashSet ByteArray)) fun s x => s.insert x
    seen.size == expected.size && got.all expected.contains

private def finish (w : World) (m : HostMeta) (errs mayErrs : List FsError) (out : Outcome)
    (onOk : Unit → Option (World × HostMeta)) : Option (World × HostMeta) :=
  match out with
  | .err e => if errs.contains e || mayErrs.contains e then some (w, m) else none
  | _ => if errs.isEmpty then onOk () else none

private def failOnly (w : World) (m : HostMeta) (errs mayErrs : List FsError)
    (out : Outcome) : Option (World × HostMeta) :=
  finish w m errs mayErrs out fun _ => none

private def stepStat (w : World) (m : HostMeta) (raw : ByteArray) (follow : Bool)
    (out : Outcome) : Option (World × HostMeta) :=
  match parseCanonical? raw with
  | none => failOnly w m [.invalidInput] [] out
  | some p =>
    match resolvePath w m p (if follow then .followFinal else .nofollow) with
    | .err errs _ mayProt => failOnly w m errs (mayOf mayProt) out
    | .missing _ _ _ mayProt => failOnly w m [.notFound] (mayOf mayProt) out
    | .found child trail mayProt =>
      let may := mayOf mayProt
      match w.fs.nodes.get? child with
      | some (.file data mode) =>
        if trail then failOnly w m [.notDir] may out
        else finish w m [] may out fun _ =>
          if out == .info (.file data.size mode) then some (w, m) else none
      | some (.dir mode) =>
        finish w m [] may out fun _ =>
          if out == .info (.dir mode) then some (w, m) else none
      | some (.symlink target) =>
        finish w m [] may out fun _ =>
          if out == .info (.symlink target.size) then some (w, m) else none
      | none =>
        match m.others.get? child with
        | some oe =>
          if trail then failOnly w m [.notDir] may out
          else finish w m [] may out fun _ =>
            if out == .info (.other oe.mode) then some (w, m) else none
        | none => failOnly w m [.notFound] may out

private def sideChecks (w : World) (m : HostMeta) (par : AbsPath) (parMode : UInt32)
    (entry : AbsPath) (errs may : List FsError) : List FsError × List FsError :=
  let e0 := pushDeny w m par 2 errs
  if existsAt w m entry then
    let (e1, m1) := stickyDelete m par parMode entry e0 may
    let e2 := if m.mounts.contains entry then pushErr e1 .busy else e1
    (e2, m1)
  else (e0, may)

private def stepRename (w : World) (m : HostMeta) (srcRaw dstRaw : ByteArray)
    (out : Outcome) : Option (World × HostMeta) :=
  match parseCanonical? srcRaw |>.bind splitParentBase?,
        parseCanonical? dstRaw |>.bind splitParentBase? with
  | some (sParSegs, sBase), some (dParSegs, dBase) =>
    let sRes := resolveParent w m sParSegs sBase
    let dRes := resolveParent w m dParSegs dBase
    let baseMay := mayOf (sRes.mayProt || dRes.mayProt)
    match sRes, dRes with
    | .err sErrs _, .err dErrs _ =>
      failOnly w m (mergeErrs sErrs dErrs) baseMay out
    | .err sErrs _, .ok dPar dMode dBase _ =>
      let (es, ms) := sideChecks w m dPar dMode (childPath dPar dBase) sErrs baseMay
      failOnly w m es ms out
    | .ok sPar sMode sBase _, .err dErrs _ =>
      let src := childPath sPar sBase
      let e0 := if !existsAt w m src then pushErr dErrs .notFound else dErrs
      let (es, ms) := sideChecks w m sPar sMode src e0 baseMay
      failOnly w m es ms out
    | .ok srcPar srcParMode srcBase _, .ok dstPar dstParMode dstBase _ =>
      let src := childPath srcPar srcBase
      let dst := childPath dstPar dstBase
      let srcExists := existsAt w m src
      if src == dst && srcExists then
        let (eS, mS) := sideChecks w m srcPar srcParMode src [] baseMay
        finish w m [] (mergeErrs mS eS) out fun _ =>
          if out == .unit then some (w, m) else none
      else
        let e0 := (if mountOf m srcPar != mountOf m dstPar then [.crossDevice] else []) ++
          (if !srcExists then [.notFound] else [])
        let e1 := if isProperPrefix src dst then pushErr e0 .invalidInput else e0
        let e2 := if srcExists && isProperPrefix dst src then pushErr e1 .notEmpty else e1
        let (e3, m1) := sideChecks w m srcPar srcParMode src e2 baseMay
        let (e4, m2) := sideChecks w m dstPar dstParMode dst e3 m1
        let srcIsDir := w.fs.nodes.get? src matches some (.dir _)
        let (e4', m3) :=
          if srcIsDir && srcPar != dstPar then
            if m.mounts.contains src then
              (e4, if !isPrivileged m then pushErr m2 .permissionDenied else m2)
            else (pushDeny w m src 2 e4, m2)
          else (e4, m2)
        let e5 := if srcExists && existsAt w m dst then
          let dstIsDir := w.fs.nodes.get? dst matches some (.dir _)
          let a := if srcIsDir && !dstIsDir then pushErr e4' .notDir else e4'
          let b := if !srcIsDir && dstIsDir then pushErr a .isDir else a
          if srcIsDir && dstIsDir && hasChild w m dst then pushErr b .notEmpty else b
        else e4'
        finish w m e5 m3 out fun _ => do
          guard (out == .unit)
          let nodes' := rewriteSubtreeMap src dst (w.fs.nodes.erase dst)
          let others' := rewriteSubtreeMap src dst (m.others.erase dst)
          let locks' := rewriteSubtreeMap src dst (w.fs.locks.erase dst)
          let mounts' := rewriteSubtreeSet src dst m.mounts
          let owners' := rewriteSubtreeMap src dst (m.owners.erase dst)
          let (table', deadCwds') :=
            w.procs.table.fold (init := (w.procs.table, m.deadCwds)) fun (tbl, dc) pid p =>
              if m.deadCwds.contains pid then (tbl, dc)
              else if dst == p.cwd then (tbl, dc.insert pid)
              else if src.segments.isPrefixOf p.cwd.segments then
                (tbl.insert pid { p with cwd := rewritePrefix src dst p.cwd }, dc)
              else (tbl, dc)
          let w' := {
            w with
            fs := { nodes := nodes', locks := locks' }
            procs := { w.procs with table := table' }
          }
          let m' := { m with others := others', mounts := mounts', owners := owners',
                             deadCwds := deadCwds' }
          some (w', m')
  | _, _ => failOnly w m [.invalidInput] [] out

def step (w : World) (m : HostMeta) (op : Op) (out : Outcome)
    (observedMode? : Option UInt32 := none) : Option (World × HostMeta) := do
  guard (w.isValid && m.isValid w)
  let proc ← w.procs.selfProc?
  if !((op matches .writeFile _ _ || op matches .chmod _ _) && out == .unit) then
    guard observedMode?.isNone
  match op with
  | .cwd =>
    if m.deadCwds.contains w.procs.self then
      failOnly w m [.notFound] [] out
    else
      let rendered := renderAbsPath proc.cwd
      if rendered.size >= pathLimit then
        failOnly w m [.invalidInput] [] out
      else
        if out == .bytes rendered then some (w, m) else none
  | .readFile raw =>
    match parseCanonical? raw with
    | none => failOnly w m [.invalidInput] [] out
    | some p =>
      match resolvePath w m p .followFinal with
      | .err errs _ mayProt => failOnly w m errs (mayOf mayProt) out
      | .missing _ _ _ mayProt => failOnly w m [.notFound] (mayOf mayProt) out
      | .found child trail mayProt =>
        let may := mayOf mayProt
        match w.fs.nodes.get? child with
        | some (.file data _) =>
          finish w m (pushDeny w m child 4 (if trail then [.notDir] else [])) may out fun _ =>
            if out == .bytes data then some (w, m) else none
        | some (.dir _) => failOnly w m (pushDeny w m child 4 [.isDir]) may out
        | some (.symlink _) => failOnly w m [.symlinkLoop] may out
        | none =>
          if m.others.contains child then
            failOnly w m (pushDeny w m child 4 (.invalidInput :: if trail then [.notDir] else []))
              may out
          else failOnly w m [.notFound] may out
  | .writeFile raw data =>
    match parseCanonical? raw with
    | none => failOnly w m [.invalidInput] [] out
    | some p =>
      match resolvePath w m p .followFinal with
      | .err errs trail mayProt =>
        failOnly w m (if trail then pushErr errs .isDir else errs) (mayOf mayProt) out
      | .missing par child trail mayProt =>
        finish w m (pushDeny w m par 2 (if trail then [.isDir, .notFound, .notDir] else []))
          (mayOf mayProt) out fun _ => do
            guard (out == .unit)
            let created := 0o666 &&& ~~~m.umask
            guard (observedMode?.all (· == created))
            let parMode := (modeAt? w m par).getD 0
            let nodes' := w.fs.nodes.insert child (.file data created)
            let m' := { m with owners := m.owners.insert child (createdOwner m par parMode) }
            some ({ w with fs := { w.fs with nodes := nodes' } }, m')
      | .found child trail mayProt =>
        let may := mayOf mayProt
        match w.fs.nodes.get? child with
        | some (.dir _) => failOnly w m (pushDeny w m child 2 [.isDir]) may out
        | some (.file _ oldMode) =>
          let errs0 := if trail then [.isDir, .notDir] else []
          let errs := pushDeny w m child 2 (pushStickyDeny w m child m.protectedRegular errs0)
          finish w m errs may out fun _ => do
            guard (out == .unit)
            let priv := isPrivileged m
            let nm := observedMode?.getD (defaultWriteMode priv oldMode)
            guard (writeFileModeOk priv oldMode nm)
            let nodes' := w.fs.nodes.insert child (.file data nm)
            some ({ w with fs := { w.fs with nodes := nodes' } }, m)
        | some (.symlink _) => failOnly w m [.symlinkLoop] may out
        | none =>
          match m.others.get? child with
          | some oe =>
            let lvl := match oe.kind with | .fifo => m.protectedFifos | .special => 1
            let errs0 := .invalidInput :: if trail then [.isDir, .notDir] else []
            let errs := pushDeny w m child 2 (pushStickyDeny w m child lvl errs0)
            failOnly w m errs may out
          | none => failOnly w m [.notFound] may out
  | .mkdir raw =>
    match parseCanonical? raw |>.bind splitParentBase? with
    | none => failOnly w m [.invalidInput] [] out
    | some (parSegs, base) =>
      match resolveParent w m parSegs base with
      | .err errs mayProt => failOnly w m errs (mayOf mayProt) out
      | .ok par parMode name mayProt =>
        let child := childPath par name
        finish w m (pushDeny w m par 2 (if existsAt w m child then [.alreadyExists] else []))
          (mayOf mayProt) out fun _ => do
            guard (out == .unit)
            let mode := (0o777 &&& ~~~m.umask) ||| (parMode &&& 0o2000)
            let nodes' := w.fs.nodes.insert child (.dir mode)
            let m' := { m with owners := m.owners.insert child (createdOwner m par parMode) }
            some ({ w with fs := { w.fs with nodes := nodes' } }, m')
  | .unlink raw =>
    match parseCanonical? raw |>.bind splitParentBase? with
    | none => failOnly w m [.invalidInput] [] out
    | some (parSegs, base) =>
      match resolveParent w m parSegs base with
      | .err errs mayProt => failOnly w m errs (mayOf mayProt) out
      | .ok par parMode name mayProt =>
        let may := mayOf mayProt
        let child := childPath par name
        if !existsAt w m child then failOnly w m (pushDeny w m par 2 [.notFound]) may out
        else
          let (e1, m1) := stickyDelete m par parMode child [] may
          let e2 := if w.fs.nodes.get? child matches some (.dir _) then pushErr e1 .isDir else e1
          let e3 := if m.mounts.contains child then pushErr e2 .busy else e2
          finish w m (pushDeny w m par 2 e3) m1 out fun _ => do
            guard (out == .unit)
            let fs' := { nodes := w.fs.nodes.erase child, locks := w.fs.locks.erase child }
            let m' := { m with others := m.others.erase child, owners := m.owners.erase child }
            some ({ w with fs := fs' }, m')
  | .rmdir raw =>
    match parseCanonical? raw |>.bind splitParentBase? with
    | none => failOnly w m [.invalidInput] [] out
    | some (parSegs, base) =>
      match resolveParent w m parSegs base with
      | .err errs mayProt => failOnly w m errs (mayOf mayProt) out
      | .ok par parMode name mayProt =>
        let may := mayOf mayProt
        let child := childPath par name
        if !existsAt w m child then failOnly w m (pushDeny w m par 2 [.notFound]) may out
        else
          let (e1, m1) := stickyDelete m par parMode child [] may
          let isDir := w.fs.nodes.get? child matches some (.dir _)
          let e2 := if !isDir then pushErr e1 .notDir else e1
          let e3 := if m.mounts.contains child then pushErr e2 .busy else e2
          let e4 := if hasChild w m child then pushErr e3 .notEmpty else e3
          finish w m (pushDeny w m par 2 e4) m1 out fun _ => do
            guard (out == .unit)
            let fs' := { nodes := w.fs.nodes.erase child, locks := w.fs.locks.erase child }
            let deadCwds' := w.procs.table.fold (init := m.deadCwds) fun dc pid p =>
              if p.cwd == child then dc.insert pid else dc
            let m' := { m with owners := m.owners.erase child, deadCwds := deadCwds' }
            some ({ w with fs := fs' }, m')
  | .rename srcRaw dstRaw => stepRename w m srcRaw dstRaw out
  | .listDir raw =>
    match parseCanonical? raw with
    | none => failOnly w m [.invalidInput] [] out
    | some p =>
      match resolvePath w m p .followFinal with
      | .err errs _ mayProt => failOnly w m errs (mayOf mayProt) out
      | .missing _ _ _ mayProt => failOnly w m [.notFound] (mayOf mayProt) out
      | .found child _ mayProt =>
        let may := mayOf mayProt
        match w.fs.nodes.get? child with
        | some (.dir _) =>
          finish w m (pushDeny w m child 4 []) may out fun _ =>
            match out with
            | .entries names =>
              if isPermOfSet names (immediateNames w m child) then some (w, m) else none
            | _ => none
        | _ => failOnly w m (pushDeny w m child 4 [.notDir]) may out
  | .stat raw => stepStat w m raw true out
  | .lstat raw => stepStat w m raw false out
  | .symlink target rawLink =>
    if !validateSymlinkTarget target then failOnly w m [.invalidInput] [] out
    else match parseCanonical? rawLink |>.bind splitParentBase? with
    | none => failOnly w m [.invalidInput] [] out
    | some (parSegs, base) =>
      match resolveParent w m parSegs base with
      | .err errs mayProt => failOnly w m errs (mayOf mayProt) out
      | .ok par parMode name mayProt =>
        let child := childPath par name
        finish w m (pushDeny w m par 2 (if existsAt w m child then [.alreadyExists] else []))
          (mayOf mayProt) out fun _ => do
            guard (out == .unit)
            let nodes' := w.fs.nodes.insert child (.symlink target)
            let m' := { m with owners := m.owners.insert child (createdOwner m par parMode) }
            some ({ w with fs := { w.fs with nodes := nodes' } }, m')
  | .readLink raw =>
    match parseCanonical? raw with
    | none => failOnly w m [.invalidInput] [] out
    | some p =>
      match resolvePath w m p .nofollow with
      | .err errs _ mayProt => failOnly w m errs (mayOf mayProt) out
      | .missing _ _ _ mayProt => failOnly w m [.notFound] (mayOf mayProt) out
      | .found child _ mayProt =>
        let may := mayOf mayProt
        match w.fs.nodes.get? child with
        | some (.symlink target) =>
          finish w m [] may out fun _ =>
            if out == .bytes target then some (w, m) else none
        | some (.file _ _) | some (.dir _) =>
          failOnly w m [.invalidInput] may out
        | none =>
          if m.others.contains child then failOnly w m [.invalidInput] may out
          else failOnly w m [.notFound] may out
  | .chmod raw mode =>
    if mode > modeBitsMask then failOnly w m [.invalidInput] [] out
    else match parseCanonical? raw with
    | none => failOnly w m [.invalidInput] [] out
    | some p =>
      match resolvePath w m p .followFinal with
      | .err errs _ mayProt => failOnly w m errs (mayOf mayProt) out
      | .missing _ _ _ mayProt => failOnly w m [.notFound] (mayOf mayProt) out
      | .found child trail mayProt =>
        let may := mayOf mayProt
        let permErrs := if !isPrivileged m && !isOwned m child then [.permissionDenied] else []
        let applyMode (update : UInt32 → World × HostMeta) : Unit → Option (World × HostMeta) :=
          fun _ => do
            guard (out == .unit)
            let actual := observedMode?.getD (defaultChmodMode m child mode)
            guard (chmodModeOk m child mode actual)
            some (update actual)
        match w.fs.nodes.get? child with
        | some (.file data _) =>
          if trail then failOnly w m (pushErr permErrs .notDir) may out
          else finish w m permErrs may out <| applyMode fun actual =>
            ({ w with fs := { w.fs with nodes := w.fs.nodes.insert child (.file data actual) } }, m)
        | some (.dir _) =>
          finish w m permErrs may out <| applyMode fun actual =>
            ({ w with fs := { w.fs with nodes := w.fs.nodes.insert child (.dir actual) } }, m)
        | some (.symlink _) => failOnly w m [.symlinkLoop] may out
        | none =>
          match m.others.get? child with
          | some oe =>
            if trail then failOnly w m (pushErr permErrs .notDir) may out
            else finish w m permErrs may out <| applyMode fun actual =>
              (w, { m with others := m.others.insert child { oe with mode := actual } })
          | none => failOnly w m [.notFound] may out

end LeanSweProofs.Io.Fs.Model
