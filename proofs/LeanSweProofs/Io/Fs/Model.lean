import LeanSwe.Io.Fs.Types
import LeanSweProofs.World

namespace LeanSweProofs.Io.Fs.Model

open LeanSwe.Io.Fs LeanSweProofs.World

structure HostMeta where
  umask : UInt32 := 0o022
  privileged : Bool := false
  foreign : Std.HashSet AbsPath := ({} : Std.HashSet AbsPath).insert .root
  mounts : Std.HashSet AbsPath := ({} : Std.HashSet AbsPath).insert .root
  others : Std.HashMap AbsPath UInt32 := {}
  cwdAlive : Bool := true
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

def validateMutAbsPath (p : ByteArray) : Bool :=
  validateAbsPath p && p.size > 1

/-- Check that `t` is a valid opaque symlink target (`1..4095` bytes, no NUL byte). -/
def validateSymlinkTarget (t : ByteArray) : Bool :=
  !t.isEmpty && t.size < pathLimit && !t.data.contains 0

def parseCanonical? (p : ByteArray) : Option AbsPath :=
  if !validateAbsPath p then none
  else if p.size == 1 then some .root
  else some ⟨splitSlash p 1⟩

def renderAbsPath (p : AbsPath) : ByteArray :=
  match p.segments with
  | [] => ⟨#[slashByte]⟩
  | segs => segs.foldl (init := ByteArray.empty) fun acc seg => acc.push slashByte ++ seg

private def parseTarget (target : ByteArray) : Bool × List ByteArray × Bool :=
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

def isOwned (m : HostMeta) (p : AbsPath) : Bool :=
  !m.foreign.contains p

def existsAt (w : World) (m : HostMeta) (p : AbsPath) : Bool :=
  w.fs.nodes.contains p || m.others.contains p

def modeAt? (w : World) (m : HostMeta) (p : AbsPath) : Option UInt32 :=
  match w.fs.nodes.get? p with
  | some (.file _ mode) | some (.dir mode) => some mode
  | some (.symlink _) => none
  | none => m.others.get? p

def hasChild (w : World) (m : HostMeta) (p : AbsPath) : Bool :=
  let inMap {α : Type} (mp : Std.HashMap AbsPath α) :=
    mp.fold (init := false) fun acc k _ => acc || k.parent? == some p
  inMap w.fs.nodes || inMap m.others

def mountOf (m : HostMeta) (p : AbsPath) : AbsPath :=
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

def rewriteSubtreeMap {α : Type} (src dst : AbsPath) (mp : Std.HashMap AbsPath α) :
    Std.HashMap AbsPath α :=
  let kept := mp.fold (init := {}) fun acc k v =>
    if src.segments.isPrefixOf k.segments then acc else acc.insert k v
  mp.fold (init := kept) fun acc k v =>
    if src.segments.isPrefixOf k.segments then
      acc.insert ⟨dst.segments ++ k.segments.drop src.segments.length⟩ v
    else acc

def rewriteSubtreeSet (src dst : AbsPath) (s : Std.HashSet AbsPath) : Std.HashSet AbsPath :=
  let kept := s.fold (init := {}) fun acc k =>
    if src.segments.isPrefixOf k.segments then acc else acc.insert k
  s.fold (init := kept) fun acc k =>
    if src.segments.isPrefixOf k.segments then
      acc.insert ⟨dst.segments ++ k.segments.drop src.segments.length⟩
    else acc

def HostMeta.isValid (w : World) (m : HostMeta) : Bool :=
  let umaskOk := m.umask <= 0o777
  let mountsOk := m.mounts.contains .root &&
    m.mounts.fold (init := true) fun acc mp => acc && mp.isValid && existsAt w m mp
  let foreignOk := m.foreign.fold (init := true) fun acc fp =>
    acc && fp.isValid && existsAt w m fp
  let cwdOk := !m.cwdAlive || match w.procs.selfProc? with
    | some p => (w.fs.nodes.get? p.cwd matches some (.dir _))
    | none => false
  let othersOk := m.others.fold (init := true) fun acc p mode =>
    acc && p.isValid && mode <= modeBitsMask && !w.fs.nodes.contains p &&
      match p.parent? with
      | some par => (w.fs.nodes.get? par matches some (.dir _))
      | none => false
  umaskOk && mountsOk && foreignOk && cwdOk && othersOk

def permCheck (privileged owned : Bool) (mode bits : UInt32) : Bool × Bool :=
  if privileged then (false, false)
  else if owned then (((mode >>> 6) &&& bits) != bits, false)
  else
    let g := ((mode >>> 3) &&& bits) == bits
    let o := (mode &&& bits) == bits
    (!g && !o, g != o)

def addPerm (reqBits : Std.HashMap AbsPath UInt32) (p : AbsPath) (bit : UInt32) :
    Std.HashMap AbsPath UInt32 :=
  reqBits.insert p ((reqBits.getD p 0) ||| bit)

private def mergePerms (a b : Std.HashMap AbsPath UInt32) : Std.HashMap AbsPath UInt32 :=
  b.fold (init := a) fun acc p bits => addPerm acc p bits

def flushPerms (w : World) (m : HostMeta) (reqBits : Std.HashMap AbsPath UInt32)
    (errs mayErrs : List FsError) : List FsError × List FsError :=
  reqBits.fold (init := (errs, mayErrs)) fun (es, ms) p mask =>
    match modeAt? w m p with
    | none => (es, ms)
    | some mode =>
      let (md, od) := permCheck m.privileged (isOwned m p) mode mask
      let es' := if md then pushErr es .permissionDenied else es
      let ms' := if od then pushErr ms .permissionDenied else ms
      (es', ms')

private def stickyDelete (m : HostMeta) (par : AbsPath) (parMode : UInt32) (entry : AbsPath)
    (errs mayErrs : List FsError) : List FsError × List FsError :=
  if !m.privileged && (parMode &&& 0o1000) != 0 && !isOwned m par then
    if m.mounts.contains entry then (errs, pushErr mayErrs .permissionDenied)
    else if !isOwned m entry then (pushErr errs .permissionDenied, mayErrs)
    else (errs, mayErrs)
  else (errs, mayErrs)

private def protectedOpen (w : World) (m : HostMeta) (entry : AbsPath)
    (mayErrs : List FsError) : List FsError :=
  match entry.parent?.bind (modeAt? w m) with
  | some parMode =>
    if (parMode &&& 0o1000) != 0 && (parMode &&& 0o022) != 0 && !isOwned m entry then
      pushErr mayErrs .permissionDenied
    else mayErrs
  | none => mayErrs

private def protectedSymlink (m : HostMeta) (curMode : UInt32) (link : AbsPath)
    (mayErrs : List FsError) : List FsError :=
  if (curMode &&& 0o1000) != 0 && (curMode &&& 0o002) != 0 && !isOwned m link then
    pushErr mayErrs .permissionDenied
  else mayErrs

inductive ExpectDirRes where
  | ok (mode : UInt32) (reqBits : Std.HashMap AbsPath UInt32) (mayErrs : List FsError)
  | err (e : FsError) (reqBits : Std.HashMap AbsPath UInt32) (mayErrs : List FsError)

def expectDir (w : World) (m : HostMeta) (p : AbsPath)
    (reqBits : Std.HashMap AbsPath UInt32) (mayErrs : List FsError) : ExpectDirRes :=
  if !existsAt w m p then .err .notFound reqBits mayErrs
  else match w.fs.nodes.get? p with
    | some (.dir mode) =>
      let reqBits' := addPerm reqBits p 1
      if (permCheck m.privileged (isOwned m p) mode 1).1 then
        .err .permissionDenied reqBits' mayErrs
      else .ok mode reqBits' mayErrs
    | _ => .err .notDir reqBits mayErrs

inductive ResolveRes where
  | found (path : AbsPath) (trail : Bool)
      (reqBits : Std.HashMap AbsPath UInt32) (mayErrs : List FsError)
  | missing (par child : AbsPath) (trail : Bool)
      (reqBits : Std.HashMap AbsPath UInt32) (mayErrs : List FsError)
  | err (e : FsError) (trail : Bool)
      (reqBits : Std.HashMap AbsPath UInt32) (mayErrs : List FsError)

def resolvePath (w : World) (m : HostMeta) (path : AbsPath) (followFinal : Bool) : ResolveRes :=
  go 40 .root path.segments false {} []
where
  go (fuel : Nat) (cur : AbsPath) (segs : List ByteArray) (trail : Bool)
      (reqBits : Std.HashMap AbsPath UInt32) (mayErrs : List FsError) : ResolveRes :=
    match segs with
    | [] => .found cur trail reqBits mayErrs
    | seg :: rest =>
      match expectDir w m cur reqBits mayErrs with
      | .err e reqBits' mayErrs' => .err e trail reqBits' mayErrs'
      | .ok curMode reqBits' mayErrs' =>
        if seg == dotSeg then
          go fuel cur rest trail reqBits' mayErrs'
        else if seg == dotDotSeg then
          go fuel (cur.parent?.getD .root) rest trail reqBits' mayErrs'
        else if seg.size > segLimit then
          .err .invalidInput trail reqBits' mayErrs'
        else
          let child := childPath cur seg
          match w.fs.nodes.get? child with
          | some (.symlink target) =>
            if !rest.isEmpty || followFinal then
              let mayErrs'' := protectedSymlink m curMode child mayErrs'
              match fuel with
              | 0 => .err .symlinkLoop trail reqBits' mayErrs''
              | fuel' + 1 =>
                let (tAbs, tSegs, tTrail) := parseTarget target
                let trail' := if rest.isEmpty then trail || tTrail else trail
                let nextCur := if tAbs then .root else cur
                go fuel' nextCur (tSegs ++ rest) trail' reqBits' mayErrs''
            else .found child trail reqBits' mayErrs'
          | _ =>
            if !rest.isEmpty then
              if !existsAt w m child then .err .notFound trail reqBits' mayErrs'
              else go fuel child rest trail reqBits' mayErrs'
            else if existsAt w m child then .found child trail reqBits' mayErrs'
            else .missing cur child trail reqBits' mayErrs'
  termination_by (fuel, segs.length)

inductive ResolveParentRes where
  | ok (par : AbsPath) (parMode : UInt32) (base : ByteArray)
      (reqBits : Std.HashMap AbsPath UInt32) (mayErrs : List FsError)
  | err (e : FsError) (reqBits : Std.HashMap AbsPath UInt32) (mayErrs : List FsError)

def resolveParent (w : World) (m : HostMeta) (parSegs : List ByteArray) (base : ByteArray) :
    ResolveParentRes :=
  match resolvePath w m ⟨parSegs⟩ true with
  | .err e _ reqBits mayErrs => .err e reqBits mayErrs
  | .missing _ _ _ reqBits mayErrs => .err .notFound reqBits mayErrs
  | .found par _ reqBits mayErrs =>
    match expectDir w m par reqBits mayErrs with
    | .err e reqBits' mayErrs' => .err e reqBits' mayErrs'
    | .ok parMode reqBits' mayErrs' => .ok par parMode base reqBits' mayErrs'

def writeFileModeOk (privileged : Bool) (oldMode newMode : UInt32) : Bool :=
  newMode <= modeBitsMask &&
  (newMode &&& ~~~oldMode) == 0 &&
  (newMode &&& 0o1777) == (oldMode &&& 0o1777) &&
  if privileged then true
  else (newMode &&& 0o4000) == 0 && ((oldMode &&& 0o0010) == 0 || (newMode &&& 0o2000) == 0)

/-- Check whether observed post-`chmod` mode `actual` is valid for requested `req`. -/
def chmodModeOk (privileged : Bool) (req actual : UInt32) : Bool :=
  req <= modeBitsMask && (actual == req || (!privileged && actual == (req &&& ~~~0o2000)))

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

private def cwdAncestorDenied (w : World) (m : HostMeta) (cwd : AbsPath) : Bool :=
  let denies (p : AbsPath) (mask : UInt32) : Bool :=
    match modeAt? w m p with
    | some mode =>
      let (md, od) := permCheck m.privileged (isOwned m p) mode mask
      md || od
    | none => false
  let rec ancDenies : List ByteArray → Bool
    | [] => denies .root 5
    | s :: rest =>
      let segs := s :: rest
      denies ⟨segs⟩ 5 || ancDenies segs.dropLast
  termination_by segs => segs.length
  decreasing_by simp
  denies cwd 1 || match cwd.parent? with
    | some par => ancDenies par.segments
    | none => false

private def setSelfProc (w : World) (proc : Proc) : World :=
  { w with procs := { w.procs with table := w.procs.table.insert w.procs.self proc } }

private def finish (w : World) (m : HostMeta) (req : Std.HashMap AbsPath UInt32)
    (errs mayErrs : List FsError) (out : Outcome)
    (onOk : Unit → Option (World × HostMeta)) : Option (World × HostMeta) :=
  let (es, ms) := flushPerms w m req errs mayErrs
  match out with
  | .err e => if es.contains e || ms.contains e then some (w, m) else none
  | _ => if es.isEmpty then onOk () else none

private def failOnly (w : World) (m : HostMeta) (req : Std.HashMap AbsPath UInt32)
    (errs mayErrs : List FsError) (out : Outcome) : Option (World × HostMeta) :=
  finish w m req errs mayErrs out fun _ => none

private def stepStat (w : World) (m : HostMeta) (raw : ByteArray) (follow : Bool)
    (out : Outcome) : Option (World × HostMeta) :=
  match parseCanonical? raw with
  | none => failOnly w m {} [.invalidInput] [] out
  | some p =>
    match resolvePath w m p follow with
    | .err e _ req may => failOnly w m req [e] may out
    | .missing _ _ _ req may => failOnly w m req [.notFound] may out
    | .found child trail req may =>
      match w.fs.nodes.get? child with
      | some (.file data mode) =>
        if trail then failOnly w m req [.notDir] may out
        else finish w m req [] may out fun _ =>
          if out == .info (.file data.size mode) then some (w, m) else none
      | some (.dir mode) =>
        finish w m req [] may out fun _ =>
          if out == .info (.dir mode) then some (w, m) else none
      | some (.symlink target) =>
        finish w m req [] may out fun _ =>
          if out == .info (.symlink target.size) then some (w, m) else none
      | none =>
        match m.others.get? child with
        | some mode =>
          if trail then failOnly w m req [.notDir] may out
          else finish w m req [] may out fun _ =>
            if out == .info (.other mode) then some (w, m) else none
        | none => failOnly w m req [.notFound] may out

private def sideChecks (w : World) (m : HostMeta) (par : AbsPath) (parMode : UInt32)
    (entry : AbsPath) (req : Std.HashMap AbsPath UInt32) (errs may : List FsError) :
    Std.HashMap AbsPath UInt32 × List FsError × List FsError :=
  let req' := addPerm req par 2
  if existsAt w m entry then
    let (e1, m1) := stickyDelete m par parMode entry errs may
    let e2 := if m.mounts.contains entry then pushErr e1 .busy else e1
    (req', e2, m1)
  else (req', errs, may)

private def stepRename (w : World) (m : HostMeta) (proc : Proc) (srcRaw dstRaw : ByteArray)
    (out : Outcome) : Option (World × HostMeta) :=
  match parseCanonical? srcRaw |>.bind splitParentBase?,
        parseCanonical? dstRaw |>.bind splitParentBase? with
  | some (sParSegs, sBase), some (dParSegs, dBase) =>
    match resolveParent w m sParSegs sBase, resolveParent w m dParSegs dBase with
    | .err se sReq sMay, .err de dReq dMay =>
      failOnly w m (mergePerms sReq dReq) (pushErr [se] de) (mergeErrs sMay dMay) out
    | .err se sReq sMay, .ok dPar dMode dBase dReq dMay =>
      let (req, es, ms) := sideChecks w m dPar dMode (childPath dPar dBase)
        (mergePerms sReq dReq) [se] (mergeErrs sMay dMay)
      failOnly w m req es ms out
    | .ok sPar sMode sBase sReq sMay, .err de dReq dMay =>
      let src := childPath sPar sBase
      let e0 := if !existsAt w m src then pushErr [de] .notFound else [de]
      let (req, es, ms) := sideChecks w m sPar sMode src
        (mergePerms sReq dReq) e0 (mergeErrs sMay dMay)
      failOnly w m req es ms out
    | .ok srcPar srcParMode srcBase sReq sMay, .ok dstPar dstParMode dstBase dReq dMay =>
      let req := mergePerms sReq dReq
      let may := mergeErrs sMay dMay
      let src := childPath srcPar srcBase
      let dst := childPath dstPar dstBase
      let srcExists := existsAt w m src
      if src == dst && srcExists then
        let (reqS, eS, mS) := sideChecks w m srcPar srcParMode src {} [] may
        let (se, sm) := flushPerms w m reqS eS mS
        finish w m req [] (mergeErrs sm se) out fun _ =>
          if out == .unit then some (w, m) else none
      else
        let e0 := (if mountOf m srcPar != mountOf m dstPar then [.crossDevice] else []) ++
          (if !srcExists then [.notFound] else [])
        let e1 := if isProperPrefix src dst then pushErr e0 .invalidInput else e0
        let e2 := if srcExists && isProperPrefix dst src then pushErr e1 .notEmpty else e1
        let (req1, e3, m1) := sideChecks w m srcPar srcParMode src req e2 may
        let (req2, e4, m2) := sideChecks w m dstPar dstParMode dst req1 e3 m1
        let srcIsDir := w.fs.nodes.get? src matches some (.dir _)
        let (req3, m3) :=
          if srcIsDir && srcPar != dstPar then
            if m.mounts.contains src then
              (req2, if !m.privileged then pushErr m2 .permissionDenied else m2)
            else (addPerm req2 src 2, m2)
          else (req2, m2)
        let e5 := if srcExists && existsAt w m dst then
          let dstIsDir := w.fs.nodes.get? dst matches some (.dir _)
          let a := if srcIsDir && !dstIsDir then pushErr e4 .notDir else e4
          let b := if !srcIsDir && dstIsDir then pushErr a .isDir else a
          if srcIsDir && dstIsDir && hasChild w m dst then pushErr b .notEmpty else b
        else e4
        finish w m req3 e5 m3 out fun _ => do
          guard (out == .unit)
          let locksCleared := w.fs.locks.fold (init := {}) fun acc k v =>
            if dst.segments.isPrefixOf k.segments then acc else acc.insert k v
          let nodes' := rewriteSubtreeMap src dst (w.fs.nodes.erase dst)
          let others' := rewriteSubtreeMap src dst (m.others.erase dst)
          let locks' := rewriteSubtreeMap src dst locksCleared
          let mounts' := rewriteSubtreeSet src dst m.mounts
          let foreign' := rewriteSubtreeSet src dst (m.foreign.erase dst)
          let (w1, cwdAlive') :=
            if m.cwdAlive && dst == proc.cwd then (w, false)
            else if m.cwdAlive && src.segments.isPrefixOf proc.cwd.segments then
              let newCwd : AbsPath :=
                ⟨dst.segments ++ proc.cwd.segments.drop src.segments.length⟩
              (setSelfProc w { proc with cwd := newCwd }, true)
            else (w, m.cwdAlive)
          let w' := { w1 with fs := { nodes := nodes', locks := locks' } }
          let m' := { m with others := others', mounts := mounts', foreign := foreign',
                             cwdAlive := cwdAlive' }
          some (w', m')
  | _, _ => failOnly w m {} [.invalidInput] [] out

def step (w : World) (m : HostMeta) (op : Op) (out : Outcome)
    (observedMode? : Option UInt32 := none) : Option (World × HostMeta) := do
  guard (w.isValid && m.isValid w)
  let proc ← w.procs.selfProc?
  if !((op matches .writeFile _ _ || op matches .chmod _ _) && out == .unit) then
    guard observedMode?.isNone
  match op with
  | .cwd =>
    if !m.cwdAlive then failOnly w m {} [.notFound] [] out
    else
      let rendered := renderAbsPath proc.cwd
      let may0 := if rendered.size >= pathLimit then [.invalidInput] else []
      let may := if cwdAncestorDenied w m proc.cwd then
        pushErr may0 .permissionDenied else may0
      finish w m {} [] may out fun _ =>
        if out == .bytes rendered then some (w, m) else none
  | .readFile raw =>
    match parseCanonical? raw with
    | none => failOnly w m {} [.invalidInput] [] out
    | some p =>
      match resolvePath w m p true with
      | .err e _ req may => failOnly w m req [e] may out
      | .missing _ _ _ req may => failOnly w m req [.notFound] may out
      | .found child trail req may =>
        match w.fs.nodes.get? child with
        | some (.file data _) =>
          finish w m (addPerm req child 4) (if trail then [.notDir] else []) may out fun _ =>
            if out == .bytes data then some (w, m) else none
        | some (.dir _) => failOnly w m (addPerm req child 4) [.isDir] may out
        | some (.symlink _) => failOnly w m req [.symlinkLoop] may out
        | none =>
          if m.others.contains child then
            failOnly w m (addPerm req child 4)
              (.invalidInput :: if trail then [.notDir] else []) may out
          else failOnly w m req [.notFound] may out
  | .writeFile raw data =>
    match parseCanonical? raw with
    | none => failOnly w m {} [.invalidInput] [] out
    | some p =>
      match resolvePath w m p true with
      | .err e trail req may =>
        failOnly w m req (if trail then pushErr [e] .isDir else [e]) may out
      | .missing par child trail req may =>
        finish w m (addPerm req par 2)
          (if trail then [.isDir, .notFound, .notDir] else []) may out fun _ => do
            guard (out == .unit)
            let created := 0o666 &&& ~~~m.umask
            guard (observedMode?.all (· == created))
            let nodes' := w.fs.nodes.insert child (.file data created)
            let m' := { m with foreign := m.foreign.erase child }
            some ({ w with fs := { w.fs with nodes := nodes' } }, m')
      | .found child trail req may =>
        match w.fs.nodes.get? child with
        | some (.dir _) => failOnly w m (addPerm req child 2) [.isDir] may out
        | some (.file _ oldMode) =>
          let may' := protectedOpen w m child may
          finish w m (addPerm req child 2)
            (if trail then [.isDir, .notDir] else []) may' out fun _ => do
              guard (out == .unit)
              let nm := observedMode?.getD (defaultWriteMode m.privileged oldMode)
              guard (writeFileModeOk m.privileged oldMode nm)
              let nodes' := w.fs.nodes.insert child (.file data nm)
              some ({ w with fs := { w.fs with nodes := nodes' } }, m)
        | some (.symlink _) => failOnly w m req [.symlinkLoop] may out
        | none =>
          if m.others.contains child then
            failOnly w m (addPerm req child 2)
              (.invalidInput :: if trail then [.isDir, .notDir] else [])
              (protectedOpen w m child may) out
          else failOnly w m req [.notFound] may out
  | .mkdir raw =>
    match parseCanonical? raw |>.bind splitParentBase? with
    | none => failOnly w m {} [.invalidInput] [] out
    | some (parSegs, base) =>
      match resolveParent w m parSegs base with
      | .err e req may => failOnly w m req [e] may out
      | .ok par parMode name req may =>
        let child := childPath par name
        finish w m (addPerm req par 2)
          (if existsAt w m child then [.alreadyExists] else []) may out fun _ => do
            guard (out == .unit)
            let mode := (0o777 &&& ~~~m.umask) ||| (parMode &&& 0o2000)
            let nodes' := w.fs.nodes.insert child (.dir mode)
            let m' := { m with foreign := m.foreign.erase child }
            some ({ w with fs := { w.fs with nodes := nodes' } }, m')
  | .unlink raw =>
    match parseCanonical? raw |>.bind splitParentBase? with
    | none => failOnly w m {} [.invalidInput] [] out
    | some (parSegs, base) =>
      match resolveParent w m parSegs base with
      | .err e req may => failOnly w m req [e] may out
      | .ok par parMode name req may =>
        let child := childPath par name
        if !existsAt w m child then failOnly w m (addPerm req par 2) [.notFound] may out
        else
          let (e1, m1) := stickyDelete m par parMode child [] may
          let e2 := if w.fs.nodes.get? child matches some (.dir _) then pushErr e1 .isDir else e1
          let e3 := if m.mounts.contains child then pushErr e2 .busy else e2
          finish w m (addPerm req par 2) e3 m1 out fun _ => do
            guard (out == .unit)
            let fs' := { nodes := w.fs.nodes.erase child, locks := w.fs.locks.erase child }
            let m' := { m with others := m.others.erase child, foreign := m.foreign.erase child }
            some ({ w with fs := fs' }, m')
  | .rmdir raw =>
    match parseCanonical? raw |>.bind splitParentBase? with
    | none => failOnly w m {} [.invalidInput] [] out
    | some (parSegs, base) =>
      match resolveParent w m parSegs base with
      | .err e req may => failOnly w m req [e] may out
      | .ok par parMode name req may =>
        let child := childPath par name
        if !existsAt w m child then failOnly w m (addPerm req par 2) [.notFound] may out
        else
          let (e1, m1) := stickyDelete m par parMode child [] may
          let isDir := w.fs.nodes.get? child matches some (.dir _)
          let e2 := if !isDir then pushErr e1 .notDir else e1
          let e3 := if m.mounts.contains child then pushErr e2 .busy else e2
          let e4 := if hasChild w m child then pushErr e3 .notEmpty else e3
          finish w m (addPerm req par 2) e4 m1 out fun _ => do
            guard (out == .unit)
            let fs' := { nodes := w.fs.nodes.erase child, locks := w.fs.locks.erase child }
            let alive' := if m.cwdAlive && child == proc.cwd then false else m.cwdAlive
            let m' := { m with foreign := m.foreign.erase child, cwdAlive := alive' }
            some ({ w with fs := fs' }, m')
  | .rename srcRaw dstRaw => stepRename w m proc srcRaw dstRaw out
  | .listDir raw =>
    match parseCanonical? raw with
    | none => failOnly w m {} [.invalidInput] [] out
    | some p =>
      match resolvePath w m p true with
      | .err e _ req may => failOnly w m req [e] may out
      | .missing _ _ _ req may => failOnly w m req [.notFound] may out
      | .found child _ req may =>
        match w.fs.nodes.get? child with
        | some (.dir _) =>
          finish w m (addPerm req child 4) [] may out fun _ =>
            match out with
            | .entries names =>
              if isPermOfSet names (immediateNames w m child) then some (w, m) else none
            | _ => none
        | _ => failOnly w m (addPerm req child 4) [.notDir] may out
  | .stat raw => stepStat w m raw true out
  | .lstat raw => stepStat w m raw false out
  | .symlink target rawLink =>
    if !validateSymlinkTarget target then failOnly w m {} [.invalidInput] [] out
    else match parseCanonical? rawLink |>.bind splitParentBase? with
    | none => failOnly w m {} [.invalidInput] [] out
    | some (parSegs, base) =>
      match resolveParent w m parSegs base with
      | .err e req may => failOnly w m req [e] may out
      | .ok par _ name req may =>
        let child := childPath par name
        finish w m (addPerm req par 2)
          (if existsAt w m child then [.alreadyExists] else []) may out fun _ => do
            guard (out == .unit)
            let nodes' := w.fs.nodes.insert child (.symlink target)
            let m' := { m with foreign := m.foreign.erase child }
            some ({ w with fs := { w.fs with nodes := nodes' } }, m')
  | .readLink raw =>
    match parseCanonical? raw with
    | none => failOnly w m {} [.invalidInput] [] out
    | some p =>
      match resolvePath w m p false with
      | .err e _ req may => failOnly w m req [e] may out
      | .missing _ _ _ req may => failOnly w m req [.notFound] may out
      | .found child _ req may =>
        match w.fs.nodes.get? child with
        | some (.symlink target) =>
          finish w m req [] may out fun _ =>
            if out == .bytes target then some (w, m) else none
        | some (.file _ _) | some (.dir _) =>
          failOnly w m req [.invalidInput] may out
        | none =>
          if m.others.contains child then failOnly w m req [.invalidInput] may out
          else failOnly w m req [.notFound] may out
  | .chmod raw mode =>
    if mode > modeBitsMask then failOnly w m {} [.invalidInput] [] out
    else match parseCanonical? raw with
    | none => failOnly w m {} [.invalidInput] [] out
    | some p =>
      match resolvePath w m p true with
      | .err e _ req may => failOnly w m req [e] may out
      | .missing _ _ _ req may => failOnly w m req [.notFound] may out
      | .found child trail req may =>
        let permErrs := if !m.privileged && !isOwned m child then [.permissionDenied] else []
        let applyMode (update : UInt32 → World × HostMeta) : Unit → Option (World × HostMeta) :=
          fun _ => do
            guard (out == .unit)
            let actual := observedMode?.getD mode
            guard (chmodModeOk m.privileged mode actual)
            some (update actual)
        match w.fs.nodes.get? child with
        | some (.file data _) =>
          if trail then failOnly w m req (pushErr permErrs .notDir) may out
          else finish w m req permErrs may out <| applyMode fun actual =>
            ({ w with fs := { w.fs with nodes := w.fs.nodes.insert child (.file data actual) } }, m)
        | some (.dir _) =>
          finish w m req permErrs may out <| applyMode fun actual =>
            ({ w with fs := { w.fs with nodes := w.fs.nodes.insert child (.dir actual) } }, m)
        | some (.symlink _) => failOnly w m req [.symlinkLoop] may out
        | none =>
          if m.others.contains child then
            if trail then failOnly w m req (pushErr permErrs .notDir) may out
            else finish w m req permErrs may out <| applyMode fun actual =>
              (w, { m with others := m.others.insert child actual })
          else failOnly w m req [.notFound] may out

end LeanSweProofs.Io.Fs.Model
