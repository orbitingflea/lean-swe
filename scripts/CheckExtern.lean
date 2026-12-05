import AuditCommon

open Lean

private def externPrefixFor (pkg : Name) : Option String :=
  match pkg with
  | .str _ seg => if seg.isEmpty then none else some s!"leanswe_{seg.toLower}_"
  | _ => none

private def checkPrefixOverlaps (manifest : Std.HashMap Name AuditCommon.PkgEntry)
    (manifestPkgs : Array Name) : Array String := Id.run do
  let mut pfxs : Array (Name × String) := #[]
  let mut errs : Array String := #[]
  for pkg in manifestPkgs do
    if (manifest.getD pkg {}).extBoundary then
      match externPrefixFor pkg with
      | some pfx => pfxs := pfxs.push (pkg, pfx)
      | none => errs := errs.push s!"EXTERN_BAD_PREFIX: {pkg} (cannot derive extern prefix)"
  for h1 : i in [0 : pfxs.size] do
    let (p1, x1) := pfxs[i]
    for h2 : j in [i + 1 : pfxs.size] do
      let (p2, x2) := pfxs[j]
      if x1.startsWith x2 || x2.startsWith x1 then
        errs := errs.push s!"OVERLAPPING_EXTERN_PREFIX: {p1} ('{x1}') and {p2} ('{x2}')"
  return errs

private def checkExternSyms (m name : Name) (pfx : String) (ed : ExternAttrData) : Option String :=
  if ed.entries.isEmpty then some s!"INVALID_EXTERN: {name} in {m} (invalid extern symbol)"
  else ed.entries.findSome? fun
    | .standard backend sym =>
      if (backend != `all && backend != `c) || !sym.all AuditCommon.isAsciiIdentChar then
        some s!"INVALID_EXTERN: {name} in {m} (invalid extern symbol)"
      else if !sym.startsWith pfx || sym.length <= pfx.length then
        some s!"EXTERN_BAD_PREFIX: {name} in {m} ('{sym}' must match '{pfx}<name>')"
      else none
    | _ => some s!"INVALID_EXTERN: {name} in {m} (invalid extern symbol)"

private def impurePrimitives : Std.HashSet Name :=
  ({} : Std.HashSet Name)
    |>.insert ``IO.RealWorld
    |>.insert ``dbgTrace
    |>.insert ``dbgSleep
    |>.insert ``dbgStackTrace
    |>.insert ``dbgTraceIfShared
    |>.insert ``Task.spawn
    |>.insert ``Task.map
    |>.insert ``Task.bind
    |>.insert ``System.Platform.Internal.getHardwareConcurrency

private def findImpureRef (env : Environment) (root : ConstantInfo) :
    StateM (Std.HashSet Name × Std.HashMap Name Name) (Option Name) := do
  let (safe, impure) ← get
  if let some hit := impure.get? root.name then return some hit
  let mut work := AuditCommon.constRefs root
  let mut seen : Std.HashSet Name := {}
  while !work.isEmpty do
    let cur := work.back!
    work := work.pop
    let hit? := if impurePrimitives.contains cur then some cur else impure.get? cur
    if let some hit := hit? then
      modify fun (s, imp) => (s, imp.insert root.name hit)
      return some hit
    if safe.contains cur || seen.contains cur then continue
    seen := seen.insert cur
    if let some ci := env.find? cur then
      for u in AuditCommon.constRefs ci do
        if !safe.contains u && !seen.contains u then work := work.push u
  modify fun (s, imp) => (seen.fold (init := s) fun acc n => acc.insert n, imp)
  return none

private def isIoOrBaseIoRet (env : Environment) (ty : Expr) : Bool :=
  match AuditCommon.whnfPeel env false {} 0 ty with
  | none => false
  | some (lctx, ret) =>
    let last? := if lctx.decls.size > 0 then lctx.lastDecl else none
    let world := Expr.const ``IO.RealWorld []
    let tok := Expr.app (.const ``ST.Internal.Void []) world
    match last? with
    | none => false
    | some last =>
      if !Lean.Kernel.isDefEqGuarded env lctx last.type tok then false
      else
        let r := ret.consumeMData
        if r.isAppOfArity ``EST.Out 3 then
          Lean.Kernel.isDefEqGuarded env lctx (r.getArg! 0) (.const ``IO.Error []) &&
            Lean.Kernel.isDefEqGuarded env lctx (r.getArg! 1) world
        else if r.isAppOfArity ``ST.Out 2 then
          Lean.Kernel.isDefEqGuarded env lctx (r.getArg! 0) world
        else false

private def checkExternDecl (env : Environment) (localConsts : Std.HashMap Name ConstantInfo)
    (manifest : Std.HashMap Name AuditCommon.PkgEntry) (manifestPkgs : Array Name)
    (m : Name) (c : ConstantInfo) (ed : ExternAttrData) : Option String :=
  let invalid (reason : String) := some s!"INVALID_EXTERN: {c.name} in {m} ({reason})"
  if m.getRoot != `LeanSwe then invalid "not in LeanSwe"
  else match AuditCommon.pkgOf manifestPkgs m with
  | none => invalid "undeclared package"
  | some pkg =>
    if (manifest.get? pkg).map (·.extBoundary) != some true then
      invalid s!"package {pkg} lacks external_boundary=true"
    else if m != Name.str pkg "Interface" then
      invalid s!"must live in {Name.str pkg "Interface"}"
    else if Lean.privatePrefix? c.name != some (Name.mkNum (Lean.privateHeader ++ m) 0) then
      invalid "must be module-private"
    else if !(c matches .opaqueInfo _) then invalid "must be opaque"
    else
      let unsafeRec := Name.str c.name "_unsafe_rec"
      if localConsts.contains unsafeRec || env.contains unsafeRec then invalid "cannot be partial"
      else match externPrefixFor pkg with
      | none => invalid "invalid extern symbol"
      | some pfx =>
        if let some symErr := checkExternSyms m c.name pfx ed then some symErr
        else if !isIoOrBaseIoRet env c.type then invalid "must return IO or BaseIO"
        else none

private def checkEnv (env : Environment) (manifest : Std.HashMap Name AuditCommon.PkgEntry) :
    Nat × Nat × Array String := Id.run do
  let manifestPkgs := manifest.keysArray.qsort (·.toString < ·.toString)
  let mut errs : Array String := checkPrefixOverlaps manifest manifestPkgs
  let mut rwCache : Std.HashSet Name × Std.HashMap Name Name := ({}, {})
  let mut modsN : Nat := 0
  let mut extN : Nat := 0
  for h : i in [0 : env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if !AuditCommon.isProjectMod m then continue
    modsN := modsN + 1
    let some md := env.header.moduleData[i]? | continue
    if m.getRoot == `LeanSwe then
      let isExtBoundary := match AuditCommon.pkgOf manifestPkgs m with
        | some pkg => (manifest.get? pkg).map (·.extBoundary) == some true
        | none => false
      if !isExtBoundary then
        for c in md.constants do
          let (hit?, nextCache) := (findImpureRef env c).run rwCache
          rwCache := nextCache
          if let some hit := hit? then
            errs := errs.push s!"FORBIDDEN_PURE_IO: {c.name} in {m} (uses {hit})"
    let entries :=
      (Lean.externAttr.ext.getModuleEntries env i).qsort (·.1.toString < ·.1.toString)
    if entries.isEmpty then continue
    let mut localConsts : Std.HashMap Name ConstantInfo :=
      Std.HashMap.emptyWithCapacity md.constants.size
    for c in md.constants do
      localConsts := localConsts.insert c.name c
    for (name, ed) in entries do
      extN := extN + 1
      match localConsts.get? name with
      | none => errs := errs.push s!"INVALID_EXTERN: {name} in {m} (not declared in module)"
      | some c =>
        if let some err := checkExternDecl env localConsts manifest manifestPkgs m c ed then
          errs := errs.push err
  return (modsN, extN, errs)

unsafe def main (args : List String) : IO UInt32 := do
  let some env ← AuditCommon.loadProjectEnv args | return 1
  let manifest ← match ← AuditCommon.loadManifest with
    | .ok m => pure m
    | .error msg =>
      IO.eprintln msg
      return 1
  let (modCount, extCount, errors) := checkEnv env manifest
  IO.println s!"CHECK_EXTERN: modules={modCount} externs={extCount} errors={errors.size}"
  for err in errors do IO.eprintln err
  return if errors.isEmpty then 0 else 1
