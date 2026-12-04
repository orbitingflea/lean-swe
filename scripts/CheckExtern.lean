import AuditCommon

/-!
Verify `@[extern]` boundary placement, per-package symbol prefixes, and pure-package `IO`
isolation across compiled `LeanSwe` and `LeanSweProofs` modules. Every `@[extern]` declaration
must be a module-private `opaque` (without `_unsafe_rec`) in `<Pkg>.Interface` for a manifest
package with `external_boundary == true`, use only `all`/`c` standard ASCII symbols prefixed with
`leanswe_<pkg_lower>_` plus a non-empty suffix (with pairwise non-overlapping prefixes across
`external_boundary == true` packages), and return `IO` or `BaseIO` (final parameter
`ST.Internal.Void IO.RealWorld`). Declarations inside `LeanSwe.*` modules of packages with
`external_boundary == false` must not transitively reference `IO.RealWorld`.
-/

open Lean Meta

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

private def usesRealWorld (env : Environment) (root : ConstantInfo) :
    StateM (Std.HashSet Name × Std.HashSet Name) Bool := do
  let (safe, impure) ← get
  let mut work := AuditCommon.constRefs root
  let mut seen : Std.HashSet Name := {}
  while !work.isEmpty do
    let cur := work.back!
    work := work.pop
    if cur == ``IO.RealWorld || impure.contains cur then
      modify fun (s, imp) => (s, imp.insert root.name)
      return true
    if safe.contains cur || seen.contains cur then continue
    seen := seen.insert cur
    if let some ci := env.find? cur then
      for u in AuditCommon.constRefs ci do
        if !safe.contains u && !seen.contains u then work := work.push u
  modify fun (s, imp) => (seen.fold (init := s) fun acc n => acc.insert n, imp)
  return false

private def isConstWhnf (e : Expr) (name : Name) : MetaM Bool := do
  let e := e.consumeMData
  if e.isConstOf name then return true
  return (← withTransparency .reducible (whnf e)).consumeMData.isConstOf name

private def isIoOrBaseIoRet (ty : Expr) : MetaM Bool :=
  forallTelescopeReducing ty fun xs ret => do
    let lastWorld ←
      if h : xs.size > 0 then
        let lastTy ← inferType xs[xs.size - 1]
        let lt := (← withTransparency .reducible (whnf lastTy)).consumeMData
        if lt.isAppOfArity ``ST.Internal.Void 1 then isConstWhnf (lt.getArg! 0) ``IO.RealWorld
        else pure false
      else pure false
    if !lastWorld then return false
    let r := (← whnf ret).consumeMData
    if r.isAppOfArity ``EST.Out 3 then
      return (← isConstWhnf (r.getArg! 0) ``IO.Error) &&
        (← isConstWhnf (r.getArg! 1) ``IO.RealWorld)
    else if r.isAppOfArity ``ST.Out 2 then
      isConstWhnf (r.getArg! 0) ``IO.RealWorld
    else
      return false

private def checkExternDecl (env : Environment) (localConsts : Std.HashMap Name ConstantInfo)
    (manifest : Std.HashMap Name AuditCommon.PkgEntry) (manifestPkgs : Array Name)
    (m : Name) (c : ConstantInfo) (ed : ExternAttrData) : MetaM (Option String) := do
  let invalid (reason : String) := some s!"INVALID_EXTERN: {c.name} in {m} ({reason})"
  if m.getRoot != `LeanSwe then return invalid "not in LeanSwe"
  let some pkg := AuditCommon.pkgOf manifestPkgs m | return invalid "undeclared package"
  if (manifest.get? pkg).map (·.extBoundary) != some true then
    return invalid s!"package {pkg} lacks external_boundary=true"
  if m != Name.str pkg "Interface" then return invalid s!"must live in {Name.str pkg "Interface"}"
  if Lean.privatePrefix? c.name != some (Name.mkNum (Lean.privateHeader ++ m) 0) then
    return invalid "must be module-private"
  if !(c matches .opaqueInfo _) then return invalid "must be opaque"
  let unsafeRec := Name.str c.name "_unsafe_rec"
  if localConsts.contains unsafeRec || env.contains unsafeRec then
    return invalid "cannot be partial"
  let some pfx := externPrefixFor pkg | return invalid "invalid extern symbol"
  if let some symErr := checkExternSyms m c.name pfx ed then return some symErr
  if !(← isIoOrBaseIoRet c.type) then return invalid "must return IO or BaseIO"
  return none

private def checkEnv (env : Environment) (manifest : Std.HashMap Name AuditCommon.PkgEntry) :
    IO (Nat × Nat × Array String) := do
  let manifestPkgs := manifest.keysArray.qsort (·.toString < ·.toString)
  let ctx : Core.Context := {
    fileName := "<CheckExtern>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 8192
  }
  let (res, _) ← (MetaM.run' do
    let mut errs : Array String := checkPrefixOverlaps manifest manifestPkgs
    let mut rwCache : Std.HashSet Name × Std.HashSet Name := ({}, {})
    let mut modsN : Nat := 0
    let mut extN : Nat := 0
    for h : i in [0 : env.header.moduleNames.size] do
      let m := env.header.moduleNames[i]
      if !AuditCommon.isProjectMod m then continue
      modsN := modsN + 1
      let some md := env.header.moduleData[i]? | continue
      if m.getRoot == `LeanSwe then
        if let some pkg := AuditCommon.pkgOf manifestPkgs m then
          if (manifest.get? pkg).map (·.extBoundary) == some false then
            for c in md.constants do
              let (hit, nextCache) := (usesRealWorld env c).run rwCache
              rwCache := nextCache
              if hit then
                errs := errs.push s!"FORBIDDEN_PURE_IO: {c.name} in {m} (uses IO.RealWorld)"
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
          if let some err ← checkExternDecl env localConsts manifest manifestPkgs m c ed then
            errs := errs.push err
    return (modsN, extN, errs)).toIO ctx { env }
  return res

/-- Entry point for `CheckExtern`. -/
unsafe def main (args : List String) : IO UInt32 := do
  let some env ← AuditCommon.loadProjectEnv args | return 1
  let manifest ← match ← AuditCommon.loadManifest with
    | .ok m => pure m
    | .error msg =>
      IO.eprintln msg
      return 1
  try
    let (modCount, extCount, errors) ← checkEnv env manifest
    IO.println s!"CHECK_EXTERN: modules={modCount} externs={extCount} errors={errors.size}"
    for err in errors do IO.eprintln err
    return if errors.isEmpty then 0 else 1
  catch e =>
    IO.eprintln e
    return 1
