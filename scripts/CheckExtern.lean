import AuditCommon

/-!
Verify `@[extern]` boundary placement and signatures across compiled `LeanSwe` and
`LeanSweProofs` modules. Every `@[extern]` declaration must be a module-private `opaque`
(without `_unsafe_rec`) in `<Pkg>.Interface` for a manifest package with
`external_boundary == true`, use only `all`/`c` standard ASCII symbols prefixed with
`leanswe_` (length > 8), and return `IO` or `BaseIO`
(final parameter `ST.Internal.Void IO.RealWorld`).
-/

open Lean Meta

private def hasValidExternSyms (ed : ExternAttrData) : Bool :=
  !ed.entries.isEmpty &&
    ed.entries.all fun
      | .standard backend sym =>
        (backend == `all || backend == `c) &&
        sym.startsWith "leanswe_" &&
        sym.length > 8 &&
        sym.all AuditCommon.isAsciiIdentChar
      | _ => false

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
  if m.getRoot != `LeanSwe then return some "not in LeanSwe"
  let some pkg := AuditCommon.pkgOf manifestPkgs m | return some "undeclared package"
  if (manifest.get? pkg).map (·.extBoundary) != some true then
    return some s!"package {pkg} lacks external_boundary=true"
  if m != Name.str pkg "Interface" then return some s!"must live in {Name.str pkg "Interface"}"
  if Lean.privatePrefix? c.name != some (Name.mkNum (Lean.privateHeader ++ m) 0) then
    return some "must be module-private"
  if !(c matches .opaqueInfo _) then return some "must be opaque"
  let unsafeRec := Name.str c.name "_unsafe_rec"
  if localConsts.contains unsafeRec || env.contains unsafeRec then return some "cannot be partial"
  if !hasValidExternSyms ed then return some "invalid extern symbol"
  if !(← isIoOrBaseIoRet c.type) then return some "must return IO or BaseIO"
  return none

private def checkEnv (env : Environment) (manifest : Std.HashMap Name AuditCommon.PkgEntry) :
    IO (Nat × Nat × Array String) := do
  let manifestPkgs := manifest.keysArray.qsort (·.toString < ·.toString)
  let ctx : Core.Context := {
    fileName := "<CheckExtern>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 8192
  }
  let (res, _) ← (MetaM.run' do
    let mut errs : Array String := #[]
    let mut modsN : Nat := 0
    let mut extN : Nat := 0
    for h : i in [0 : env.header.moduleNames.size] do
      let m := env.header.moduleNames[i]
      if !AuditCommon.isProjectMod m then continue
      modsN := modsN + 1
      let some md := env.header.moduleData[i]? | continue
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
          if let some reason ← checkExternDecl env localConsts manifest manifestPkgs m c ed then
            errs := errs.push s!"INVALID_EXTERN: {name} in {m} ({reason})"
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
