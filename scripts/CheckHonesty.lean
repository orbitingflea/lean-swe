import AuditCommon

open Lean

private def allowedAxioms : Std.HashSet Name :=
  ({} : Std.HashSet Name)
    |>.insert ``propext
    |>.insert ``Classical.choice
    |>.insert ``Quot.sound

private def dedupModulePairs (pairs : Array (Name × Name)) : Array (Name × Name) := Id.run do
  let mut seen : Std.HashSet (Name × Name) := {}
  let mut out : Array (Name × Name) := #[]
  for p in pairs do
    if !seen.contains p then
      seen := seen.insert p
      out := out.push p
  return out.qsort fun a b =>
    if a.1 != b.1 then a.1.toString < b.1.toString else a.2.toString < b.2.toString

private def peelLams : Nat → Expr → Option Expr
  | 0, e => some e
  | k + 1, .lam _ _ b _ => peelLams k b
  | _, _ => none

private def isValidCtorIdxPair (env : Environment) (modIdx : Nat)
    (localConsts : Std.HashMap Name ConstantInfo) (p : Name) : Bool :=
  let bvars hi count := (Array.range count).map fun k => Expr.bvar (hi - k)
  let ctorName := Name.str p "ctorIdx"
  let implName := Name.str ctorName "_impl"
  let ok? : Option Unit := do
    guard (p != .anonymous && env.getModuleIdxFor? p == some modIdx)
    let some (.inductInfo iv) := localConsts.get? p | failure
    guard (!iv.isUnsafe && iv.numCtors != 1 && iv.ctors.length == iv.numCtors)
    let (_, .sort u) ← AuditCommon.whnfPeel env false {} 0 iv.type | failure
    guard (!u.isAlwaysZero && (u.isNeverZero || iv.numCtors == 0))
    let some (.defnInfo dv) := localConsts.get? ctorName | failure
    let some (.defnInfo impl) := localConsts.get? implName | failure
    guard ((Lean.declRangeExt.find? env ctorName).isNone &&
      (Lean.declRangeExt.find? env implName).isNone &&
      dv.safety == .safe && impl.safety == .unsafe &&
      dv.levelParams == iv.levelParams && impl.levelParams == iv.levelParams &&
      dv.type == impl.type)
    let pN := iv.numParams
    let iN := iv.numIndices
    let n := pN + iN + 1
    let us := iv.levelParams.map Level.param
    let indApp := mkAppN (.const iv.name us) (bvars (n - 1) (pN + iN))
    let .app (.app (.const tag [uTag]) ty) (.bvar 0) ← peelLams n impl.value | failure
    guard (tag == ``getObjTagNat && ty == indApp && uTag.normalize == u.normalize)
    let body ← peelLams n dv.value
    let args := body.getAppArgs
    guard (body.getAppFn == .const (Name.str iv.name "casesOn") (.succ .zero :: us) &&
      args.size == pN + iN + 2 + iv.numCtors &&
      args.extract 0 pN == bvars (n - 1) pN &&
      (args[pN]?.bind (peelLams (iN + 1))) == some (.const ``Nat []) &&
      args.extract (pN + 1) (pN + 1 + iN) == bvars iN iN &&
      args[pN + 1 + iN]? == some (.bvar 0))
    for (ctor, k) in iv.ctors.zipIdx do
      let some (.ctorInfo cv) := localConsts.get? ctor | failure
      guard (cv.cidx == k &&
        (args[pN + 2 + iN + k]?.bind (peelLams cv.numFields)) == some (.lit (.natVal k)))
  ok?.isSome

private def findBadAxiom (env : Environment) (root : ConstantInfo) :
    StateM (Std.HashSet Name) (Option Name) := do
  let safe ← get
  let mut work := AuditCommon.constRefs root
  let mut seen : Std.HashSet Name := {}
  let mut bad? : Option Name := none
  while !work.isEmpty && bad?.isNone do
    let cur := work.back!
    work := work.pop
    if allowedAxioms.contains cur || safe.contains cur || seen.contains cur then continue
    seen := seen.insert cur
    let some ci := env.find? cur | do
      bad? := some cur
      break
    if ci matches .axiomInfo _ then
      bad? := some cur
      break
    for u in AuditCommon.constRefs ci do
      if !seen.contains u && !safe.contains u then work := work.push u
  if bad?.isSome then return bad?
  modify fun s => seen.fold (init := s) fun acc n => acc.insert n
  return none

-- Lean discards `@[local csimp]` entries before `.olean` serialization after same-file use.
private def checkEnv (env : Environment) : Nat × Nat × Array String := Id.run do
  let mut errors : Array String := #[]
  let mut safeCache : Std.HashSet Name := {}
  let mut modCount : Nat := 0
  let mut constCount : Nat := 0
  for h : i in [0 : env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if !AuditCommon.isProjectMod m then continue
    modCount := modCount + 1
    let mut seenCSimp : Std.HashSet Name := {}
    let mut csimpTargets : Array Name := #[]
    for entry in AuditCommon.modExtEntries Lean.Compiler.CSimp.ext.ext env i do
      let target := match entry with | .global e | .scoped _ e => e.fromDeclName
      if !seenCSimp.contains target then
        seenCSimp := seenCSimp.insert target
        csimpTargets := csimpTargets.push target
    for target in csimpTargets.qsort (·.toString < ·.toString) do
      errors := errors.push s!"FORBIDDEN_CSIMP: {target} in {m}"
    let some md := env.header.moduleData[i]? | continue
    let mut localConsts : Std.HashMap Name ConstantInfo :=
      Std.HashMap.emptyWithCapacity md.constants.size
    for c in md.constants do
      localConsts := localConsts.insert c.name c
    for c in md.constants do
      constCount := constCount + 1
      if c matches .axiomInfo _ then
        errors := errors.push s!"CUSTOM_AXIOM: {c.name} in {m}"
      else
        let (badAx?, nextSafe) := (findBadAxiom env c).run safeCache
        safeCache := nextSafe
        if let some b := badAx? then
          errors := errors.push s!"UNALLOWED_AXIOM: {c.name} in {m} uses {b}"
      if c.isUnsafe then
        let ok := match c.name with
          | .str (.str p "ctorIdx") "_impl" => isValidCtorIdxPair env i localConsts p
          | _ => false
        if !ok then
          errors := errors.push s!"FORBIDDEN_UNSAFE: {c.name} in {m}"
    for (name, _) in dedupModulePairs (AuditCommon.modExtEntries Lean.exportAttr.ext env i) do
      errors := errors.push s!"FORBIDDEN_EXPORT: {name} in {m}"
    let implEntries := AuditCommon.modExtEntries Lean.Compiler.implementedByAttr.ext env i
    for (name, impl) in dedupModulePairs implEntries do
      let implOk := match name with
        | .str p "ctorIdx" =>
          impl == Name.str name "_impl" && isValidCtorIdxPair env i localConsts p
        | _ => false
      if !implOk then
        errors := errors.push s!"FORBIDDEN_IMPLEMENTED_BY: {name} -> {impl} in {m}"
  return (modCount, constCount, errors)

unsafe def main (args : List String) : IO UInt32 := do
  let some env ← AuditCommon.loadProjectEnv args | return 1
  let (modCount, constCount, errors) := checkEnv env
  IO.println s!"CHECK_HONESTY: modules={modCount} constants={constCount} errors={errors.size}"
  for err in errors do IO.eprintln err
  return if errors.isEmpty then 0 else 1
