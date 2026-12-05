import AuditCommon

open Lean

private def allowedAxioms : Std.HashSet Name :=
  ({} : Std.HashSet Name)
    |>.insert ``propext
    |>.insert ``Classical.choice
    |>.insert ``Quot.sound

private def peelLams : Nat → Expr → Option Expr
  | 0, e => some e
  | k + 1, .lam _ _ b _ => peelLams k b
  | _, _ => none

private def bvarRange (hi count : Nat) : Array Expr := Id.run do
  let mut out := Array.emptyWithCapacity count
  for k in [0 : count] do
    out := out.push (.bvar (hi - k))
  return out

private def hasExpectedBvars (args : Array Expr) (start hi count : Nat) : Bool := Id.run do
  for k in [0 : count] do
    if args[start + k]? != some (.bvar (hi - k)) then return false
  return true

private def isValidCtorIdxAlts (localConsts : Std.HashMap Name ConstantInfo) (args : Array Expr)
    (start : Nat) (ctors : List Name) : Bool := Id.run do
  let mut k : Nat := 0
  for ctor in ctors do
    let some (.ctorInfo cv) := localConsts.get? ctor | return false
    let some alt := args[start + k]? | return false
    if peelLams cv.numFields alt != some (.lit (.natVal k)) then return false
    k := k + 1
  return true

private def isSameModInduct (env : Environment) (modIdx : Nat)
    (localConsts : Std.HashMap Name ConstantInfo) (p : Name) : Option (InductiveVal × Level) := do
  guard (p != .anonymous && env.getModuleIdxFor? p == some modIdx)
  let some (.inductInfo iv) := localConsts.get? p | none
  guard (!iv.isUnsafe && iv.numCtors != 1 && !Lean.Compiler.LCNF.isRuntimeBuiltinType iv.name)
  let some (_, .sort u) := AuditCommon.whnfPeel env false {} 0 iv.type | none
  guard (!u.isAlwaysZero && (u.isNeverZero || iv.numCtors == 0))
  return (iv, u)

private def isValidCtorIdxPair (env : Environment) (modIdx : Nat)
    (localConsts : Std.HashMap Name ConstantInfo) (p : Name) : Bool :=
  match isSameModInduct env modIdx localConsts p with
  | none => false
  | some (iv, u) =>
    let ctorName := Name.str p "ctorIdx"
    let implName := Name.str ctorName "_impl"
    match localConsts.get? ctorName, localConsts.get? implName with
    | some (.defnInfo dv), some (.defnInfo impl) =>
      let n := iv.numParams + iv.numIndices + 1
      let us := iv.levelParams.map Level.param
      let headerOk :=
        (Lean.declRangeExt.find? env ctorName).isNone &&
        (Lean.declRangeExt.find? env implName).isNone &&
        dv.safety == .safe && impl.safety == .unsafe &&
        dv.levelParams == iv.levelParams && impl.levelParams == iv.levelParams &&
        dv.type == impl.type
      let indApp := mkAppN (.const iv.name us) (bvarRange (n - 1) (iv.numParams + iv.numIndices))
      let implOk := match peelLams n impl.value with
        | some (.app (.app (.const tag [uTag]) ty) (.bvar 0)) =>
          tag == ``getObjTagNat && ty == indApp && uTag.normalize == u.normalize
        | _ => false
      let dvOk := match peelLams n dv.value with
        | some body =>
          let args := body.getAppArgs
          let pN := iv.numParams
          let iN := iv.numIndices
          body.getAppFn == .const (Name.str iv.name "casesOn") (.succ .zero :: us) &&
          args.size == pN + 1 + iN + 1 + iv.numCtors &&
          iv.ctors.length == iv.numCtors &&
          hasExpectedBvars args 0 (n - 1) pN &&
          (args[pN]?.bind (peelLams (iN + 1))) == some (.const ``Nat []) &&
          hasExpectedBvars args (pN + 1) iN iN &&
          args[pN + 1 + iN]? == some (.bvar 0) &&
          isValidCtorIdxAlts localConsts args (pN + 2 + iN) iv.ctors
        | none => false
      headerOk && implOk && dvOk
    | _, _ => false

private def isCompilerCtorIdxImpl (env : Environment) (modIdx : Nat)
    (localConsts : Std.HashMap Name ConstantInfo) (c : ConstantInfo) : Bool :=
  match c.name with
  | .str (.str p "ctorIdx") "_impl" => isValidCtorIdxPair env modIdx localConsts p
  | _ => false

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
private def csimpEntries (env : Environment) (i : Nat) :
    Array (ScopedEnvExtension.Entry Lean.Compiler.CSimp.Entry) :=
  let ext := Lean.Compiler.CSimp.ext.ext
  ext.getModuleEntries env i ++ ext.getModuleIREntries env i

private def collectCSimpTargets (env : Environment) : Std.HashSet Name := Id.run do
  let mut targets : Std.HashSet Name := {}
  for i in [0 : env.header.moduleNames.size] do
    for entry in csimpEntries env i do
      match entry with
      | .global e | .scoped _ e => targets := targets.insert e.fromDeclName
  return targets

private def checkEnv (env : Environment) : Nat × Nat × Array String := Id.run do
  let csimpTargets := collectCSimpTargets env
  let mut errors : Array String := #[]
  let mut safeCache : Std.HashSet Name := {}
  let mut modCount : Nat := 0
  let mut constCount : Nat := 0
  for h : i in [0 : env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if !AuditCommon.isProjectMod m then continue
    modCount := modCount + 1
    if !(csimpEntries env i).isEmpty then
      errors := errors.push s!"FORBIDDEN_CSIMP: module {m}"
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
      if csimpTargets.contains c.name then
        errors := errors.push s!"FORBIDDEN_CSIMP: {c.name} in {m}"
      if c.isUnsafe && !isCompilerCtorIdxImpl env i localConsts c then
        errors := errors.push s!"FORBIDDEN_UNSAFE: {c.name} in {m}"
    let expExt := Lean.exportAttr.ext
    let expEntries := expExt.getModuleEntries env i ++ expExt.getModuleIREntries env i
    for (name, _) in AuditCommon.dedupModulePairs expEntries do
      errors := errors.push s!"FORBIDDEN_EXPORT: {name} in {m}"
    let implExt := Lean.Compiler.implementedByAttr.ext
    let implEntries := implExt.getModuleEntries env i ++ implExt.getModuleIREntries env i
    for (name, impl) in AuditCommon.dedupModulePairs implEntries do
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
