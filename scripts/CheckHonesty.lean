import AuditCommon

/-!
Audit compiled `.olean` honesty across all `LeanSwe` and `LeanSweProofs` modules.
Rejects custom axioms, transitive non-standard axioms (allowing only `propext`,
`Classical.choice`, and `Quot.sound`), persistent and scoped `@[csimp]` recorded in
`Lean.Compiler.CSimp.ext`, per-module `@[export]`, `unsafe`, and per-module
`@[implemented_by]`.

Scope boundaries:
- Audited from compiled `.olean` artifacts only; does not re-parse `.lean` source files
  for elaboration-only `@[local csimp]`, which Lean discards before `.olean` serialization
  (covered by code review).
- Compiler-generated `*.ctorIdx` / `*.ctorIdx._impl` allowlist verifies missing
  `declRangeExt`, safe `ctorIdx` mapping to `ctorIdx._impl`, and a safe same-module
  `.inductInfo` parent with `numCtors != 1`; does not reconstruct full kernel binder ASTs
  or verify that a `Prop` inductive originally emitted `_impl`.
-/

open Lean

private def allowedAxioms : Std.HashSet Name :=
  ({} : Std.HashSet Name)
    |>.insert ``propext
    |>.insert ``Classical.choice
    |>.insert ``Quot.sound

private def isProjectMod (m : Name) : Bool :=
  m.getRoot == `LeanSwe || m.getRoot == `LeanSweProofs

private def isSameModInduct (env : Environment) (modIdx : Nat) (p : Name) : Bool :=
  p != .anonymous && env.getModuleIdxFor? p == some modIdx &&
    match env.find? p with
    | some (.inductInfo iv) => !iv.isUnsafe && iv.numCtors != 1
    | _ => false

private def isCompilerCtorIdxImpl (env : Environment) (modIdx : Nat) (c : ConstantInfo) : Bool :=
  match c.name, c with
  | .str (.str p "ctorIdx") "_impl", .defnInfo _ =>
    (Lean.declRangeExt.find? env c.name).isNone && isSameModInduct env modIdx p
  | _, _ => false

private def isCompilerCtorIdx (env : Environment) (modIdx : Nat) (c : ConstantInfo) : Bool :=
  match c.name, c with
  | .str p "ctorIdx", .defnInfo _ =>
    !c.isUnsafe && (Lean.declRangeExt.find? env c.name).isNone && isSameModInduct env modIdx p
  | _, _ => false

private def constRefs (ci : ConstantInfo) : Array Name :=
  let valUsed := match ci with
    | .defnInfo v => v.value.getUsedConstants
    | .thmInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | _ => #[]
  let extra : Array Name := match ci with
    | .ctorInfo v => #[v.induct]
    | .recInfo v => v.all.toArray
    | .inductInfo v => (v.all ++ v.ctors).toArray
    | _ => #[]
  ci.type.getUsedConstants ++ valUsed ++ extra

private def findBadAxiom (env : Environment) (root : ConstantInfo) :
    StateM (Std.HashSet Name) (Option Name) := do
  let safe ← get
  let mut work := constRefs root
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
    for u in constRefs ci do
      if !seen.contains u && !safe.contains u then work := work.push u
  if bad?.isSome then return bad?
  modify fun s => seen.fold (init := s) fun acc n => acc.insert n
  return none

private def sortedNamePairs (pairs : Array (Name × Name)) : Array (Name × Name) :=
  pairs.qsort fun a b =>
    if a.1 != b.1 then a.1.toString < b.1.toString else a.2.toString < b.2.toString

private def checkEnv (env : Environment) : Nat × Nat × Array String := Id.run do
  let csimpMap := (Lean.Compiler.CSimp.ext.getState env).map
  let mut errors : Array String := #[]
  let mut safeCache : Std.HashSet Name := {}
  let mut modCount : Nat := 0
  let mut constCount : Nat := 0
  for h : i in [0 : env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if !isProjectMod m then continue
    modCount := modCount + 1
    if !(Lean.Compiler.CSimp.ext.ext.getModuleEntries env i).isEmpty then
      errors := errors.push s!"FORBIDDEN_CSIMP: module {m}"
    let some md := env.header.moduleData[i]? | continue
    let mut localConsts : Std.HashMap Name ConstantInfo :=
      Std.HashMap.emptyWithCapacity md.constants.size
    for c in md.constants do
      localConsts := localConsts.insert c.name c
      constCount := constCount + 1
      if c matches .axiomInfo _ then
        errors := errors.push s!"CUSTOM_AXIOM: {c.name} in {m}"
      else
        let (badAx?, nextSafe) := (findBadAxiom env c).run safeCache
        safeCache := nextSafe
        if let some b := badAx? then
          errors := errors.push s!"UNALLOWED_AXIOM: {c.name} in {m} uses {b}"
      if csimpMap.contains c.name then
        errors := errors.push s!"FORBIDDEN_CSIMP: {c.name} in {m}"
      if c.isUnsafe && !isCompilerCtorIdxImpl env i c then
        errors := errors.push s!"FORBIDDEN_UNSAFE: {c.name} in {m}"
    for (name, _) in sortedNamePairs (Lean.exportAttr.ext.getModuleEntries env i) do
      errors := errors.push s!"FORBIDDEN_EXPORT: {name} in {m}"
    let implEntries := Lean.Compiler.implementedByAttr.ext.getModuleEntries env i
    for (name, impl) in sortedNamePairs implEntries do
      let implOk :=
        impl == Name.str name "_impl" &&
        (localConsts.get? name).any (isCompilerCtorIdx env i) &&
        (localConsts.get? impl).any (isCompilerCtorIdxImpl env i)
      if !implOk then
        errors := errors.push s!"FORBIDDEN_IMPLEMENTED_BY: {name} -> {impl} in {m}"
  return (modCount, constCount, errors)

/-- Entry point for `CheckHonesty`. -/
unsafe def main (args : List String) : IO UInt32 := do
  let some env ← AuditCommon.loadProjectEnv args | return 1
  let (modCount, constCount, errors) := checkEnv env
  IO.println s!"CHECK_HONESTY: modules={modCount} constants={constCount} errors={errors.size}"
  for err in errors do IO.eprintln err
  return if errors.isEmpty then 0 else 1
