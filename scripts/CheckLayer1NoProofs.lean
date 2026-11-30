import AuditCommon

/-!
Reject source-declared proofs (theorems, proposition-valued `def`/`abbrev`/`opaque` proof
terms, and proposition-valued `._default` / `._inherited_default` field defaults on
`Prop`-valued structures, including inherited defaults from parent classes) in compiled
`LeanSwe` (Layer 1) modules, except:
- structure field and parent projection functions,
- same-module `Nonempty` typeclass instances for local type-level opaque or pointed types, and
- module-private helpers reachable via kernel references in the same module from a runtime seed
  (source-ranged non-`Prop` `def`/`opaque`, `partial` `_unsafe_rec`, local type-level inductive
  and constructor types, local data-structure parent projections, and local data-structure
  field defaults).
-/

open Lean

private def isModPrivate (m n : Name) : Bool :=
  Lean.privatePrefix? n == some (Name.mkNum (Lean.privateHeader ++ m) 0)

private inductive TyKind where
  | propType | proof | data
  deriving BEq, Inhabited

private partial def whnfPeel (env : Environment) (lams : Bool) (lctx : LocalContext) (k : Nat)
    (e : Expr) : Option (LocalContext × Expr) :=
  let step n d b bi :=
    let fv : FVarId := { name := .num `_l1p k }
    whnfPeel env lams (lctx.mkLocalDecl fv n d bi .default) (k + 1) (b.instantiate1 (.fvar fv))
  match Lean.Kernel.whnf env lctx e with
  | .ok (.forallE n d b bi) => if lams then some (lctx, .forallE n d b bi) else step n d b bi
  | .ok (.lam n d b bi) => if lams then step n d b bi else some (lctx, .lam n d b bi)
  | .ok w => some (lctx, w)
  | .error _ => none

private def instOne (ps : List Name) (e : Expr) : Expr :=
  e.instantiateLevelParams ps (ps.map fun _ => .succ .zero)

private def classifyConst (env : Environment) (c : ConstantInfo) : TyKind :=
  match whnfPeel env false {} 0 (instOne c.levelParams c.type) with
  | some (_, .sort .zero) => .propType
  | some (_, .sort (.succ _)) => .data
  | some (lctx, w) =>
    match Lean.Kernel.check env lctx w with
    | .ok s =>
      if (Lean.Kernel.whnf env lctx s).toOption == some (.sort .zero) then .proof else .data
    | .error _ => .proof
  | none => .proof

private def isOpaqueNonemptyInst (env : Environment) (modIdx : Nat)
    (modInsts : Std.HashSet Name) (c : ConstantInfo) : Bool :=
  let localHead? (e : Expr) : Option ConstantInfo := do
    let n ← e.consumeMData.getAppFn.consumeMData.constName?
    guard (env.getModuleIdxFor? n == some modIdx)
    env.find? n
  let isPointed (dv : DefinitionVal) :=
    match whnfPeel env true {} 0 (instOne dv.levelParams dv.value) with
    | some (_, .proj ``Subtype 0 s) =>
      match localHead? s with
      | some (.opaqueInfo ov) => ov.type.getForallBody.consumeMData.isConstOf ``NonemptyType
      | _ => false
    | _ => false
  modInsts.contains c.name &&
    match whnfPeel env false {} 0 c.type with
    | some (_, .app (.const ``Nonempty [u]) target) =>
      u.isNeverZero && match localHead? target with
        | some (.opaqueInfo _) => true
        | some (.defnInfo dv) => isPointed dv
        | _ => false
    | _ => false

private def moduleInstanceNames (env : Environment) (modIdx : Nat) : Std.HashSet Name :=
  (Lean.Meta.instanceExtension.ext.getModuleEntries env modIdx).foldl (init := {}) fun s entry =>
    let ie := match entry with | .global e | .scoped _ e => e
    match ie.globalName? with | some n => s.insert n | none => s

private def moduleParentProjs (env : Environment) (md : ModuleData) : Std.HashSet Name :=
  md.constants.foldl (init := {}) fun acc c =>
    match Lean.getStructureInfo? env c.name with
    | some si => si.parentInfo.foldl (init := acc) fun s pi => s.insert pi.projFn
    | none => acc

private def defaultStructKind? (env : Environment) (modIdx : Nat) (m n : Name) : Option TyKind :=
  let find : Name → Option TyKind
    | .str (.str s _) suf =>
      if (suf == "_default" || suf == "_inherited_default") && Lean.isStructure env s &&
          env.getModuleIdxFor? s == some modIdx then
        (env.find? s).map (classifyConst env)
      else none
    | _ => none
  if (Lean.declRangeExt.find? env n).isSome then none
  else (find n).orElse fun _ =>
    if isModPrivate m n then (Lean.privateToUserName? n).bind find else none

private def isUserDecl (env : Environment) (modIdx : Nat) (m n : Name) : Bool :=
  (Lean.declRangeExt.find? env n).isSome ||
    defaultStructKind? env modIdx m n == some TyKind.propType

private def isLocalDataInduct (env : Environment) (modIdx : Nat) (ind : Name) : Bool :=
  env.getModuleIdxFor? ind == some modIdx &&
    (Lean.declRangeExt.find? env ind).isSome &&
    (env.find? ind).any (classifyConst env · == TyKind.data)

private def constRefs : ConstantInfo → Array Name
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | c => c.type.getUsedConstants

private def isRuntimeSeed (env : Environment) (modIdx : Nat) (m : Name)
    (parentProjs : Std.HashSet Name) (c : ConstantInfo) : Bool :=
  let hasRange := (Lean.declRangeExt.find? env c.name).isSome
  match c with
  | .defnInfo dv =>
    defaultStructKind? env modIdx m c.name == some TyKind.data ||
    (classifyConst env c == TyKind.data && (hasRange ||
      match c.name with
      | .str p "_unsafe_rec" => dv.safety == .partial && (Lean.declRangeExt.find? env p).isSome
      | _ => false))
  | .thmInfo _ =>
    hasRange && parentProjs.contains c.name && isLocalDataInduct env modIdx c.name.getPrefix
  | .opaqueInfo _ | .inductInfo _ => hasRange && classifyConst env c == TyKind.data
  | .ctorInfo cv => isLocalDataInduct env modIdx cv.induct
  | _ => false

private def sameModRuntimeReach (env : Environment) (modIdx : Nat) (m : Name)
    (parentProjs : Std.HashSet Name) (md : ModuleData) : Std.HashSet Name := Id.run do
  let mut localConsts : Std.HashMap Name ConstantInfo := {}
  let mut work : Array Name := #[]
  for c in md.constants do
    localConsts := localConsts.insert c.name c
  for c in md.constants do
    if isRuntimeSeed env modIdx m parentProjs c then
      for u in constRefs c do
        if localConsts.contains u then work := work.push u
  let mut seen : Std.HashSet Name := {}
  while !work.isEmpty do
    let u := work.back!
    work := work.pop
    if seen.contains u then continue
    seen := seen.insert u
    let next := match localConsts.get? u with
      | some ci@(.thmInfo _) | some ci@(.defnInfo _) | some ci@(.opaqueInfo _) =>
        let kind := classifyConst env ci
        if !isUserDecl env modIdx m u || kind == TyKind.propType ||
            (kind == TyKind.proof && isModPrivate m u) then constRefs ci else #[]
      | some ci@(.inductInfo iv) =>
        if classifyConst env ci == TyKind.propType then
          iv.type.getUsedConstants ++ iv.ctors.toArray
        else #[]
      | some (.ctorInfo cv) => cv.type.getUsedConstants
      | _ => #[]
    for w in next do
      if localConsts.contains w && !seen.contains w then work := work.push w
  return seen

private def checkEnv (env : Environment) : Nat × Nat × Array String := Id.run do
  let mut errors : Array String := #[]
  let mut modCount : Nat := 0
  let mut constCount : Nat := 0
  for h : i in [0 : env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if m.getRoot != `LeanSwe then continue
    let some md := env.header.moduleData[i]? | continue
    modCount := modCount + 1
    let modInsts := moduleInstanceNames env i
    let parentProjs := moduleParentProjs env md
    let runtimeReach := sameModRuntimeReach env i m parentProjs md
    for c in md.constants do
      constCount := constCount + 1
      let isProof := match c with
        | .thmInfo _ => true
        | .defnInfo _ | .opaqueInfo _ => classifyConst env c == TyKind.proof
        | _ => false
      if isUserDecl env i m c.name && isProof &&
          !env.isProjectionFn c.name && !parentProjs.contains c.name then
        let allowed :=
          isOpaqueNonemptyInst env i modInsts c ||
          (isModPrivate m c.name && runtimeReach.contains c.name)
        if !allowed then
          errors := errors.push s!"FORBIDDEN_LAYER1_THEOREM: {c.name} in {m}"
  return (modCount, constCount, errors)

/-- Entry point for `CheckLayer1NoProofs`. -/
unsafe def main (args : List String) : IO UInt32 := do
  let some env ← AuditCommon.loadProjectEnv args | return 1
  let (modCount, constCount, errors) := checkEnv env
  let summary := s!"modules={modCount} constants={constCount} errors={errors.size}"
  IO.println s!"CHECK_LAYER1_NO_PROOFS: {summary}"
  for err in errors do IO.eprintln err
  return if errors.isEmpty then 0 else 1
