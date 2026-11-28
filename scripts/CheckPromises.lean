import Lean

/-!
Promise coverage audit for `lean-swe` compiled `.olean` artifacts.

Checks:
1. Every `LeanSwe/**/SpecTests.lean` and `LeanSwe/**/SpecMutants.lean` file on disk is
   transitively imported by `LeanSwe`. (`SpecTests`/`SpecMutants` are optional on
   `kind == "model"` packages that have verified `obeys_model`, and strictly enforced
   whenever present.)
2. Zero custom `axiom` declarations exist in `Core` or `LeanSwe`.
3. Every present `SpecTests` module has a companion `SpecMutants` module containing at least one
   `Core.AllPass` mutant theorem/example (and no orphan `SpecMutants` module exists without its
   companion `SpecTests`), and no `SpecTests` module contains any theorem, `example`, or
   `Core.AllPass` reference.
4. Every public `test_*` (and non-legacy `empirical_*`) declaration in a `SpecTests` module has
   a public, non-projection theorem outside `SpecTests`, `SpecMutants`, and `RuntimeTests` whose
   conclusion is `Core.AllPass` applied to that promise, plus one with `Core.CanReach` when the
   promise uses `Core.NondetTest.assume`.
5. Qualifying theorems have no hypothesis (`Prop` binder) and all qualifying theorems plus all
   `SpecMutants` declarations/examples use only standard axioms
   (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`/`admit`/`native_decide`.
6. One-way transitive `.olean` import-DAG and no-proof-content audit covering `LeanSwe`,
   any standalone `<Pkg>.Verified` verification roots, and any extra unimported modules:
   - Within-package transitive checks (`Types`/`Model`/`SpecTests` cannot import
     same-package `Impl`/`SysBridge`/`Interface` or any non-API role
     `Properties`/`Proofs`/`SpecMutants`/`RuntimeTests`/`TestSupport`/`Umbrella`/`Other`;
     `Properties` may import same-package `Types`/`Model`/`SpecTests`/`Interface`/`Properties.*`
     to state direct function-level theorems, but cannot import `Proofs`/`SpecMutants`/
     `RuntimeTests`/`TestSupport`/`Umbrella`/`Other`;
     `SpecMutants` cannot transitively import same-package `Impl`/`SysBridge`/`Interface` or
     `Properties`/`RuntimeTests`/`TestSupport`/`Umbrella`/`Other`;
     `Impl`/`SysBridge`/`Interface` cannot import same-package
     `SpecTests` or any non-API role
     `Properties`/`Proofs`/`SpecMutants`/`RuntimeTests`/`TestSupport`/`Umbrella`/`Other`).
   - Cross-package checks: direct imports target only another package's `Types`, `Model`, or
     `Interface` (no `Impl`/`SysBridge`/`Proofs`/`SpecTests`/`Properties`/`SpecMutants`/
     `RuntimeTests`/`TestSupport`/`Umbrella`/`Other`), plus cross-package transitive leak checks
     and constant-level indirect reach-in and `.Internal.` reach-in checks on non-proof modules.
   - `namespace <Pkg>.Model` ban inside non-API roles (`Properties`/`Proofs`/`SpecMutants`/
     `RuntimeTests`/`TestSupport`/`Umbrella`/`Other`) over `.olean` constant tables (excluding
     strictly verified lazy compiler-generated aux lemmas for existing API/spec/impl `Model`
     decls).
   - No constants from non-API roles (`Properties`/`Proofs`/`SpecMutants`/`RuntimeTests`/
     `TestSupport`/`Umbrella`/`Other`, i.e., any `LeanSwe.*` module outside `{Types, Model,
     SpecTests, Impl, SysBridge, Interface}`) in `SpecTests`/`Properties` (`type` or `value`,
     excluding same-package `Properties.*` references inside `Properties`), in exported
     `obeys_model` theorem signatures, or in qualifying `AllPass` / `CanReach` theorem
     signatures (zero-tolerance fail-closed).
7. Manifest-driven (`scripts/package_manifest.json`) package-agnostic trusted-closure audit,
   `obeys_model` presence/non-vacuity audit, and generalized `.olean` wiring / middle-hook ban
   across all registered packages:
   - Complete parity between compiled `LeanSwe` packages and `scripts/package_manifest.json`.
   - Direct project imports restricted to `{<Pkg>.*, Core.*}` plus declared transitive `deps`.
   - Strict `@[extern]` boundary discipline (forbidden when `external_boundary == false`; must be
     `private` opaque in `<Pkg>.Interface` with `leanswe_*` C symbol when `external_boundary == true`),
     plus zero forbidden host IO externs reachable outside allowed boundary/Core runtime primitives.
   - Presence, standard-axioms, unconditionality, and non-vacuity checks on `<Pkg>.Model` and
     `<Pkg>.Proofs.obeys_model`.
   - Generalized `.olean` wiring and capability-type provenance audit banning same-package
     un-fuzzed middle hooks in composite packages.
8. Mechanical `.olean` `Expr` synthesis and `Meta.isDefEq` (`.reducible`) verification for
   `obeys_model` across `kind == "model"` and `kind == "property"` packages, optional pure-function
   `Model` twins (requiring a conjunct whenever a
   matching `Model` twin exists while allowing direct `Properties`/`Proofs` or unmodeled pure
   helpers otherwise), uniform joint canonical stateful step model-equivalence checks, plus
   `--print-obeys-sig <Pkg>` CLI signature synthesis.
-/

open Lean Meta

private def allowedAxioms : Std.HashSet Name :=
  Std.HashSet.emptyWithCapacity 4 |>.insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound

private def legacyEmpiricalModules : Std.HashSet Name :=
  Std.HashSet.emptyWithCapacity 0

private def isLeanSweRoot (r : Name) : Bool :=
  r == `LeanSwe || r == `LeanSweProofs

private def isLeanSweMod (m : Name) : Bool :=
  isLeanSweRoot m.getRoot

private def isLeanSweUmbrella (m : Name) : Bool :=
  m == `LeanSwe || m == `LeanSweProofs

private def normalizeLeanSweMod (m : Name) : Name :=
  match m.components with
  | `LeanSweProofs :: rest =>
    rest.foldl (fun acc seg =>
      match seg with
      | .str _ s => Name.str acc s
      | .num _ n => Name.num acc n
      | .anonymous => acc) `LeanSwe
  | _ => m

private def isProjectModule (m : Name) : Bool :=
  let r := m.getRoot
  r == `Core || isLeanSweRoot r

private def nameLastStr (n : Name) : String :=
  match n with
  | .str _ s => s
  | _ => ""

private def isNamePrefixComps (pfx comps : List Name) : Bool :=
  pfx.length <= comps.length && comps.take pfx.length == pfx

private def isVerifiedOnlyMod (verifiedMod m : Name) : Bool :=
  if m == verifiedMod then true
  else
    let pkg := (normalizeLeanSweMod verifiedMod).getPrefix
    let nm := normalizeLeanSweMod m
    isNamePrefixComps pkg.components nm.components &&
      match nm.components.drop pkg.components.length with
      | h :: _ =>
        h == `Verified || h == `Aeneas || h == `SpecTests ||
          h == `SpecMutants || h == `Proofs || h == `Properties
      | [] => false

private def forbiddenStdSubtrees : Array Name :=
  #[`Net, `Http, `Async, `Internal]

private def isAllowedClosureStdlibModule
    (allowStdSync : Bool := false) (allowAeneas : Bool := false) (m : Name) : Bool :=
  let r := m.getRoot
  if r == `Init then true
  else if m.components.take 2 == [`Lean, `Data] then true
  else if allowAeneas && r == `Aeneas then true
  else if r == `Std then
    m.components.take 3 == [`Std, `Internal, `ForIn] ||
      match m.components.drop 1 with
      | `Sync :: _ => allowStdSync
      | sub :: _ => !forbiddenStdSubtrees.contains sub
      | [] => true
  else false

private def isLeansweStandardExtern (extData? : Option ExternAttrData) : Bool :=
  match extData? with
  | some data =>
    match data.entries with
    | [.standard backend sym] => backend == `all && sym.startsWith "leanswe_"
    | _ => false
  | none => false

private def isAllowedBoundaryStdMutexOrRef (cName : Name) (extData : ExternAttrData) : Bool :=
  let expectedSym? : Option String :=
    if cName == `ST.Prim.mkRef then some "lean_st_mk_ref"
    else if cName == `ST.Prim.Ref.get then some "lean_st_ref_get"
    else if cName == `ST.Prim.Ref.put then some "lean_st_ref_put"
    else if cName == `ST.Prim.Ref.take then some "lean_st_ref_take"
    else if cName == `ST.Prim.Ref.swap then some "lean_st_ref_swap"
    else if cName == `Std.BaseMutex.new then some "lean_io_basemutex_new"
    else if cName == `Std.BaseMutex.lock then some "lean_io_basemutex_lock"
    else if cName == `Std.BaseMutex.tryLock then some "lean_io_basemutex_try_lock"
    else if cName == `Std.BaseMutex.unlock then some "lean_io_basemutex_unlock"
    else none
  match expectedSym? with
  | some sym => extData.entries == [.standard `all sym]
  | none => false

private def forbiddenHostCSymPrefixes : Array String :=
  #["lean_io_", "lean_uv_", "lean_dbg_", "lean_st_", "lean_process_",
    "lean_get_current_time", "lean_get_windows_", "lean_windows_",
    "lean_task_", "lean_runtime_", "lean_dynlib_", "lean_load_",
    "lean_get_std", "lean_get_set_std", "lean_option_get_or_block",
    "lean_internal_get_"]

private def typeMentionsIOEffect (ty : Expr) : Bool :=
  ty.getUsedConstants.any fun u =>
    u == ``IO.RealWorld || u == ``BaseIO || u == ``EIO || u == ``EST

private def isForbiddenHostExtern (cName : Name) (cinfo : ConstantInfo) (extData : ExternAttrData) : Bool :=
  cName.getRoot == `IO || cName.components.contains `IO ||
    cName == `dbgTrace || cName == `dbgTraceVal ||
    cName.toString.startsWith "Lean.IO." ||
    cName.toString.startsWith "Std.Internal.UV." ||
    cName.toString.startsWith "ST.Prim." ||
    cName.toString.startsWith "BaseIO." ||
    typeMentionsIOEffect cinfo.type ||
    extData.entries.any fun e =>
      match e with
      | .adhoc _ => true
      | .inline _ s => forbiddenHostCSymPrefixes.any fun p => s.startsWith p
      | .standard _ s => forbiddenHostCSymPrefixes.any fun p => s.startsWith p
      | .opaque => false

private def isCompilerGeneratedCtorIdx (env : Environment) (cName impl : Name) (cinfo : ConstantInfo) : IO Bool := do
  let .str indName "ctorIdx" := cName | return false
  if indName == .anonymous || impl != cName.str "_impl" then
    return false
  let .defnInfo cDef := cinfo | return false
  if cDef.name != cName || cDef.safety != .safe then
    return false
  if (Lean.declRangeExt.find? env cName).isSome || (Lean.declRangeExt.find? env impl).isSome then
    return false
  if env.getModuleIdxFor? indName != env.getModuleIdxFor? cName ||
      env.getModuleIdxFor? impl != env.getModuleIdxFor? cName then
    return false
  let some (.inductInfo iv) := env.find? indName | return false
  let some (.defnInfo implInfo) := env.find? impl | return false
  if iv.isUnsafe || iv.ctors.length <= 1 then
    return false
  if !(implInfo.value.getUsedConstants.contains `getObjTagNat) then
    return false
  if !(implInfo.value.getUsedConstants.all fun u =>
      u == `getObjTagNat || u == indName || cinfo.type.getUsedConstants.contains u) then
    return false
  let ctx : Core.Context := { fileName := "<ctorIdx>", fileMap := default, maxHeartbeats := 0 }
  let state : Core.State := { env }
  let (ok, _) ← (Meta.MetaM.run' <| Meta.withTransparency .all do
    let isPropInd ← Meta.forallTelescopeReducing iv.type fun _ body => do
      let b ← Meta.whnf body
      return b == .sort .zero
    if isPropInd then
      return false
    Meta.forallTelescopeReducing cinfo.type fun xs ret => do
      if xs.size != iv.numParams + iv.numIndices + 1 then
        return false
      let retWhnf ← Meta.whnf ret
      if retWhnf != mkConst ``Nat then
        return false
      let lastTy ← Meta.inferType xs.back!
      let lastTyWhnf ← Meta.whnf lastTy
      return lastTyWhnf.getAppFn.constName? == some iv.name
  ).toIO ctx state
  return ok

private partial def hasAttrNameInStx (names : Array String) (stx : Syntax) : Bool :=
  if stx.getKind == ``Lean.Parser.Attr.extern then names.contains "extern"
  else if stx.getKind == ``Lean.Parser.Attr.export then names.contains "export"
  else if stx.getKind == ``Lean.Parser.Term.attrInstance then
    let rec hasId : Syntax → Bool
      | .ident _ _ val _ =>
        let s := val.toString
        let last := match val with | .str _ ls => ls | _ => s
        names.contains s || names.contains last
      | .atom _ val => names.contains val
      | .node _ _ args => args.any hasId
      | .missing => false
    hasId stx
  else match stx with
  | .node _ _ args => args.any (hasAttrNameInStx names)
  | _ => false

private partial def hasSyntaxKindInClosure (k : Name) (stx : Syntax) : Bool :=
  if stx.getKind == k then true
  else match stx with
  | .node _ _ args => args.any (hasSyntaxKindInClosure k)
  | _ => false

private def isAllowedProjectDirectImport (allowAeneas : Bool) (m imp : Name) : Bool :=
  let r := imp.getRoot
  r == `Init || r == `Std || r == `Core || isLeanSweRoot r ||
    imp.components.take 2 == [`Lean, `Data] ||
    (allowAeneas && imp == `Aeneas && m.components.contains `Aeneas)

private def closureForbiddenMetaSyntaxKinds : Array Name :=
  #[``Lean.Parser.Command.macro, ``Lean.Parser.Command.macro_rules,
    ``Lean.Parser.Command.elab, ``Lean.Parser.Command.elab_rules,
    ``Lean.Parser.Command.syntax, ``Lean.Parser.Command.syntaxAbbrev,
    ``Lean.Parser.Command.syntaxCat, ``Lean.Parser.Command.binderPredicate,
    ``Lean.Parser.Command.notation, ``Lean.Parser.Command.mixfix,
    `Lean.runCmd, `Lean.runElab, `Lean.runMeta, `Lean.testExternCmd,
    ``Lean.Parser.Command.eval, ``Lean.Parser.Command.evalBang,
    `Lean.reduceCmd, ``Lean.Parser.Command.check, ``Lean.Parser.Command.check_failure,
    `Lean.Parser.checkTactic, `Lean.Parser.checkTacticFailure,
    ``Lean.Parser.Command.synth, ``Lean.Parser.Command.init_quot,
    `Lean.Elab.Command.reprove, `Lean.Elab.Command.aux_def,
    `Lean.guardMsgsCmd, `Lean.GuardMsgs.guardMsgsCmd, `Lean.guardPanicCmd]

private def proofForbiddenMetaSyntaxKinds : Array Name :=
  closureForbiddenMetaSyntaxKinds.filter fun k =>
    k != ``Lean.Parser.Command.macro && k != ``Lean.Parser.Command.notation

private def moduleToFilePath (repoDir : System.FilePath) (modName : Name) : System.FilePath :=
  let parts := modName.components.map (·.toString)
  (parts.foldl (fun p seg => p / seg) repoDir).withExtension "lean"

private def resolveModuleFilePath (repoDir : System.FilePath) (modName : Name) : IO System.FilePath := do
  let rootPath := moduleToFilePath repoDir modName
  if ← rootPath.pathExists then
    return rootPath
  let proofsPath := moduleToFilePath (repoDir / "proofs") modName
  if ← proofsPath.pathExists then
    return proofsPath
  return rootPath

private def proofAttrScanTriggers : Array String :=
  #["macro", "elab", "syntax", "infix", "prefix", "postfix", "binder_predicate",
    "run_cmd", "run_elab", "run_meta", "test_extern", "#eval", "#reduce",
    "#check", "#synth", "#guard", "init_quot", "reprove", "aux_def",
    "initialize", "extern", "export", "implemented_by", "csimp"]

private def checkClosureModuleAttrs (repoDir : System.FilePath) (env : Environment) (modName : Name)
    (allowExtern allowInit isProof : Bool) : IO (Option String) := do
  let path ← resolveModuleFilePath repoDir modName
  unless ← path.pathExists do
    return some s!"TRUSTED_CLOSURE_MISSING_SOURCE: {path} for {modName}"
  let input ← IO.FS.readFile path
  if isProof && !proofAttrScanTriggers.any (fun tok => (input.splitOn tok).length > 1) then
    return none
  let ictx := Parser.mkInputContext input path.toString
  let (_header, pstate0, msgs0) ← Parser.parseHeader ictx
  if msgs0.hasErrors then
    return some s!"TRUSTED_CLOSURE_PARSE_ERROR: header parse error in {path}"
  let mut pstate := pstate0
  let mut msgs := msgs0
  let pmctx : Parser.ParserModuleContext := { env, options := {} }
  let forbidden := if allowExtern then #["export", "implemented_by", "csimp"] else #["extern", "export", "implemented_by", "csimp"]
  let metaKinds := if isProof then proofForbiddenMetaSyntaxKinds else closureForbiddenMetaSyntaxKinds
  repeat do
    let (stx, nextState, nextMsgs) := Parser.parseCommand ictx pmctx pstate msgs
    pstate := nextState
    msgs := nextMsgs
    if Parser.isTerminalCommand stx then break
    if metaKinds.any (hasSyntaxKindInClosure · stx) then
      return some s!"TRUSTED_CLOSURE_FORBIDDEN_SYNTAX: {path} uses macro/elab/syntax/notation/run_cmd"
    if !allowInit && hasSyntaxKindInClosure ``Lean.Parser.Command.initialize stx then
      return some s!"TRUSTED_CLOSURE_FORBIDDEN_INIT_SYNTAX: {path} uses initialize/builtin_initialize"
    if hasAttrNameInStx forbidden stx then
      return some s!"TRUSTED_CLOSURE_FORBIDDEN_SOURCE_ATTR: {path} uses forbidden attribute ({String.intercalate "/" forbidden.toList})"
  if msgs.hasErrors && !isProof then
    return some s!"TRUSTED_CLOSURE_PARSE_ERROR: command parse error in {path}"
  return none

private def isAllowedCoreInitDecl (modName cName : Name) : Bool :=
  let u := privateToUserName? cName |>.getD cName
  modName == `Core.Assumptions &&
    (u == `Core.assumpLogSinkRef || u == `Core.openedAssumpLogPathsRef)

private def isAllowedCoreInitFnConst (u : Name) : Bool :=
  u == ``IO.mkRef || u == ``IO.Ref || u == ``BaseIO || u == ``EIO || u == ``IO.Error ||
    u == ``liftM || u == ``instMonadLiftTOfMonadLift || u == ``instMonadLiftBaseIOEIO ||
    u == ``instMonadLiftT || u == ``Option || u == ``Option.none || u == ``Array ||
    u == ``String || u == ``List.toArray || u == ``List.nil ||
    (privateToUserName? u == some `Core.AssumpLogSink)

private def isAllowedCoreInitFn (env : Environment) (modName cName initFn : Name) : Bool :=
  if !isAllowedCoreInitDecl modName cName then false
  else match env.find? initFn with
    | some (.defnInfo iv) =>
      iv.safety == .safe &&
        (getExternAttrData? env initFn).isNone &&
        (Lean.Compiler.getImplementedBy? env initFn).isNone &&
        iv.value.getUsedConstants.all isAllowedCoreInitFnConst
    | _ => false

private def isDerivedReprOrBeqPartial (env : Environment) (cName : Name) : Bool :=
  let base := match cName with | .str p "_unsafe_rec" => p | _ => cName
  let short := nameLastStr base
  let instName := base.getPrefix
  let instStr := nameLastStr instName
  let expectedCls? : Option (Name × Name) :=
    if instStr.startsWith "instRepr" && short == "repr" then some (``Repr, ``Std.Format)
    else if instStr.startsWith "instBEq" && short == "beq" then some (``BEq, ``Bool)
    else none
  let rec retHead : Expr → Option Name
    | .forallE _ _ b _ => retHead b
    | .mdata _ b => retHead b
    | e => e.getAppFn.consumeMData.constName?
  match expectedCls?, env.find? base, env.find? instName with
  | some (cls, retTyHead), some (.opaqueInfo bv), some (.defnInfo iv) =>
    (getExternAttrData? env base).isNone && (getExternAttrData? env cName).isNone &&
      (Lean.Compiler.getImplementedBy? env base).isNone && (Lean.Compiler.getImplementedBy? env cName).isNone &&
      env.getModuleIdxFor? instName == env.getModuleIdxFor? base &&
      !typeMentionsIOEffect bv.type && retHead bv.type == some retTyHead &&
      iv.safety == .safe && iv.value.getUsedConstants.contains base &&
      retHead iv.type == some cls
  | _, _, _ => false

private def isAllowedCompilerUnsafeDef (env : Environment) (cName : Name) (v : DefinitionVal) : IO Bool := do
  if (Lean.declRangeExt.find? env cName).isSome then
    return false
  match cName with
  | .str parent "_impl" =>
    match env.find? parent with
    | some parentInfo => isCompilerGeneratedCtorIdx env parent cName parentInfo
    | none => return false
  | .str parent "_unsafe_rec" =>
    if v.safety != .partial then return false
    return env.getModuleIdxFor? parent == env.getModuleIdxFor? cName &&
      match env.find? parent with
      | some (.defnInfo pv) => pv.safety == .safe
      | some (.opaqueInfo _) => isDerivedReprOrBeqPartial env parent
      | _ => false
  | _ => return false

private partial def etaReduceExpr (e : Expr) : Expr :=
  let cur := e.consumeMData
  match cur with
  | .lam n ty body bi =>
    let body' := (etaReduceExpr body).consumeMData
    match body' with
    | .app fn (.bvar 0) =>
      let fn' := fn.consumeMData
      if !fn'.hasLooseBVar 0 then
        etaReduceExpr (fn'.lowerLooseBVars 1 1)
      else
        .lam n ty body' bi
    | _ => .lam n ty body' bi
  | _ => cur

private structure AxCache where
  safe : Std.HashSet Name := {}
  bad : Std.HashMap Name Name := {}
  inStack : Std.HashSet Name := {}

private partial def findBadAxiom (env : Environment) (cName : Name) : StateM AxCache (Option Name) := do
  if allowedAxioms.contains cName then return none
  let st ← get
  if st.safe.contains cName || st.inStack.contains cName then return none
  if let some b := st.bad.get? cName then return some b
  let some cinfo := env.find? cName | do
    modify fun s => { s with safe := s.safe.insert cName }
    return none
  if cinfo matches .axiomInfo _ then
    modify fun s => { s with bad := s.bad.insert cName cName }
    return some cName
  modify fun s => { s with inStack := s.inStack.insert cName }
  let mut foundBad : Option Name := none
  for u in cinfo.type.getUsedConstants do
    if let some b ← findBadAxiom env u then
      foundBad := some b
      break
  if foundBad.isNone then
    let val? := match cinfo with
      | .defnInfo v => some v.value
      | .thmInfo v => some v.value
      | .opaqueInfo v => some v.value
      | _ => none
    if let some val := val? then
      for u in val.getUsedConstants do
        if let some b ← findBadAxiom env u then
          foundBad := some b
          break
  if foundBad.isNone then
    let extra : List Name := match cinfo with
      | .ctorInfo v => [v.induct]
      | .recInfo v => v.all
      | .inductInfo v => v.all ++ v.ctors
      | _ => []
    for u in extra do
      if let some b ← findBadAxiom env u then
        foundBad := some b
        break
  modify fun s => { s with inStack := s.inStack.erase cName }
  if let some b := foundBad then
    modify fun s => { s with bad := s.bad.insert cName b }
    return some b
  modify fun s => { s with safe := s.safe.insert cName }
  return none

private def checkAxiomsOk (cName : Name) : StateT AxCache CoreM (Option String) := do
  let env ← getEnv
  let (b?, st) := (findBadAxiom env cName).run (← get)
  set st
  if b?.isNone then return none
  let axioms ← Lean.collectAxioms cName
  let bad := axioms.filter fun ax => !allowedAxioms.contains ax
  if bad.isEmpty then return none
  else return some (String.intercalate ", " (bad.toList.map (·.toString)))

private def isPrivateOrInternal (n : Name) : Bool :=
  isPrivateName n || n.isInternalOrNum

private def isMutantModule (m : Name) : Bool :=
  nameLastStr m == "SpecMutants" || m.components.contains `SpecMutants

private def isCompilerAuxThm (env : Environment) (n : Name) : Bool :=
  let s := nameLastStr n
  let pref := n.getPrefix
  env.contains pref &&
    (s == "inj" || s == "injEq" || s == "sizeOf_spec" || s == "noConfusion" ||
      s == "noConfusionType" || s == "eq_def" ||
      (s.startsWith "eq_" && (s.drop 3).all Char.isDigit) ||
      (s.startsWith "_proof_" && (s.drop 7).all Char.isDigit))

private def moduleToIleanPath (libDir : System.FilePath) (modName : Name) : System.FilePath :=
  let parts := modName.components.map (·.toString)
  (parts.foldl (fun p seg => p / seg) libDir).withExtension "ilean"

private def resolveModuleIleanPath (libDirs : List System.FilePath) (modName : Name) : IO System.FilePath := do
  for d in libDirs do
    let p := moduleToIleanPath d modName
    if ← p.pathExists then
      return p
  return moduleToIleanPath (libDirs.headD ".") modName

private def stripRootPrefix (s : String) : String :=
  if s.startsWith "_root_." then (s.drop 7).toString else s

private partial def hasIdentOrAtom (pred : String → Bool) (stx : Syntax) : Bool :=
  match stx with
  | .ident _ _ val _ =>
    let raw := val.toString
    pred raw || pred (stripRootPrefix raw) || pred (nameLastStr val)
  | .atom _ val => pred val || pred (stripRootPrefix val)
  | .node _ _ args => args.any (hasIdentOrAtom pred)
  | .missing => false

private partial def hasSyntaxKind (k : Name) (stx : Syntax) : Bool :=
  if stx.getKind == k then true
  else match stx with
  | .node _ _ args => args.any (hasSyntaxKind k)
  | _ => false

private partial def findSyntaxKind? (k : Name) (stx : Syntax) : Option Syntax :=
  if stx.getKind == k then some stx
  else match stx with
  | .node _ _ args => args.findSome? (findSyntaxKind? k)
  | _ => none

private def isAllPassToken (s : String) : Bool :=
  s == "AllPass" || s == "Core.AllPass" || s == "AllPassRun" || s == "Core.AllPassRun" ||
    s == "CanReach" || s == "Core.CanReach" || s == "CanReachRun" || s == "Core.CanReachRun"

private def isForbiddenMutantToken (s : String) : Bool :=
  s == "sorry" || s == "admit" || s == "sorryAx" || s == "native_decide" ||
    s == "Lean.ofReduceBool" || s == "Lean.ofReduceNat" || s == "Lean.trustCompiler" ||
    s == "ofReduceBool" || s == "ofReduceNat" || s == "trustCompiler" ||
    s == "lcProof" || s == "lcCast" || s == "lcUnreachable" || s == "unsafe"

private def forbiddenIleanMutantRefs : Array String :=
  #["sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler",
    "Lean.Parser.Tactic.DecideConfig.native"]

private def forbiddenMetaSyntaxKinds : Array Name :=
  #[``Lean.Parser.Command.macro, ``Lean.Parser.Command.macro_rules,
    ``Lean.Parser.Command.elab, ``Lean.Parser.Command.elab_rules,
    ``Lean.Parser.Command.syntax, ``Lean.Parser.Command.syntaxAbbrev,
    ``Lean.Parser.Command.syntaxCat, ``Lean.Parser.Command.binderPredicate,
    ``Lean.Parser.Command.notation, ``Lean.Parser.Command.mixfix,
    ``Lean.Parser.Term.local,
    `Lean.runCmd, `Lean.runElab, `Lean.runMeta, `Lean.testExternCmd,
    ``Lean.Parser.Command.eval, ``Lean.Parser.Command.evalBang,
    `Lean.reduceCmd, ``Lean.Parser.Command.check, ``Lean.Parser.Command.check_failure,
    `Lean.Parser.checkTactic, `Lean.Parser.checkTacticFailure,
    ``Lean.Parser.Command.synth, ``Lean.Parser.Command.init_quot,
    `Lean.Elab.Command.reprove, `Lean.Elab.Command.aux_def,
    `Lean.guardMsgsCmd, `Lean.GuardMsgs.guardMsgsCmd, `Lean.guardPanicCmd]

private partial def hasForbiddenAttr (stx : Syntax) : Bool :=
  if stx.getKind == ``Lean.Parser.Attr.extern || stx.getKind == ``Lean.Parser.Attr.export then true
  else if stx.getKind == ``Lean.Parser.Term.attrInstance then
    hasIdentOrAtom (fun s => s == "extern" || s == "export" || s == "implemented_by" || s == "csimp") stx
  else match stx with
  | .node _ _ args => args.any hasForbiddenAttr
  | _ => false

private partial def hasNativeTacticConfig (stx : Syntax) : Bool :=
  if stx.getKind == ``Lean.Parser.Tactic.posConfigItem || stx.getKind == ``Lean.Parser.Tactic.configItem then
    hasIdentOrAtom (· == "native") stx
  else match stx with
  | .node _ _ args => args.any hasNativeTacticConfig
  | _ => false

private def checkForbiddenMetaOrAttr (path : System.FilePath) (stx : Syntax) : Option String :=
  if forbiddenMetaSyntaxKinds.any (hasSyntaxKind · stx) then
    some s!"FORBIDDEN_SYNTAX_EXT: {path} uses macro/elab/syntax/notation/local/run_cmd"
  else if hasForbiddenAttr stx then
    some s!"FORBIDDEN_ATTRIBUTE: {path} uses extern/implemented_by/csimp attribute"
  else if hasNativeTacticConfig stx then
    some s!"UNALLOWED_AXIOM_IN_MUTANT: {path} uses +native tactic configuration"
  else
    none

private def readIleanRefNames (ileanPath : System.FilePath) : IO (Except String (Array String)) := do
  unless ← ileanPath.pathExists do
    return .error s!"MISSING_ILEAN: {ileanPath}"
  let raw ← IO.FS.readFile ileanPath
  let .ok json := Json.parse raw
    | return .error s!"INVALID_ILEAN_JSON: {ileanPath}"
  let .ok (.obj refs) := json.getObjVal? "references"
    | return .error s!"INVALID_ILEAN_REFS: {ileanPath}"
  let mut names : Array String := #[]
  for (k, _) in refs do
    if let .ok kjson := Json.parse k then
      if let .ok cObj := kjson.getObjVal? "c" then
        if let .ok n := cObj.getObjValAs? String "n" then
          names := names.push n
  return .ok names

private def exprUsesOnlyAllowedAxioms (e : Expr) : MetaM Bool := do
  if e.hasSorry then return false
  let env ← getEnv
  for u in e.getUsedConstants do
    let uMod := env.getModuleIdxFor? u |>.bind (env.header.moduleNames[·]?) |>.getD .anonymous
    if isProjectModule uMod || !allowedAxioms.contains u && (env.find? u |>.map (· matches .axiomInfo _) |>.getD false) then
      let axs ← Lean.collectAxioms u
      if axs.any fun ax => !allowedAxioms.contains ax then
        return false
  return true

mutual
private partial def allCtorFieldsInhabited
    (visited : List Name) (availDoms : List Expr) (ty : Expr) (fuel : Nat) : MetaM Bool := do
  let tyWhnf ← Meta.whnf ty
  match tyWhnf with
  | .forallE n dom body bi =>
    if ← Meta.isProp dom then
      return false
    if !(← isKnownInhabited visited availDoms dom (fuel - 1)) then
      return false
    withLocalDecl n bi dom fun x =>
      allCtorFieldsInhabited visited availDoms (body.instantiate1 x) fuel
  | _ => return true

private partial def isKnownInhabited (visited : List Name) (availDoms : List Expr) (d : Expr) (fuel : Nat := 12) : MetaM Bool := do
  Meta.withTransparency .all do
    if ← Meta.isProp d then
      return false
    if ← availDoms.anyM (fun ad => Meta.isDefEq ad d) then
      return true
    let env ← getEnv
    try
      let neTy ← Meta.mkAppM ``Nonempty #[d]
      if let some inst ← Meta.synthInstance? neTy then
        if ← exprUsesOnlyAllowedAxioms inst then
          return true
    catch _ => pure ()
    if fuel == 0 then
      return false
    let dWhnf ← Meta.whnf d
    if ← availDoms.anyM (fun ad => Meta.isDefEq ad dWhnf) then
      return true
    match dWhnf with
    | .sort (.succ _) => return true
    | .sort .zero => return false
    | .forallE .. =>
      Meta.forallTelescopeReducing dWhnf fun xs ret => do
        let mut ext := availDoms
        for x in xs do
          ext := (← Meta.inferType x) :: ext
        isKnownInhabited visited ext ret (fuel - 1)
    | _ =>
      let fn := dWhnf.getAppFn
      let .const indName lvls := fn | return false
      if visited.contains indName then
        return false
      let some (.inductInfo iv) := env.find? indName | return false
      if iv.ctors.isEmpty || iv.numIndices > 0 then
        return false
      let args := dWhnf.getAppArgs
      if args.size < iv.numParams then
        return false
      let params := args.extract 0 iv.numParams
      for ctorName in iv.ctors do
        let some (.ctorInfo cv) := env.find? ctorName | continue
        let ctorTy := cv.type.instantiateLevelParams cv.levelParams lvls
        let appliedTy ← Meta.instantiateForall ctorTy params
        if ← allCtorFieldsInhabited (indName :: visited) availDoms appliedTy fuel then
          return true
      return false
end

private def hasCanonicalNondetInst (expectedInst : Name) (prog : Expr) : MetaM Bool := do
  Meta.withTransparency .all do
    let prog := prog.consumeMData
    let mut sawNondetInst := false
    for arg in prog.getAppArgs do
      let arg := arg.consumeMData
      let ty ← Meta.inferType arg
      let tyWhnf ← Meta.whnf ty
      if tyWhnf.isAppOfArity `Core.NondetTest 1 then
        sawNondetInst := true
        if arg != .const expectedInst [] then
          return false
    return sawNondetInst

private partial def isValidNegatedAllPassMutant (allowedPromises : Std.HashSet Name) (ty : Expr) : MetaM Bool := do
  let checkProg (arg : Expr) : MetaM Bool := do
    let arg := arg.consumeMData
    if !arg.isAppOfArity `Core.AllPass 1 then
      return false
    let prog := arg.appArg!.consumeMData
    let .const fn _ := prog.getAppFn.consumeMData | return false
    if !allowedPromises.contains fn then
      return false
    hasCanonicalNondetInst `Core.instNondetTestAllPassRun prog
  let cur := ty.consumeMData
  match cur with
  | .forallE n dom body bi =>
    if body.consumeMData == .const ``False [] then
      checkProg dom
    else
      if !(← isKnownInhabited [] [] dom) then
        return false
      withLocalDecl n bi dom fun x =>
        isValidNegatedAllPassMutant allowedPromises (body.instantiate1 x)
  | .letE _ _ v body _ =>
    isValidNegatedAllPassMutant allowedPromises (body.instantiate1 v)
  | .app (.const ``Not []) arg =>
    checkProg arg
  | _ => return false

private def checkValidNegatedMutantIO (env : Environment) (allowedPromises : Std.HashSet Name) (ty : Expr) : IO Bool := do
  let ctx : Core.Context := { fileName := "<MutantSigAudit>", fileMap := default, maxHeartbeats := 0 }
  let state : Core.State := { env }
  let (ok, _) ← (Meta.MetaM.run' (isValidNegatedAllPassMutant allowedPromises ty)).toIO ctx state
  return ok

private def rewriteExampleToAxiom (idx : Nat) (stx : Syntax) : Option Syntax :=
  if stx.getKind == ``Lean.Parser.Command.declaration && stx[1].getKind == ``Lean.Parser.Command.example then
    let exStx := stx[1]
    let optSig := exStx[1]
    let typeSpecNull := optSig[1]
    if typeSpecNull.isNone then none
    else
      let tySpec := typeSpecNull[0]
      let declId := Syntax.node .none ``Lean.Parser.Command.declId
        #[mkIdent (Name.mkSimple s!"_sigAudit_{idx}"), Syntax.node .none `null #[]]
      let declSig := Syntax.node .none ``Lean.Parser.Command.declSig #[optSig[0], tySpec]
      let axStx := Syntax.node .none ``Lean.Parser.Command.axiom #[mkAtom "axiom", declId, declSig]
      let privMods := Syntax.node .none ``Lean.Parser.Command.declModifiers #[
        Syntax.node .none `null #[],
        Syntax.node .none `null #[],
        Syntax.node .none `null #[Syntax.node .none ``Lean.Parser.Command.private #[mkAtom "private"]],
        Syntax.node .none `null #[],
        Syntax.node .none `null #[],
        Syntax.node .none `null #[],
        Syntax.node .none `null #[]
      ]
      some (Syntax.node .none ``Lean.Parser.Command.declaration #[privMods, axStx])
  else
    none

private unsafe def countElaboratedNegatedAllPass
    (headEnv : Environment)
    (allowedPromises : Std.HashSet Name)
    (m : Name)
    (path : System.FilePath) : IO (Except String Nat) := do
  unless ← path.pathExists do
    return .error s!"MISSING_SOURCE_FILE: {path}"
  let input ← IO.FS.readFile path
  let ictx := Parser.mkInputContext input path.toString
  let (_header, pstate0, msgs0) ← Parser.parseHeader ictx
  let mut cmdState := Elab.Command.mkState (headEnv.setMainModule (m ++ `_SigAudit)) msgs0 {}
  let mut pstate := pstate0
  let mut modNeg := 0
  let mut idx := 0
  repeat do
    let scope := cmdState.scopes.head!
    let pmctx : Parser.ParserModuleContext := {
      env := cmdState.env
      options := scope.opts
      currNamespace := scope.currNamespace
      openDecls := scope.openDecls
    }
    let (stx, nextP, nextMsgs) := Parser.parseCommand ictx pmctx pstate cmdState.messages
    pstate := nextP
    cmdState := { cmdState with messages := nextMsgs }
    if Parser.isTerminalCommand stx then break
    let mut isEx := false
    let mut cmdToRun := stx
    if !scope.varDecls.isEmpty then
      return .error s!"FORBIDDEN_VARIABLE_IN_MUTANT: {path} uses section variable"
    if let some axCmd := rewriteExampleToAxiom (idx + 1) stx then
      idx := idx + 1
      isEx := true
      cmdToRun := axCmd
    else if stx.getKind == ``Lean.Parser.Command.declaration && stx[1].getKind == ``Lean.Parser.Command.theorem then
      let thmStx := stx[1]
      let declId := thmStx[1]
      let optSig := thmStx[2]
      let declSig := Syntax.node .none ``Lean.Parser.Command.declSig #[optSig[0], optSig[1]]
      let axStx := Syntax.node .none ``Lean.Parser.Command.axiom #[mkAtom "axiom", declId, declSig]
      cmdToRun := Syntax.node .none ``Lean.Parser.Command.declaration #[stx[0], axStx]
    let ((), nextCmdState) ←
      ((Elab.Command.elabCommand cmdToRun).run
        { fileName := path.toString, fileMap := ictx.fileMap, snap? := none, cancelTk? := none } |>.run cmdState)
        |>.toIO fun _ => IO.Error.userError s!"ELAB_ERROR in {m}"
    cmdState := nextCmdState
    if isEx then
      let cname := cmdState.scopes.head!.currNamespace ++ Name.mkSimple s!"_sigAudit_{idx}"
      let privName := mkPrivateName cmdState.env cname
      let c? := cmdState.env.find? privName |>.orElse fun _ => cmdState.env.find? cname
      if let some c := c? then
        if !c.type.hasSorry then
          if ← checkValidNegatedMutantIO cmdState.env allowedPromises c.type then
            modNeg := modNeg + 1
  return .ok modNeg

private def parseModuleCommands (env : Environment) (path : System.FilePath)
    (allowMacroRecovery : Bool := false) : IO (Except String (Array Syntax)) := do
  unless ← path.pathExists do
    return .error s!"MISSING_SOURCE_FILE: {path}"
  let input ← IO.FS.readFile path
  let ictx := Parser.mkInputContext input path.toString
  let (header, parserState, messages) ← Parser.parseHeader ictx
  if messages.hasErrors then
    return .error s!"PARSE_ERROR: header parse error in {path}"
  let mut cmds : Array Syntax := #[header]
  let mut pstate := parserState
  let mut msgs := messages
  let pmctx : Parser.ParserModuleContext := { env, options := {} }
  repeat do
    let (stx, nextState, nextMsgs) := Parser.parseCommand ictx pmctx pstate msgs
    pstate := nextState
    msgs := nextMsgs
    if Parser.isTerminalCommand stx then
      break
    cmds := cmds.push stx
  if msgs.hasErrors && !allowMacroRecovery then
    return .error s!"PARSE_ERROR: command parse error in {path}"
  return .ok cmds

private partial def collectConclusionAtoms (e : Expr) : Array Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then
    collectConclusionAtoms e.appFn!.appArg! ++ collectConclusionAtoms e.appArg!
  else
    #[e]

private def usesAssumeTransitive
    (env : Environment)
    (start : Name) : Bool := Id.run do
  let mut queue : Array Name := #[start]
  let mut seen : Std.HashSet Name := {}
  while !queue.isEmpty do
    let cName := queue.back!
    queue := queue.pop
    if cName == `Core.NondetTest.assume then
      return true
    if seen.contains cName then
      continue
    seen := seen.insert cName
    if !isProjectModule (env.getModuleIdxFor? cName |>.bind (env.header.moduleNames[·]?) |>.getD .anonymous) then
      continue
    let body? := match env.find? cName with
      | some (.defnInfo dv) => some dv.value
      | some (.opaqueInfo ov) => some ov.value
      | _ => none
    if let some body := body? then
      for u in body.getUsedConstants do
        if !seen.contains u then
          queue := queue.push u
  return false

private partial def withUnconditionalAtoms {α : Type} (ty : Expr) (k : Option (Array Expr) → MetaM α) : MetaM α := do
  let cur := ty.consumeMData
  if let .forallE n d b bi := cur then
    if !(← isKnownInhabited [] [] d) then
      k none
    else
      withLocalDecl n bi d fun x =>
        withUnconditionalAtoms (b.instantiate1 x) k
  else if let .letE _ _ v b _ := cur then
    withUnconditionalAtoms (b.instantiate1 v) k
  else
    k (some (collectConclusionAtoms cur))

private def moduleNameUnderRoot (rootDir entry : System.FilePath) (rootMod : Name) : Name :=
  ((entry.withExtension "").components.drop rootDir.components.length).foldl
    (fun acc seg => if seg == "." || seg.isEmpty then acc else Name.str acc seg) rootMod

private partial def collectLeanRelFiles (dir : System.FilePath) (relPrefix : String) :
    IO (Array (String × System.FilePath)) := do
  let mut out : Array (String × System.FilePath) := #[]
  let entries ← dir.readDir
  let sorted := entries.qsort fun a b => a.fileName < b.fileName
  for entry in sorted do
    let rel := s!"{relPrefix}/{entry.fileName}"
    if ← entry.path.isDir then
      let sub ← collectLeanRelFiles entry.path rel
      out := out ++ sub
    else if entry.path.extension == some "lean" then
      out := out.push (rel, entry.path)
  return out

private def moduleToOleanPath (libDir : System.FilePath) (modName : Name) : System.FilePath :=
  let parts := modName.components.map (·.toString)
  (parts.foldl (fun p seg => p / seg) libDir).withExtension "olean"

private def resolveModuleOleanPath (libDirs : List System.FilePath) (modName : Name) : IO System.FilePath := do
  for d in libDirs do
    let p := moduleToOleanPath d modName
    if ← p.pathExists then
      return p
  return moduleToOleanPath (libDirs.headD ".") modName

private partial def peelLambdas (e : Expr) : Expr :=
  match e.consumeMData with
  | .lam _ _ body _ => peelLambdas body
  | cur => cur

private inductive DagModuleRole where
  | types
  | model
  | specTests
  | properties
  | impl
  | sysBridge
  | iface
  | proofs
  | specMutants
  | runtimeTests
  | testSupport
  | umbrella
  | other
  deriving BEq, Inhabited

private def DagModuleRole.label : DagModuleRole → String
  | .types => "Types"
  | .model => "Model"
  | .specTests => "SpecTests"
  | .properties => "Properties"
  | .impl => "Impl"
  | .sysBridge => "SysBridge"
  | .iface => "Interface"
  | .proofs => "Proofs"
  | .specMutants => "SpecMutants"
  | .runtimeTests => "RuntimeTests"
  | .testSupport => "TestSupport"
  | .umbrella => "Umbrella"
  | .other => "Other"

/-- Non-API/non-production roles disallowed in `SpecTests`/`Properties` bodies, exported
`obeys_model` signatures, qualifying `Core.AllPass`/`Core.CanReach` theorem
signatures, `namespace <Pkg>.Model` declarations, and production-module transitive imports.
Bare `Properties` modules (outside `SpecTests/`) are not spec-locked by `check_spec_change.py`,
so they are treated as disallowed targets alongside `Proofs`/`TestSupport`/`Other`. -/
private def DagModuleRole.isDisallowedSpecOrSigRole : DagModuleRole → Bool
  | .types | .model | .specTests | .impl | .sysBridge | .iface => false
  | .properties | .proofs | .specMutants | .runtimeTests | .testSupport | .umbrella | .other => true

private def dagPkgMarkerSegs : Array String := #[
  "Types", "Model", "Impl", "Interface", "SpecTests", "Properties",
  "SpecMutants", "RuntimeTests", "Proofs", "SysBridge"
]

private def dagSubdirExcludeSegs : Array Name := #[
  `Proofs, `Model, `SpecTests, `Properties, `SpecMutants, `RuntimeTests,
  `Impl, `Interface, `SysBridge, `Host, `Init, `Aeneas, `TestSupport
]

private def discoverDagPackages (modNames : Array Name) : Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut pkgs : Array Name := #[]
  for rawM in modNames do
    let m := normalizeLeanSweMod rawM
    if m.getRoot != `LeanSwe || m == `LeanSwe then
      continue
    match m with
    | .str p seg =>
      if dagPkgMarkerSegs.contains seg && p.getRoot == `LeanSwe && p != `LeanSwe then
        if !(p.components.any dagSubdirExcludeSegs.contains) && !seen.contains p then
          seen := seen.insert p
          pkgs := pkgs.push p
    | _ => pure ()
  return pkgs.qsort fun a b =>
    let la := a.components.length
    let lb := b.components.length
    if la != lb then la > lb else a.toString < b.toString

private def dagPkgOf (knownPkgs : Array Name) (m : Name) : Name := Id.run do
  let nm := normalizeLeanSweMod m
  if nm == `LeanSwe then
    return `LeanSwe
  let mc := nm.components
  for p in knownPkgs do
    if isNamePrefixComps p.components mc then
      return p
  if let some tsIdx := mc.findIdx? (· == `TestSupport) then
    if tsIdx >= 1 then
      return (mc.take (tsIdx + 1)).foldl (fun acc seg => Name.str acc seg.getString!) .anonymous
  if mc.length >= 2 then
    return Name.str `LeanSwe mc[1]!.getString!
  return nm

private def dagRoleOf (knownPkgs : Array Name) (m : Name) : DagModuleRole :=
  if isLeanSweUmbrella m then .umbrella
  else if !isLeanSweMod m then .other
  else
    let nm := normalizeLeanSweMod m
    let pkg := dagPkgOf knownPkgs nm
    if nameLastStr pkg == "TestSupport" then .testSupport
    else
      let rem := nm.components.drop pkg.components.length
      if rem.isEmpty then .umbrella
      else
        let head := rem.head!
        let headStr := head.toString
        let last := rem.getLast!
        let lastStr := last.toString
        if rem.contains `Proofs || headStr.endsWith "Proofs" || lastStr.endsWith "Proofs" ||
            head == `Verified || last == `Verified then
          .proofs
        else if head == `SpecMutants || rem.contains `SpecMutants then
          .specMutants
        else if head == `RuntimeTests || rem.contains `RuntimeTests then
          .runtimeTests
        else if head == `TestSupport || rem.contains `TestSupport then
          .testSupport
        else if head == `SpecTests || rem.contains `SpecTests then
          .specTests
        else if head == `Properties || rem.contains `Properties then
          .properties
        else if head == `Types then
          .types
        else if head == `Model then
          .model
        else if head == `Interface then
          .iface
        else if head == `SysBridge then
          .sysBridge
        else if head == `Aeneas then
          if last == `Types || last == `TypesExternal then .types
          else if last == `Model || rem.contains `Model then .model
          else .impl
        else if head == `Impl then
          .impl
        else
          .other

private def isLazyAuxModelSuffix (s : String) : Bool :=
  s == "eq_def" || s == "eq_unfold" || s == "splitter" || s == "elim" ||
    s == "congr_simp" || s == "fun_cases" || s == "induct" || s == "induct_unfolding" ||
    s == "sizeOf_spec" || s == "inj" || s == "injEq" || s == "noConfusion" ||
    s == "noConfusionType" || s == "below" || s == "brecOn" || s == "else_eq" ||
    (s.startsWith "eq_" && !(s.drop 3).isEmpty && (s.drop 3).all Char.isDigit) ||
    (s.startsWith "congr_eq_" && !(s.drop 9).isEmpty && (s.drop 9).all Char.isDigit) ||
    (s.startsWith "match_" && !(s.drop 6).isEmpty && (s.drop 6).all Char.isDigit) ||
    (s.startsWith "_sparseCasesOn_" && !(s.drop 15).isEmpty && (s.drop 15).all Char.isDigit) ||
    (s.startsWith "_proof_" && !(s.drop 7).isEmpty && (s.drop 7).all Char.isDigit)

private def isModelNamespaceDeclName (uName : Name) : Bool :=
  let comps := uName.components
  match comps.head? with
  | some r =>
    if !isLeanSweRoot r then false
    else
      let rec scan : List Name → Bool
        | [] => false
        | seg :: rest =>
          if seg == `Proofs || seg.toString.endsWith "Proofs" then false
          else if seg == `Model then true
          else scan rest
      scan (comps.drop 1)
  | none => false

private def hasNonProofUserDeclPrefix (nonProofUsers : Std.HashSet Name) (u : Name) : Bool :=
  let rec go : Nat → Name → Bool
    | 0, _ | _, .anonymous => false
    | k + 1, .str p _ => if nonProofUsers.contains p then true else go k p
    | k + 1, .num p _ => go k p
  go 8 u

private def isCompilerLazyModelAux (env : Environment) (nonProofUsers : Std.HashSet Name) (c : ConstantInfo) : Bool :=
  if (Lean.declRangeExt.find? env c.name).isSome then false
  else
    let u := (privateToUserName? c.name).getD c.name
    isLazyAuxModelSuffix u.getString! && hasNonProofUserDeclPrefix nonProofUsers u

private def stableConstLabel (n : Name) : String :=
  match privateToUserName? n with
  | some u => s!"private:{u}"
  | none => n.toString

private def computeLeanSweTransImports (env : Environment) : Array (Std.HashSet Nat) := Id.run do
  let n := env.header.moduleNames.size
  let mut idxMap : Std.HashMap Name Nat := Std.HashMap.emptyWithCapacity n
  for h : i in [0 : n] do
    idxMap := idxMap.insert env.header.moduleNames[i] i
  let mut adj : Array (Array Nat) := Array.replicate n #[]
  for i in [0 : n] do
    let m := env.header.moduleNames[i]!
    if !isProjectModule m || isLeanSweUmbrella m then continue
    let some data := env.header.moduleData[i]? | continue
    let mut deps : Array Nat := #[]
    for imp in data.imports do
      if let some j := idxMap.get? imp.module then
        let jm := env.header.moduleNames[j]!
        if isProjectModule jm && !isLeanSweUmbrella jm then
          deps := deps.push j
    adj := adj.set! i deps
  let mut trans : Array (Std.HashSet Nat) := Array.replicate n {}
  for i in [0 : n] do
    let m := env.header.moduleNames[i]!
    if !isLeanSweMod m || isLeanSweUmbrella m then continue
    let mut visited : Std.HashSet Nat := {}
    let mut leanSweSeen : Std.HashSet Nat := {}
    let mut stack : Array Nat := adj[i]!
    while !stack.isEmpty do
      let j := stack.back!
      stack := stack.pop
      if visited.contains j then continue
      visited := visited.insert j
      if isLeanSweMod env.header.moduleNames[j]! then
        leanSweSeen := leanSweSeen.insert j
      for k in adj[j]! do
        if !visited.contains k then
          stack := stack.push k
    trans := trans.set! i leanSweSeen
  return trans

private structure DagAuditReport where
  violations : Std.HashMap String String := {}
  sigProofCounts : Std.HashMap String (Nat × Array String) := {}
  checkedModules : Nat := 0

private def recordDagViolation (m : Std.HashMap String String) (key msg : String) :
    Std.HashMap String String :=
  if m.contains key then m else m.insert key msg

private def recordSigProofHit (m : Std.HashMap String (Nat × Array String)) (key thmName : String) :
    Std.HashMap String (Nat × Array String) :=
  match m.get? key with
  | some (cnt, sample) =>
    let sample' := if sample.size < 3 && !sample.contains thmName then sample.push thmName else sample
    m.insert key (cnt + 1, sample')
  | none => m.insert key (1, #[thmName])

private partial def isOnlyPromiseHeadInSig (ty : Expr) (u : Name) : Bool := Id.run do
  let rec peel : Expr → Option Expr
    | .forallE _ d b _ => if d.getUsedConstants.contains u then none else peel b
    | .letE _ d v b _ =>
      if d.getUsedConstants.contains u || v.getUsedConstants.contains u then none else peel b
    | .mdata _ b => peel b
    | e => some e
  match peel ty with
  | none => return false
  | some body =>
    let atoms := collectConclusionAtoms body
    let mut sawHead := false
    for atom in atoms do
      let ac := atom.consumeMData
      if ac.isAppOfArity `Core.AllPass 1 || ac.isAppOfArity `Core.CanReach 1 then
        let prog := ac.appArg!.consumeMData
        if prog.getAppFn.consumeMData.constName? == some u then
          sawHead := true
        if prog.getAppArgs.any (fun a => a.getUsedConstants.contains u) then
          return false
      else if ac.getUsedConstants.contains u then
        return false
    return sawHead

private def isTopLevelProofOrPropMod (knownPkgs : Array Name) (m : Name)
    (strictSplitRoot : Bool := false) : Bool :=
  if !isLeanSweMod m || isLeanSweUmbrella m || (strictSplitRoot && m.getRoot != `LeanSweProofs) then false
  else
    let nm := normalizeLeanSweMod m
    let pkg := dagPkgOf knownPkgs nm
    let rem := nm.components.drop pkg.components.length
    rem == [`Proofs] || rem == [`Properties]

private def isProofsSourceMod (knownPkgs : Array Name) (m : Name)
    (strictSplitRoot : Bool := false) : Bool :=
  if !isLeanSweMod m || isLeanSweUmbrella m || (strictSplitRoot && m.getRoot != `LeanSweProofs) then false
  else
    let nm := normalizeLeanSweMod m
    let pkg := dagPkgOf knownPkgs nm
    let rem := nm.components.drop pkg.components.length
    match rem with
    | `Proofs :: _ => true
    | [`Verified] => true
    | _ => false

private def isDeclaredDirectDep (directDeps? : Option (Std.HashMap Name (Array Name)))
    (srcPkg depPkg : Name) : Bool :=
  match directDeps? with
  | none => false
  | some depsMap => (depsMap.get? srcPkg |>.map (·.contains depPkg)).getD false

private def isNonemptyPredExpr (e : Expr) : Bool :=
  match e.consumeMData with
  | .const ``Nonempty _ => true
  | .lam _ dom body _ =>
    dom.consumeMData.isSort &&
      body.consumeMData.isAppOfArity ``Nonempty 1 &&
      body.consumeMData.appArg!.consumeMData == .bvar 0
  | _ => false

private def isPointedNonemptyInstance (env : Environment) (roleM : DagModuleRole) (c : ConstantInfo) : Bool :=
  if roleM != .types then false
  else
    let cModIdx? := env.getModuleIdxFor? c.name
    let pointedOpaqueName? (e : Expr) : Option Name :=
      match e.consumeMData with
      | .const oname _ =>
        if isPrivateName oname && cModIdx?.isSome && env.getModuleIdxFor? oname == cModIdx? then
          match env.find? oname with
          | some (.opaqueInfo ov) =>
            if ov.type.consumeMData.isConstOf ``NonemptyType then some oname else none
          | _ => none
        else none
      | _ => none
    let isPointedTypeProj (oname : Name) (e : Expr) : Bool :=
      match e.consumeMData with
      | .proj ``Subtype 0 s => s.consumeMData.isConstOf oname
      | .proj ``NonemptyType 0 s => s.consumeMData.isConstOf oname
      | e' =>
        (e'.isAppOfArity ``Subtype.val 3 &&
          let args := e'.getAppArgs
          args[0]!.consumeMData.isSort && isNonemptyPredExpr args[1]! &&
          args[2]!.consumeMData.isConstOf oname) ||
        (e'.isAppOfArity `NonemptyType.type 1 && e'.appArg!.consumeMData.isConstOf oname)
    let isPointedTypeArg (oname : Name) (e : Expr) : Bool :=
      if isPointedTypeProj oname e then true
      else
        match e.consumeMData with
        | .const tname _ =>
          env.getModuleIdxFor? tname == cModIdx? &&
            match env.find? tname with
            | some (.defnInfo dv) =>
              dv.type.consumeMData.isSort && isPointedTypeProj oname dv.value
            | _ => false
        | _ => false
    match c with
    | .thmInfo tv =>
      if !(Lean.Meta.instanceExtension.getState env).instanceNames.contains c.name ||
          !tv.type.consumeMData.isAppOfArity ``Nonempty 1 then
        false
      else
        let oname? :=
          match tv.value.consumeMData with
          | .proj ``Subtype 1 s => pointedOpaqueName? s
          | .proj ``NonemptyType 1 s => pointedOpaqueName? s
          | e =>
            if e.isAppOfArity ``Subtype.property 3 then
              let args := e.getAppArgs
              if args[0]!.consumeMData.isSort && isNonemptyPredExpr args[1]! then
                pointedOpaqueName? args[2]!
              else none
            else if e.isAppOfArity `NonemptyType.property 1 then
              pointedOpaqueName? e.appArg!
            else none
        match oname? with
        | some oname => isPointedTypeArg oname tv.type.consumeMData.appArg!
        | none => false
    | _ => false

private def isLayer1CompilerAuxThm (env : Environment) (c : ConstantInfo)
    (roleM : DagModuleRole := .other) : Bool :=
  let n := c.name
  if env.isProjectionFn n || isPointedNonemptyInstance env roleM c then
    true
  else if (Lean.declRangeExt.find? env n).isSome then
    false
  else
    let u := (privateToUserName? n).getD n
    let s := nameLastStr u
    let ps := nameLastStr u.getPrefix
    isCompilerAuxThm env n || isLazyAuxModelSuffix s ||
      s == "_sunfold" || s.startsWith "_cstage" || s == "rec" || s == "recOn" ||
      s == "casesOn" || s == "binductionOn" || s == "ctorElim" ||
      s == "ofNat_ctorIdx" || s == "_arg_pusher" ||
      (s == "eq" && (ps == "brecOn" || (ps.startsWith "brecOn_" && !(ps.drop 7).isEmpty && (ps.drop 7).all Char.isDigit))) ||
      (s.startsWith "_sizeOf_" && s.endsWith "_eq" &&
        (let mid := (s.drop 8).dropEnd 3; !mid.isEmpty && mid.all Char.isDigit)) ||
      (s.startsWith "_simp_" && !(s.drop 6).isEmpty && (s.drop 6).all Char.isDigit) ||
      (s.startsWith "_eq_" && !(s.drop 4).isEmpty && (s.drop 4).all Char.isDigit) ||
      u.components.any fun seg =>
        let ss := seg.toString
        ss.startsWith "match_" || ss.startsWith "_proof_" || ss.startsWith "_sparseCasesOn_"

private partial def isPropOrPredExpr (env : Environment) (lctx : LocalContext) (nextId : Nat) (e : Expr) : Bool :=
  match Lean.Kernel.whnf env lctx e with
  | .error _ => true
  | .ok w =>
    match w with
    | .sort .zero => true
    | .sort (.succ _) => false
    | .forallE n dom body bi =>
      let fvId : FVarId := { name := .num `_l1_chk nextId }
      let lctx' := lctx.mkLocalDecl fvId n dom bi .default
      isPropOrPredExpr env lctx' (nextId + 1) (body.instantiate1 (.fvar fvId))
    | _ =>
      match Lean.Kernel.check env lctx w with
      | .error _ => true
      | .ok wTy =>
        match Lean.Kernel.whnf env lctx wTy with
        | .error _ => true
        | .ok (.sort .zero) => true
        | .ok _ => false

private def isPropOrPredType (env : Environment) (levelParams : List Name) (type : Expr) : Bool :=
  let lvls := levelParams.map fun _ => Level.succ .zero
  let ty := type.instantiateLevelParams levelParams lvls
  isPropOrPredExpr env {} 0 ty

private def isPropOrPredDef (env : Environment) (dv : DefinitionVal) : Bool :=
  isPropOrPredType env dv.levelParams dv.type

private def collectSameModRuntimeReachable (env : Environment) (data : ModuleData) : Std.HashSet Name := Id.run do
  let mut modConsts : Std.HashMap Name ConstantInfo := Std.HashMap.emptyWithCapacity data.constants.size
  for c in data.constants do
    modConsts := modConsts.insert c.name c
  let mut work : Array Name := #[]
  for c in data.constants do
    if let .defnInfo dv := c then
      let isSeedDef :=
        !isPropOrPredDef env dv &&
          ((Lean.declRangeExt.find? env c.name).isSome ||
            match c.name with
            | .str p "_unsafe_rec" =>
              dv.safety == .partial && (Lean.declRangeExt.find? env p).isSome
            | .str (.str structName fieldName) "_default" =>
              let ownerStruct :=
                if modConsts.contains structName then structName
                else (privateToUserName? structName).getD structName
              dv.safety == .safe &&
                Lean.getDefaultFnForField? env ownerStruct (.str .anonymous fieldName) == some c.name &&
                (Lean.declRangeExt.find? env ownerStruct).isSome &&
                match modConsts.get? ownerStruct with
                | some (.inductInfo iv) => !isPropOrPredType env iv.levelParams iv.type
                | _ => false
            | _ => false)
      if isSeedDef then
        for u in dv.type.getUsedConstants ++ dv.value.getUsedConstants do
          if modConsts.contains u then
            work := work.push u
  let mut reachable : Std.HashSet Name := {}
  while !work.isEmpty do
    let u := work.back!
    work := work.pop
    if reachable.contains u then continue
    reachable := reachable.insert u
    match modConsts.get? u with
    | some c@(.thmInfo tv) =>
      if isPrivateName u || isLayer1CompilerAuxThm env c then
        for w in tv.type.getUsedConstants ++ tv.value.getUsedConstants do
          if modConsts.contains w && !reachable.contains w then
            work := work.push w
    | some (.defnInfo dv) =>
      if (Lean.declRangeExt.find? env u).isNone then
        for w in dv.type.getUsedConstants ++ dv.value.getUsedConstants do
          if modConsts.contains w && !reachable.contains w then
            work := work.push w
    | _ => pure ()
  return reachable

private def auditImportDagEnv
    (env : Environment)
    (includeMod : Name → Bool)
    (allPassMap canReachMap : Std.HashMap Name (Array Name))
    (scanPublicAllPassDirect : Bool := false)
    (directDeps? : Option (Std.HashMap Name (Array Name)) := none)
    (strictSplitRoot : Bool := false) : DagAuditReport := Id.run do
  let knownPkgs := discoverDagPackages env.header.moduleNames
  let trans := computeLeanSweTransImports env
  let mut nonProofUsers : Std.HashSet Name := {}
  for h : i in [0 : env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if !isLeanSweMod m || isLeanSweUmbrella m then continue
    if (dagRoleOf knownPkgs m).isDisallowedSpecOrSigRole then continue
    let some data := env.header.moduleData[i]? | continue
    for c in data.constants do
      let u := (privateToUserName? c.name).getD c.name
      nonProofUsers := nonProofUsers.insert u
  let mut qualifyingThms : Std.HashSet Name := {}
  for (_, ts) in allPassMap.toList do
    for t in ts do
      qualifyingThms := qualifyingThms.insert t
  for (_, ts) in canReachMap.toList do
    for t in ts do
      qualifyingThms := qualifyingThms.insert t
  let modOf (c : Name) : Name :=
    env.getModuleIdxFor? c |>.bind (env.header.moduleNames[·]?) |>.getD .anonymous
  let originConstOf (u : Name) : Name := Id.run do
    let mut cur := u
    let mut stripped := false
    while true do
      if env.contains cur && (Lean.declRangeExt.find? env cur).isSome then
        return cur
      match cur with
      | .str p s =>
        if isLazyAuxModelSuffix s then
          cur := p
          stripped := true
        else
          break
      | _ => break
    if stripped && env.contains cur then cur else u
  let mut violations : Std.HashMap String String := {}
  let mut sigCounts : Std.HashMap String (Nat × Array String) := {}
  let mut checkedModules : Nat := 0
  for h : i in [0 : env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if m == `LeanSwe && includeMod m then
      if let some rootData := env.header.moduleData[i]? then
        for c in rootData.constants do
          if c matches .thmInfo _ && !isLayer1CompilerAuxThm env c then
            let key := s!"LAYER1_THM|{m}|{stableConstLabel c.name}"
            let msg := s!"LAYER1_THEOREM_FORBIDDEN: {stableConstLabel c.name} in {m} (Umbrella) is forbidden in Layer 1; move theorems to proofs/LeanSweProofs/<Pkg>/Proofs.lean or proofs/LeanSweProofs/<Pkg>/Properties.lean"
            violations := recordDagViolation violations key msg
    if !isLeanSweMod m || isLeanSweUmbrella m || !includeMod m then continue
    let some data := env.header.moduleData[i]? | continue
    checkedModules := checkedModules + 1
    let pkgM := dagPkgOf knownPkgs m
    let roleM := dagRoleOf knownPkgs m
    for j in trans[i]! do
      let t := env.header.moduleNames[j]!
      if t == m then continue
      let pkgT := dagPkgOf knownPkgs t
      let roleT := dagRoleOf knownPkgs t
      if pkgM == pkgT then
        if roleM == .types && roleT == .model then
          let key := s!"WITHIN|{m}|{t}"
          let msg := s!"DAG_WITHIN_VIOLATION: {m} ({roleM.label}) transitively imports same-package {t} ({roleT.label})"
          violations := recordDagViolation violations key msg
        if (roleM == .types || roleM == .model || roleM == .specTests) &&
            (roleT == .impl || roleT == .sysBridge || roleT == .iface || roleT.isDisallowedSpecOrSigRole) then
          let key := s!"WITHIN|{m}|{t}"
          let msg := s!"DAG_WITHIN_VIOLATION: {m} ({roleM.label}) transitively imports same-package {t} ({roleT.label})"
          violations := recordDagViolation violations key msg
        if roleM == .properties && roleT.isDisallowedSpecOrSigRole && roleT != .properties then
          let key := s!"WITHIN|{m}|{t}"
          let msg := s!"DAG_WITHIN_VIOLATION: {m} ({roleM.label}) transitively imports same-package {t} ({roleT.label})"
          violations := recordDagViolation violations key msg
        if roleM == .specMutants &&
            (roleT == .impl || roleT == .sysBridge || roleT == .iface ||
             roleT == .properties || roleT == .runtimeTests || roleT == .testSupport ||
             roleT == .umbrella || roleT == .other) then
          let key := s!"WITHIN|{m}|{t}"
          let msg := s!"DAG_WITHIN_VIOLATION: {m} ({roleM.label}) transitively imports same-package {t} ({roleT.label})"
          violations := recordDagViolation violations key msg
        let isAeneasImpl := roleM == .impl && m.components.contains `Aeneas
        if (roleM == .impl || roleM == .sysBridge || roleM == .iface) &&
            ((roleT == .model && !isAeneasImpl) || roleT == .specTests || roleT.isDisallowedSpecOrSigRole) then
          let key := s!"WITHIN|{m}|{t}"
          let msg := s!"DAG_WITHIN_VIOLATION: {m} ({roleM.label}) transitively imports same-package {t} ({roleT.label})"
          violations := recordDagViolation violations key msg
      else
        if (roleM == .types || roleM == .impl || roleM == .sysBridge || roleM == .iface) &&
            (roleT == .model || roleT == .specTests || roleT.isDisallowedSpecOrSigRole) then
          let key := s!"TRANS_LEAK|{m}|{t}"
          let msg := s!"DAG_TRANS_LEAK: {m} ({roleM.label}) transitively imports cross-package {t} ({roleT.label})"
          violations := recordDagViolation violations key msg
        if roleM == .model &&
            (roleT == .specTests || roleT.isDisallowedSpecOrSigRole) then
          let key := s!"TRANS_LEAK|{m}|{t}"
          let msg := s!"DAG_TRANS_LEAK: {m} ({roleM.label}) transitively imports cross-package {t} ({roleT.label})"
          violations := recordDagViolation violations key msg
        if (roleM == .specTests || roleM == .properties || roleM == .specMutants) && roleT.isDisallowedSpecOrSigRole then
          let key := s!"TRANS_LEAK|{m}|{t}"
          let msg := s!"DAG_TRANS_LEAK: {m} ({roleM.label}) transitively imports cross-package {t} ({roleT.label})"
          violations := recordDagViolation violations key msg
    let mut directCrossNonPublic : Std.HashSet Name := {}
    for imp in data.imports do
      let t := imp.module
      if !isLeanSweMod t || isLeanSweUmbrella t then continue
      let pkgT := dagPkgOf knownPkgs t
      let roleT := dagRoleOf knownPkgs t
      let allowedCrossProofImport :=
        isProofsSourceMod knownPkgs m strictSplitRoot &&
          isTopLevelProofOrPropMod knownPkgs t strictSplitRoot &&
          isDeclaredDirectDep directDeps? pkgM pkgT
      if pkgM != pkgT && roleT != .types && roleT != .model && roleT != .iface && !allowedCrossProofImport then
        directCrossNonPublic := directCrossNonPublic.insert t
        let key := s!"CROSS|{m}|{t}"
        let msg := s!"DAG_CROSS_IMPORT_VIOLATION: {m} ({roleM.label}) directly imports cross-package {t} ({roleT.label}; only Types/Model/Interface or direct-dep top-level Proofs/Properties allowed)"
        violations := recordDagViolation violations key msg
    let isStrictLayer1NoThm :=
      roleM == .types || roleM == .iface || roleM == .other || roleM == .umbrella ||
        roleM == .testSupport || roleM == .runtimeTests ||
        (strictSplitRoot && roleM != .impl && roleM != .sysBridge)
    if m.getRoot == `LeanSwe && (isStrictLayer1NoThm || roleM == .impl || roleM == .sysBridge) then
      let pkgRel := String.intercalate "/" (pkgM.components.drop 1 |>.map (·.toString))
      let runtimeReach :=
        if roleM == .impl || roleM == .sysBridge then collectSameModRuntimeReachable env data else {}
      for c in data.constants do
        if c matches .thmInfo _ && !isLayer1CompilerAuxThm env c roleM then
          if isStrictLayer1NoThm then
            let key := s!"LAYER1_THM|{m}|{stableConstLabel c.name}"
            let msg := s!"LAYER1_THEOREM_FORBIDDEN: {stableConstLabel c.name} in {m} ({roleM.label}) is forbidden in Layer 1; move theorems to proofs/LeanSweProofs/{pkgRel}/Proofs.lean or proofs/LeanSweProofs/{pkgRel}/Properties.lean"
            violations := recordDagViolation violations key msg
          else if !isPrivateName c.name then
            let key := s!"LAYER1_PUB_THM|{m}|{c.name}"
            let msg := s!"LAYER1_PUBLIC_THEOREM_FORBIDDEN: {c.name} in {m} ({roleM.label}) is a public theorem in Layer 1; move it to proofs/LeanSweProofs/{pkgRel}/Proofs.lean or proofs/LeanSweProofs/{pkgRel}/Properties.lean (or mark private if used by a same-file runtime def)"
            violations := recordDagViolation violations key msg
          else if !runtimeReach.contains c.name then
            let key := s!"LAYER1_UNUSED_THM|{m}|{stableConstLabel c.name}"
            let msg := s!"LAYER1_UNUSED_PRIVATE_THEOREM: {stableConstLabel c.name} in {m} ({roleM.label}) is not referenced by any same-file runtime def; move it to proofs/LeanSweProofs/{pkgRel}/Proofs.lean or proofs/LeanSweProofs/{pkgRel}/Properties.lean"
            violations := recordDagViolation violations key msg
    for c in data.constants do
      let uName := (privateToUserName? c.name).getD c.name
      if roleM.isDisallowedSpecOrSigRole && isModelNamespaceDeclName uName && !isCompilerLazyModelAux env nonProofUsers c then
        let key := s!"PROOF_NS_MODEL|{m}|{uName}"
        let msg := s!"PROOF_MODEL_NS_FORBIDDEN: {m} ({roleM.label}) defines {stableConstLabel c.name} inside Model namespace"
        violations := recordDagViolation violations key msg
      let usedTy := c.type.getUsedConstants
      let usedVal := match c with
        | .defnInfo v => v.value.getUsedConstants
        | .opaqueInfo v => v.value.getUsedConstants
        | .thmInfo v => v.value.getUsedConstants
        | _ => #[]
      if roleM == .specTests || roleM == .properties then
        for u in usedTy ++ usedVal do
          let um := modOf u
          if isLeanSweMod um then
            let roleU := dagRoleOf knownPkgs um
            if !(roleM == .properties && dagPkgOf knownPkgs um == pkgM && roleU == .properties) &&
                roleU.isDisallowedSpecOrSigRole then
              let uLbl := stableConstLabel u
              let key := s!"SPEC_PROOF_CONST|{m}|{stableConstLabel c.name}|{um}|{uLbl}"
              let msg := s!"PROOF_CONST_IN_SPEC: {stableConstLabel c.name} in {m} references disallowed {roleU.label} constant {uLbl} from {um}"
              violations := recordDagViolation violations key msg
      if roleM != .specMutants && roleM != .runtimeTests &&
          !isPrivateName c.name && !c.name.isInternalOrNum && !env.isProjectionFn c.name then
        let short := c.name.getString!
        if short == "obeys_model" then
          let mut seenU : Std.HashSet String := {}
          for u in c.type.getUsedConstants do
            let um := modOf u
            if isLeanSweMod um then
              let roleU := dagRoleOf knownPkgs um
              let allowedPropHead :=
                roleU == .properties && dagPkgOf knownPkgs um == pkgM && isOnlyPromiseHeadInSig c.type u
              if roleU.isDisallowedSpecOrSigRole && !allowedPropHead then
                let uLbl := stableConstLabel u
                let dedupKey := s!"{um}|{uLbl}"
                if !seenU.contains dedupKey then
                  seenU := seenU.insert dedupKey
                  let key := s!"REFINES_PROOF_CONST|{c.name}|{um}|{uLbl}"
                  let msg := s!"PROOF_CONST_IN_SIGNATURE: {c.name} in {m} uses disallowed {roleU.label} constant {uLbl} from {um}"
                  violations := recordDagViolation violations key msg
        else if let .thmInfo v := c then
          let isTrackedPromiseThm :=
            qualifyingThms.contains c.name ||
            (scanPublicAllPassDirect && v.type.getUsedConstants.any fun k => k == `Core.AllPass || k == `Core.CanReach)
          if isTrackedPromiseThm then
            let mut seenU : Std.HashSet String := {}
            for u in v.type.getUsedConstants do
              let um := modOf u
              if isLeanSweMod um then
                let roleU := dagRoleOf knownPkgs um
                let allowedPropHead :=
                  roleU == .properties && dagPkgOf knownPkgs um == pkgM && isOnlyPromiseHeadInSig v.type u
                if roleU.isDisallowedSpecOrSigRole && !allowedPropHead then
                  let uLbl := stableConstLabel u
                  let sKey := s!"{m}|{um}|{uLbl}"
                  if !seenU.contains sKey then
                    seenU := seenU.insert sKey
                    sigCounts := recordSigProofHit sigCounts sKey c.name.toString
      for u in usedTy ++ usedVal do
        let uOrigin := originConstOf u
        let um := modOf uOrigin
        if isLeanSweMod um && !isLeanSweUmbrella um then
          let pkgU := dagPkgOf knownPkgs um
          if pkgU != pkgM then
            let roleU := dagRoleOf knownPkgs um
            let uUser := (privateToUserName? uOrigin).getD uOrigin
            if roleU != .types && roleU != .model && roleU != .iface then
              let uMod := modOf u
              let uActualUser := (privateToUserName? u).getD u
              let isPublicProofThm :=
                !isPrivateName u && !uActualUser.components.contains `Internal &&
                  !env.isProjectionFn u && (Lean.declRangeExt.find? env u).isSome &&
                  match env.find? u with
                  | some (.thmInfo _) => true
                  | _ => false
              let allowedCrossProofRef :=
                isProofsSourceMod knownPkgs m strictSplitRoot &&
                  isTopLevelProofOrPropMod knownPkgs uMod strictSplitRoot &&
                  isDeclaredDirectDep directDeps? pkgM (dagPkgOf knownPkgs uMod) &&
                  isPublicProofThm
              let reportMod :=
                if isLeanSweMod uMod && !isLeanSweUmbrella uMod && dagPkgOf knownPkgs uMod != pkgM then uMod
                else um
              if !allowedCrossProofRef && !directCrossNonPublic.contains um && !directCrossNonPublic.contains reportMod then
                let key := s!"CROSS_REF|{m}|{reportMod}"
                let msg := s!"DAG_CROSS_REACHIN_VIOLATION: {m} ({roleM.label}) reaches into cross-package {reportMod} ({(dagRoleOf knownPkgs reportMod).label}) via {stableConstLabel c.name} -> {stableConstLabel u}"
                violations := recordDagViolation violations key msg
            else
              if uUser.components.contains `Internal then
                let key := s!"CROSS_INTERNAL|{m}|{um}|{uUser}"
                let msg := s!"DAG_CROSS_INTERNAL_REACHIN: {m} ({roleM.label}) references cross-package internal constant {uUser} in {um}"
                violations := recordDagViolation violations key msg
  return { violations, sigProofCounts := sigCounts, checkedModules }

private def mergeDagReports (a b : DagAuditReport) : DagAuditReport := Id.run do
  let mut v := a.violations
  for (k, msg) in b.violations.toList do
    v := recordDagViolation v k msg
  let mut sc := a.sigProofCounts
  for (k, (cnt, samples)) in b.sigProofCounts.toList do
    sc := match sc.get? k with
      | some (prev, pSamples) =>
        let merged := samples.foldl (fun acc s => if acc.size < 3 && !acc.contains s then acc.push s else acc) pSamples
        sc.insert k (prev + cnt, merged)
      | none =>
        let capped := samples.foldl (fun acc s => if acc.size < 3 && !acc.contains s then acc.push s else acc) #[]
        sc.insert k (cnt, capped)
  return { violations := v, sigProofCounts := sc, checkedModules := a.checkedModules + b.checkedModules }

private def encodeDagReportWireLines (rep : DagAuditReport) : Array String := Id.run do
  let mut lines : Array String := #[]
  for (k, msg) in rep.violations.toList do
    lines := lines.push s!"PFW_DAG_V:{k}\t{msg}"
  for (k, (cnt, samples)) in rep.sigProofCounts.toList do
    lines := lines.push s!"PFW_DAG_S:{k}\t{cnt}\t{String.intercalate "," samples.toList}"
  lines := lines.push s!"PFW_DAG_MODS:{rep.checkedModules}"
  return lines

private def parseDagWireLine? (ln : String) : Option DagAuditReport :=
  if ln.startsWith "PFW_DAG_V:" then
    let body := (ln.drop 10).toString
    match body.splitOn "\t" with
    | k :: rest =>
      let msg := String.intercalate "\t" rest
      some { violations := recordDagViolation {} k msg }
    | [] => none
  else if ln.startsWith "PFW_DAG_S:" then
    let body := (ln.drop 10).toString
    match body.splitOn "\t" with
    | [k, cntStr, sampleCsv] =>
      let cnt := cntStr.toNat!
      let samples := (sampleCsv.splitOn ",").filter (!·.isEmpty) |>.toArray
      some { sigProofCounts := ({} : Std.HashMap String (Nat × Array String)).insert k (cnt, samples) }
    | _ => none
  else if ln.startsWith "PFW_DAG_MODS:" then
    some { checkedModules := (ln.drop 13).toString.toNat! }
  else
    none

private def decodeDagReportWireLines (lines : Array String) : DagAuditReport :=
  lines.foldl (init := {}) fun acc ln =>
    match parseDagWireLine? ln with
    | some delta => mergeDagReports acc delta
    | none => acc

private def formatDagAuditErrors (rep : DagAuditReport) : Array String := Id.run do
  let mut errs : Array String := #[]
  let obsKeys := (rep.violations.toList.map (·.1)).toArray.qsort (· < ·)
  for k in obsKeys do
    errs := errs.push s!"{rep.violations.getD k k} [key={k}]"
  let obsSigKeys := (rep.sigProofCounts.toList.map (·.1)).toArray.qsort (· < ·)
  for k in obsSigKeys do
    let (obsCnt, samples) := rep.sigProofCounts.getD k (0, #[])
    let sampleStr := String.intercalate ", " samples.toList
    errs := errs.push s!"PROOF_CONST_IN_SIGNATURE: {k} count={obsCnt} (e.g. {sampleStr})"
  return errs

private def isAsciiAlpha (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

private def isAsciiIdentCont (c : Char) : Bool :=
  isAsciiAlpha c || ('0' ≤ c && c ≤ '9') || c == '_'

private def isValidManifestOpIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isAsciiAlpha c && cs.all isAsciiIdentCont

private structure ManifestPkgSpec where
  name : Name
  kind : String
  purity : String
  deps : Array Name
  externalBoundary : Bool
  fuzzSuite? : Option String := none
  specStyle? : Option String := none
  deriving Inhabited

private structure PackageManifest where
  version : Nat
  packages : Std.HashMap Name ManifestPkgSpec
  deriving Inhabited

private def manifestDirectDeps (manifest : PackageManifest) : Std.HashMap Name (Array Name) := Id.run do
  let mut out : Std.HashMap Name (Array Name) := {}
  for (pkg, spec) in manifest.packages.toList do
    out := out.insert pkg spec.deps
  return out

private def parsePackageManifest (raw : String) : Except String PackageManifest := do
  let json ← Lean.Json.parse raw |>.mapError (fun e => s!"MANIFEST_SCHEMA_ERROR: invalid JSON ({e})")
  let ver ← match json.getObjVal? "version" with
    | .ok (.num n) =>
      if n.exponent == 0 && n.mantissa >= 0 then pure n.mantissa.toNat
      else .error "MANIFEST_SCHEMA_ERROR: 'version' must be a natural number"
    | _ => .error "MANIFEST_SCHEMA_ERROR: missing numeric 'version'"
  if ver != 1 then
    .error s!"MANIFEST_SCHEMA_ERROR: unsupported version {ver} (expected 1)"
  let pkgsJson ← json.getObjVal? "packages" |>.mapError (fun _ => "MANIFEST_SCHEMA_ERROR: missing 'packages' object")
  let .obj pkgsObj := pkgsJson | .error "MANIFEST_SCHEMA_ERROR: 'packages' must be an object"
  let mut pkgs : Std.HashMap Name ManifestPkgSpec := {}
  for (pkgStr, entry) in pkgsObj do
    let .obj entryObj := entry | .error s!"MANIFEST_SCHEMA_ERROR: {pkgStr} entry must be an object"
    for (k, _) in entryObj do
      if k != "kind" && k != "purity" && k != "deps" && k != "external_boundary" &&
          k != "fuzz_suite" && k != "spec_style" && k != "unmodeled_pure_ops" then
        .error s!"MANIFEST_SCHEMA_ERROR: {pkgStr} has unknown key '{k}'"
    let pkgName := pkgStr.toName
    let kind ← entry.getObjValAs? String "kind"
      |>.mapError (fun _ => s!"MANIFEST_SCHEMA_ERROR: {pkgStr} missing string 'kind'")
    if kind != "model" && kind != "support" && kind != "property" then
      .error s!"MANIFEST_SCHEMA_ERROR: {pkgStr} has invalid kind '{kind}'"
    let purity ← entry.getObjValAs? String "purity"
      |>.mapError (fun _ => s!"MANIFEST_SCHEMA_ERROR: {pkgStr} missing string 'purity'")
    if purity != "pure" && purity != "nondet_io" && purity != "mixed" && purity != "types_only" then
      .error s!"MANIFEST_SCHEMA_ERROR: {pkgStr} has invalid purity '{purity}'"
    let extB ← entry.getObjValAs? Bool "external_boundary"
      |>.mapError (fun _ => s!"MANIFEST_SCHEMA_ERROR: {pkgStr} missing bool 'external_boundary'")
    if purity == "pure" && extB then
      .error s!"MANIFEST_SCHEMA_ERROR: {pkgStr} cannot be both purity='pure' and external_boundary=true"
    let depsJson ← entry.getObjVal? "deps"
      |>.mapError (fun _ => s!"MANIFEST_SCHEMA_ERROR: {pkgStr} missing array 'deps'")
    let .arr depsArr := depsJson | .error s!"MANIFEST_SCHEMA_ERROR: {pkgStr} 'deps' must be an array"
    let mut deps : Array Name := #[]
    for d in depsArr do
      match d.getStr? with
      | .ok ds => deps := deps.push ds.toName
      | .error _ => .error s!"MANIFEST_SCHEMA_ERROR: {pkgStr} 'deps' entry must be a string"
    let fuzzSuite? ← match entry.getObjVal? "fuzz_suite" with
      | .error _ => pure none
      | .ok fsVal =>
        match fsVal.getStr? with
        | .ok fsStr =>
          if fsStr.trimAscii.toString.isEmpty then
            .error s!"MANIFEST_SCHEMA_ERROR: {pkgStr} has empty 'fuzz_suite'"
          else pure (some fsStr)
        | .error _ => .error s!"MANIFEST_SCHEMA_ERROR: {pkgStr} has non-string 'fuzz_suite'"
    let specStyle? ← match entry.getObjVal? "spec_style" with
      | .error _ => pure none
      | .ok ssVal =>
        match ssVal.getStr? with
        | .ok ssStr =>
          if ssStr != "pure_eq" && ssStr != "inverse_render" && ssStr != "state_step" then
            .error s!"MANIFEST_SCHEMA_ERROR: {pkgStr} has invalid spec_style '{ssStr}'"
          else pure (some ssStr)
        | .error _ => .error s!"MANIFEST_SCHEMA_ERROR: {pkgStr} has non-string 'spec_style'"
    match entry.getObjVal? "unmodeled_pure_ops" with
    | .error _ => pure ()
    | .ok uVal =>
      if kind != "model" then
        .error s!"MANIFEST_SCHEMA_ERROR: {pkgStr} declares 'unmodeled_pure_ops' with kind='{kind}' (expected 'model')"
      else if purity != "mixed" && purity != "nondet_io" then
        .error s!"MANIFEST_SCHEMA_ERROR: {pkgStr} declares 'unmodeled_pure_ops' with purity='{purity}' (expected 'mixed' or 'nondet_io')"
      else if specStyle? != some "state_step" then
        .error s!"MANIFEST_SCHEMA_ERROR: {pkgStr} declares 'unmodeled_pure_ops' without spec_style='state_step'"
      else
        let .arr uArr := uVal
          | .error s!"MANIFEST_SCHEMA_ERROR: {pkgStr} 'unmodeled_pure_ops' must be an array"
        if uArr.isEmpty then
          .error s!"MANIFEST_SCHEMA_ERROR: {pkgStr} 'unmodeled_pure_ops' must be non-empty"
        else
          let mut seen : Std.HashSet String := {}
          let mut prev? : Option String := none
          for item in uArr do
            let opStr ← item.getStr?
              |>.mapError (fun _ => s!"MANIFEST_SCHEMA_ERROR: {pkgStr} 'unmodeled_pure_ops' entry must be a string")
            if !isValidManifestOpIdent opStr then
              .error s!"MANIFEST_SCHEMA_ERROR: {pkgStr} has invalid identifier '{opStr}' in 'unmodeled_pure_ops'"
            if seen.contains opStr then
              .error s!"MANIFEST_SCHEMA_ERROR: {pkgStr} has duplicate entry '{opStr}' in 'unmodeled_pure_ops'"
            if let some prev := prev? then
              if !(prev < opStr) then
                .error s!"MANIFEST_SCHEMA_ERROR: {pkgStr} 'unmodeled_pure_ops' must be sorted"
            seen := seen.insert opStr
            prev? := some opStr
    pkgs := pkgs.insert pkgName {
      name := pkgName
      kind := kind
      purity := purity
      deps := deps
      externalBoundary := extB
      fuzzSuite? := fuzzSuite?
      specStyle? := specStyle?
    }
  return { version := ver, packages := pkgs }

private def loadPackageManifest (repoDir : System.FilePath) : IO (Except String PackageManifest) := do
  let path := repoDir / "scripts" / "package_manifest.json"
  unless ← path.pathExists do
    return .error s!"MANIFEST_MISSING: {path} not found"
  let raw ← IO.FS.readFile path
  return parsePackageManifest raw

private structure ManifestAuditReport where
  hardErrors : Array String := #[]
  modelPresenceObs : Std.HashMap String String := {}
  middleHookObs : Std.HashMap String String := {}
  obeysSynthObs : Std.HashMap String String := {}
  checkedModelPkgs : Nat := 0
  checkedWiredPkgs : Nat := 0
  checkedSynthPkgs : Nat := 0

private def recordManifestObs (m : Std.HashMap String String) (key msg : String) :
    Std.HashMap String String :=
  match m.get? key with
  | some prev => if prev == msg then m else m.insert key s!"{prev}; {msg}"
  | none => m.insert key msg

private def modOfConst (env : Environment) (c : Name) : Name :=
  env.getModuleIdxFor? c |>.bind (env.header.moduleNames[·]?) |>.getD .anonymous

private def isAllowedCoreRuntimeCap (c : Name) : Bool :=
  c == `Core.ioConcOps

private def isDepDefaultCap (depSet : Std.HashSet Name) (c : Name) : Bool :=
  let s := c.getString!
  (s == "defaultApi" || s == "defaultOps" || s == "defaultOpsBase") && depSet.contains c.getPrefix

private def isKnownContractPredHead (fn : Name) : Bool :=
  fn == `Core.ObeysPure || fn == `Core.ObeysPure2 || fn == `Core.ObeysPure3 || fn == `Core.ObeysPure4 ||
    fn == `Core.ObeysPureEq || fn == `Core.ObeysPureEq2 || fn == `Core.ObeysPureEq3 || fn == `Core.ObeysPureEq4 ||
    fn == `Core.ObeysInverseRender || fn == `Core.ObeysInverseRenderWithin ||
    fn == `Core.ObeysPureFrom || fn == `Core.ObeysInverseRenderFrom ||
    fn == `Core.ObeysStep || fn == `Core.ObeysStepExcept || fn == `Core.ObeysStepId ||
    fn == `Core.ObeysStepFrom || fn == `Core.ObeysStepFromFinally || fn == `Core.ObeysStepFromConc ||
    fn == `Core.ObeysStepFromExcept || fn == `Core.ObeysStepFromConcCell || fn == `Core.ObeysStepFrom2

private def isTrivialTruePred (env : Environment) (e : Expr) : Bool :=
  let b := (peelLambdas e).consumeMData
  if b.isConstOf ``True then true
  else match b.getAppFn.consumeMData with
    | .const fn _ =>
      match env.find? fn with
      | some (.defnInfo dv) => (peelLambdas dv.value).consumeMData.isConstOf ``True
      | _ => false
    | _ => false

private def isTrivialFalsePred (env : Environment) (e : Expr) : Bool :=
  let b := (peelLambdas e).consumeMData
  if b.isConstOf ``False then true
  else match b.getAppFn.consumeMData with
    | .const fn _ =>
      match env.find? fn with
      | some (.defnInfo dv) => (peelLambdas dv.value).consumeMData.isConstOf ``False
      | _ => false
    | _ => false

private def isTrivialFalseBoolFn (env : Environment) (e : Expr) : Bool :=
  let b := (peelLambdas e).consumeMData
  if b.isConstOf ``Bool.false then true
  else match b.getAppFn.consumeMData with
    | .const fn _ =>
      match env.find? fn with
      | some (.defnInfo dv) => (peelLambdas dv.value).consumeMData.isConstOf ``Bool.false
      | _ => false
    | _ => false

private def isVacuousFalseUnaryPred (env : Environment) (domTy predExpr : Expr) : MetaM Bool := do
  if isTrivialFalsePred env predExpr then return true
  Meta.withLocalDeclD `_vacArg domTy fun x => do
    let app := (mkApp predExpr x).headBeta
    let w := (← Meta.withTransparency .all (Meta.whnf app)).consumeMData
    if w.isConstOf ``False then return true
    if w.isAppOfArity ``Eq 3 then
      let lhs := (← Meta.withTransparency .all (Meta.whnf w.appFn!.appArg!)).consumeMData
      let rhs := (← Meta.withTransparency .all (Meta.whnf w.appArg!)).consumeMData
      if (lhs.isConstOf ``Bool.false && rhs.isConstOf ``Bool.true) ||
          (lhs.isConstOf ``Bool.true && rhs.isConstOf ``Bool.false) then
        return true
    return false

private def declTypeTouchesConcreteIo (ty : Expr) : MetaM Bool :=
  Meta.forallTelescopeReducing ty fun xs ret => do
    let retW ← Meta.withTransparency .reducible (Meta.whnf ret)
    if typeMentionsIOEffect retW || retW.getUsedConstants.contains ``IO then
      return true
    for x in xs do
      let xTyW ← Meta.withTransparency .reducible (Meta.whnf (← Meta.inferType x))
      if typeMentionsIOEffect xTyW || xTyW.getUsedConstants.contains ``IO then
        return true
    return false

private def exprDelegatesToCanonicalDefault
    (env : Environment) (defApiName defOpsName : Name) (e : Expr)
    (defOpsBaseName? : Option Name := none) : Bool :=
  let body := (peelLambdas (etaReduceExpr e)).consumeMData
  let isCanonName (u : Name) : Bool :=
    u == defApiName || u == defOpsName || defOpsBaseName? == some u
  let isCanonTarget (t : Expr) : Bool :=
    match t.consumeMData with
    | .const u _ => isCanonName u
    | _ => false
  let fn := body.getAppFn.consumeMData
  let args := body.getAppArgs
  let headOk := match fn with
    | .proj _ _ s => isCanonTarget s
    | .const fnName _ => env.isProjectionFn fnName && args.any isCanonTarget
    | _ => false
  if !headOk then false
  else
    e.getUsedConstants.all fun u =>
      if isCanonName u || env.isProjectionFn u then true
      else
        let m := modOfConst env u
        !isLeanSweMod m ||
          match env.find? u with
          | some (.inductInfo _) | some (.ctorInfo _) => true
          | _ => m.components.contains `Types || m.components.contains `Model

private def checkConcreteIoInterfaceDecls
    (env : Environment) (pkg ifaceMod defApiName defOpsName : Name)
    (defOpsBaseName? : Option Name := none) : MetaM (Array String) := do
  let some idx := env.header.moduleNames.findIdx? (· == ifaceMod) | return #[]
  let some data := env.header.moduleData[idx]? | return #[]
  let mut errs : Array String := #[]
  for c in data.constants do
    let .defnInfo dv := c | continue
    if isPrivateOrInternal c.name || env.isProjectionFn c.name then continue
    if c.name == defApiName || c.name == defOpsName || defOpsBaseName? == some c.name then continue
    if ← declTypeTouchesConcreteIo dv.type then
      if dv.safety != .safe ||
          !exprDelegatesToCanonicalDefault env defApiName defOpsName dv.value defOpsBaseName? then
        errs := errs.push s!"MIDDLE_HOOK_VIOLATION: {c.name} in {ifaceMod} exposes concrete IO without delegating directly to {pkg}.defaultApi/defaultOps"
  return errs

private def extractStepFromConj? (ab : Expr) : Option (Name × Array Expr × Expr) :=
  if ab.isAppOfArity `Core.ObeysStepFrom 16 || ab.isAppOfArity `Core.ObeysStepFromFinally 16 ||
      ab.isAppOfArity `Core.ObeysStepFromConc 16 || ab.isAppOfArity `Core.ObeysStepFromExcept 16 then
    let a := ab.getAppArgs
    match (peelLambdas (etaReduceExpr a[13]!)).consumeMData.getAppFn.consumeMData with
    | .const mkFn _ => some (mkFn, #[a[2]!], a[3]!)
    | _ => none
  else if ab.isAppOfArity `Core.ObeysStepFromConcCell 19 then
    let a := ab.getAppArgs
    match (peelLambdas (etaReduceExpr a[16]!)).consumeMData.getAppFn.consumeMData with
    | .const mkFn _ => some (mkFn, #[a[3]!], a[5]!)
    | _ => none
  else if ab.isAppOfArity `Core.ObeysStepFrom2 21 then
    let a := ab.getAppArgs
    match (peelLambdas (etaReduceExpr a[18]!)).consumeMData.getAppFn.consumeMData with
    | .const mkFn _ => some (mkFn, #[a[2]!, a[3]!], a[4]!)
    | _ => none
  else
    none

private def countExplicitBinders (e : Expr) : Nat := Id.run do
  let mut cur := e.consumeMData
  let mut acc : Nat := 0
  while cur.isForall do
    let .forallE _ _ body bi := cur | break
    if bi == .default then acc := acc + 1
    cur := body.consumeMData
  return acc

private def unfoldThinIfaceBuilder (env : Environment) (pkg c : Name) : Name :=
  let step1 :=
    if modOfConst env c == Name.str pkg "Interface" then
      match env.find? c with
      | some (.defnInfo dv) =>
        match (peelLambdas (etaReduceExpr dv.value)).consumeMData.getAppFn.consumeMData with
        | .const tgt _ =>
          if modOfConst env tgt == Name.str pkg "Impl" && tgt.getString!.startsWith "mk" &&
              (env.find? tgt |>.any fun tci => countExplicitBinders dv.type <= countExplicitBinders tci.type) then
            tgt
          else c
        | _ => c
      | _ => c
    else c
  if modOfConst env step1 == Name.str pkg "Impl" then
    match env.find? step1 with
    | some (.defnInfo dv) =>
      match (peelLambdas (etaReduceExpr dv.value)).consumeMData.getAppFn.consumeMData with
      | .const tgt _ =>
        if modOfConst env tgt == Name.str pkg "Impl" && tgt.getString!.startsWith "mk" &&
            (env.find? tgt |>.any fun tci => countExplicitBinders dv.type <= countExplicitBinders tci.type) then
          tgt
        else step1
      | _ => step1
    | _ => step1
  else step1

private def isPkgBuilderConst (env : Environment) (pkg c : Name) : Bool :=
  let m := modOfConst env c
  let s := c.getString!
  s.startsWith "mk" &&
    ((m == Name.str pkg "Impl" && (c.components.contains `Internal || c.components.contains `Impl)) ||
      (m == Name.str pkg "Interface" && (c.components.contains `Internal || unfoldThinIfaceBuilder env pkg c != c)))

private def isPureCapContainerCtor (env : Environment) (pkg ctorName : Name) : Bool :=
  match env.find? ctorName with
  | some (.ctorInfo ci) =>
    if !Lean.isStructure env ci.induct then false
    else
      let m := normalizeLeanSweMod (modOfConst env ci.induct)
      let typesMod := Name.str pkg "Types"
      let modelMod := Name.str pkg "Model"
      m == typesMod || m == modelMod ||
        m.toString.startsWith (typesMod.toString ++ ".") ||
        m.toString.startsWith (modelMod.toString ++ ".")
  | _ => false

private def collectNonTypeNonInstArgs (env : Environment) (fnConst : Name) (args : Array Expr) :
    MetaM (Array Expr) := do
  let some ci := env.find? fnConst | return args
  Meta.forallTelescopeReducing ci.type fun xs _ => do
    let mut out : Array Expr := #[]
    let n := min xs.size args.size
    for i in [0 : n] do
      let x := xs[i]!
      let bi ← x.fvarId!.getBinderInfo
      if bi == .instImplicit then continue
      let xTy ← Meta.inferType x
      if ← Meta.isTypeFormerType xTy then continue
      if ← Meta.isProp xTy then continue
      out := out.push args[i]!
    return out

private def allowedInitRefIoConsts : Array Name := #[
  ``IO, ``IO.mkRef, ``IO.Ref, ``ST.mkRef, ``ST.Ref, ``ST.Prim.mkRef, ``ST.RefPointed,
  ``IO.RealWorld, ``IO.RealWorld.nonemptyType, ``IO.Error,
  ``BaseIO, ``EIO, ``BaseIO.toEIO, ``instMonadLiftBaseIOEIO
]

private def isAllowedInterfaceStateCellArg
    (env : Environment) (knownPkgs : Array Name) (pkg : Name) (depSet : Std.HashSet Name) (e : Expr) : Bool :=
  if !e.isAppOfArity `Core.ioStateCell 2 then false
  else
    match e.appArg!.consumeMData with
    | .const refName _ =>
      if !isPrivateName refName || modOfConst env refName != Name.str pkg "Interface" then false
      else if (getExternAttrData? env refName).isSome || (Lean.Compiler.getImplementedBy? env refName).isSome then false
      else
        match Lean.regularInitAttr.getParam? env refName with
        | none => false
        | some initFn =>
          if (getExternAttrData? env initFn).isSome || (Lean.Compiler.getImplementedBy? env initFn).isSome then false
          else
            match env.find? initFn with
            | some (.defnInfo iv) =>
              let usedVal := iv.value.getUsedConstants
              let usedAll := iv.type.getUsedConstants ++ usedVal
              iv.safety == .safe &&
                (usedVal.contains ``IO.mkRef || usedVal.contains ``ST.mkRef || usedVal.contains ``ST.Prim.mkRef) &&
                usedAll.all fun u =>
                  if u == refName || u == initFn then true
                  else
                    let uMod := modOfConst env u
                    if uMod.getRoot == `Core then uMod != `Core.Assumptions
                    else if isLeanSweMod uMod then
                      let uPkg := dagPkgOf knownPkgs uMod
                      let uRole := dagRoleOf knownPkgs uMod
                      (uPkg == pkg || depSet.contains uPkg) && (uRole == .types || uRole == .model)
                    else
                      let us := u.toString
                      if (getExternAttrData? env u).isSome || u.getRoot == `IO || u.components.contains `IO ||
                          us.startsWith "ST.Prim." || us.startsWith "BaseIO." ||
                          us.startsWith "Std.Internal." || us.startsWith "System.FilePath" ||
                          u == `dbgTrace || u == `dbgTraceVal then
                        allowedInitRefIoConsts.contains u
                      else
                        true
            | _ => false
    | _ => false

private def allowedInitMutexIoConsts : Array Name := #[
  ``IO, ``Std.Mutex, ``Std.Mutex.new, ``Std.BaseMutex, ``Std.BaseMutex.new,
  ``ST.Prim.mkRef, ``ST.Ref, ``ST.RefPointed,
  ``IO.RealWorld, ``IO.RealWorld.nonemptyType, ``IO.Error,
  ``BaseIO, ``EIO, ``BaseIO.toEIO, ``liftM,
  ``instMonadLiftTOfMonadLift, ``instMonadLiftBaseIOEIO, ``instMonadLiftT,
  ``MonadLiftT.monadLift, ``MonadLift.monadLift
]

private def computeTransAllowedPkgs (manifest : PackageManifest) (pkg : Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert pkg
  let mut stack : Array Name := #[pkg]
  while !stack.isEmpty do
    let cur := stack.back!
    stack := stack.pop
    if let some spec := manifest.packages.get? cur then
      for d in spec.deps do
        if !seen.contains d then
          seen := seen.insert d
          stack := stack.push d
  return seen

private def isAllowedInterfaceInitFn
    (env : Environment) (knownPkgs : Array Name) (manifest : PackageManifest)
    (modName cName initFn : Name) : Bool :=
  if !isPrivateName cName || dagRoleOf knownPkgs modName != .iface then false
  else if (getExternAttrData? env cName).isSome || (Lean.Compiler.getImplementedBy? env cName).isSome then false
  else if (getExternAttrData? env initFn).isSome || (Lean.Compiler.getImplementedBy? env initFn).isSome then false
  else
    let pkg := dagPkgOf knownPkgs modName
    let spec? := manifest.packages.get? pkg
    let allowedPkgs := computeTransAllowedPkgs manifest pkg
    match env.find? initFn with
    | some (.defnInfo iv) =>
      if iv.safety != .safe then false
      else
        let usedVal := iv.value.getUsedConstants
        let usedAll := iv.type.getUsedConstants ++ usedVal
        let isRefInit := usedVal.contains ``IO.mkRef || usedVal.contains ``ST.mkRef || usedVal.contains ``ST.Prim.mkRef
        let isMutexInit := (spec?.map (·.externalBoundary) |>.getD false) && usedVal.contains ``Std.Mutex.new
        let stdOk (allowList : Array Name) (u : Name) : Bool :=
          let us := u.toString
          if (getExternAttrData? env u).isSome || u.getRoot == `IO || u.components.contains `IO ||
              us.startsWith "ST.Prim." || us.startsWith "BaseIO." ||
              us.startsWith "Std.Internal." || us.startsWith "System.FilePath" ||
              u == `dbgTrace || u == `dbgTraceVal then
            allowList.contains u
          else true
        let refOk := isRefInit && usedAll.all fun u =>
          if u == cName || u == initFn then true
          else
            let uMod := modOfConst env u
            if uMod.getRoot == `Core then uMod != `Core.Assumptions
            else if isLeanSweMod uMod then
              let uPkg := dagPkgOf knownPkgs uMod
              let uRole := dagRoleOf knownPkgs uMod
              allowedPkgs.contains uPkg && (uRole == .types || uRole == .model)
            else stdOk allowedInitRefIoConsts u
        let mutexOk := isMutexInit && usedAll.all fun u =>
          if u == cName || u == initFn then true
          else
            let uMod := modOfConst env u
            if uMod.getRoot == `Core then uMod != `Core.Assumptions
            else if isLeanSweMod uMod then
              let uPkg := dagPkgOf knownPkgs uMod
              let uRole := dagRoleOf knownPkgs uMod
              if allowedPkgs.contains uPkg && (uRole == .types || uRole == .model) then true
              else if uMod == modName then
                match env.find? u with
                | some (.inductInfo _) | some (.ctorInfo _) => true
                | some (.defnInfo dv) =>
                  dv.safety == .safe && (getExternAttrData? env u).isNone &&
                    (Lean.Compiler.getImplementedBy? env u).isNone && !typeMentionsIOEffect dv.type
                | _ => false
              else false
            else stdOk allowedInitMutexIoConsts u
        refOk || mutexOk
    | _ => false

private def isAllowedInterfaceInitDecl
    (env : Environment) (knownPkgs : Array Name) (manifest : PackageManifest)
    (modName cName : Name) : Bool :=
  match Lean.regularInitAttr.getParam? env cName with
  | some initFn => isAllowedInterfaceInitFn env knownPkgs manifest modName cName initFn
  | none => false

private def isPrivatePointedNonemptyType (role : DagModuleRole) (c : ConstantInfo) (extData? : Option ExternAttrData) : Bool :=
  isPrivateName c.name && role == .types && (c matches .opaqueInfo _) &&
    extData?.isNone && c.type.consumeMData.isConstOf ``NonemptyType

private def checkGenericAeneasApiWiring (env : Environment) (pkg : Name) :
    Array String × Std.HashMap Name Name := Id.run do
  let aeneasPrefix := Name.str pkg "Aeneas"
  let apiMod := Name.str aeneasPrefix "Api"
  let funsMod := Name.str aeneasPrefix "Funs"
  let some apiIdx := env.header.moduleNames.findIdx? (fun m => normalizeLeanSweMod m == apiMod) | return (#[], {})
  let some apiData := env.header.moduleData[apiIdx]? | return (#[], {})
  let mut errs : Array String := #[]
  let mut bundles : Std.HashMap Name Name := {}
  if !env.header.moduleNames.any (fun m => normalizeLeanSweMod m == funsMod) then
    return (#[s!"TRUSTED_CLOSURE_AENEAS_WIRING_MISMATCH: {apiMod} missing companion {funsMod}"], {})
  let mut foundBundle := false
  for c in apiData.constants do
    let .defnInfo dv := c | continue
    if isPrivateOrInternal c.name || env.isProjectionFn c.name then continue
    let some stName := dv.type.consumeMData.getAppFn.consumeMData.constName? | continue
    if !Lean.isStructure env stName then continue
    let stMod := normalizeLeanSweMod (modOfConst env stName)
    if !isNamePrefixComps aeneasPrefix.components stMod.components then continue
    foundBundle := true
    let some (.inductInfo iv) := env.find? stName | continue
    let [ctorName] := iv.ctors | do errs := errs.push s!"TRUSTED_CLOSURE_AENEAS_WIRING_MISMATCH: {c.name} type {stName} lacks unique ctor"; continue
    let some (.ctorInfo ci) := env.find? ctorName | continue
    let v := dv.value.consumeMData
    let args := v.getAppArgs
    if dv.safety != .safe || v.getAppFn.consumeMData.constName? != some ctorName ||
        args.size != ci.numParams + ci.numFields || ci.numFields == 0 then
      errs := errs.push s!"TRUSTED_CLOSURE_AENEAS_WIRING_MISMATCH: invalid Aeneas API bundle {c.name}"
      continue
    let mut allOk := true
    for j in [0 : ci.numFields] do
      match (etaReduceExpr args[ci.numParams + j]!).consumeMData.constName? with
      | some exp =>
        if normalizeLeanSweMod (modOfConst env exp) != funsMod || (getExternAttrData? env exp).isSome ||
            (Lean.Compiler.getImplementedBy? env exp).isSome then
          errs := errs.push s!"TRUSTED_CLOSURE_AENEAS_WIRING_MISMATCH: {c.name} field #{j} ({exp}) must reference {funsMod} without extern/implemented_by"
          allOk := false
      | none =>
        errs := errs.push s!"TRUSTED_CLOSURE_AENEAS_WIRING_MISMATCH: {c.name} field #{j} is not a bare {funsMod} constant"
        allOk := false
    if allOk then
      bundles := bundles.insert stName c.name
  if !foundBundle then
    errs := errs.push s!"TRUSTED_CLOSURE_AENEAS_WIRING_MISMATCH: {apiMod} defines no public Aeneas API bundle"
  return (errs, bundles)

private def collectAllAeneasApiBundles (env : Environment) (knownPkgs : Array Name) : Std.HashMap Name Name := Id.run do
  let mut out : Std.HashMap Name Name := {}
  for pkg in knownPkgs do
    let (_, bs) := checkGenericAeneasApiWiring env pkg
    for (stName, bName) in bs.toList do
      out := out.insert stName bName
  return out

private def roleExemptMask (r : DagModuleRole) : UInt8 :=
  (if r == .specTests then 1 else 0) +
  (if r == .iface then 2 else 0) +
  (if r == .proofs then 4 else 0)

private def checkManifestTrustedClosures
    (repoDir : System.FilePath) (env : Environment) (manifest : PackageManifest)
    (includeMod : Name → Bool) (checkSource : Bool := true) (inVerifiedWorker : Bool := false)
    (strictSplitRoot : Bool := false) :
    IO (Array String × Nat) := do
  let knownPkgs := discoverDagPackages env.header.moduleNames
  let csimpState := Lean.Compiler.CSimp.ext.getState env
  let mut transCache : Std.HashMap Name (Std.HashSet Name) := {}
  for (pkg, _) in manifest.packages.toList do
    transCache := transCache.insert pkg (computeTransAllowedPkgs manifest pkg)
  let mut errs : Array String := #[]
  let mut checkedMods : Nat := 0
  let mut allowedInitFns : Std.HashSet Name := {}
  let mut queue : Array (Name × DagModuleRole × Bool × Bool × Bool × Name) := #[]

  for h : i in [0 : env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    for scEntry in Lean.Compiler.CSimp.ext.ext.getModuleEntries env i do
      let entry := match scEntry with | .global e => e | .scoped _ e => e
      let origMod := modOfConst env entry.fromDeclName
      let thmMod := modOfConst env entry.thmName
      let toMod := modOfConst env entry.toDeclName
      if isProjectModule m || isProjectModule origMod || isProjectModule thmMod || isProjectModule toMod then
        errs := errs.push s!"TRUSTED_CLOSURE_FORBIDDEN_CSIMP: {entry.fromDeclName} -> {entry.toDeclName} (thm={entry.thmName}, mod={m})"
    if !isProjectModule m || isLeanSweUmbrella m || !includeMod m then continue
    let some data := env.header.moduleData[i]? | continue
    checkedMods := checkedMods + 1
    let isCore := m.getRoot == `Core
    let pkg := if isCore then `Core else dagPkgOf knownPkgs m
    let role := if isCore then .other else dagRoleOf knownPkgs m
    let spec? := if isCore then none else manifest.packages.get? pkg
    let isBoundary := spec?.map (·.externalBoundary) |>.getD false
    let isBoundaryIface := !isCore && role == .iface && isBoundary
    let isAeneasMod := inVerifiedWorker && !isCore && ((normalizeLeanSweMod m).components.drop pkg.components.length).head? == some `Aeneas
    let allowedPkgs := transCache.getD pkg (({} : Std.HashSet Name).insert pkg)

    for imp in data.imports do
      let im := imp.module
      if im.getRoot == `Core then pure ()
      else if isLeanSweMod im then
        if isLeanSweUmbrella im || isCore then
          errs := errs.push s!"TRUSTED_CLOSURE_UNALLOWED_IMPORT: {m} imports {im}"
        else
          let impPkg := dagPkgOf knownPkgs im
          let impRole := dagRoleOf knownPkgs im
          let isDirectDep := spec?.map (·.deps.contains impPkg) |>.getD false
          if !allowedPkgs.contains impPkg then
            errs := errs.push s!"TRUSTED_CLOSURE_UNALLOWED_IMPORT: {m} imports {im} (undeclared dep {impPkg} for {pkg})"
          else if impPkg != pkg && (impRole == .proofs || impRole == .properties) &&
              !(isProofsSourceMod knownPkgs m strictSplitRoot &&
                isDirectDep && isTopLevelProofOrPropMod knownPkgs im strictSplitRoot) then
            errs := errs.push s!"TRUSTED_CLOSURE_UNALLOWED_IMPORT: {m} imports cross-package {im} (requires Proofs -> declared direct dep top-level Proofs/Properties)"
          else if impRole == .runtimeTests ||
              (impRole == .specMutants && !(impPkg == pkg && (role == .specMutants || nameLastStr m == "Verified"))) then
            errs := errs.push s!"TRUSTED_CLOSURE_UNALLOWED_IMPORT: {m} imports {im}"
      else if !isAllowedClosureStdlibModule isBoundaryIface isAeneasMod im then
        errs := errs.push s!"TRUSTED_CLOSURE_UNALLOWED_IMPORT: {m} imports {im}"

    if checkSource && role != .runtimeTests && role != .specMutants then
      if let some attrErr ← checkClosureModuleAttrs repoDir env m isBoundaryIface (m == `Core.Assumptions || (!isCore && role == .iface)) (role == .proofs) then
        errs := errs.push attrErr

    for c in data.constants do
      if (Lean.getExportNameFor? env c.name).isSome then
        errs := errs.push s!"TRUSTED_CLOSURE_FORBIDDEN_EXPORT: {c.name} in {m}"
      if let some initFn := Lean.regularInitAttr.getParam? env c.name then
        if isAllowedCoreInitFn env m c.name initFn || isAllowedInterfaceInitFn env knownPkgs manifest m c.name initFn then
          allowedInitFns := allowedInitFns.insert initFn
        else
          errs := errs.push s!"TRUSTED_CLOSURE_FORBIDDEN_INIT: {c.name} in {m}"
      if (Lean.builtinInitAttr.getParam? env c.name).isSome then
        errs := errs.push s!"TRUSTED_CLOSURE_FORBIDDEN_BUILTIN_INIT: {c.name} in {m}"
      if c matches .axiomInfo _ && !allowedAxioms.contains c.name then
        errs := errs.push s!"TRUSTED_CLOSURE_AXIOM_FORBIDDEN: {c.name} in {m}"
      if let .defnInfo v := c then
        if v.safety != .safe && !(← isAllowedCompilerUnsafeDef env c.name v) then
          errs := errs.push s!"TRUSTED_CLOSURE_FORBIDDEN_UNSAFE_DEF: {c.name} in {m}"
      if let some impl := Lean.Compiler.getImplementedBy? env c.name then
        if !(← isCompilerGeneratedCtorIdx env c.name impl c) then
          errs := errs.push s!"TRUSTED_CLOSURE_FORBIDDEN_IMPL_BY: {c.name} -> {impl} in {m}"
      let extData? := getExternAttrData? env c.name
      if (c matches .opaqueInfo _ || extData?.isSome) && role != .runtimeTests && role != .specMutants then
        let okOpaque :=
          if isCore then
            isAllowedCoreInitDecl m c.name && (c matches .opaqueInfo _) && extData?.isNone
          else
            (isAllowedInterfaceInitDecl env knownPkgs manifest m c.name && (c matches .opaqueInfo _) && extData?.isNone) ||
            isPrivatePointedNonemptyType role c extData? ||
            isDerivedReprOrBeqPartial env c.name ||
            (isBoundaryIface && isPrivateName c.name && (c matches .opaqueInfo _) &&
              (c.type.getUsedConstants.contains ``BaseIO || c.type.getUsedConstants.contains ``IO) &&
              isLeansweStandardExtern extData?)
        if !okOpaque then
          errs := errs.push s!"TRUSTED_CLOSURE_UNALLOWED_EXTERN: {c.name} in {m}"

    if m != `Core.Assumptions && role != .runtimeTests && role != .specMutants then
      for c in data.constants do
        if !(c.name == `Core.ioConcOps || c.name == `Core.ioStateCell) then
          let isProofThm := role == .proofs && (c matches .thmInfo _)
          queue := queue.push (m, role, false, isBoundaryIface, isProofThm, c.name)

  let isProofRefPrim (cName : Name) (extData : ExternAttrData) : Bool :=
    (cName == `ST.Prim.Ref.get || cName == `ST.Prim.Ref.put ||
      cName == `ST.Prim.Ref.take || cName == `ST.Prim.Ref.swap) &&
      isAllowedBoundaryStdMutexOrRef cName extData
  let mut visited : Std.HashSet (Name × Bool × Bool × Bool × UInt8) := {}
  while !queue.isEmpty do
    let (originMod, originRole, inStdImpl, viaBoundaryIface, inProofThm, cName) := queue.back!
    queue := queue.pop
    let mask := roleExemptMask originRole
    if visited.contains (cName, inStdImpl, viaBoundaryIface, inProofThm, mask) then continue
    visited := visited.insert (cName, inStdImpl, viaBoundaryIface, inProofThm, mask)
    let some cinfo := env.find? cName | continue
    if cinfo matches .axiomInfo _ then
      if !allowedAxioms.contains cName && !(inStdImpl && cName == `lcProof) then
        errs := errs.push s!"TRUSTED_CLOSURE_AXIOM_FORBIDDEN: {cName} reachable from {originMod}"
      continue
    let cMod := modOfConst env cName
    if cMod == `Core.Assumptions && originRole == .specTests then continue
    if (cName == `Core.ioConcOps || cName == `Core.ioStateCell) &&
        (originRole == .iface || originRole == .proofs) then
      continue
    if allowedInitFns.contains cName && originRole == .iface then continue
    let projMod := isProjectModule cMod
    if !projMod then
      let cRoot := cMod.getRoot
      if inVerifiedWorker && (cRoot == `Aeneas || cRoot == `Mathlib || cRoot == `Batteries || cRoot == `Qq ||
          cRoot == `Aesop || cRoot == `ProofWidgets || cRoot == `ImportGraph ||
          cRoot == `LeanSearchClient || cRoot == `Plausible) then
        continue
    let cIsBoundaryIface :=
      if isLeanSweMod cMod && !isLeanSweUmbrella cMod then
        let cPkg := dagPkgOf knownPkgs cMod
        dagRoleOf knownPkgs cMod == .iface && (manifest.packages.get? cPkg |>.map (·.externalBoundary) |>.getD false)
      else false
    let nextViaB := if projMod then cIsBoundaryIface else viaBoundaryIface
    if let some impl := Lean.Compiler.getImplementedBy? env cName then
      let nextStd := inStdImpl || !projMod
      if !visited.contains (impl, nextStd, nextViaB, inProofThm, mask) then
        queue := queue.push (originMod, originRole, nextStd, nextViaB, inProofThm, impl)
    if let some entry := csimpState.map.find? cName then
      let nextStd := inStdImpl || !projMod
      if !visited.contains (entry.toDeclName, nextStd, nextViaB, inProofThm, mask) then
        queue := queue.push (originMod, originRole, nextStd, nextViaB, inProofThm, entry.toDeclName)
      let thmMod := modOfConst env entry.thmName
      let toMod := modOfConst env entry.toDeclName
      if projMod || isProjectModule thmMod || isProjectModule toMod then
        errs := errs.push s!"TRUSTED_CLOSURE_FORBIDDEN_CSIMP: {cName} -> {entry.toDeclName} (thm={entry.thmName}) reachable from {originMod}"
    if !projMod then
      if let some extData := getExternAttrData? env cName then
        if !(viaBoundaryIface && isAllowedBoundaryStdMutexOrRef cName extData) &&
            !(inProofThm && isProofRefPrim cName extData) &&
            isForbiddenHostExtern cName cinfo extData then
          errs := errs.push s!"TRUSTED_CLOSURE_FORBIDDEN_HOST_IO_EXTERN: {cName} in {cMod} reachable from {originMod}"
    let val? := match cinfo with
      | .defnInfo v => some v.value
      | .thmInfo v => some v.value
      | .opaqueInfo v => some v.value
      | _ => none
    let extra : List Name := match cinfo with
      | .ctorInfo v => [v.induct]
      | .recInfo v => v.all
      | .inductInfo v => v.all ++ v.ctors
      | _ => []
    for u in cinfo.type.getUsedConstants ++ (val?.map (·.getUsedConstants) |>.getD #[]) ++ extra.toArray do
      if !visited.contains (u, inStdImpl, nextViaB, inProofThm, mask) then
        queue := queue.push (originMod, originRole, inStdImpl, nextViaB, inProofThm, u)
  return (errs, checkedMods)

private partial def checkCompositeCapArg
    (env : Environment) (knownPkgs : Array Name) (pkg : Name) (depSet : Std.HashSet Name)
    (allowSelfDefaultOps : Bool) (fuel : Nat) (rawArg : Expr)
    (allowSelfDefaultOpsBase : Bool := false) : MetaM (Except String Unit) := do
  let e := (etaReduceExpr rawArg).consumeMData
  match e with
  | .const c _ =>
    if isDepDefaultCap depSet c then return .ok ()
    else if isAllowedCoreRuntimeCap c then return .ok ()
    else if allowSelfDefaultOps && c == Name.str pkg "defaultOps" then return .ok ()
    else if allowSelfDefaultOpsBase && c == Name.str pkg "defaultOpsBase" then return .ok ()
    else if c.toString.startsWith (pkg.toString ++ ".") then
      return .error s!"same-package middle hook {c} passed to {pkg} builder"
    else
      return .error s!"unmanifested or non-canonical capability {c} passed to {pkg} builder"
  | _ =>
    if isAllowedInterfaceStateCellArg env knownPkgs pkg depSet e then
      return .ok ()
    if fuel == 0 then
      return .error s!"capability container nesting exceeded in {pkg}"
    let hd := e.getAppFn.consumeMData
    let args := e.getAppArgs
    match hd with
    | .const ctorName _ =>
      if isPureCapContainerCtor env pkg ctorName then
        let valArgs ← collectNonTypeNonInstArgs env ctorName args
        if valArgs.isEmpty then
          return .error s!"empty capability container {ctorName} in {pkg}"
        for va in valArgs do
          match ← checkCompositeCapArg env knownPkgs pkg depSet allowSelfDefaultOps (fuel - 1) va allowSelfDefaultOpsBase with
          | .ok () => pure ()
          | .error err => return .error err
        return .ok ()
      else
        return .error s!"same-package or ad-hoc adapter {ctorName} passed to {pkg} builder"
    | _ =>
      return .error s!"non-canonical expression (lambda/adapter) passed to {pkg} builder"

private def checkCompositeDefaultDef
    (env : Environment) (knownPkgs : Array Name) (pkg : Name) (depSet : Std.HashSet Name)
    (allowSelfDefaultOps : Bool) (defName : Name)
    (allowSelfDefaultOpsBase : Bool := false) : MetaM (Except String Name) := do
  let some (.defnInfo dv) := env.find? defName
    | return .error s!"missing definition {defName}"
  if dv.safety != .safe then
    return .error s!"{defName} must be safe"
  if modOfConst env defName != Name.str pkg "Interface" then
    return .error s!"{defName} must be defined in {pkg}.Interface"
  let body := dv.value.consumeMData
  let hd := body.getAppFn.consumeMData
  let args := body.getAppArgs
  let .const mkFn _ := hd
    | return .error s!"{defName} does not apply an Internal.mk* builder"
  if !isPkgBuilderConst env pkg mkFn then
    return .error s!"{defName} calls {mkFn} instead of a {pkg}.Internal.mk* builder"
  let valArgs ← collectNonTypeNonInstArgs env mkFn args
  if valArgs.isEmpty then
    return .error s!"{defName} calls {mkFn} with zero capability arguments"
  for va in valArgs do
    match ← checkCompositeCapArg env knownPkgs pkg depSet allowSelfDefaultOps 4 va allowSelfDefaultOpsBase with
    | .ok () => pure ()
    | .error err => return .error s!"{defName}: {err}"
  return .ok mkFn

private def extractCapTypeHead? (e : Expr) : MetaM (Option Name) := do
  let body := (peelLambdas e).consumeMData
  match body.getAppFn.consumeMData with
  | .const n _ => return some n
  | _ =>
    let w ← Meta.withTransparency .reducible (Meta.whnf body)
    return w.consumeMData.getAppFn.consumeMData.constName?

private partial def isAllowedCapType
    (env : Environment) (knownPkgs : Array Name) (pkg : Name)
    (depSet provenSelfCapTypes : Std.HashSet Name) (fuel : Nat) (tyExpr : Expr) : MetaM Bool := do
  let some tyName ← extractCapTypeHead? tyExpr | return false
  let tyMod := modOfConst env tyName
  if tyMod.getRoot == `Core then return true
  let tyPkg := dagPkgOf knownPkgs tyMod
  if depSet.contains tyPkg then return true
  if provenSelfCapTypes.contains tyName then return true
  if tyPkg == pkg && fuel > 0 then
    if Lean.isStructure env tyName then
      let some sInfo := Lean.getStructureInfo? env tyName | return false
      if sInfo.fieldInfo.isEmpty then return false
      for fi in sInfo.fieldInfo do
        let some pInfo := env.find? fi.projFn | return false
        let fieldOk ← Meta.forallTelescope pInfo.type fun _ ret =>
          isAllowedCapType env knownPkgs pkg depSet provenSelfCapTypes (fuel - 1) ret
        if !fieldOk then return false
      return true
    else if let some (.defnInfo dv) := env.find? tyName then
      return ← isAllowedCapType env knownPkgs pkg depSet provenSelfCapTypes (fuel - 1) dv.value
  return false

private def reachesOwnPrivateExtern (env : Environment) (ifaceMod root : Name) : Bool := Id.run do
  let mut q : Array Name := #[root]
  let mut seen : Std.HashSet Name := {}
  while !q.isEmpty do
    let cur := q.back!
    q := q.pop
    if seen.contains cur then continue
    seen := seen.insert cur
    let cMod := modOfConst env cur
    if cMod != ifaceMod then continue
    if isPrivateName cur && (getExternAttrData? env cur).isSome then
      return true
    match env.find? cur with
    | some (.defnInfo dv) =>
      for u in dv.value.getUsedConstants do
        if !seen.contains u then q := q.push u
    | _ => pure ()
  return false

private def stripOptParam (ty : Expr) : Expr :=
  let c := ty.consumeMData
  if c.isAppOfArity ``optParam 2 then c.appFn!.appArg! else ty

private def isDefEqReducible (a b : Expr) : MetaM Bool := do
  let st ← Meta.saveState
  try
    Meta.withTransparency .reducible (Meta.isDefEq a b)
  finally
    st.restore

private def capFirst (s : String) : String :=
  match s.toList with
  | [] => ""
  | c :: cs => String.ofList (c.toUpper :: cs)

private def lowerFirst (s : String) : String :=
  match s.toList with
  | [] => ""
  | c :: cs => String.ofList (c.toLower :: cs)

private def opCamelName (pkg opName : Name) : String :=
  let pkgComps := pkg.components
  let opComps := opName.components
  let rel := if isNamePrefixComps pkgComps opComps then opComps.drop pkgComps.length else [opName]
  match rel.map (·.toString) with
  | [] => opName.getString!
  | [single] => single
  | hd :: tl => lowerFirst hd ++ String.join (tl.map capFirst)

private partial def typeHasTypeToTypeBinder (e : Expr) : Bool :=
  match e.consumeMData with
  | .forallE _ dom body _ =>
    let isTypeToType := match dom.consumeMData with
      | .forallE _ d1 b1 _ => d1.consumeMData.isSort && b1.consumeMData.isSort
      | _ => false
    isTypeToType || typeHasTypeToTypeBinder body
  | _ => false

private def constHasTypeToTypeBinder (env : Environment) (cName : Name) : Bool :=
  match env.find? cName with
  | none => false
  | some ci => typeHasTypeToTypeBinder ci.type

private def isSynthCompilerAux (n : Name) : Bool :=
  let s := nameLastStr n
  s == "rec" || s == "recOn" || s == "casesOn" || s == "noConfusion" ||
    s == "noConfusionType" || s == "below" || s == "brecOn" || s == "binductionOn" ||
    s == "ctorIdx" || s == "toCtorIdx" || s == "sizeOf_spec" || s == "inj" || s == "injEq" ||
    s.startsWith "match_" || s.startsWith "_unsafe_rec" || s.startsWith "_cstage" ||
    s.endsWith "_eq" || s.startsWith "eq_"

private def isDirectClassInstanceSynth (env : Environment) (n : Name) (ty : Expr) : MetaM Bool := do
  if ← Meta.isInstance n then return true
  if (nameLastStr n).startsWith "inst" then
    let isCls ← Meta.forallTelescope ty fun _ ret => do
      match ret.consumeMData.getAppFn.consumeMData with
      | .const hd _ => return Lean.isClass env hd
      | _ => return false
    if isCls then return true
  return false

private def isDerivedInhabitedDefaultAuxSynth (env : Environment) (n : Name) (ty : Expr) : MetaM Bool := do
  if nameLastStr n != "default" || ty.consumeMData.isForall then return false
  let pfx := n.getPrefix
  if !(nameLastStr pfx).startsWith "instInhabited" || !(← Meta.isInstance pfx) then return false
  let some (.defnInfo pv) := env.find? pfx | return false
  if !pv.value.getUsedConstants.contains n then return false
  Meta.forallTelescope pv.type fun _ ret => do
    let rc := ret.consumeMData
    if !rc.isAppOfArity ``Inhabited 1 then return false
    match rc.appArg!.consumeMData.getAppFn.consumeMData with
    | .const ind _ => return (env.find? ind) matches some (.inductInfo _) && !Lean.isClass env ind
    | _ => return false

private def isClassInstanceOrAuxSynth (env : Environment) (n : Name) (ty : Expr) : MetaM Bool := do
  if ← isDirectClassInstanceSynth env n ty then return true
  isDerivedInhabitedDefaultAuxSynth env n ty

private def isCapBundleSynth (env : Environment) (knownPkgs : Array Name) (pkg cName : Name) (ty : Expr) :
    MetaM Bool := do
  if cName != Name.str pkg "defaultApi" && cName != Name.str pkg "defaultOps" &&
      cName != Name.str pkg "defaultOpsBase" && cName != Name.str pkg "defaultRawOps" then
    return false
  Meta.forallTelescope ty fun fxs ret => do
    for fx in fxs do
      if (← fx.fvarId!.getBinderInfo) == .default then return false
    let rc := ret.consumeMData
    if rc.isAppOfArity ``IO 1 || rc.isAppOfArity ``BaseIO 1 || rc.isAppOfArity ``EIO 2 then
      return false
    let rw := (← Meta.withTransparency .reducible (Meta.whnf ret)).consumeMData
    let .const stName _ := rw.getAppFn.consumeMData | return false
    if !Lean.isStructure env stName then return false
    return dagPkgOf knownPkgs (modOfConst env stName) == pkg

private def isEffectfulOpSynth (env : Environment) (ty : Expr) (cName : Name) : MetaM Bool := do
  if constHasTypeToTypeBinder env cName then return true
  Meta.forallTelescope ty fun fxs ret => do
    let rc := ret.consumeMData
    if rc.isAppOfArity ``IO 1 || rc.isAppOfArity ``BaseIO 1 ||
        rc.isAppOfArity ``EIO 2 || rc.isAppOfArity ``EStateM 3 ||
        rc.isAppOfArity ``StateT 3 || rc.isAppOfArity ``StateM 2 then
      return true
    if let .fvar fv := rc.getAppFn.consumeMData then
      if fxs.any (·.fvarId! == fv) then return true
    let rw := (← Meta.withTransparency .reducible (Meta.whnf ret)).consumeMData
    return rw.isAppOfArity ``EIO 2 || rw.isAppOfArity ``EStateM 3

private def collectInterfaceOpsSynth (env : Environment) (knownPkgs : Array Name) (pkg : Name) :
    MetaM (Array (Name × Expr) × Array (Name × Expr)) := do
  let ifaceMod := Name.str pkg "Interface"
  let some idx := env.header.moduleNames.findIdx? (· == ifaceMod) | return (#[], #[])
  let some data := env.header.moduleData[idx]? | return (#[], #[])
  let mut pureOps : Array (Name × Expr) := #[]
  let mut effOps : Array (Name × Expr) := #[]
  for c in data.constants do
    let .defnInfo _ := c | continue
    if isPrivateOrInternal c.name || isSynthCompilerAux c.name || env.isProjectionFn c.name then continue
    if ← isClassInstanceOrAuxSynth env c.name c.type then continue
    if ← isCapBundleSynth env knownPkgs pkg c.name c.type then continue
    if ← isEffectfulOpSynth env c.type c.name then
      effOps := effOps.push (c.name, c.type)
    else
      pureOps := pureOps.push (c.name, c.type)
  return (pureOps.qsort (fun a b => a.1.toString < b.1.toString),
          effOps.qsort (fun a b => a.1.toString < b.1.toString))

private def collectPkgModelModules (env : Environment) (pkg : Name) : Std.HashSet Name := Id.run do
  let modelMod := Name.str pkg "Model"
  let pfx := modelMod.toString ++ "."
  let mut mods : Std.HashSet Name := {}
  for m in env.header.moduleNames do
    let nm := normalizeLeanSweMod m
    if nm == modelMod || nm.toString.startsWith pfx then
      mods := mods.insert m
  return mods

private def collectModelDefNames (env : Environment) (modelMods : Std.HashSet Name) : Array Name := Id.run do
  let mut out : Array Name := #[]
  for h : i in [0 : env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if !modelMods.contains m then continue
    let some data := env.header.moduleData[i]? | continue
    for c in data.constants do
      if c matches .defnInfo _ then
        if !isPrivateOrInternal c.name && !isSynthCompilerAux c.name && !env.isProjectionFn c.name then
          out := out.push c.name
  return out.qsort (fun a b => a.toString < b.toString)

private def matchAppliedModelConst? (env : Environment) (cName : Name) (polyXs : Array Expr) (expectedTy : Expr) :
    MetaM (Option Expr) := do
  if isPrivateOrInternal cName then return none
  let some (.defnInfo ci) := env.find? cName | return none
  let st ← Meta.saveState
  try
    let lvls ← ci.levelParams.mapM fun _ => Meta.mkFreshLevelMVar
    let mut curTy := ci.type.instantiateLevelParams ci.levelParams lvls
    let mut ok := true
    for px in polyXs do
      let curW ← Meta.withTransparency .reducible (Meta.whnf curTy)
      match curW with
      | .forallE _ dom body _ =>
        let pxTy ← Meta.inferType px
        if !(← Meta.withTransparency .reducible (Meta.isDefEq dom pxTy)) then
          ok := false
          break
        curTy := body.instantiate1 px
      | _ =>
        ok := false
        break
    if ok then
      if ← Meta.withTransparency .reducible (Meta.isDefEq curTy expectedTy) then
        let res ← instantiateMVars (mkAppN (mkConst cName lvls) polyXs)
        st.restore
        return some res
    st.restore
    return none
  catch _ =>
    st.restore
    return none

private def findModelConstByShortNames?
    (env : Environment) (modelMods : Std.HashSet Name) (modelDefs : Array Name)
    (pkg : Name) (shortNames : Array String) (polyXs : Array Expr) (expectedTy : Expr) :
    MetaM (Option (Name × Expr)) := do
  let modelMod := Name.str pkg "Model"
  for short in shortNames do
    let direct := Name.str modelMod short
    if modelMods.contains (modOfConst env direct) then
      if let some e ← matchAppliedModelConst? env direct polyXs expectedTy then
        return some (direct, e)
  for short in shortNames do
    for cName in modelDefs do
      if nameLastStr cName == short then
        if let some e ← matchAppliedModelConst? env cName polyXs expectedTy then
          return some (cName, e)
  return none

private def extractErrFieldProj? (env : Environment) (errTy : Expr) (fieldNames : Array Name) :
    MetaM (Option (Expr × Expr)) := do
  let errW := (← Meta.withTransparency .reducible (Meta.whnf errTy)).consumeMData
  let .const stName stLvls := errW.getAppFn.consumeMData | return none
  if !Lean.isStructure env stName then return none
  let stParams := errW.getAppArgs
  for fld in fieldNames do
    let projName := Name.str stName fld.toString
    if env.contains projName then
      let projBase := mkAppN (mkConst projName stLvls) stParams
      let projTy ← try some <$> Meta.inferType projBase catch _ => pure none
      if let some pt := projTy then
        let ptW := (← Meta.withTransparency .reducible (Meta.whnf pt)).consumeMData
        match ptW with
        | .forallE _ dom body _ =>
          if !body.hasLooseBVars && (← isDefEqReducible dom errTy) then
            return some (body, projBase)
        | _ => pure ()
  return none

private def extractErrMsgOnly? (env : Environment) (errTy : Expr) : MetaM (Option Expr) := do
  let some (msgTy, msgProj) ← extractErrFieldProj? env errTy #[`message, `msg] | return none
  if !(← isDefEqReducible msgTy (mkConst ``String)) then return none
  return some msgProj

private def findInverseRenderModel?
    (env : Environment) (modelMods : Std.HashSet Name) (modelDefs : Array Name)
    (pkg : Name) (objTy rawTy : Expr) : MetaM (Option (Name × Expr × Expr)) := do
  let modelMod := Name.str pkg "Model"
  let mut cands : Array Name := #[]
  let direct := Name.str modelMod "render"
  if modelMods.contains (modOfConst env direct) then
    cands := cands.push direct
  for cName in modelDefs do
    if nameLastStr cName == "render" && !cands.contains cName then
      cands := cands.push cName
  for rName in cands do
    let some (.defnInfo ci) := env.find? rName | continue
    let st ← Meta.saveState
    try
      let lvls ← ci.levelParams.mapM fun _ => Meta.mkFreshLevelMVar
      let rTy := ci.type.instantiateLevelParams ci.levelParams lvls
      let matched? ← Meta.forallTelescope rTy fun rxs rRet => do
        if rxs.size != 2 then return none
        let d0 ← Meta.inferType rxs[0]!
        let d1 ← Meta.inferType rxs[1]!
        if !(← Meta.withTransparency .reducible (Meta.isDefEq d0 objTy)) then return none
        let optRaw := mkApp (mkConst ``Option [Level.zero]) rawTy
        if !(← Meta.withTransparency .reducible (Meta.isDefEq rRet optRaw)) then return none
        let tapeTy ← instantiateMVars d1
        let rConst ← instantiateMVars (mkConst rName lvls)
        return some (rName, rConst, tapeTy)
      st.restore
      if let some res := matched? then
        return some res
    catch _ =>
      st.restore
  return none

private structure PureCompositeCtx where
  depPkg : Name
  depTy : Expr
  u1 : Level
  pkgStName : Name
  pkgApiTy : Expr
  u2 : Level
  mkFn : Name
  depObeysExpr : Expr

private def resolvePureCompositeContext?
    (env : Environment) (knownPkgs : Array Name) (spec : ManifestPkgSpec) :
    MetaM (Option PureCompositeCtx) := do
  let pkg := spec.name
  let ifaceMod := Name.str pkg "Interface"
  let defApiName := Name.str pkg "defaultApi"
  let some (.defnInfo dv) := env.find? defApiName | return none
  if modOfConst env defApiName != ifaceMod then return none
  let body := dv.value.consumeMData
  let .const mkFn _ := body.getAppFn.consumeMData | return none
  if !isPkgBuilderConst env pkg mkFn then return none
  let valArgs ← collectNonTypeNonInstArgs env mkFn body.getAppArgs
  if valArgs.size != 1 then return none
  let .const depDefCap _ := (etaReduceExpr valArgs[0]!).consumeMData | return none
  let depSet : Std.HashSet Name := spec.deps.foldl (fun s d => s.insert d) {}
  if !isDepDefaultCap depSet depDefCap then return none
  let depPkg := depDefCap.getPrefix
  let depModelMods := collectPkgModelModules env depPkg
  let depObeysName := Name.str (Name.str depPkg "Model") "ObeysApi"
  if !env.contains depObeysName || isPrivateOrInternal depObeysName ||
      !depModelMods.contains (modOfConst env depObeysName) then
    return none
  let some depCapInfo := env.find? depDefCap | return none
  let depTy := depCapInfo.type
  let pkgApiTy := dv.type
  let pkgApiW := (← Meta.withTransparency .reducible (Meta.whnf pkgApiTy)).consumeMData
  let .const pkgStName _ := pkgApiW.getAppFn.consumeMData | return none
  if !Lean.isStructure env pkgStName || dagPkgOf knownPkgs (modOfConst env pkgStName) != pkg then
    return none
  let .sort (.succ u1) := (← Meta.whnf (← Meta.inferType depTy)).consumeMData | return none
  let .sort (.succ u2) := (← Meta.whnf (← Meta.inferType pkgApiTy)).consumeMData | return none
  return some {
    depPkg
    depTy
    u1
    pkgStName
    pkgApiTy
    u2
    mkFn := unfoldThinIfaceBuilder env pkg mkFn
    depObeysExpr := mkConst depObeysName []
  }

private def extractInterfaceProjOnDefaultApi?
    (env : Environment) (defApiName pkgStName opName : Name) : Option Name :=
  match env.find? opName with
  | some (.defnInfo dv) =>
    if !exprDelegatesToCanonicalDefault env defApiName (Name.str defApiName.getPrefix "defaultOps") dv.value then
      none
    else
      let body := (peelLambdas (etaReduceExpr dv.value)).consumeMData
      let fn := body.getAppFn.consumeMData
      let args := body.getAppArgs
      match fn with
      | .proj stName idx s =>
        if stName == pkgStName && s.consumeMData.isConstOf defApiName then
          let flds := Lean.getStructureFields env stName
          flds[idx]?.map fun fld => Name.str stName fld.toString
        else none
      | .const projFn _ =>
        if env.isProjectionFn projFn && projFn.getPrefix == pkgStName &&
            args.any (fun a => a.consumeMData.isConstOf defApiName) then
          some projFn
        else none
      | _ => none
  | _ => none

private def projDependsOnCapParam (depTy mkExpr projExpr : Expr) : MetaM Bool := do
  Meta.withLocalDeclD `_capDep1 depTy fun d1 =>
    Meta.withLocalDeclD `_capDep2 depTy fun d2 => do
      let st ← Meta.saveState
      try
        let eq ← Meta.withNewMCtxDepth <| Meta.withTransparency .default <|
          Meta.isDefEq (mkApp projExpr (mkApp mkExpr d1)) (mkApp projExpr (mkApp mkExpr d2))
        return !eq
      catch _ =>
        return true
      finally
        st.restore

private def constTransitivelyTouchesImplOrIface
    (env : Environment) (knownPkgs : Array Name) (start : Name) : Bool := Id.run do
  let mut work : Array Name := #[start]
  let mut seen : Std.HashSet Name := {}
  while !work.isEmpty do
    let cur := work.back!
    work := work.pop
    if seen.contains cur then continue
    seen := seen.insert cur
    let m := modOfConst env cur
    if isLeanSweMod m && !isLeanSweUmbrella m then
      let role := dagRoleOf knownPkgs m
      if role == .impl || role == .iface || role == .sysBridge then
        return true
    if !isProjectModule m then continue
    if let some ci := env.find? cur then
      let valUsed := match ci with
        | .defnInfo v => v.value.getUsedConstants
        | .thmInfo v => v.value.getUsedConstants
        | .opaqueInfo v => v.value.getUsedConstants
        | _ => #[]
      for u in ci.type.getUsedConstants ++ valUsed do
        if !seen.contains u then
          work := work.push u
  return false

private def hasPureFromSatisfiabilityWitness
    (env : Environment) (knownPkgs : Array Name) (depPkg pkg : Name)
    (depTy depObeys : Expr) (axCacheIn : AxCache) : MetaM (Bool × AxCache) := do
  let mut axCache := axCacheIn
  let depModelMods := collectPkgModelModules env depPkg
  let proofsMod := Name.str pkg "Proofs"
  let proofsPfx := proofsMod.toString ++ "."
  for h : i in [0 : env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    let nm := normalizeLeanSweMod m
    if !depModelMods.contains m && nm != proofsMod && !nm.toString.startsWith proofsPfx then
      continue
    let some data := env.header.moduleData[i]? | continue
    for c in data.constants do
      let .thmInfo tv := c | continue
      if isPrivateOrInternal c.name || env.isProjectionFn c.name then continue
      let tc := tv.type.consumeMData
      if !tc.isAppOfArity ``Exists 2 then continue
      let typeMatches ← do
        let st ← Meta.saveState
        try
          Meta.withNewMCtxDepth <| Meta.withTransparency .default do
            if !(← Meta.isDefEq tc.appFn!.appArg! depTy) then
              return false
            Meta.withLocalDeclD `_witDep depTy fun d =>
              Meta.isDefEq (mkApp tc.appArg! d) (mkApp depObeys d)
        catch _ =>
          pure false
        finally
          st.restore
      if !typeMatches then continue
      let (badAx?, nextAx) ← (checkAxiomsOk c.name).run axCache
      axCache := nextAx
      if badAx?.isSome then continue
      if constTransitivelyTouchesImplOrIface env knownPkgs c.name then continue
      return (true, axCache)
  return (false, axCache)

private inductive PureOpSynthResult where
  | matched (expected : Expr)
  | noModelTwin
  | error (reason : String)

private def synthPureOpConjunct
    (env : Environment) (spec : ManifestPkgSpec)
    (modelMods : Std.HashSet Name) (modelDefs : Array Name)
    (compCtx? : Option PureCompositeCtx)
    (opName : Name) (opTy : Expr) : MetaM PureOpSynthResult := do
  let some opInfo := env.find? opName
    | return .error s!"missing constant {opName}"
  let defApiName := Name.str spec.name "defaultApi"
  let camel := opCamelName spec.name opName
  let modelCands := #[camel, camel ++ "Model"]
  let allowedShort := "allowed" ++ capFirst camel
  let hasDirectModelTwin : Bool :=
    modelDefs.any (fun d =>
      let s := nameLastStr d
      s == camel || s == camel ++ "Model" || s == allowedShort) ||
    (spec.specStyle? == some "inverse_render" && camel == "parse" &&
      modelDefs.any (fun d => nameLastStr d == "render"))
  Meta.forallTelescope opTy fun xs ret => do
    let mut polyXs : Array Expr := #[]
    let mut valXs : Array Expr := #[]
    let mut sawDefault := false
    for x in xs do
      let bi ← x.fvarId!.getBinderInfo
      if bi == .default then
        sawDefault := true
        if ← Meta.isProp (← Meta.inferType x) then
          return if hasDirectModelTwin then .error s!"pure op {opName} has Prop value binder" else .noModelTwin
        valXs := valXs.push x
      else
        if sawDefault then
          return if hasDirectModelTwin then .error s!"pure op {opName} has implicit binder after explicit argument" else .noModelTwin
        polyXs := polyXs.push x
    let arity := valXs.size
    if arity == 0 || arity > 4 then
      return if hasDirectModelTwin then .error s!"pure op {opName} has unsupported arity {arity} (expected 1..4)" else .noModelTwin
    let mut argTys : Array Expr := #[]
    for vx in valXs do
      argTys := argTys.push (stripOptParam (← Meta.inferType vx))
    let retTy := stripOptParam ret
    let opLvls := opInfo.levelParams.map fun _ => Level.zero
    let opApplied := mkAppN (mkConst opName opLvls) polyXs
    let fnTy := argTys.foldr (fun d b => Expr.forallE `_ d b .default) retTy
    let allowedTy := argTys.foldr (fun d b => Expr.forallE `_ d b .default)
      (Expr.forallE `_ retTy (.sort .zero) .default)
    let retW := (← Meta.withTransparency .reducible (Meta.whnf retTy)).consumeMData
    let pureFromTarget? : Option (PureCompositeCtx × Expr × Expr) ← do
      if !polyXs.isEmpty || arity != 1 then
        pure none
      else
        match compCtx? with
        | none => pure none
        | some ctx =>
          match extractInterfaceProjOnDefaultApi? env defApiName ctx.pkgStName opName with
          | none => pure none
          | some projFn =>
            let mkInfo? := env.find? ctx.mkFn
            let projInfo? := env.find? projFn
            match mkInfo?, projInfo? with
            | some mkCi, some projCi =>
              let mkExpr := mkConst ctx.mkFn (mkCi.levelParams.map fun _ => Level.zero)
              let projExpr := mkConst projFn (projCi.levelParams.map fun _ => Level.zero)
              if ← projDependsOnCapParam ctx.depTy mkExpr projExpr then
                pure (some (ctx, mkExpr, projExpr))
              else
                pure none
            | _, _ => pure none

    if spec.specStyle? == some "inverse_render" && arity == 1 && retW.isAppOfArity ``Except 2 then
      let errTy := retW.appFn!.appArg!
      let objTy := retW.appArg!
      let rawTy := argTys[0]!
      if let some (_, renderExpr, tapeTy) ← findInverseRenderModel? env modelMods modelDefs spec.name objTy rawTy then
        let wfTy := Expr.forallE `_ objTy (.sort .zero) .default
        let equivTy := Expr.forallE `_ objTy (Expr.forallE `_ objTy (.sort .zero) .default) .default
        let withinTy := Expr.forallE `_ tapeTy (.sort .zero) .default
        let wf? ← findModelConstByShortNames? env modelMods modelDefs spec.name
          #["wf", "WellFormed", "WellFormedDoc", "WellFormedTable", "WellFormedValue", "WellFormedJson", "wellFormed"] polyXs wfTy
        let equiv? ← findModelConstByShortNames? env modelMods modelDefs spec.name
          #["equiv", "Equiv", "TomlTableEquiv", "TableEquiv", "JsonEquiv", "DocEquiv", "ValueEquiv"] polyXs equivTy
        let within? ← findModelConstByShortNames? env modelMods modelDefs spec.name
          #["withinResourceLimits", "withinLimits"] polyXs withinTy
        let msgOf? ← extractErrMsgOnly? env errTy
        match wf?, msgOf? with
        | some (_, wfExpr), some msgExpr =>
          let equivExpr := match equiv? with
            | some (_, eqE) => eqE
            | none => mkApp (mkConst ``Eq [Level.succ Level.zero]) objTy
          let pred := match within?, pureFromTarget? with
            | some (_, withinExpr), _ =>
              mkAppN (mkConst `Core.ObeysInverseRenderWithin [])
                #[objTy, tapeTy, rawTy, errTy, opApplied, renderExpr, withinExpr, wfExpr, equivExpr, msgExpr]
            | none, some (ctx, mkExpr, projExpr) =>
              mkAppN (mkConst `Core.ObeysInverseRenderFrom [ctx.u1, ctx.u2])
                #[ctx.depTy, ctx.pkgApiTy, objTy, tapeTy, rawTy, errTy,
                  ctx.depObeysExpr, mkExpr, projExpr, renderExpr, wfExpr, equivExpr, msgExpr]
            | none, none =>
              mkAppN (mkConst `Core.ObeysInverseRender [])
                #[objTy, tapeTy, rawTy, errTy, opApplied, renderExpr, wfExpr, equivExpr, msgExpr]
          return .matched (← Meta.mkForallFVars polyXs pred)
        | none, _ =>
          return .error s!"inverse_render op {opName} has Model.render but lacks wf predicate in {spec.name}.Model"
        | _, none =>
          return .error s!"inverse_render op {opName} error type lacks message/msg projection"

    if let some (_, mExpr) ← findModelConstByShortNames? env modelMods modelDefs spec.name modelCands polyXs fnTy then
      let head := match arity with
        | 1 => `Core.ObeysPureEq
        | 2 => `Core.ObeysPureEq2
        | 3 => `Core.ObeysPureEq3
        | _ => `Core.ObeysPureEq4
      let pred := mkAppN (mkConst head []) (argTys ++ #[retTy, opApplied, mExpr])
      return .matched (← Meta.mkForallFVars polyXs pred)

    if let some (_, allowedExpr) ← findModelConstByShortNames? env modelMods modelDefs spec.name #[allowedShort] polyXs allowedTy then
      if isTrivialTruePred env allowedExpr then
        return .error s!"pure op {opName} matched tautological predicate {allowedShort}"
      let pred := match pureFromTarget? with
        | some (ctx, mkExpr, projExpr) =>
          mkAppN (mkConst `Core.ObeysPureFrom [ctx.u1, ctx.u2])
            #[ctx.depTy, ctx.pkgApiTy, argTys[0]!, retTy, ctx.depObeysExpr, mkExpr, projExpr, allowedExpr]
        | none =>
          let head := match arity with
            | 1 => `Core.ObeysPure
            | 2 => `Core.ObeysPure2
            | 3 => `Core.ObeysPure3
            | _ => `Core.ObeysPure4
          mkAppN (mkConst head []) (argTys ++ #[retTy, opApplied, allowedExpr])
      return .matched (← Meta.mkForallFVars polyXs pred)

    if hasDirectModelTwin then
      return .error s!"pure op {opName} has Model twin with mismatched type (tried Model.{camel}, Model.{camel}Model, Model.{allowedShort})"
    return .noModelTwin

private partial def collectUsedStructFieldsInExpr (env : Environment) (e : Expr) : Std.HashSet (Name × Nat) :=
  let rec go (acc : Std.HashSet (Name × Nat)) (cur : Expr) : Std.HashSet (Name × Nat) :=
    match cur with
    | .proj stName idx s => go (acc.insert (stName, idx)) s
    | .const fnName _ =>
      match env.getProjectionFnInfo? fnName with
      | some pInfo =>
        match env.find? pInfo.ctorName with
        | some (.ctorInfo ci) => acc.insert (ci.induct, pInfo.i)
        | _ => acc
      | none => acc
    | .app f a => go (go acc f) a
    | .lam _ t b _ => go (go acc t) b
    | .forallE _ t b _ => go (go acc t) b
    | .letE _ t v b _ => go (go (go acc t) v) b
    | .mdata _ b => go acc b
    | _ => acc
  go {} e

private def collectUsedStructFieldsTransitive
    (env : Environment) (walkMods : Std.HashSet Name) (skipConsts : Std.HashSet Name) (root : Name) :
    Std.HashSet (Name × Nat) := Id.run do
  let mut q : Array Name := #[root]
  let mut seen : Std.HashSet Name := {}
  let mut fields : Std.HashSet (Name × Nat) := {}
  while !q.isEmpty do
    let cur := q.back!
    q := q.pop
    if seen.contains cur || skipConsts.contains cur then continue
    seen := seen.insert cur
    if !walkMods.contains (modOfConst env cur) then continue
    if let some (.defnInfo dv) := env.find? cur then
      for f in collectUsedStructFieldsInExpr env dv.value do
        fields := fields.insert f
      for u in dv.value.getUsedConstants do
        if !seen.contains u && !skipConsts.contains u && walkMods.contains (modOfConst env u) then
          q := q.push u
  return fields

private partial def isPureReqProjExpr (reqFV : FVarId) (e : Expr) : Bool :=
  let c := e.consumeMData
  match c with
  | .fvar fv => fv == reqFV
  | .proj ``Prod _ inner => isPureReqProjExpr reqFV inner
  | _ =>
    let fn := c.getAppFn.consumeMData
    let args := c.getAppArgs
    if (fn.isConstOf ``Prod.fst || fn.isConstOf ``Prod.snd) && args.size == 3 then
      isPureReqProjExpr reqFV args[2]!
    else
      false

private def execPkgInvokesApiParam (env : Environment) (execPkgFn : Name) : MetaM Bool := do
  let some (.defnInfo dv) := env.find? execPkgFn | return false
  Meta.lambdaTelescope dv.value fun xs body => do
    if xs.size < 3 then return false
    let apiFV := xs[1]!.fvarId!
    let reqFV := xs[2]!.fvarId!
    let reqTy := (← Meta.inferType xs[2]!).consumeMData
    let reqTriv := reqTy.isConstOf ``Unit || reqTy.isConstOf ``PUnit
    let bc := (etaReduceExpr body).consumeMData
    if bc.getAppFn.consumeMData != .fvar apiFV then return false
    let callArgs := bc.getAppArgs
    if callArgs.isEmpty then
      return reqTriv
    for i in [0 : callArgs.size] do
      let ai := callArgs[i]!.consumeMData
      if !isPureReqProjExpr reqFV ai then return false
      for j in [0 : i] do
        if callArgs[j]!.consumeMData == ai then return false
    return true

private def collectCoveredMkApiImplHelpers
    (env : Environment) (implMod mkApiFn : Name) (execFields : Std.HashSet (Name × Nat)) :
    MetaM (Std.HashSet Name) := do
  let some (.defnInfo dv) := env.find? mkApiFn | return {}
  let body := (peelLambdas dv.value).consumeMData
  let hd := body.getAppFn.consumeMData
  let args := body.getAppArgs
  let .const ctorName _ := hd | return {}
  let some (.ctorInfo ci) := env.find? ctorName | return {}
  if !Lean.isStructure env ci.induct then return {}
  let mut helpers : Std.HashSet Name := {}
  let fieldArgs := args.extract ci.numParams args.size
  for i in [0 : fieldArgs.size] do
    if execFields.contains (ci.induct, i) then
      for u in fieldArgs[i]!.getUsedConstants do
        if modOfConst env u == implMod && !isPrivateOrInternal u then
          helpers := helpers.insert u
  return helpers

private def checkBareModelConst (env : Environment) (modelMods : Std.HashSet Name) (allowId : Bool) (e : Expr) :
    Option Name :=
  let c := (etaReduceExpr e).consumeMData
  match c.getAppFn.consumeMData with
  | .const fn _ =>
    if allowId && fn == ``id then some fn
    else if !isPrivateOrInternal fn && modelMods.contains (modOfConst env fn) then some fn
    else none
  | _ => none

private structure ProvenStepTuple where
  atom : Expr
  head : Name
  lvls : List Level
  args : Array Expr
  wfIdx : Nat
  execIdx : Nat
  allowedIdx : Nat

private def isDefEqReducibleSafe (a b : Expr) : MetaM Bool :=
  try isDefEqReducible a b catch _ => pure false

private def checkCanonicalStepModelEquiv
    (env : Environment) (pkg : Name) (modelMods : Std.HashSet Name)
    (steps : Array ProvenStepTuple) : MetaM (Array String) := do
  let modelMod := Name.str pkg "Model"
  let lookupCanon (short : String) : Option Name :=
    let c := Name.str modelMod short
    if env.contains c && modelMods.contains (modOfConst env c) && !isPrivateOrInternal c then some c else none
  let canonWf? := (lookupCanon "pkgWf").orElse fun _ => lookupCanon "rawStepWf"
  let canonExec? := lookupCanon "execPkgStep"
  let canonAllowed? := lookupCanon "allowedPkgStep"
  if canonWf?.isNone && canonExec?.isNone && canonAllowed?.isNone then return #[]
  let mkCanon (c : Name) : MetaM Expr := do
    let lvls ← match env.find? c with
      | some ci => ci.levelParams.mapM fun _ => Meta.mkFreshLevelMVar
      | none => pure []
    pure (mkConst c lvls)
  let matchesConst (c? : Option Name) (e : Expr) : MetaM Bool := do
    match c? with
    | none => pure true
    | some c =>
      let st ← Meta.saveState
      try isDefEqReducibleSafe (← mkCanon c) e finally st.restore
  let mut anyJoint := false
  let mut anyWf := canonWf?.isNone
  let mut anyExec := canonExec?.isNone
  let mut anyAllowed := canonAllowed?.isNone
  for t in steps do
    anyWf := anyWf || (← matchesConst canonWf? t.args[t.wfIdx]!)
    anyExec := anyExec || (← matchesConst canonExec? t.args[t.execIdx]!)
    anyAllowed := anyAllowed || (← matchesConst canonAllowed? t.args[t.allowedIdx]!)
    let st ← Meta.saveState
    let jointOk ← try
      let mut eArgs := t.args
      if let some c := canonWf? then eArgs := eArgs.set! t.wfIdx (← mkCanon c)
      if let some c := canonExec? then eArgs := eArgs.set! t.execIdx (← mkCanon c)
      if let some c := canonAllowed? then eArgs := eArgs.set! t.allowedIdx (← mkCanon c)
      let expectedAtom :=
        if t.head == `Core.ObeysStepId then
          mkAppN (mkConst `Core.ObeysStep [])
            #[eArgs[0]!, eArgs[0]!, eArgs[1]!, eArgs[2]!, mkApp (mkConst ``id [Level.succ Level.zero]) eArgs[0]!, eArgs[3]!, eArgs[4]!, eArgs[5]!]
        else mkAppN (mkConst t.head t.lvls) eArgs
      isDefEqReducibleSafe expectedAtom t.atom
    finally st.restore
    if jointOk then anyJoint := true
  if anyJoint then return #[]
  let mut errs : Array String := #[]
  if !anyWf then if let some c := canonWf? then errs := errs.push s!"OBEYS_SYNTH_WF_MISMATCH: {pkg} defines {c} not matched by isDefEq in obeys_model"
  if !anyExec then if let some c := canonExec? then errs := errs.push s!"OBEYS_SYNTH_EXEC_MISMATCH: {pkg} defines {c} not matched by isDefEq in obeys_model"
  if !anyAllowed then if let some c := canonAllowed? then errs := errs.push s!"OBEYS_SYNTH_ALLOWED_MISMATCH: {pkg} defines {c} not matched by isDefEq in obeys_model"
  if errs.isEmpty then
    errs := errs.push s!"OBEYS_SYNTH_STEP_EQUIV_MISMATCH: {pkg} canonical Model step defs are not matched jointly by any single ObeysStep* conjunct in obeys_model"
  return errs

private structure StepSynthSummary where
  stepCount : Nat := 0
  coveredBuilders : Std.HashSet Name := {}
  coveredStepOps : Std.HashSet Name := {}
  coveredExecFields : Std.HashSet (Name × Nat) := {}
  coveredImplHelpers : Std.HashSet Name := {}
  provenSteps : Array ProvenStepTuple := #[]
  provenMkApiExprs : Array Expr := #[]

private def auditEffectfulStepSynthesis
    (env : Environment) (pkg : Name) (ifaceHasPrivateExtern : Bool)
    (modelMods : Std.HashSet Name) (effOps : Array (Name × Expr))
    (actualAtoms : Array Expr) : MetaM (Array String) := do
  let ifaceMod := Name.str pkg "Interface"
  let implMod := Name.str pkg "Impl"
  let mut errs : Array String := #[]
  let mut st : StepSynthSummary := {}

  for atom in actualAtoms do
    let ab := atom.consumeMData
    let fn := ab.getAppFn.consumeMData
    let .const fnName fnLvls := fn | continue
    let args := ab.getAppArgs
    if (fnName == `Core.ObeysStep || fnName == `Core.ObeysStepExcept) && args.size == 8 then
      st := { st with
        stepCount := st.stepCount + 1
        provenSteps := st.provenSteps.push { atom, head := fnName, lvls := fnLvls, args, wfIdx := 5, execIdx := 6, allowedIdx := 7 } }
      let some _ := checkBareModelConst env modelMods true args[4]!
        | errs := errs.push s!"step proj in {pkg} is not id or public Model constant"
      let some _ := checkBareModelConst env modelMods false args[5]!
        | errs := errs.push s!"step wf in {pkg} is not a public Model constant"
      let some _ := checkBareModelConst env modelMods false args[7]!
        | errs := errs.push s!"step allowed in {pkg} is not a public Model constant"
      if let .const stepFn _ := (etaReduceExpr args[6]!).consumeMData.getAppFn.consumeMData then
        let sm := modOfConst env stepFn
        if sm == ifaceMod then st := { st with coveredStepOps := st.coveredStepOps.insert stepFn }
        else if sm == implMod then st := { st with coveredImplHelpers := st.coveredImplHelpers.insert stepFn }
    else if fnName == `Core.ObeysStepId && args.size == 6 then
      st := { st with
        stepCount := st.stepCount + 1
        provenSteps := st.provenSteps.push { atom, head := fnName, lvls := fnLvls, args, wfIdx := 3, execIdx := 4, allowedIdx := 5 } }
      let some _ := checkBareModelConst env modelMods false args[3]!
        | errs := errs.push s!"stepId wf in {pkg} is not a public Model constant"
      let some _ := checkBareModelConst env modelMods false args[5]!
        | errs := errs.push s!"stepId allowed in {pkg} is not a public Model constant"
      if let .const stepFn _ := (etaReduceExpr args[4]!).consumeMData.getAppFn.consumeMData then
        let sm := modOfConst env stepFn
        if sm == ifaceMod then st := { st with coveredStepOps := st.coveredStepOps.insert stepFn }
        else if sm == implMod then st := { st with coveredImplHelpers := st.coveredImplHelpers.insert stepFn }
    else if (fnName == `Core.ObeysStepFrom || fnName == `Core.ObeysStepFromFinally ||
        fnName == `Core.ObeysStepFromConc || fnName == `Core.ObeysStepFromExcept) && args.size == 16 then
      st := { st with stepCount := st.stepCount + 1 }
      let some _ := checkBareModelConst env modelMods true args[8]!
        | errs := errs.push s!"stepFrom mapS in {pkg} is not id or public Model constant"
      let some _ := checkBareModelConst env modelMods false args[9]!
        | errs := errs.push s!"stepFrom rawWf in {pkg} is not a public Model constant"
      let some _ := checkBareModelConst env modelMods false args[10]!
        | errs := errs.push s!"stepFrom execRaw in {pkg} is not a public Model constant"
      let some _ := checkBareModelConst env modelMods false args[11]!
        | errs := errs.push s!"stepFrom rawAllowed in {pkg} is not a public Model constant"
      let some _ := checkBareModelConst env modelMods false args[12]!
        | errs := errs.push s!"stepFrom pkgWf in {pkg} is not a public Model constant"
      let some execPkgFn := checkBareModelConst env modelMods false args[14]!
        | errs := errs.push s!"stepFrom execPkg in {pkg} is not a public Model constant"
      let some _ := checkBareModelConst env modelMods false args[15]!
        | errs := errs.push s!"stepFrom pkgAllowed in {pkg} is not a public Model constant"
      let mkExpr := (etaReduceExpr args[13]!).consumeMData
      st := { st with
        provenSteps := st.provenSteps.push { atom, head := fnName, lvls := fnLvls, args, wfIdx := 12, execIdx := 14, allowedIdx := 15 }
        provenMkApiExprs := st.provenMkApiExprs.push mkExpr }
      let mkHead? : Option Name := match (peelLambdas mkExpr).consumeMData.getAppFn.consumeMData with
        | .const mkFn _ => some mkFn
        | _ => none
      let isDirectIfaceComb := match mkHead? with
        | some mkFn => modOfConst env mkFn == ifaceMod && !isPrivateOrInternal mkFn && !isPkgBuilderConst env pkg mkFn
        | none => false
      if isDirectIfaceComb then
        if !(← execPkgInvokesApiParam env execPkgFn) then
          errs := errs.push s!"execPkg {execPkgFn} in {pkg} must directly invoke Interface op on request projections"
        else if let some mkFn := mkHead? then
          st := { st with coveredStepOps := st.coveredStepOps.insert mkFn }
      else
        let execFlds := collectUsedStructFieldsTransitive env modelMods {} execPkgFn
        if execFlds.isEmpty then
          errs := errs.push s!"execPkg {execPkgFn} in {pkg} projects zero capability fields"
        let mut nextFlds := st.coveredExecFields
        for f in execFlds do nextFlds := nextFlds.insert f
        st := { st with coveredExecFields := nextFlds }
        if let some mkFn := mkHead? then
          let mkCanon := unfoldThinIfaceBuilder env pkg mkFn
          st := { st with coveredBuilders := (st.coveredBuilders.insert mkFn).insert mkCanon }
          let mut nextHelpers := st.coveredImplHelpers
          for h in ← collectCoveredMkApiImplHelpers env implMod mkCanon execFlds do
            nextHelpers := nextHelpers.insert h
          st := { st with coveredImplHelpers := nextHelpers }
    else if fnName == `Core.ObeysStepFromConcCell && args.size == 19 then
      st := { st with stepCount := st.stepCount + 1 }
      let some _ := checkBareModelConst env modelMods false args[10]!
        | errs := errs.push s!"stepFromConcCell mapS in {pkg} is not a public Model constant"
      let some _ := checkBareModelConst env modelMods false args[11]!
        | errs := errs.push s!"stepFromConcCell cellToModel in {pkg} is not a public Model constant"
      let some _ := checkBareModelConst env modelMods false args[12]!
        | errs := errs.push s!"stepFromConcCell rawWf in {pkg} is not a public Model constant"
      let some _ := checkBareModelConst env modelMods false args[13]!
        | errs := errs.push s!"stepFromConcCell execRaw in {pkg} is not a public Model constant"
      let some _ := checkBareModelConst env modelMods false args[14]!
        | errs := errs.push s!"stepFromConcCell rawAllowed in {pkg} is not a public Model constant"
      let some _ := checkBareModelConst env modelMods false args[15]!
        | errs := errs.push s!"stepFromConcCell pkgWf in {pkg} is not a public Model constant"
      let some execPkgFn := checkBareModelConst env modelMods false args[17]!
        | errs := errs.push s!"stepFromConcCell execPkg in {pkg} is not a public Model constant"
      let some _ := checkBareModelConst env modelMods false args[18]!
        | errs := errs.push s!"stepFromConcCell pkgAllowed in {pkg} is not a public Model constant"
      let mkExpr := (etaReduceExpr args[16]!).consumeMData
      st := { st with
        provenSteps := st.provenSteps.push { atom, head := fnName, lvls := fnLvls, args, wfIdx := 15, execIdx := 17, allowedIdx := 18 }
        provenMkApiExprs := st.provenMkApiExprs.push mkExpr }
      let mkHead? : Option Name := match (peelLambdas mkExpr).consumeMData.getAppFn.consumeMData with
        | .const mkFn _ => some mkFn
        | _ => none
      let isDirectIfaceComb := match mkHead? with
        | some mkFn => modOfConst env mkFn == ifaceMod && !isPrivateOrInternal mkFn && !isPkgBuilderConst env pkg mkFn
        | none => false
      if isDirectIfaceComb then
        if !(← execPkgInvokesApiParam env execPkgFn) then
          errs := errs.push s!"execPkg {execPkgFn} in {pkg} must directly invoke Interface op on request projections"
        else if let some mkFn := mkHead? then
          st := { st with coveredStepOps := st.coveredStepOps.insert mkFn }
      else
        let execFlds := collectUsedStructFieldsTransitive env modelMods {} execPkgFn
        if execFlds.isEmpty then
          errs := errs.push s!"execPkg {execPkgFn} in {pkg} projects zero capability fields"
        let mut nextFlds := st.coveredExecFields
        for f in execFlds do nextFlds := nextFlds.insert f
        st := { st with coveredExecFields := nextFlds }
        if let some mkFn := mkHead? then
          let mkCanon := unfoldThinIfaceBuilder env pkg mkFn
          st := { st with coveredBuilders := (st.coveredBuilders.insert mkFn).insert mkCanon }
          let mut nextHelpers := st.coveredImplHelpers
          for h in ← collectCoveredMkApiImplHelpers env implMod mkCanon execFlds do
            nextHelpers := nextHelpers.insert h
          st := { st with coveredImplHelpers := nextHelpers }
    else if fnName == `Core.ObeysStepFrom2 && args.size == 21 then
      st := { st with stepCount := st.stepCount + 1 }
      let some _ := checkBareModelConst env modelMods true args[11]!
        | errs := errs.push s!"stepFrom2 mapS in {pkg} is not id or public Model constant"
      let some _ := checkBareModelConst env modelMods false args[12]!
        | errs := errs.push s!"stepFrom2 rawWf in {pkg} is not a public Model constant"
      let some _ := checkBareModelConst env modelMods false args[13]!
        | errs := errs.push s!"stepFrom2 execRaw1 in {pkg} is not a public Model constant"
      let some _ := checkBareModelConst env modelMods false args[14]!
        | errs := errs.push s!"stepFrom2 rawAllowed1 in {pkg} is not a public Model constant"
      let some _ := checkBareModelConst env modelMods false args[15]!
        | errs := errs.push s!"stepFrom2 execRaw2 in {pkg} is not a public Model constant"
      let some _ := checkBareModelConst env modelMods false args[16]!
        | errs := errs.push s!"stepFrom2 rawAllowed2 in {pkg} is not a public Model constant"
      let some _ := checkBareModelConst env modelMods false args[17]!
        | errs := errs.push s!"stepFrom2 pkgWf in {pkg} is not a public Model constant"
      let some execPkgFn := checkBareModelConst env modelMods false args[19]!
        | errs := errs.push s!"stepFrom2 execPkg in {pkg} is not a public Model constant"
      let some _ := checkBareModelConst env modelMods false args[20]!
        | errs := errs.push s!"stepFrom2 pkgAllowed in {pkg} is not a public Model constant"
      let mkExpr := (etaReduceExpr args[18]!).consumeMData
      st := { st with
        provenSteps := st.provenSteps.push { atom, head := fnName, lvls := fnLvls, args, wfIdx := 17, execIdx := 19, allowedIdx := 20 }
        provenMkApiExprs := st.provenMkApiExprs.push mkExpr }
      let mkHead? : Option Name := match (peelLambdas mkExpr).consumeMData.getAppFn.consumeMData with
        | .const mkFn _ => some mkFn
        | _ => none
      let isDirectIfaceComb := match mkHead? with
        | some mkFn => modOfConst env mkFn == ifaceMod && !isPrivateOrInternal mkFn && !isPkgBuilderConst env pkg mkFn
        | none => false
      if isDirectIfaceComb then
        if !(← execPkgInvokesApiParam env execPkgFn) then
          errs := errs.push s!"execPkg {execPkgFn} in {pkg} must directly invoke Interface op on request projections"
        else if let some mkFn := mkHead? then
          st := { st with coveredStepOps := st.coveredStepOps.insert mkFn }
      else
        let execFlds := collectUsedStructFieldsTransitive env modelMods {} execPkgFn
        if execFlds.isEmpty then
          errs := errs.push s!"execPkg {execPkgFn} in {pkg} projects zero capability fields"
        let mut nextFlds := st.coveredExecFields
        for f in execFlds do nextFlds := nextFlds.insert f
        st := { st with coveredExecFields := nextFlds }
        if let some mkFn := mkHead? then
          let mkCanon := unfoldThinIfaceBuilder env pkg mkFn
          st := { st with coveredBuilders := (st.coveredBuilders.insert mkFn).insert mkCanon }
          let mut nextHelpers := st.coveredImplHelpers
          for h in ← collectCoveredMkApiImplHelpers env implMod mkCanon execFlds do
            nextHelpers := nextHelpers.insert h
          st := { st with coveredImplHelpers := nextHelpers }

  if st.stepCount == 0 then
    return errs.push s!"OBEYS_SYNTH_MISSING_STEP: {pkg} exposes {effOps.size} effectful Interface ops but has zero ObeysStep* conjuncts"

  errs := errs ++ (← checkCanonicalStepModelEquiv env pkg modelMods st.provenSteps)

  let defApiName := Name.str pkg "defaultApi"
  let defOpsName := Name.str pkg "defaultOps"
  let defOpsBaseName := Name.str pkg "defaultOpsBase"
  let defRawOpsName := Name.str pkg "defaultRawOps"
  let hasDefApiMod := env.contains defApiName && modOfConst env defApiName == ifaceMod
  let hasDefOpsMod := env.contains defOpsName && modOfConst env defOpsName == ifaceMod
  let hasDefBaseMod := env.contains defOpsBaseName && modOfConst env defOpsBaseName == ifaceMod
  let defRoots : Array Name :=
    if ifaceHasPrivateExtern then
      (if hasDefApiMod then #[defApiName] else #[]) ++
      (if hasDefOpsMod then #[defOpsName] else #[]) ++
      (if hasDefBaseMod then #[defOpsBaseName] else #[])
    else
      if hasDefApiMod then #[defApiName]
      else if hasDefOpsMod then #[defOpsName]
      else if hasDefBaseMod then #[defOpsBaseName]
      else #[]
  let mut checkedDefRoots : Std.HashSet Name := {}
  for defRoot0 in defRoots do
    let defRoot :=
      if ifaceHasPrivateExtern && defRoot0 == defOpsName && hasDefBaseMod then
        match env.find? defRoot0 with
        | some (.defnInfo dv0) =>
          let b0 := dv0.value.consumeMData
          if hasDefApiMod then
            if b0.isConstOf defOpsBaseName then defOpsBaseName else defRoot0
          else
            match b0.getAppFn.consumeMData with
            | .const hd0 _ =>
              if !isPkgBuilderConst env pkg hd0 && b0.getUsedConstants.contains defOpsBaseName then defOpsBaseName
              else defRoot0
            | _ => defRoot0
        | _ => defRoot0
      else defRoot0
    if checkedDefRoots.contains defRoot then continue
    checkedDefRoots := checkedDefRoots.insert defRoot
    let isLeafRoot :=
      ifaceHasPrivateExtern && !(hasDefApiMod && (hasDefOpsMod || hasDefBaseMod) && defRoot == defApiName)
    if let some (.defnInfo dv) := env.find? defRoot then
      let body := dv.value.consumeMData
      match body.getAppFn.consumeMData with
      | .const defHead _ =>
        if isLeafRoot then
          let directProven (cand : Name) : Bool :=
            let candCanon := unfoldThinIfaceBuilder env pkg cand
            st.provenMkApiExprs.any fun mkE =>
              let used := mkE.getUsedConstants
              used.contains cand || used.contains candCanon
          let matchesFdSpecWrapper : MetaM Bool := do
            if !isPkgBuilderConst env pkg defHead then return false
            let dArgs := body.getAppArgs
            if dArgs.size < 4 then return false
            let mut matched := false
            for mkE in st.provenMkApiExprs do
              if matched then break
              let .const u _ := (peelLambdas (etaReduceExpr mkE)).consumeMData.getAppFn.consumeMData | continue
              if !isPkgBuilderConst env pkg u then continue
              let some (.defnInfo udv) := env.find? u | continue
              let okU ← Meta.lambdaTelescope udv.value fun xs uBody => do
                if xs.size != 3 then return false
                let ub := uBody.consumeMData
                let .const tgt _ := ub.getAppFn.consumeMData | return false
                if tgt != defHead then return false
                let uArgs := ub.getAppArgs
                if uArgs.size != dArgs.size then return false
                if uArgs[0]!.consumeMData != xs[0]! || uArgs[1]!.consumeMData != xs[1]! then return false
                if uArgs[2]!.hasLooseBVars || uArgs[2]!.hasFVar then return false
                if uArgs[3]!.consumeMData != xs[2]! then return false
                for j in [4 : dArgs.size] do
                  if uArgs[j]!.hasLooseBVars || uArgs[j]!.hasFVar then return false
                  if !(← isDefEqReducible uArgs[j]! dArgs[j]!) then return false
                return true
              if okU then matched := true
            return matched
          let matchesStructFieldLift : MetaM Bool := do
            let some (.ctorInfo ci) := env.find? defHead | return false
            if ci.numFields == 0 || !ci.induct.toString.startsWith (pkg.toString ++ ".") then return false
            let cArgs := body.getAppArgs
            if cArgs.size != ci.numParams + ci.numFields then return false
            let structFields := Lean.getStructureFields env ci.induct
            if structFields.size != ci.numFields then return false
            for fldIdx in [0 : ci.numFields] do
              let fldExpr := cArgs[ci.numParams + fldIdx]!
              let expectedProj := Name.str ci.induct structFields[fldIdx]!.toString
              let fldOk ← Meta.lambdaTelescope fldExpr fun fxs fBody => do
                let fb0 := fBody.consumeMData
                let fb :=
                  match fb0.getAppFn.consumeMData with
                  | .const liftFn _ =>
                    if (liftFn == ``liftM || liftFn == ``MonadLiftT.monadLift ||
                        liftFn == ``MonadLift.monadLift || liftFn == `Lean.Internal.coeM) &&
                        !fb0.getAppArgs.isEmpty then
                      fb0.appArg!.consumeMData
                    else fb0
                  | _ => fb0
                let fullArgs := fb.getAppArgs
                if fullArgs.size < fxs.size then return false
                let prefixLen := fullArgs.size - fxs.size
                for k in [0 : fxs.size] do
                  if fullArgs[prefixLen + k]!.consumeMData != fxs[k]! then return false
                let projExpr := (mkAppN fb.getAppFn (fullArgs.extract 0 prefixLen)).consumeMData
                let innerObj? : Option Expr :=
                  match projExpr with
                  | .proj sName idx inner =>
                    if sName == ci.induct && idx == fldIdx then some inner else none
                  | _ =>
                    match projExpr.getAppFn.consumeMData with
                    | .const pFn _ =>
                      let pArgs := projExpr.getAppArgs
                      if pFn == expectedProj && !pArgs.isEmpty then some pArgs.back! else none
                    | _ => none
                let some innerObj := innerObj? | return false
                match innerObj.consumeMData.getAppFn.consumeMData with
                | .const b _ => return isPkgBuilderConst env pkg b && directProven b
                | _ => return false
              if !fldOk then return false
            return true
          let ok ←
            if directProven defHead then pure true
            else if ← matchesFdSpecWrapper then pure true
            else matchesStructFieldLift
          if !ok then
            errs := errs.push s!"OBEYS_SYNTH_BUILDER_MISMATCH: leaf {defRoot} builder {defHead} not referenced in obeys_model"
        else if !isPkgBuilderConst env pkg defHead then
          errs := errs.push s!"OBEYS_SYNTH_BUILDER_MISMATCH: {defRoot} top-level head {defHead} is not a {pkg} mk* builder"
        else
          let defCanon := unfoldThinIfaceBuilder env pkg defHead
          let mut matchedBuilder := false
          for mkE in st.provenMkApiExprs do
            let headMatch ← match env.find? defHead with
              | some ci => isDefEqReducible (mkConst defHead (ci.levelParams.map fun _ => Level.zero)) mkE
              | none => pure false
            let canonMatch ← match env.find? defCanon with
              | some ci => isDefEqReducible (mkConst defCanon (ci.levelParams.map fun _ => Level.zero)) mkE
              | none => pure false
            if headMatch || canonMatch then
              matchedBuilder := true
              break
          if !matchedBuilder then
            errs := errs.push s!"OBEYS_SYNTH_BUILDER_MISMATCH: {defRoot} builder {defHead} failed isDefEq against obeys_model mkApi"
      | _ =>
        errs := errs.push s!"OBEYS_SYNTH_BUILDER_MISMATCH: {defRoot} does not apply a constant mk* builder"

  let skipBundles : Std.HashSet Name :=
    Std.HashSet.emptyWithCapacity 4
      |>.insert defApiName
      |>.insert defOpsName
      |>.insert defOpsBaseName
      |>.insert defRawOpsName
  let ifaceSingleton : Std.HashSet Name := Std.HashSet.emptyWithCapacity 1 |>.insert ifaceMod
  for (opName, _) in effOps do
    let some (.defnInfo dv) := env.find? opName | continue
    let opFields := collectUsedStructFieldsTransitive env ifaceSingleton skipBundles opName
    let coveredByFields := !opFields.isEmpty && opFields.all st.coveredExecFields.contains
    let usedBody := dv.value.getUsedConstants
    let coveredByHelper := usedBody.any st.coveredImplHelpers.contains
    let coveredByBuilder := st.coveredBuilders.contains opName || usedBody.any st.coveredBuilders.contains
    if !st.coveredStepOps.contains opName && !coveredByFields && !coveredByHelper && !coveredByBuilder then
      errs := errs.push s!"OBEYS_SYNTH_UNCOVERED_EFF_OP: effectful Interface op {opName} is not covered by synthesized step contract"

  return errs

private def auditModelObeysSynthesis
    (env : Environment) (knownPkgs : Array Name) (spec : ManifestPkgSpec)
    (ifaceHasPrivateExtern : Bool) (thmName : Name) (thmType : Expr) :
    MetaM (Array String) := do
  let pkg := spec.name
  let ifaceMod := Name.str pkg "Interface"
  let (pureOps, effOps) ← collectInterfaceOpsSynth env knownPkgs pkg
  let hasDefBundle :=
    (env.contains (Name.str pkg "defaultApi") && modOfConst env (Name.str pkg "defaultApi") == ifaceMod) ||
    (env.contains (Name.str pkg "defaultOps") && modOfConst env (Name.str pkg "defaultOps") == ifaceMod)
  if pureOps.isEmpty && effOps.isEmpty && !hasDefBundle then
    return #[s!"OBEYS_SYNTH_EMPTY_INTERFACE: {pkg}.Interface exposes zero public operations"]
  let modelMods := collectPkgModelModules env pkg
  let modelDefs := collectModelDefNames env modelMods
  let compCtx? ← resolvePureCompositeContext? env knownPkgs spec
  let mut errs : Array String := #[]
  let hasOuterBinders := thmType.consumeMData.isForall
  if hasOuterBinders then
    errs := errs.push s!"OBEYS_SYNTH_OUTER_BINDERS: {thmName} must bind parameters per conjunct, not at outer level"
  let actualAtoms := collectConclusionAtoms thmType
  let mut matchedPureCount : Nat := 0
  for (opName, opTy) in pureOps do
    match ← synthPureOpConjunct env spec modelMods modelDefs compCtx? opName opTy with
    | .noModelTwin => pure ()
    | .error reason =>
      errs := errs.push s!"OBEYS_SYNTH_NO_MODEL_OP: {reason}"
    | .matched expectedExpr =>
      matchedPureCount := matchedPureCount + 1
      let mut matched := false
      for atom in actualAtoms do
        if ← isDefEqReducible expectedExpr atom then
          matched := true
          break
      if !matched then
        let expFmt ← withOptions (fun o => (o.setBool `pp.universes false).setBool `pp.explicit false)
          (Meta.ppExpr expectedExpr)
        errs := errs.push s!"OBEYS_SYNTH_PURE_MISMATCH: {thmName} lacks reducible-isDefEq conjunct for {opName} (expected: {expFmt.pretty})"
  if spec.purity == "pure" && effOps.isEmpty && matchedPureCount == 0 && errs.isEmpty then
    errs := errs.push s!"OBEYS_SYNTH_NO_MATCHED_PURE_OP: {pkg} (kind=model, purity=pure) has zero pure Interface ops matched by Model specs"
  if !effOps.isEmpty || (spec.purity != "pure" && hasDefBundle) then
    let effErrs ← auditEffectfulStepSynthesis env pkg ifaceHasPrivateExtern modelMods effOps actualAtoms
    errs := errs ++ effErrs
  return errs

private def collectPropertyDecls (env : Environment) (pkg : Name) : MetaM (Bool × Array (Name × Expr)) := do
  let propMod := Name.str pkg "Properties"
  let propPfx := propMod.toString ++ "."
  let checksMod := Name.str pkg "ModelChecks"
  let checksPfx := checksMod.toString ++ "."
  let mut foundMod := false
  let mut props : Array (Name × Expr) := #[]
  for h : idx in [0 : env.header.moduleNames.size] do
    let pm := normalizeLeanSweMod env.header.moduleNames[idx]
    let ps := pm.toString
    if pm == propMod || ps.startsWith propPfx || pm == checksMod || ps.startsWith checksPfx then
      foundMod := true
      if let some data := env.header.moduleData[idx]? then
        for c in data.constants do
          let .defnInfo _ := c | continue
          if isPrivateOrInternal c.name || isSynthCompilerAux c.name || env.isProjectionFn c.name then continue
          if ← isClassInstanceOrAuxSynth env c.name c.type then continue
          let isNondetProp ← Meta.forallTelescope c.type fun xs ret => do
            let mut hasNondet := false
            let mut rFVar? : Option FVarId := none
            for x in xs do
              let xTy := (← Meta.inferType x).consumeMData
              if xTy.isAppOfArity `Core.NondetTest 1 then
                hasNondet := true
                if let .fvar fv := xTy.appArg!.consumeMData then
                  rFVar? := some fv
            if !hasNondet then return false
            let rc := ret.consumeMData
            match rFVar?, rc.getAppFn.consumeMData with
            | some rfv, .fvar retFv =>
              return rfv == retFv && rc.getAppArgs.size == 1 && (← isDefEqReducible rc.appArg! (mkConst ``Unit))
            | _, _ => return false
          if isNondetProp then
            props := props.push (c.name, c.type)
  return (foundMod, props.qsort (fun a b => a.1.toString < b.1.toString))

private def synthPropertyObligations
    (env : Environment) (pkg propName : Name) (propTy : Expr) :
    MetaM (Except String (Expr × Expr)) := do
  let defApiName := Name.str pkg "defaultApi"
  let defOpsName := Name.str pkg "defaultOps"
  let buildApp (runConst instConst wrapConst : Name) : MetaM (Except String Expr) := do
    Meta.forallTelescope propTy fun xs _ => do
      let mut args : Array Expr := #[]
      let mut rFVar? : Option FVarId := none
      for x in xs do
        let xTy := (← Meta.inferType x).consumeMData
        let isRunnerBinder := match xTy with
          | .forallE _ d b _ => d.consumeMData == .sort (.succ .zero) && b.consumeMData == .sort (.succ .zero)
          | _ => false
        if isRunnerBinder && rFVar?.isNone then
          rFVar? := some x.fvarId!
          args := args.push (mkConst runConst [])
        else if xTy.isAppOfArity `Core.NondetTest 1 then
          args := args.push (mkConst instConst [])
        else
          let mut matchedCap? : Option Expr := none
          for cand in #[defApiName, defOpsName] do
            if matchedCap?.isNone then
              if let some (.defnInfo dv) := env.find? cand then
                if ← isDefEqReducible xTy dv.type then
                  matchedCap? := some (mkConst cand [])
          match matchedCap? with
          | some capExpr => args := args.push capExpr
          | none =>
            return .error s!"property {propName} has unsupported binder type {xTy}"
      let app := mkAppN (mkConst propName []) args
      return .ok (mkApp (mkConst wrapConst []) app)
  match ← buildApp `Core.AllPassRun `Core.instNondetTestAllPassRun `Core.AllPass with
  | .error e => return .error e
  | .ok allPassExpr =>
    match ← buildApp `Core.CanReachRun `Core.instNondetTestCanReachRun `Core.CanReach with
    | .error e => return .error e
    | .ok canReachExpr => return .ok (allPassExpr, canReachExpr)

private def auditPropertyObeysSynthesis
    (env : Environment) (spec : ManifestPkgSpec) (axCacheIn : AxCache) :
    MetaM (Array String × AxCache) := do
  let pkg := spec.name
  let mut axCache := axCacheIn
  let (foundMod, props) ← collectPropertyDecls env pkg
  if !foundMod then
    return (#[s!"OBEYS_SYNTH_MISSING_PROPERTIES: {pkg} (kind=property) lacks {pkg}.Properties or {pkg}.ModelChecks"], axCache)
  if props.isEmpty then
    return (#[s!"OBEYS_SYNTH_EMPTY_PROPERTIES: {pkg} (kind=property) defines zero Core.NondetTest properties"], axCache)
  let proofsMod := Name.str pkg "Proofs"
  let obeysName := Name.str proofsMod "obeys_model"
  let mut errs : Array String := #[]
  let mut candidateAtoms : Array Expr := #[]

  if let some (.thmInfo tv) := env.find? obeysName then
    if isPrivateName obeysName || normalizeLeanSweMod (modOfConst env obeysName) != proofsMod then
      errs := errs.push s!"INVALID_OBEYS_MODEL_DECL: {obeysName} must be a public theorem in {proofsMod}"
    let (badAx?, nextAx) ← (checkAxiomsOk obeysName).run axCache
    axCache := nextAx
    if let some badAx := badAx? then
      errs := errs.push s!"UNALLOWED_AXIOM_IN_OBEYS_MODEL: {obeysName} uses [{badAx}]"
    let atoms? ← Meta.forallTelescope tv.type fun oxs body => do
      for ox in oxs do
        if ← Meta.isProp (← Meta.inferType ox) then
          return none
      return some (collectConclusionAtoms body)
    match atoms? with
    | none =>
      errs := errs.push s!"CONDITIONAL_OBEYS_MODEL: {obeysName} has Prop hypothesis"
    | some atoms =>
      candidateAtoms := atoms
  else
    let proofsPfx := proofsMod.toString ++ "."
    let propsMod := Name.str pkg "Properties"
    let propsPfx := propsMod.toString ++ "."
    for h : i in [0 : env.header.moduleNames.size] do
      let m := normalizeLeanSweMod env.header.moduleNames[i]
      let ms := m.toString
      if m != proofsMod && !ms.startsWith proofsPfx && m != propsMod && !ms.startsWith propsPfx then continue
      let some data := env.header.moduleData[i]? | continue
      for c in data.constants do
        let .thmInfo tv := c | continue
        if isPrivateOrInternal c.name || env.isProjectionFn c.name then continue
        let (badAx?, nextAx) ← (checkAxiomsOk c.name).run axCache
        axCache := nextAx
        if badAx?.isSome then continue
        let atoms? ← Meta.forallTelescope tv.type fun oxs body => do
          for ox in oxs do
            if ← Meta.isProp (← Meta.inferType ox) then return none
          return some (collectConclusionAtoms body)
        if let some atoms := atoms? then
          candidateAtoms := candidateAtoms ++ atoms

  for (propName, propTy) in props do
    match ← synthPropertyObligations env pkg propName propTy with
    | .error reason =>
      errs := errs.push s!"OBEYS_SYNTH_PROP_ERROR: {reason}"
    | .ok (allPassExpr, canReachExpr) =>
      let mut hasAllPass := false
      let mut hasCanReach := false
      for atom in candidateAtoms do
        if !hasAllPass && (← isDefEqReducible allPassExpr atom) then
          hasAllPass := true
        if !hasCanReach && (← isDefEqReducible canReachExpr atom) then
          hasCanReach := true
      if !hasAllPass then
        errs := errs.push s!"OBEYS_SYNTH_MISSING_ALLPASS: {pkg}.Proofs lacks reducible-isDefEq Core.AllPass proof for {propName}"
      if !hasCanReach then
        errs := errs.push s!"OBEYS_SYNTH_MISSING_CANREACH: {pkg}.Proofs lacks reducible-isDefEq Core.CanReach proof for {propName}"
  return (errs, axCache)

private def formatSynthExpr (e : Expr) : MetaM String := do
  let fmt ← withOptions (fun o => (o.setBool `pp.universes false).setBool `pp.explicit false) (Meta.ppExpr e)
  return fmt.pretty

private def renderSynthesizedObeysSig
    (env : Environment) (manifest : PackageManifest) (rawPkg : Name) :
    MetaM (Except String String) := do
  let leanSweCand := ("LeanSwe." ++ rawPkg.toString).toName
  let pkg :=
    if manifest.packages.contains rawPkg then rawPkg
    else if rawPkg.getRoot != `LeanSwe && manifest.packages.contains leanSweCand then leanSweCand
    else rawPkg
  let some spec := manifest.packages.get? pkg
    | return .error s!"UNKNOWN_PACKAGE_FOR_PRINT_OBEYS_SIG: {rawPkg} not found in scripts/package_manifest.json"
  if spec.kind == "support" then
    return .error s!"SUPPORT_PACKAGE_FOR_PRINT_OBEYS_SIG: {pkg} has kind='support' (no obeys_model obligation)"
  let mut conjuncts : Array String := #[]
  if spec.kind == "property" then
    let (foundMod, props) ← collectPropertyDecls env pkg
    if !foundMod then
      return .error s!"MISSING_PROPERTIES_MODULE: {pkg} lacks {pkg}.Properties or {pkg}.ModelChecks"
    for (propName, propTy) in props do
      match ← synthPropertyObligations env pkg propName propTy with
      | .error reason =>
        conjuncts := conjuncts.push s!"<PROPERTY_SYNTH_ERROR: {reason}>"
      | .ok (allPassExpr, canReachExpr) =>
        conjuncts := conjuncts.push (← formatSynthExpr allPassExpr)
        conjuncts := conjuncts.push (← formatSynthExpr canReachExpr)
  else
    let knownPkgs := discoverDagPackages env.header.moduleNames
    let ifaceMod := Name.str pkg "Interface"
    if !env.header.moduleNames.contains ifaceMod then
      return .error s!"MISSING_INTERFACE_MODULE: {ifaceMod} is not loaded"
    let (pureOps, effOps) ← collectInterfaceOpsSynth env knownPkgs pkg
    let hasDefBundle :=
      (env.contains (Name.str pkg "defaultApi") && modOfConst env (Name.str pkg "defaultApi") == ifaceMod) ||
      (env.contains (Name.str pkg "defaultOps") && modOfConst env (Name.str pkg "defaultOps") == ifaceMod)
    let modelMods := collectPkgModelModules env pkg
    let modelDefs := collectModelDefNames env modelMods
    let compCtx? ← resolvePureCompositeContext? env knownPkgs spec
    for (opName, opTy) in pureOps do
      match ← synthPureOpConjunct env spec modelMods modelDefs compCtx? opName opTy with
      | .matched expectedExpr =>
        conjuncts := conjuncts.push (← formatSynthExpr expectedExpr)
      | .noModelTwin => pure ()
      | .error reason =>
        conjuncts := conjuncts.push s!"<MISSING_MODEL_SPEC: {reason}>"
    if !effOps.isEmpty || (spec.purity != "pure" && hasDefBundle) then
      let modelMod := Name.str pkg "Model"
      let bundleCands := #[Name.str pkg "defaultApi", Name.str pkg "defaultOps", Name.str pkg "defaultOpsBase"]
      let mkApiFromBundle? := bundleCands.findSome? fun bName =>
        match env.find? bName with
        | some (.defnInfo dv) =>
          match dv.value.consumeMData.getAppFn.consumeMData with
          | .const fn _ =>
            if isPkgBuilderConst env pkg fn then
              some (if constHasTypeToTypeBinder env fn then fn else unfoldThinIfaceBuilder env pkg fn)
            else none
          | _ => none
        | _ => none
      let mkApiCand := match mkApiFromBundle? with
        | some fn => some fn
        | none =>
          let cand := Name.str (Name.str pkg "Internal") "mkApiM"
          if env.contains cand then some cand else none
      let isConcCell := match mkApiCand.bind (env.find? ·) with
        | some ci =>
          let ucs := ci.type.getUsedConstants
          ucs.contains `Core.ConcOpsM && ucs.contains `Core.StateCellM
        | none => false
      let stepHead := match mkApiCand.bind (env.find? ·) with
        | some ci =>
          let ucs := ci.type.getUsedConstants
          if ucs.contains `Core.ConcOpsM && ucs.contains `Core.StateCellM then "Core.ObeysStepFromConcCell"
          else if ucs.contains `Core.ConcOpsM then "Core.ObeysStepFromConc"
          else if ucs.contains ``MonadExceptOf then "Core.ObeysStepFromExcept"
          else if ucs.contains ``MonadFinally then "Core.ObeysStepFromFinally"
          else "Core.ObeysStepFrom"
        | none => "Core.ObeysStepFrom"
      let findShort (cands : Array String) (fallback : String) : String :=
        match cands.findSome? fun s =>
          let direct := Name.str modelMod s
          if env.contains direct && modelMods.contains (modOfConst env direct) then some direct.toString
          else (modelDefs.find? fun d => nameLastStr d == s).map (·.toString) with
        | some found => found
        | none => fallback
      let mapStr := findShort #["mapFullWorldToState", "mapFullToRawWorld", "mapS"] "id"
      let cellToModelStr := findShort #["procCellToState", "cellToRawTable", "cellToModel"] "id"
      let rawWfStr := findShort #["rawStepWf", "healthyWf", "pkgWf", "fullWorldWf", "fullRawWf"] "<WF>"
      let pkgWfStr := findShort #["processStateWf", "rawHostWorldWf", "rawStepWf", "healthyWf", "pkgWf", "fullWorldWf"] rawWfStr
      let execRawStr := findShort (if isConcCell then #["execFullRawStep", "execRawStep", "execRaw"] else #["execRawStep", "execFullRawStep", "execRaw"]) "<EXEC_RAW>"
      let allowedRawStr := findShort (if isConcCell then #["allowedFullRawStep", "allowedRawStep", "allowedRaw"] else #["allowedRawStep", "allowedFullRawStep", "allowedRaw"]) "<ALLOWED_RAW>"
      let execPkgStr := findShort #["execPkgStep", "execPkg"] "<EXEC_PKG>"
      let allowedPkgStr := findShort #["allowedPkgStep", "allowedPkg"] "<ALLOWED_PKG>"
      let mkStr := (mkApiCand.map (·.toString)).getD "<MK_API>"
      let stepLine :=
        if isConcCell then
          s!"{stepHead} {mapStr} {cellToModelStr} {rawWfStr} {execRawStr} {allowedRawStr} {pkgWfStr} {mkStr} {execPkgStr} {allowedPkgStr}"
        else
          s!"{stepHead} id {rawWfStr} {execRawStr} {allowedRawStr} {rawWfStr} {mkStr} {execPkgStr} {allowedPkgStr}"
      conjuncts := conjuncts.push stepLine
  if conjuncts.isEmpty then
    return .error s!"EMPTY_OBEYS_SIG: {pkg} synthesized zero conjuncts"
  let body := String.intercalate " ∧\n    " conjuncts.toList
  return .ok s!"namespace {pkg}.Proofs\n\ntheorem obeys_model :\n    {body}\n\nend {pkg}.Proofs"

private def auditManifestAndWiring (env : Environment) (manifest : PackageManifest)
    (onlyPkg? : Option Name := none) : IO ManifestAuditReport := do
  let knownPkgs :=
    if onlyPkg?.isSome then
      (manifest.packages.toList.map (·.1)).toArray
    else
      discoverDagPackages env.header.moduleNames
  let mut hardErrors : Array String := #[]
  let mut modelPresenceObs : Std.HashMap String String := {}
  let mut middleHookObs : Std.HashMap String String := {}
  let mut obeysSynthObs : Std.HashMap String String := {}
  let mut checkedModelPkgs : Nat := 0
  let mut checkedWiredPkgs : Nat := 0
  let mut checkedSynthPkgs : Nat := 0
  let mut modSet : Std.HashSet Name := {}
  let mut normModSet : Std.HashSet Name := {}
  for m in env.header.moduleNames do
    modSet := modSet.insert m
    normModSet := normModSet.insert (normalizeLeanSweMod m)

  if onlyPkg?.isNone then
    for kPkg in knownPkgs do
      if !manifest.packages.contains kPkg then
        hardErrors := hardErrors.push s!"MANIFEST_UNREGISTERED_PACKAGE: {kPkg} is compiled in LeanSwe but missing from scripts/package_manifest.json"
  let sortedPkgs : Array Name :=
    match onlyPkg? with
    | some target => if manifest.packages.contains target then #[target] else #[]
    | none => (manifest.packages.toList.map Prod.fst).toArray.qsort (fun a b => a.toString < b.toString)
  if onlyPkg?.isNone then
    for pkg in sortedPkgs do
      let pfxStr := pkg.toString ++ "."
      let hasAnyMod := env.header.moduleNames.any fun m =>
        let nm := normalizeLeanSweMod m
        nm == pkg || nm.toString.startsWith pfxStr
      if !hasAnyMod then
        hardErrors := hardErrors.push s!"MANIFEST_ORPHAN_PACKAGE: {pkg} in scripts/package_manifest.json has no compiled modules in LeanSwe"

  let mut ifaceHasPrivateExtern : Std.HashSet Name := {}
  for h : i in [0 : env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if !isLeanSweMod m || isLeanSweUmbrella m then continue
    let pkg := dagPkgOf knownPkgs m
    if let some target := onlyPkg? then
      if pkg != target then continue
    let role := dagRoleOf knownPkgs m
    if role == .runtimeTests || role == .specMutants then continue
    let some data := env.header.moduleData[i]? | continue
    let spec? := manifest.packages.get? pkg
    for c in data.constants do
      if let some extData := getExternAttrData? env c.name then
        match spec? with
        | some spec =>
          if !spec.externalBoundary then
            hardErrors := hardErrors.push s!"FORBIDDEN_EXTERN_IN_NON_BOUNDARY: {c.name} in {m} ({pkg} has external_boundary=false)"
          else if role != .iface || !isPrivateName c.name then
            hardErrors := hardErrors.push s!"INVALID_EXTERN_PLACEMENT: {c.name} in {m} must be private in {pkg}.Interface"
          else if !isLeansweStandardExtern (some extData) then
            hardErrors := hardErrors.push s!"INVALID_EXTERN_SYMBOL: {c.name} in {m} must use @[extern \"leanswe_*\"]"
          else
            ifaceHasPrivateExtern := ifaceHasPrivateExtern.insert pkg
        | none =>
          hardErrors := hardErrors.push s!"FORBIDDEN_EXTERN_IN_NON_BOUNDARY: {c.name} in {m} (unregistered package {pkg})"

  let ctx : Core.Context := { fileName := "<CheckPromises.ManifestWiring>", fileMap := default, maxHeartbeats := 0 }
  let ((metaHardErrs, metaModelObs, metaHookObs, metaSynthObs, metaModelCnt, metaWiredCnt, metaSynthCnt), _) ← (Meta.MetaM.run' do
    let mut mHard : Array String := #[]
    let mut mModelObs : Std.HashMap String String := {}
    let mut mHookObs : Std.HashMap String String := {}
    let mut mSynthObs : Std.HashMap String String := {}
    let mut mModelCnt : Nat := 0
    let mut mWiredCnt : Nat := 0
    let mut mSynthCnt : Nat := 0
    let mut axCache : AxCache := {}

    for pkg in sortedPkgs do
      let some spec := manifest.packages.get? pkg | continue
      if spec.kind == "property" then
        mSynthCnt := mSynthCnt + 1
        let (propErrs, nextAx) ← auditPropertyObeysSynthesis env spec axCache
        axCache := nextAx
        let synthKey := s!"OBEYS_SYNTH|{pkg}"
        for pe in propErrs do
          mSynthObs := recordManifestObs mSynthObs synthKey pe
        continue
      if spec.kind != "model" then continue
      mModelCnt := mModelCnt + 1
      let ifaceMod := Name.str pkg "Interface"
      let modelMod := Name.str pkg "Model"
      let proofsMod := Name.str pkg "Proofs"
      let depSet : Std.HashSet Name := spec.deps.foldl (fun s d => s.insert d) {}

      if !modSet.contains ifaceMod then
        mHard := mHard.push s!"MANIFEST_MISSING_INTERFACE: {pkg} lacks {ifaceMod}"
      let hasModelMod := normModSet.contains modelMod
      if !hasModelMod then
        let k := s!"MISSING_MODEL|{pkg}"
        mModelObs := recordManifestObs mModelObs k s!"MANIFEST_MISSING_MODEL: {pkg} lacks {modelMod}"

      let obeysName := Name.str proofsMod "obeys_model"
      let hasObeys := env.contains obeysName
      let mut stepFromConjs : Array (Name × Array Expr × Expr) := #[]
      let mut pureFromConjs : Array (Expr × Expr × Expr × Expr × Expr) := #[]
      let mut thmName? : Option Name := none
      if !hasObeys then
        let k := s!"MISSING_OBEYS_MODEL|{pkg}"
        mModelObs := recordManifestObs mModelObs k s!"MANIFEST_MISSING_OBEYS_MODEL: {pkg} lacks {obeysName}"
      else
        let thmName := obeysName
        thmName? := some thmName
        match env.find? thmName with
        | some (.thmInfo tv) =>
          if isPrivateName thmName || normalizeLeanSweMod (modOfConst env thmName) != proofsMod then
            mHard := mHard.push s!"INVALID_OBEYS_MODEL_DECL: {thmName} must be a public theorem in {proofsMod}"
          let (badAx?, nextAx) ← (checkAxiomsOk thmName).run axCache
          axCache := nextAx
          if let some badAx := badAx? then
            mHard := mHard.push s!"UNALLOWED_AXIOM_IN_OBEYS_MODEL: {thmName} uses [{badAx}]"
          let (conjErrs, sfConjs, pfConjs) ← Meta.forallTelescope tv.type fun outerXs body => do
            let mut cErrs : Array String := #[]
            let mut sfs : Array (Name × Array Expr × Expr) := #[]
            let mut pfs : Array (Expr × Expr × Expr × Expr × Expr) := #[]
            for ox in outerXs do
              if ← Meta.isProp (← Meta.inferType ox) then
                cErrs := cErrs.push s!"CONDITIONAL_OBEYS_MODEL: {thmName} has outer Prop hypothesis"
            let atoms := collectConclusionAtoms body
            let mut contractCount : Nat := 0
            for atom in atoms do
              let (aErrs, isContract, sf?, pf?) ← Meta.forallTelescope atom fun axs abRaw => do
                let mut ae : Array String := #[]
                let mut pfOut? : Option (Expr × Expr × Expr × Expr × Expr) := none
                for ax in axs do
                  if ← Meta.isProp (← Meta.inferType ax) then
                    ae := ae.push s!"CONDITIONAL_OBEYS_MODEL: {thmName} conjunct has Prop hypothesis"
                let ab := abRaw.consumeMData
                let fn := ab.getAppFn.consumeMData
                match fn with
                | .const fnName _ =>
                  if fnName == ``Exists then
                    return (ae, false, none, none)
                  else if !isKnownContractPredHead fnName then
                    ae := ae.push s!"VACUOUS_OR_INVALID_OBEYS_MODEL: {thmName} has unsupported conjunct head {fnName}"
                    return (ae, false, none, none)
                  else
                    let args := ab.getAppArgs
                    if fnName == `Core.ObeysPure && args.size == 4 then
                      if isTrivialTruePred env args[3]! then
                        ae := ae.push s!"VACUOUS_OR_INVALID_OBEYS_MODEL: {thmName} uses vacuous True predicate"
                    else if fnName == `Core.ObeysPure2 && args.size == 5 then
                      if isTrivialTruePred env args[4]! then
                        ae := ae.push s!"VACUOUS_OR_INVALID_OBEYS_MODEL: {thmName} uses vacuous True predicate"
                    else if fnName == `Core.ObeysPure3 && args.size == 6 then
                      if isTrivialTruePred env args[5]! then
                        ae := ae.push s!"VACUOUS_OR_INVALID_OBEYS_MODEL: {thmName} uses vacuous True predicate"
                    else if fnName == `Core.ObeysPure4 && args.size == 7 then
                      if isTrivialTruePred env args[6]! then
                        ae := ae.push s!"VACUOUS_OR_INVALID_OBEYS_MODEL: {thmName} uses vacuous True predicate"
                    else if fnName == `Core.ObeysInverseRender && args.size == 9 then
                      if ← isVacuousFalseUnaryPred env args[0]! args[6]! then
                        ae := ae.push s!"VACUOUS_OR_INVALID_OBEYS_MODEL: {thmName} has vacuous False wf in ObeysInverseRender"
                    else if fnName == `Core.ObeysInverseRenderWithin && args.size == 10 then
                      if (← isVacuousFalseUnaryPred env args[1]! args[6]!) ||
                          (← isVacuousFalseUnaryPred env args[0]! args[7]!) then
                        ae := ae.push s!"VACUOUS_OR_INVALID_OBEYS_MODEL: {thmName} has vacuous False withinLimits or wf in ObeysInverseRenderWithin"
                    else if fnName == `Core.ObeysPureFrom && args.size == 8 then
                      if (← isVacuousFalseUnaryPred env args[0]! args[4]!) || isTrivialTruePred env args[7]! then
                        ae := ae.push s!"VACUOUS_OR_INVALID_OBEYS_MODEL: {thmName} has vacuous depObeys or allowed in ObeysPureFrom"
                      else
                        pfOut? := some (args[0]!, args[1]!, args[4]!, args[5]!, args[6]!)
                    else if fnName == `Core.ObeysInverseRenderFrom && args.size == 13 then
                      if (← isVacuousFalseUnaryPred env args[0]! args[6]!) ||
                          (← isVacuousFalseUnaryPred env args[2]! args[10]!) then
                        ae := ae.push s!"VACUOUS_OR_INVALID_OBEYS_MODEL: {thmName} has vacuous depObeys or wf in ObeysInverseRenderFrom"
                      else
                        pfOut? := some (args[0]!, args[1]!, args[6]!, args[7]!, args[8]!)
                    else if (fnName == `Core.ObeysStep || fnName == `Core.ObeysStepExcept) && args.size == 8 then
                      if isTrivialFalseBoolFn env args[5]! || isTrivialTruePred env args[7]! then
                        ae := ae.push s!"VACUOUS_OR_INVALID_OBEYS_MODEL: {thmName} has vacuous wf or allowedStep"
                    else if fnName == `Core.ObeysStepId && args.size == 6 then
                      if isTrivialFalseBoolFn env args[3]! || isTrivialTruePred env args[5]! then
                        ae := ae.push s!"VACUOUS_OR_INVALID_OBEYS_MODEL: {thmName} has vacuous wf or allowedStep"
                    else if (fnName == `Core.ObeysStepFrom || fnName == `Core.ObeysStepFromFinally ||
                        fnName == `Core.ObeysStepFromConc || fnName == `Core.ObeysStepFromExcept) && args.size == 16 then
                      if isTrivialFalsePred env args[11]! ||
                          isTrivialFalseBoolFn env args[12]! || isTrivialTruePred env args[15]! then
                        ae := ae.push s!"VACUOUS_OR_INVALID_OBEYS_MODEL: {thmName} has vacuous rawAllowed, pkgWf, or pkgAllowed"
                    else if fnName == `Core.ObeysStepFromConcCell && args.size == 19 then
                      if isTrivialFalsePred env args[14]! ||
                          isTrivialFalseBoolFn env args[15]! || isTrivialTruePred env args[18]! then
                        ae := ae.push s!"VACUOUS_OR_INVALID_OBEYS_MODEL: {thmName} has vacuous rawAllowed, pkgWf, or pkgAllowed"
                    else if fnName == `Core.ObeysStepFrom2 && args.size == 21 then
                      if isTrivialFalsePred env args[14]! || isTrivialFalsePred env args[16]! ||
                          isTrivialFalseBoolFn env args[17]! || isTrivialTruePred env args[20]! then
                        ae := ae.push s!"VACUOUS_OR_INVALID_OBEYS_MODEL: {thmName} has vacuous rawAllowed, pkgWf, or pkgAllowed"
                    return (ae, true, extractStepFromConj? ab, pfOut?)
                | _ =>
                  ae := ae.push s!"VACUOUS_OR_INVALID_OBEYS_MODEL: {thmName} has non-constant conjunct head"
                  return (ae, false, none, none)
              cErrs := cErrs ++ aErrs
              if isContract then contractCount := contractCount + 1
              if let some sf := sf? then sfs := sfs.push sf
              if let some pf := pf? then pfs := pfs.push pf
            if contractCount == 0 then
              cErrs := cErrs.push s!"VACUOUS_OR_INVALID_OBEYS_MODEL: {thmName} contains zero Core.Obeys contracts"
            return (cErrs, sfs, pfs)
          mHard := mHard ++ conjErrs
          stepFromConjs := sfConjs
          pureFromConjs := pfConjs
          if !pureFromConjs.isEmpty then
            let defApiName := Name.str pkg "defaultApi"
            let defApiMk? ← match ← checkCompositeDefaultDef env knownPkgs pkg depSet false defApiName with
              | .ok mkFn => pure (some (unfoldThinIfaceBuilder env pkg mkFn))
              | .error err =>
                mHard := mHard.push s!"MIDDLE_HOOK_VIOLATION: {err}"
                pure none
            for (depTy, pkgApiTy, depObeys, mkArg, projArg) in pureFromConjs do
              let depObeysClean := (etaReduceExpr depObeys).consumeMData
              let mkClean := (peelLambdas (etaReduceExpr mkArg)).consumeMData
              let projClean := (etaReduceExpr projArg).consumeMData
              match depObeysClean, mkClean.getAppFn.consumeMData, projClean.getAppFn.consumeMData with
              | .const depObeysFn _, .const mkFn _, .const projFn _ =>
                if isPrivateOrInternal depObeysFn || isPrivateOrInternal mkFn || isPrivateOrInternal projFn then
                  mHard := mHard.push s!"PURE_FROM_WIRING_VIOLATION: {thmName} uses private/internal constant in Obeys*From"
                else
                  let depMod := modOfConst env depObeysFn
                  let depPkg := dagPkgOf knownPkgs depMod
                  let depModelMods := collectPkgModelModules env depPkg
                  if !depSet.contains depPkg || !depModelMods.contains depMod then
                    mHard := mHard.push s!"PURE_FROM_WIRING_VIOLATION: {thmName} uses {depObeysFn} outside declared manifest.deps .Model"
                  else if constTransitivelyTouchesImplOrIface env knownPkgs depObeysFn then
                    mHard := mHard.push s!"PURE_FROM_WIRING_VIOLATION: {thmName} depObeys {depObeysFn} references Impl/Interface"
                  else
                    let depTyOk ← match ← extractCapTypeHead? depTy with
                      | some dHead => pure (dagPkgOf knownPkgs (modOfConst env dHead) == depPkg)
                      | none => pure false
                    if !depTyOk then
                      mHard := mHard.push s!"PURE_FROM_WIRING_VIOLATION: {thmName} capability type in Obeys*From does not belong to {depPkg}"
                    if !isPkgBuilderConst env pkg mkFn then
                      mHard := mHard.push s!"PURE_FROM_WIRING_VIOLATION: {thmName} builder {mkFn} is not a {pkg} mk* builder"
                    if let some defMkCanon := defApiMk? then
                      if unfoldThinIfaceBuilder env pkg mkFn != defMkCanon then
                        mHard := mHard.push s!"MIDDLE_HOOK_VIOLATION: {defApiName} builder does not match {mkFn} in {thmName}"
                    let projOk ← match ← extractCapTypeHead? pkgApiTy with
                      | some pHead =>
                        pure (env.isProjectionFn projFn && projFn.getPrefix == pHead &&
                          dagPkgOf knownPkgs (modOfConst env pHead) == pkg)
                      | none => pure false
                    if !projOk then
                      mHard := mHard.push s!"PURE_FROM_WIRING_VIOLATION: {thmName} projection {projFn} is not a {pkg} capability field projection"
                    let depDefaultApi := Name.str depPkg "defaultApi"
                    let depObeysThm := Name.str (Name.str depPkg "Proofs") "obeys_model"
                    match env.find? depDefaultApi, env.find? depObeysThm with
                    | some (.defnInfo _), some (.thmInfo depTv) =>
                      let bridgeOk ← do
                        let st ← Meta.saveState
                        try
                          Meta.withNewMCtxDepth <| Meta.withTransparency .default <|
                            Meta.isDefEq depTv.type (mkApp depObeys (mkConst depDefaultApi [])).headBeta
                        catch _ => pure false
                        finally st.restore
                      if !bridgeOk then
                        mHard := mHard.push s!"PURE_FROM_OBEYS_MISMATCH: {thmName} assumes {depObeysFn} which is not definitionally equal to {depObeysThm} on {depDefaultApi}"
                    | _, _ =>
                      mHard := mHard.push s!"PURE_FROM_OBEYS_MISMATCH: {thmName} requires {depDefaultApi} and {depObeysThm} to discharge {depObeysFn}"
                    let (hasWit, nextAxW) ← hasPureFromSatisfiabilityWitness env knownPkgs depPkg pkg depTy depObeys axCache
                    axCache := nextAxW
                    if !hasWit then
                      mHard := mHard.push s!"MISSING_PURE_FROM_WITNESS: {thmName} uses {depObeysFn} without an Impl/Interface-free theorem ∃ d, {depObeysFn} d"
              | _, _, _ =>
                mHard := mHard.push s!"PURE_FROM_WIRING_VIOLATION: {thmName} has non-bare depObeys, mkApi, or projOp in Obeys*From"
          if hasModelMod && modSet.contains ifaceMod then
            mSynthCnt := mSynthCnt + 1
            let synthErrs ← auditModelObeysSynthesis env knownPkgs spec (ifaceHasPrivateExtern.contains pkg) thmName tv.type
            let synthKey := s!"OBEYS_SYNTH|{pkg}"
            for se in synthErrs do
              mSynthObs := recordManifestObs mSynthObs synthKey se
        | _ =>
          mHard := mHard.push s!"INVALID_OBEYS_MODEL_DECL: {thmName} must be a theorem in {proofsMod}"

      if spec.purity == "pure" then continue
      mWiredCnt := mWiredCnt + 1
      let defApiName := Name.str pkg "defaultApi"
      let defOpsName := Name.str pkg "defaultOps"
      let hasDefApi := match env.find? defApiName with
        | some (.defnInfo _) => modOfConst env defApiName == ifaceMod
        | _ => false
      let hasDefOps := match env.find? defOpsName with
        | some (.defnInfo _) => modOfConst env defOpsName == ifaceMod
        | _ => false

      if spec.externalBoundary then
        if !hasDefOps && !hasDefApi then
          mHard := mHard.push s!"BOUNDARY_MISSING_DEFAULT_OPS: {pkg} (external_boundary=true) lacks defaultOps/defaultApi in {ifaceMod}"
        else
          let mut boundaryRoots : Array Name := #[]
          if hasDefOps then boundaryRoots := boundaryRoots.push defOpsName
          if hasDefApi then boundaryRoots := boundaryRoots.push defApiName
          for bDef in boundaryRoots do
            if let some (.defnInfo dv) := env.find? bDef then
              if dv.safety != .safe then
                mHard := mHard.push s!"BOUNDARY_WIRING_UNSAFE: {bDef} must be safe"
              for u in dv.value.getUsedConstants do
                let uMod := modOfConst env u
                if isLeanSweMod uMod then
                  let uPkg := dagPkgOf knownPkgs uMod
                  if uPkg != pkg && !depSet.contains uPkg then
                    mHard := mHard.push s!"BOUNDARY_UNMANIFESTED_DEP: {bDef} references {u} from undeclared dep {uPkg}"
          if ifaceHasPrivateExtern.contains pkg then
            let reached := boundaryRoots.any (reachesOwnPrivateExtern env ifaceMod)
            if !reached then
              mHard := mHard.push s!"BOUNDARY_DISCONNECTED_EXTERN: {pkg} defines private @[extern] ops in {ifaceMod} not wired into defaultOps/defaultApi"

      if !ifaceHasPrivateExtern.contains pkg then
        let hookKey := s!"MIDDLE_HOOK|{pkg}"
        let mut defOpsOk := false
        let mut defApiBuilder? : Option Name := none
        for ioErr in ← checkConcreteIoInterfaceDecls env pkg ifaceMod defApiName defOpsName do
          mHookObs := recordManifestObs mHookObs hookKey ioErr
        if hasDefOps then
          match ← checkCompositeDefaultDef env knownPkgs pkg depSet false defOpsName with
          | .ok _ => defOpsOk := true
          | .error err =>
            mHookObs := recordManifestObs mHookObs hookKey s!"MIDDLE_HOOK_VIOLATION: {err}"
        if hasDefApi then
          match ← checkCompositeDefaultDef env knownPkgs pkg depSet (hasDefOps && defOpsOk) defApiName with
          | .ok mkFn => defApiBuilder? := some mkFn
          | .error err =>
            mHookObs := recordManifestObs mHookObs hookKey s!"MIDDLE_HOOK_VIOLATION: {err}"

        if !stepFromConjs.isEmpty then
          let mut provenSelfCapTypes : Std.HashSet Name := {}
          for (_, rawOpsTys, pkgApiTy) in stepFromConjs do
            let mut allDirectDeps := true
            for rTy in rawOpsTys do
              if !(← isAllowedCapType env knownPkgs pkg depSet {} 4 rTy) then
                allDirectDeps := false
            if allDirectDeps then
              if let some apiHead ← extractCapTypeHead? pkgApiTy then
                provenSelfCapTypes := provenSelfCapTypes.insert apiHead
          let thmLabel := (thmName?.map (·.toString)).getD s!"{pkg}.Proofs.obeys_model"
          for (thmMkFn, rawOpsTys, _) in stepFromConjs do
            for rTy in rawOpsTys do
              if !(← isAllowedCapType env knownPkgs pkg depSet provenSelfCapTypes 4 rTy) then
                let capLbl := match ← extractCapTypeHead? rTy with
                  | some n => n.toString
                  | none => "<expr>"
                mHookObs := recordManifestObs mHookObs hookKey
                  s!"MIDDLE_HOOK_VIOLATION: {thmLabel} quantifies {thmMkFn} over same-package capability {capLbl} instead of imported manifest.deps"
          if let some defMk := defApiBuilder? then
            let defMkCanon := unfoldThinIfaceBuilder env pkg defMk
            let matched := stepFromConjs.any fun (thmMk, _, _) =>
              thmMk == defMk || unfoldThinIfaceBuilder env pkg thmMk == defMkCanon
            if !matched then
              mHookObs := recordManifestObs mHookObs hookKey
                s!"MIDDLE_HOOK_VIOLATION: {defApiName} delegates to {defMk} which is not proven in {thmLabel}"
      else
        let hookKey := s!"MIDDLE_HOOK|{pkg}"
        let defOpsBaseName := Name.str pkg "defaultOpsBase"
        let hasDefOpsBase := match env.find? defOpsBaseName with
          | some (.defnInfo _) => modOfConst env defOpsBaseName == ifaceMod
          | _ => false
        for ioErr in ← checkConcreteIoInterfaceDecls env pkg ifaceMod defApiName defOpsName
            (if hasDefOpsBase then some defOpsBaseName else none) do
          mHookObs := recordManifestObs mHookObs hookKey ioErr
        if hasDefApi && (hasDefOps || hasDefOpsBase) then
          match ← checkCompositeDefaultDef env knownPkgs pkg depSet hasDefOps defApiName hasDefOpsBase with
          | .ok defMk =>
            if !stepFromConjs.isEmpty then
              let thmLabel := (thmName?.map (·.toString)).getD s!"{pkg}.Proofs.obeys_model"
              let defMkCanon := unfoldThinIfaceBuilder env pkg defMk
              let matched := stepFromConjs.any fun (thmMk, _, _) =>
                thmMk == defMk || unfoldThinIfaceBuilder env pkg thmMk == defMkCanon
              if !matched then
                mHookObs := recordManifestObs mHookObs hookKey
                  s!"MIDDLE_HOOK_VIOLATION: {defApiName} delegates to {defMk} which is not proven in {thmLabel}"
          | .error err =>
            mHookObs := recordManifestObs mHookObs hookKey s!"MIDDLE_HOOK_VIOLATION: {err}"

    return (mHard, mModelObs, mHookObs, mSynthObs, mModelCnt, mWiredCnt, mSynthCnt)
  ).toIO ctx { env }

  hardErrors := hardErrors ++ metaHardErrs
  modelPresenceObs := metaModelObs
  middleHookObs := metaHookObs
  obeysSynthObs := metaSynthObs
  checkedModelPkgs := metaModelCnt
  checkedWiredPkgs := metaWiredCnt
  checkedSynthPkgs := metaSynthCnt
  return { hardErrors, modelPresenceObs, middleHookObs, obeysSynthObs, checkedModelPkgs, checkedWiredPkgs, checkedSynthPkgs }

private def formatManifestAuditErrors (rep : ManifestAuditReport) : Array String := Id.run do
  let mut errs : Array String := rep.hardErrors
  let obsModelKeys := (rep.modelPresenceObs.toList.map (·.1)).toArray.qsort (· < ·)
  for k in obsModelKeys do
    errs := errs.push s!"{rep.modelPresenceObs.getD k k} [key={k}]"
  let obsHookKeys := (rep.middleHookObs.toList.map (·.1)).toArray.qsort (· < ·)
  for k in obsHookKeys do
    errs := errs.push s!"{rep.middleHookObs.getD k k} [key={k}]"
  let obsSynthKeys := (rep.obeysSynthObs.toList.map (·.1)).toArray.qsort (· < ·)
  for k in obsSynthKeys do
    errs := errs.push s!"OBEYS_SYNTH_MISMATCH: {rep.obeysSynthObs.getD k k} [key={k}]"
  return errs

private structure PromisePhaseReport where
  errors : Array String := #[]
  specModCount : Nat := 0
  specMods : Array Name := #[]
  mutantModsWithAllPass : Std.HashSet Name := {}
  allMutMods : Array Name := #[]
  promises : Array (Name × Name) := #[]
  allPass : Std.HashMap Name (Array Name) := {}
  canReach : Std.HashMap Name (Array Name) := {}
  assumesCount : Nat := 0

private def specTestsModOfMutant (m : Name) : Name :=
  let comps := m.components
  match comps.findIdx? (· == `SpecMutants) with
  | some idx =>
    if idx > 0 then
      let pkg := (comps.take idx).foldl (fun acc seg => Name.str acc seg.getString!) .anonymous
      Name.str pkg "SpecTests"
    else
      Name.str m.getPrefix "SpecTests"
  | none => Name.str m.getPrefix "SpecTests"

private def checkSpecMutantsParity
    (specModStrs : Array String) (mutOkAll : Std.HashSet String) (allMutModStrs : Array String) :
    Array String := Id.run do
  let mut errs : Array String := #[]
  let mut specSet : Std.HashSet String := {}
  for ms in specModStrs do
    specSet := specSet.insert ms
    let mutMod := (ms.toName.getPrefix.str "SpecMutants").toString
    if !mutOkAll.contains mutMod then
      errs := errs.push s!"MISSING_SPECMUTANTS: {ms} lacks companion {mutMod} with at least 1 negated Core.AllPass mutant"
  for mm in allMutModStrs do
    let compSpec := (specTestsModOfMutant mm.toName).toString
    if !specSet.contains compSpec then
      errs := errs.push s!"ORPHAN_SPECMUTANTS: {mm} exists without companion {compSpec}"
  return errs

private def hasCanonicalAeneasArgs (bundles : Std.HashMap Name Name) (prog : Expr) : MetaM Bool := do
  if bundles.isEmpty then return true
  for arg in prog.getAppArgs do
    let tyW ← Meta.withTransparency .reducible (Meta.whnf (← Meta.inferType arg))
    if let some stName := tyW.consumeMData.getAppFn.consumeMData.constName? then
      if let some expected := bundles.get? stName then
        if !(etaReduceExpr arg).consumeMData.isConstOf expected then
          return false
  return true

private def resolveRepoLibDirs (libDir repoDir : System.FilePath) :
    IO (Bool × System.FilePath × List System.FilePath) := do
  let hasProofsTree ← (repoDir / "proofs" / "LeanSweProofs").isDir
  let proofsLibDir := repoDir / "proofs" / ".lake" / "build" / "lib" / "lean"
  let libDirs := if hasProofsTree then [proofsLibDir, libDir] else [libDir]
  return (hasProofsTree, proofsLibDir, libDirs)

private def reachableModIndices (env : Environment) (startMod : Name) : Std.HashSet Nat :=
  Id.run do
    let some startIdx := env.header.moduleNames.findIdx? (· == startMod)
      | return {}
    let mut nameToIdx : Std.HashMap Name Nat := {}
    for h : i in [0 : env.header.moduleNames.size] do
      nameToIdx := nameToIdx.insert env.header.moduleNames[i] i
    let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert startIdx
    let mut stack : Array Nat := #[startIdx]
    while !stack.isEmpty do
      let idx := stack.back!
      stack := stack.pop
      if let some data := env.header.moduleData[idx]? then
        for imp in data.imports do
          if let some j := nameToIdx.get? imp.module then
            if !seen.contains j then
              seen := seen.insert j
              stack := stack.push j
    return seen

private unsafe def auditPromisesEnv
    (libDirs : List System.FilePath) (repoDir : System.FilePath) (auditE : Environment)
    (manifest? : Option PackageManifest := none)
    (includeMod : Name → Bool := fun _ => true)
    (inVerifiedWorker : Bool := false) :
    IO PromisePhaseReport := do
  let knownPkgs := discoverDagPackages auditE.header.moduleNames
  let canonAeneasBundles := collectAllAeneasApiBundles auditE knownPkgs
  let skipMod (m : Name) : Bool := !includeMod m
  let mut pErrs : Array String := #[]
  let mut companionPromisesByMutMod : Std.HashMap Name (Std.HashSet Name) := {}
  for h : i in [0 : auditE.header.moduleNames.size] do
    let m := auditE.header.moduleNames[i]
    if skipMod m then continue
    if isProjectModule m && m.getString! == "SpecTests" then
      let some data := auditE.header.moduleData[i]? | continue
      let mut s : Std.HashSet Name := {}
      for c in data.constants do
        if isPrivateOrInternal c.name then continue
        let short := c.name.getString!
        let trackEmpirical := short.startsWith "empirical_" && !legacyEmpiricalModules.contains m
        if short.startsWith "test_" || trackEmpirical then
          s := s.insert c.name
      companionPromisesByMutMod := companionPromisesByMutMod.insert (m.getPrefix.str "SpecMutants") s
  let mut specModCount := 0
  let mut specMods : Array Name := #[]
  let mut mutantModsWithAllPass : Std.HashSet Name := {}
  let mut allMutMods : Array Name := #[]
  let mut sigAuditTasks : Array (Name × Task (Except IO.Error (Except String Nat))) := #[]
  let mut promises : Array (Name × Name) := #[]
  let mut promiseSet : Std.HashSet Name := {}
  for h : i in [0 : auditE.header.moduleNames.size] do
    let m := auditE.header.moduleNames[i]
    if !isProjectModule m || skipMod m then continue
    let some data := auditE.header.moduleData[i]? | continue
    for imp in data.imports do
      if !isAllowedProjectDirectImport inVerifiedWorker m imp.module then
        pErrs := pErrs.push s!"FORBIDDEN_IMPORT: {m} imports {imp.module}"
    for c in data.constants do
      if let .axiomInfo _ := c then
        if !allowedAxioms.contains c.name then
          pErrs := pErrs.push s!"CUSTOM_AXIOM_FORBIDDEN: {c.name} in {m}"
      if (Lean.getExportNameFor? auditE c.name).isSome then
        pErrs := pErrs.push s!"FORBIDDEN_EXPORT: {c.name} in {m}"
      if let some initFn := Lean.regularInitAttr.getParam? auditE c.name then
        let ifaceInitOk := manifest?.map (fun man => isAllowedInterfaceInitFn auditE knownPkgs man m c.name initFn) |>.getD false
        if isMutantModule m then
          pErrs := pErrs.push s!"FORBIDDEN_INIT_IN_MUTANT: {c.name} in {m}"
        else if !isAllowedCoreInitFn auditE m c.name initFn && !ifaceInitOk then
          pErrs := pErrs.push s!"FORBIDDEN_INIT: {c.name} in {m}"
      if (Lean.builtinInitAttr.getParam? auditE c.name).isSome then
        if isMutantModule m then
          pErrs := pErrs.push s!"FORBIDDEN_INIT_IN_MUTANT: {c.name} in {m}"
        else
          pErrs := pErrs.push s!"FORBIDDEN_BUILTIN_INIT: {c.name} in {m}"
    for scEntry in Lean.Compiler.CSimp.ext.ext.getModuleEntries auditE i do
      let entry := match scEntry with | .global e => e | .scoped _ e => e
      let origMod := auditE.getModuleIdxFor? entry.fromDeclName |>.bind (auditE.header.moduleNames[·]?) |>.getD .anonymous
      let thmMod := auditE.getModuleIdxFor? entry.thmName |>.bind (auditE.header.moduleNames[·]?) |>.getD .anonymous
      let toMod := auditE.getModuleIdxFor? entry.toDeclName |>.bind (auditE.header.moduleNames[·]?) |>.getD .anonymous
      if isProjectModule m || isProjectModule origMod || isProjectModule thmMod || isProjectModule toMod then
        pErrs := pErrs.push s!"FORBIDDEN_CSIMP: {entry.fromDeclName} -> {entry.toDeclName} (thm={entry.thmName}, mod={m})"
    if m.getString! == "SpecTests" then
      specModCount := specModCount + 1
      specMods := specMods.push m
      let mut hasBadSpecConst := false
      for c in data.constants do
        let usedInType := c.type.getUsedConstants
        let usedInVal := (c.value?.map (·.getUsedConstants) |>.getD #[])
        let usesGateConst :=
          usedInType.contains `Core.AllPass || usedInType.contains `Core.CanReach ||
            usedInType.contains `Core.AllPassRun || usedInType.contains `Core.CanReachRun ||
            usedInVal.contains `Core.AllPass || usedInVal.contains `Core.CanReach ||
            usedInVal.contains `Core.AllPassRun || usedInVal.contains `Core.CanReachRun
        if usesGateConst then
          pErrs := pErrs.push s!"MUTANT_OR_THEOREM_IN_SPECTESTS: {c.name} in {m} references Core.AllPass or Core.CanReach"
          hasBadSpecConst := true
        else if c matches .thmInfo _ && !isCompilerAuxThm auditE c.name then
          pErrs := pErrs.push s!"MUTANT_OR_THEOREM_IN_SPECTESTS: {c.name} in {m} is a theorem or example"
          hasBadSpecConst := true
        if isPrivateOrInternal c.name then continue
        let short := c.name.getString!
        let trackEmpirical := short.startsWith "empirical_" && !legacyEmpiricalModules.contains m
        if short.startsWith "test_" || trackEmpirical then
          promises := promises.push (m, c.name)
          promiseSet := promiseSet.insert c.name
      match ← readIleanRefNames (← resolveModuleIleanPath libDirs m) with
      | .error err => pErrs := pErrs.push s!"MUTANT_OR_THEOREM_IN_SPECTESTS: {m} ({err})"
      | .ok refs =>
        for r in refs do
          if r == "Core.AllPass" || r == "Core.CanReach" || r == "Core.AllPassRun" || r == "Core.CanReachRun" then
            pErrs := pErrs.push s!"MUTANT_OR_THEOREM_IN_SPECTESTS: {m} .ilean references {r}"
            hasBadSpecConst := true
            break
      let specPath ← resolveModuleFilePath repoDir m
      if !hasBadSpecConst then
        match ← parseModuleCommands auditE specPath with
        | .error err => pErrs := pErrs.push s!"MUTANT_OR_THEOREM_IN_SPECTESTS: {m} ({err})"
        | .ok cmds =>
          for stx in cmds do
            if hasSyntaxKind ``Lean.Parser.Command.example stx ||
                hasSyntaxKind ``Lean.Parser.Command.theorem stx then
              pErrs := pErrs.push s!"MUTANT_OR_THEOREM_IN_SPECTESTS: {specPath} contains example or theorem"
              break
            if let some sig := findSyntaxKind? ``Lean.Parser.Term.typeSpec stx then
              if hasIdentOrAtom isAllPassToken sig then
                pErrs := pErrs.push s!"MUTANT_OR_THEOREM_IN_SPECTESTS: {specPath} references AllPass"
                break
            if let some metaErr := checkForbiddenMetaOrAttr specPath stx then
              pErrs := pErrs.push metaErr
              break
    else if isMutantModule m then
      allMutMods := allMutMods.push m
      let companionPromises := companionPromisesByMutMod.getD m {}
      let mut hasAllPassMutantThm := false
      for c in data.constants do
        if let .thmInfo v := c then
          if ← checkValidNegatedMutantIO auditE companionPromises v.type then
            hasAllPassMutantThm := true
            break
      if hasAllPassMutantThm then
        mutantModsWithAllPass := mutantModsWithAllPass.insert m
      match ← readIleanRefNames (← resolveModuleIleanPath libDirs m) with
      | .error err => pErrs := pErrs.push s!"UNALLOWED_AXIOM_IN_MUTANT: {m} ({err})"
      | .ok refs =>
        for r in refs do
          if forbiddenIleanMutantRefs.contains r then
            pErrs := pErrs.push s!"UNALLOWED_AXIOM_IN_MUTANT: {m} .ilean references {r}"
      let mutPath ← resolveModuleFilePath repoDir m
      match ← parseModuleCommands auditE mutPath with
      | .error err => pErrs := pErrs.push s!"MISSING_SPECMUTANTS: {m} ({err})"
      | .ok cmds =>
        for stx in cmds do
          if hasSyntaxKind ``Lean.Parser.Command.axiom stx then
            pErrs := pErrs.push s!"CUSTOM_AXIOM_FORBIDDEN: axiom declaration in {mutPath}"
          if hasSyntaxKind ``Lean.Parser.Command.variable stx ||
              hasSyntaxKind ``Lean.Parser.Command.include stx then
            pErrs := pErrs.push s!"FORBIDDEN_VARIABLE_IN_MUTANT: {mutPath} uses variable/include"
          if hasIdentOrAtom isForbiddenMutantToken stx then
            pErrs := pErrs.push s!"UNALLOWED_AXIOM_IN_MUTANT: {mutPath} uses forbidden sorry/admit/native_decide/unsafe"
          if let some metaErr := checkForbiddenMetaOrAttr mutPath stx then
            pErrs := pErrs.push metaErr
      if !hasAllPassMutantThm then
        let t ← IO.asTask (countElaboratedNegatedAllPass auditE companionPromises m mutPath)
        sigAuditTasks := sigAuditTasks.push (m, t)
  for (m, t) in sigAuditTasks do
    match t.get with
    | .error e => pErrs := pErrs.push s!"MISSING_SPECMUTANTS: {m} ({e})"
    | .ok (.error err) => pErrs := pErrs.push s!"MISSING_SPECMUTANTS: {m} ({err})"
    | .ok (.ok negCount) =>
      if negCount > 0 then
        mutantModsWithAllPass := mutantModsWithAllPass.insert m
  let ctx : Core.Context := { fileName := "<CheckPromises>", fileMap := default, maxHeartbeats := 0 }
  let state : Core.State := { env := auditE }
  let ((allPass, canReach, axErrs), _) ← (Meta.MetaM.run' do
    let mut allPass : Std.HashMap Name (Array Name) := {}
    let mut canReach : Std.HashMap Name (Array Name) := {}
    let mut axErrs : Array String := #[]
    let mut axCache : AxCache := {}
    for h : i in [0 : auditE.header.moduleNames.size] do
      let m := auditE.header.moduleNames[i]
      if !isProjectModule m || m.getString! == "SpecTests" || m.getString! == "RuntimeTests" ||
          m.components.contains `SpecTests || m.components.contains `RuntimeTests ||
          skipMod m then
        continue
      let some data := auditE.header.moduleData[i]? | continue
      if isMutantModule m then
        for c in data.constants do
          if c matches .thmInfo _ || c matches .defnInfo _ || c matches .opaqueInfo _ then
            let (badAx?, nextCache) ← (checkAxiomsOk c.name).run axCache
            axCache := nextCache
            if let some badAx := badAx? then
              axErrs := axErrs.push s!"UNALLOWED_AXIOM_IN_MUTANT: {c.name} in {m} uses [{badAx}]"
        continue
      let isPropsMod := isLeanSweMod m && dagRoleOf knownPkgs m == .properties
      for c in data.constants do
        let .thmInfo v := c | continue
        if isPrivateOrInternal c.name || auditE.isProjectionFn c.name then continue
        if isPropsMod && !isCompilerAuxThm auditE c.name then
          let (badAx?, nextCache) ← (checkAxiomsOk c.name).run axCache
          axCache := nextCache
          if let some badAx := badAx? then
            axErrs := axErrs.push s!"UNALLOWED_AXIOM_IN_PROPERTY: {c.name} in {m} uses [{badAx}]"
        let used := v.type.getUsedConstants
        if !used.any (fun k => k == `Core.AllPass || k == `Core.CanReach) then continue
        let (nextAllPass, nextCanReach, nextAxErrs, nextCache) ←
          withUnconditionalAtoms v.type fun atoms? => do
            let mut lAllPass := allPass
            let mut lCanReach := canReach
            let mut lAxErrs := axErrs
            let mut lCache := axCache
            let some atoms := atoms? | return (lAllPass, lCanReach, lAxErrs, lCache)
            let mut hasPromiseAtom := false
            for atom in atoms do
              if atom.isAppOfArity `Core.AllPass 1 || atom.isAppOfArity `Core.CanReach 1 then
                if let .const fn _ := atom.appArg!.consumeMData.getAppFn.consumeMData then
                  if promiseSet.contains fn || fn.getString!.startsWith "test_" || fn.getString!.startsWith "empirical_" then
                    hasPromiseAtom := true
            if hasPromiseAtom then
              let (badAx?, nc) ← (checkAxiomsOk c.name).run lCache
              lCache := nc
              if let some badAx := badAx? then
                lAxErrs := lAxErrs.push s!"UNALLOWED_AXIOM_IN_THEOREM: {c.name} uses [{badAx}]"
                return (lAllPass, lCanReach, lAxErrs, lCache)
            for atom in atoms do
              if atom.isAppOfArity `Core.AllPass 1 then
                let prog := atom.appArg!.consumeMData
                if let .const fn _ := prog.getAppFn.consumeMData then
                  if promiseSet.contains fn then
                    if !(← hasCanonicalAeneasArgs canonAeneasBundles prog) then
                      lAxErrs := lAxErrs.push s!"NON_CANONICAL_PROMISE_TARGET: {c.name} in {m} proves {fn} against non-canonical Aeneas API bundle"
                    else if ← hasCanonicalNondetInst `Core.instNondetTestAllPassRun prog then
                      lAllPass := lAllPass.insert fn ((lAllPass.getD fn #[]).push c.name)
                    else
                      lAxErrs := lAxErrs.push s!"NON_CANONICAL_NONDET_INST: {c.name} in {m} uses non-canonical NondetTest AllPassRun instance for {fn}"
              else if atom.isAppOfArity `Core.CanReach 1 then
                let prog := atom.appArg!.consumeMData
                if let .const fn _ := prog.getAppFn.consumeMData then
                  if promiseSet.contains fn then
                    if !(← hasCanonicalAeneasArgs canonAeneasBundles prog) then
                      lAxErrs := lAxErrs.push s!"NON_CANONICAL_PROMISE_TARGET: {c.name} in {m} proves {fn} against non-canonical Aeneas API bundle"
                    else if ← hasCanonicalNondetInst `Core.instNondetTestCanReachRun prog then
                      lCanReach := lCanReach.insert fn ((lCanReach.getD fn #[]).push c.name)
                    else
                      lAxErrs := lAxErrs.push s!"NON_CANONICAL_NONDET_INST: {c.name} in {m} uses non-canonical NondetTest CanReachRun instance for {fn}"
            return (lAllPass, lCanReach, lAxErrs, lCache)
        allPass := nextAllPass
        canReach := nextCanReach
        axErrs := nextAxErrs
        axCache := nextCache
    return (allPass, canReach, axErrs)
  ).toIO ctx state
  let mut assumesCount := 0
  for (m, pName) in promises do
    let usesAssume := usesAssumeTransitive auditE pName
    if usesAssume then assumesCount := assumesCount + 1
    if (allPass.getD pName #[]).isEmpty then
      pErrs := pErrs.push s!"MISSING_ALLPASS: {pName} (defined in {m})"
    if usesAssume && (canReach.getD pName #[]).isEmpty then
      pErrs := pErrs.push s!"MISSING_CANREACH: {pName} (defined in {m}, uses assume)"
  return {
    errors := pErrs ++ axErrs
    specModCount
    specMods
    mutantModsWithAllPass
    allMutMods
    promises
    allPass
    canReach
    assumesCount
  }

/-- Audit compiled `.olean` artifacts reachable from `LeanSwe` for promise coverage. -/
unsafe def main (args : List String) : IO UInt32 := do
  if args.head? == some "--internal-dag-audit" then
    let rest0 := args.drop 1
    let strictSplit := rest0.head? == some "--strict-split-root"
    let rest1 := if strictSplit then rest0.drop 1 else rest0
    let parsed? : Option (String × String × Option String) := match rest1 with
      | [libDirStr, rootsCsv] => some (libDirStr, rootsCsv, none)
      | [libDirStr, rootsCsv, manifestPathStr] => some (libDirStr, rootsCsv, some manifestPathStr)
      | _ => none
    match parsed? with
    | some (libDirStr, rootsCsv, manifestPathStr?) =>
      let directDeps? ← match manifestPathStr? with
        | none => pure none
        | some mp =>
          let raw ← IO.FS.readFile mp
          match parsePackageManifest raw with
          | .error err =>
            IO.eprintln err
            return 1
          | .ok man => pure (some (manifestDirectDeps man))
      let libDir : System.FilePath := libDirStr
      let rootMods := (rootsCsv.splitOn ",").filter (!·.isEmpty) |>.toArray.map (·.toName)
      initSearchPath (← findSysroot) [libDir]
      enableInitializersExecution
      let testEnv ← importModules (rootMods.map fun m => { module := m }) {} (loadExts := true)
      let rep := auditImportDagEnv testEnv (fun _ => true) {} {} (scanPublicAllPassDirect := true) (directDeps? := directDeps?) (strictSplitRoot := strictSplit)
      let errs := formatDagAuditErrors rep
      IO.println s!"DAG_AUDIT_TEST: modules={rep.checkedModules} edges_obs={rep.violations.size} sig_obs={rep.sigProofCounts.size} errors={errs.size}"
      for e in errs do
        IO.eprintln e
      return if errs.isEmpty then 0 else 1
    | none =>
      IO.eprintln "USAGE_ERROR: --internal-dag-audit [--strict-split-root] <libDir> <rootsCsv> [manifestPath]"
      return 1
  if args.head? == some "--internal-manifest-audit" then
    match args.drop 1 with
    | [libDirStr, manifestPathStr, rootsCsv] =>
      let libDir : System.FilePath := libDirStr
      let manifestRaw ← IO.FS.readFile manifestPathStr
      match parsePackageManifest manifestRaw with
      | .error err =>
        IO.eprintln err
        return 1
      | .ok manifest =>
        let rootMods := (rootsCsv.splitOn ",").filter (!·.isEmpty) |>.toArray.map (·.toName)
        initSearchPath (← findSysroot) [libDir]
        enableInitializersExecution
        let testEnv ← importModules (rootMods.map fun m => { module := m }) {} (loadExts := true)
        let rep ← auditManifestAndWiring testEnv manifest
        let errs := formatManifestAuditErrors rep
        IO.println s!"MANIFEST_AUDIT_TEST: model_pkgs={rep.checkedModelPkgs} wired_pkgs={rep.checkedWiredPkgs} synth_pkgs={rep.checkedSynthPkgs} model_obs={rep.modelPresenceObs.size} hook_obs={rep.middleHookObs.size} synth_obs={rep.obeysSynthObs.size} hard_errs={rep.hardErrors.size} errors={errs.size}"
        for e in errs do
          IO.eprintln e
        testEnv.freeRegions
        return if errs.isEmpty then 0 else 1
    | _ =>
      IO.eprintln "USAGE_ERROR: --internal-manifest-audit <libDir> <manifestPath> <rootsCsv>"
      return 1
  if args.head? == some "--internal-promise-manifest-audit" then
    match args.drop 1 with
    | [libDirStr, repoDirStr, manifestPathStr, rootsCsv] =>
      let libDir : System.FilePath := libDirStr
      let repoDir : System.FilePath := repoDirStr
      let manifestRaw ← IO.FS.readFile manifestPathStr
      match parsePackageManifest manifestRaw with
      | .error err =>
        IO.eprintln err
        return 1
      | .ok manifest =>
        let rootMods := (rootsCsv.splitOn ",").filter (!·.isEmpty) |>.toArray.map (·.toName)
        let (_, _, libDirs) ← resolveRepoLibDirs libDir repoDir
        initSearchPath (← findSysroot) libDirs
        enableInitializersExecution
        let testEnv ← importModules (rootMods.map fun m => { module := m }) {} (loadExts := true)
        let pRep ← auditPromisesEnv libDirs repoDir testEnv (some manifest)
        let specModStrs := pRep.specMods.map (·.toString)
        let mutOkAll : Std.HashSet String := pRep.mutantModsWithAllPass.fold (fun acc m => acc.insert m.toString) {}
        let allMutStrs := pRep.allMutMods.map (·.toString)
        let parityErrs := checkSpecMutantsParity specModStrs mutOkAll allMutStrs
        let mRep ← auditManifestAndWiring testEnv manifest
        let mErrs := formatManifestAuditErrors mRep
        let errs := pRep.errors ++ parityErrs ++ mErrs
        IO.println s!"PROMISE_MANIFEST_AUDIT_TEST: spec_modules={pRep.specModCount} promises={pRep.promises.size} with_assume={pRep.assumesCount} model_pkgs={mRep.checkedModelPkgs} errors={errs.size}"
        for e in errs do
          IO.eprintln e
        return if errs.isEmpty then 0 else 1
    | _ =>
      IO.eprintln "USAGE_ERROR: --internal-promise-manifest-audit <libDir> <repoDir> <manifestPath> <rootsCsv>"
      return 1
  if args.head? == some "--internal-closure-audit" then
    let (strictSplit, restArgs) :=
      match args.drop 1 with
      | "--strict-split-root" :: rest => (true, rest)
      | rest => (false, rest)
    match restArgs with
    | [libDirStr, repoDirStr, manifestPathStr, rootsCsv] =>
      let libDir : System.FilePath := libDirStr
      let repoDir : System.FilePath := repoDirStr
      let manifestRaw ← IO.FS.readFile manifestPathStr
      match parsePackageManifest manifestRaw with
      | .error err =>
        IO.eprintln err
        return 1
      | .ok manifest =>
        let rootMods := (rootsCsv.splitOn ",").filter (!·.isEmpty) |>.toArray.map (·.toName)
        initSearchPath (← findSysroot) [libDir]
        enableInitializersExecution
        let testEnv ← importModules (rootMods.map fun m => { module := m }) {} (loadExts := true)
        let (errs, modCnt) ← checkManifestTrustedClosures repoDir testEnv manifest (fun m => isLeanSweMod m) (strictSplitRoot := strictSplit)
        IO.println s!"CLOSURE_AUDIT_TEST: modules={modCnt} errors={errs.size}"
        for e in errs do
          IO.eprintln e
        testEnv.freeRegions
        return if errs.isEmpty then 0 else 1
    | _ =>
      IO.eprintln "USAGE_ERROR: --internal-closure-audit [--strict-split-root] <libDir> <repoDir> <manifestPath> <rootsCsv>"
      return 1
  if args.head? == some "--internal-print-obeys-sig" then
    match args.drop 1 with
    | [libDirStr, manifestPathStr, rootsCsv, pkgStr] =>
      let libDir : System.FilePath := libDirStr
      let manifestRaw ← IO.FS.readFile manifestPathStr
      match parsePackageManifest manifestRaw with
      | .error err =>
        IO.eprintln err
        return 1
      | .ok manifest =>
        let rootMods := (rootsCsv.splitOn ",").filter (!·.isEmpty) |>.toArray.map (·.toName)
        initSearchPath (← findSysroot) [libDir]
        enableInitializersExecution
        let sigEnv ← importModules (rootMods.map fun m => { module := m }) {} (loadExts := true)
        let ctx : Core.Context := { fileName := "<CheckPromises.PrintSig>", fileMap := default, maxHeartbeats := 0 }
        let (res, _) ← (Meta.MetaM.run' (renderSynthesizedObeysSig sigEnv manifest pkgStr.toName)).toIO ctx { env := sigEnv }
        match res with
        | .ok sigText =>
          IO.println sigText
          return 0
        | .error err =>
          IO.eprintln err
          return 1
    | _ =>
      IO.eprintln "USAGE_ERROR: --internal-print-obeys-sig <libDir> <manifestPath> <rootsCsv> <Pkg>"
      return 1
  if args.head? == some "--print-obeys-sig" then
    match args.drop 1 with
    | pkgStr :: rest =>
      if rest.length > 2 then
        IO.eprintln "USAGE_ERROR: --print-obeys-sig <Pkg> [libDir] [repoDir]"
        return 1
      let libDir : System.FilePath := match rest with
        | a :: _ => a
        | [] => ".lake/build/lib/lean"
      let repoDir : System.FilePath := match rest with
        | [_, b] => b
        | _ => "."
      unless ← (libDir / "LeanSwe.olean").pathExists do
        IO.eprintln s!"MISSING_OLEAN: LeanSwe ({libDir / "LeanSwe.olean"})"
        return 1
      match ← loadPackageManifest repoDir with
      | .error err =>
        IO.eprintln err
        return 1
      | .ok manifest =>
        let (hasProofsTree, proofsLibDir, libDirs) ← resolveRepoLibDirs libDir repoDir
        if hasProofsTree then
          unless ← (proofsLibDir / "LeanSweProofs.olean").pathExists do
            IO.eprintln s!"MISSING_OLEAN: LeanSweProofs ({proofsLibDir / "LeanSweProofs.olean"})"
            return 1
        initSearchPath (← findSysroot) libDirs
        enableInitializersExecution
        let rootImports :=
          if hasProofsTree then #[{ module := `LeanSwe }, { module := `LeanSweProofs }]
          else #[{ module := `LeanSwe }]
        let sigEnv ← importModules rootImports {} (loadExts := true)
        let ctx : Core.Context := { fileName := "<CheckPromises.PrintSig>", fileMap := default, maxHeartbeats := 0 }
        let (res, _) ← (Meta.MetaM.run' (renderSynthesizedObeysSig sigEnv manifest pkgStr.toName)).toIO ctx { env := sigEnv }
        match res with
        | .ok sigText =>
          IO.println sigText
          return 0
        | .error err =>
          IO.eprintln err
          return 1
    | [] =>
      IO.eprintln "USAGE_ERROR: --print-obeys-sig <Pkg> [libDir] [repoDir]"
      return 1
  if args.head? == some "--internal-verified-worker" then
    match args.drop 1 with
    | [verifiedModStr, libDirStr, repoDirStr] =>
      let verifiedMod := verifiedModStr.toName
      let verifiedPkg := (normalizeLeanSweMod verifiedMod).getPrefix
      let libDir : System.FilePath := libDirStr
      let repoDir : System.FilePath := repoDirStr
      let isVMod := isVerifiedOnlyMod verifiedMod
      let (hasProofsTreeW, _, libDirs) ← resolveRepoLibDirs libDir repoDir
      initSearchPath (← findSysroot) libDirs
      enableInitializersExecution
      let vEnv ← importModules #[{ module := verifiedMod }] {} (loadExts := true)
      for modName in vEnv.header.moduleNames do
        if isVMod modName then
          IO.println s!"PFW_MOD:{modName}"
      let manifestRes ← loadPackageManifest repoDir
      let rep2 ← auditPromisesEnv libDirs repoDir vEnv manifestRes.toOption isVMod true
      let (vAeneasErrs, _) := checkGenericAeneasApiWiring vEnv verifiedPkg
      let vDagRep := auditImportDagEnv vEnv isVMod rep2.allPass rep2.canReach false (manifestRes.toOption.map manifestDirectDeps) hasProofsTreeW
      let (vClosureErrs, vManifestParseErrs) ← match manifestRes with
        | .error err => pure (#[], #[err])
        | .ok manifest => do
          let (cErrs, _) ← checkManifestTrustedClosures repoDir vEnv manifest isVMod true true hasProofsTreeW
          let vMRep ← auditManifestAndWiring vEnv manifest (some verifiedPkg)
          for hErr in vMRep.hardErrors do
            IO.println s!"PFW_M_HARD:{hErr}"
          for (k, v) in vMRep.modelPresenceObs.toList do
            IO.println s!"PFW_M_MODEL:{k}\t{v}"
          for (k, v) in vMRep.middleHookObs.toList do
            IO.println s!"PFW_M_HOOK:{k}\t{v}"
          for (k, v) in vMRep.obeysSynthObs.toList do
            IO.println s!"PFW_M_SYNTH:{k}\t{v}"
          IO.println s!"PFW_M_STATS:{vMRep.checkedSynthPkgs}"
          pure (cErrs, #[])
      for m in rep2.specMods do
        IO.println s!"PFW_SPEC:{m}"
      for m in rep2.mutantModsWithAllPass do
        IO.println s!"PFW_MUT:{m}"
      for m in rep2.allMutMods do
        IO.println s!"PFW_MUT_ALL:{m}"
      for err in rep2.errors ++ vAeneasErrs ++ vClosureErrs ++ vManifestParseErrs do
        IO.println s!"PFW_ERR:{err}"
      for ln in encodeDagReportWireLines vDagRep do
        IO.println ln
      IO.println s!"PFW_STATS:{rep2.specModCount}:{rep2.promises.size}:{rep2.assumesCount}"
      return 0
    | _ =>
      IO.eprintln "USAGE_ERROR: --internal-verified-worker <verifiedMod> <libDir> <repoDir>"
      return 1

  let runSelfTest := args.head? == some "--with-self-test"
  let args' := if runSelfTest then args.drop 1 else args
  if args'.length > 2 then
    IO.eprintln s!"USAGE_ERROR: expected at most 2 arguments ([libDir] [repoDir]), got {args'.length}"
    return 1
  let mut libDir : System.FilePath := ".lake/build/lib/lean"
  let mut repoDir : System.FilePath := "."
  match args' with
  | [] => pure ()
  | [arg1] =>
    let p1 : System.FilePath := arg1
    if !(← (p1 / "LeanSwe.olean").pathExists) &&
        (← (p1 / ".lake" / "build" / "lib" / "lean" / "LeanSwe.olean").pathExists) then
      repoDir := p1
      libDir := p1 / ".lake" / "build" / "lib" / "lean"
    else
      libDir := p1
      let absLib? ← try some <$> IO.FS.realPath libDir catch _ => pure none
      let some absLib := absLib?
        | do
            IO.eprintln s!"MISSING_OLEAN: LeanSwe ({libDir / "LeanSwe.olean"})"
            return 1
      let comps := absLib.components
      if comps.length >= 5 && comps.drop (comps.length - 4) == [".lake", "build", "lib", "lean"] then
        repoDir := System.mkFilePath (comps.take (comps.length - 4))
      else
        IO.eprintln s!"MISSING_SOURCE_DIR: libDir {libDir} must reside at <repoDir>/.lake/build/lib/lean"
        return 1
  | [arg1, arg2] =>
    libDir := arg1
    repoDir := arg2
    let absLib? ← try some <$> IO.FS.realPath libDir catch _ => pure none
    let absExp? ← try some <$> IO.FS.realPath (repoDir / ".lake" / "build" / "lib" / "lean") catch _ => pure none
    match absLib?, absExp? with
    | some absLib, some absExp =>
      if absLib != absExp then
        IO.eprintln s!"SPLIT_BRAIN_REPO_DIR: libDir {libDir} ({absLib}) does not match {repoDir}/.lake/build/lib/lean ({absExp})"
        return 1
    | _, _ =>
      IO.eprintln s!"SPLIT_BRAIN_REPO_DIR: could not resolve {libDir} against {repoDir}/.lake/build/lib/lean"
      return 1
  | _ => unreachable!
  unless ← (libDir / "LeanSwe.olean").pathExists do
    IO.eprintln s!"MISSING_OLEAN: LeanSwe ({libDir / "LeanSwe.olean"})"
    return 1
  let leanSweDir := repoDir / "LeanSwe"
  let coreDir := repoDir / "Core"
  unless (← leanSweDir.isDir) && (← coreDir.isDir) do
    IO.eprintln s!"MISSING_SOURCE_DIR: {leanSweDir} or {coreDir}"
    return 1
  let (hasProofsTree, proofsLibDir, libDirs) ← resolveRepoLibDirs libDir repoDir
  let proofsLeanSweDir := repoDir / "proofs" / "LeanSweProofs"
  if hasProofsTree then
    unless ← (proofsLibDir / "LeanSweProofs.olean").pathExists do
      IO.eprintln s!"MISSING_OLEAN: LeanSweProofs ({proofsLibDir / "LeanSweProofs.olean"})"
      return 1
  initSearchPath (← findSysroot) libDirs

  let mut verifiedRoots : Array Name := #[]
  let leanSweDirs : Array (System.FilePath × Name) :=
    if hasProofsTree then #[(leanSweDir, `LeanSwe), (proofsLeanSweDir, `LeanSweProofs)] else #[(leanSweDir, `LeanSwe)]
  for (lsDir, rootMod) in leanSweDirs do
    for entry in (← System.FilePath.walkDir lsDir) do
      if !(← entry.isDir) && entry.fileName == some "Verified.lean" then
        let vm := moduleNameUnderRoot lsDir entry rootMod
        if !verifiedRoots.contains vm then
          verifiedRoots := verifiedRoots.push vm
  verifiedRoots := verifiedRoots.qsort fun a b => a.toString < b.toString
  for vm in verifiedRoots do
    let vmOlean ← resolveModuleOleanPath libDirs vm
    unless ← vmOlean.pathExists do
      IO.eprintln s!"MISSING_OLEAN: {vm} ({vmOlean})"
      return 1
  let isAnyVerifiedOnlyMod (m : Name) : Bool :=
    verifiedRoots.any (isVerifiedOnlyMod · m)

  let leanExe := (← findSysroot) / "bin" / "lean"
  let mut pfModNames : Std.HashSet String := {}
  let mut eErrs2 : Array String := #[]
  let mut sMods2 : Array String := #[]
  let mut mutOk2 : Std.HashSet String := {}
  let mut allMut2 : Array String := #[]
  let mut sCnt2 : Nat := 0
  let mut prom2Count : Nat := 0
  let mut wAss2 : Nat := 0
  let mut pfMHard : Array String := #[]
  let mut pfMModel : Array (String × String) := #[]
  let mut pfMHook : Array (String × String) := #[]
  let mut pfMSynth : Array (String × String) := #[]
  let mut pfMSynthCnt : Nat := 0
  let mut pfDagRep : DagAuditReport := {}
  for vm in verifiedRoots do
    let workerOut ← IO.Process.output {
      cmd := leanExe.toString
      args := #["--run", (repoDir / "scripts" / "CheckPromises.lean").toString, "--internal-verified-worker", vm.toString, libDir.toString, repoDir.toString]
    }
    if workerOut.exitCode != 0 then
      IO.eprintln s!"VERIFIED_WORKER_FAILED: {vm} exit={workerOut.exitCode} stderr={workerOut.stderr.trimAscii.toString}"
      return 1
    let workerLines := (workerOut.stdout.splitOn "\n").toArray
    pfDagRep := mergeDagReports pfDagRep (decodeDagReportWireLines workerLines)
    for ln in workerLines do
      if ln.startsWith "PFW_MOD:" then pfModNames := pfModNames.insert (ln.drop 8).toString
      else if ln.startsWith "PFW_SPEC:" then sMods2 := sMods2.push (ln.drop 9).toString
      else if ln.startsWith "PFW_MUT_ALL:" then allMut2 := allMut2.push (ln.drop 12).toString
      else if ln.startsWith "PFW_MUT:" then mutOk2 := mutOk2.insert (ln.drop 8).toString
      else if ln.startsWith "PFW_ERR:" then eErrs2 := eErrs2.push (ln.drop 8).toString
      else if ln.startsWith "PFW_M_HARD:" then pfMHard := pfMHard.push (ln.drop 11).toString
      else if ln.startsWith "PFW_M_MODEL:" then
        match (ln.drop 12).toString.splitOn "\t" with
        | k :: rest => pfMModel := pfMModel.push (k, String.intercalate "\t" rest)
        | [] => pure ()
      else if ln.startsWith "PFW_M_HOOK:" then
        match (ln.drop 11).toString.splitOn "\t" with
        | k :: rest => pfMHook := pfMHook.push (k, String.intercalate "\t" rest)
        | [] => pure ()
      else if ln.startsWith "PFW_M_SYNTH:" then
        match (ln.drop 12).toString.splitOn "\t" with
        | k :: rest => pfMSynth := pfMSynth.push (k, String.intercalate "\t" rest)
        | [] => pure ()
      else if ln.startsWith "PFW_M_STATS:" then
        pfMSynthCnt := pfMSynthCnt + (ln.drop 12).toString.toNat!
      else if ln.startsWith "PFW_STATS:" then
        match (ln.drop 10).toString.splitOn ":" with
        | [a, b, c] =>
          sCnt2 := sCnt2 + a.toNat!
          prom2Count := prom2Count + b.toNat!
          wAss2 := wAss2 + c.toNat!
        | _ => pure ()

  enableInitializersExecution
  let rootImports :=
    if hasProofsTree then #[{ module := `LeanSwe }, { module := `LeanSweProofs }]
    else #[{ module := `LeanSwe }]
  let env ← importModules rootImports {} (loadExts := true)
  let manifestRes ← loadPackageManifest repoDir
  let mut visited : Std.HashSet Name := {}
  let mut pubClosureCount := 0
  let mut pubClosureErrs := 0
  let mut errors : Array String := #[]
  for h : i in [0 : env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]
    let ms := modName.toString
    if ms == "Aeneas" || ms.startsWith "Aeneas." || modName.components.contains `Aeneas ||
        ms == "Mathlib" || ms.startsWith "Mathlib." || isAnyVerifiedOnlyMod modName then
      errors := errors.push s!"PUBLIC_CLOSURE_VIOLATION: LeanSwe transitively imports {modName}"
      pubClosureErrs := pubClosureErrs + 1
    if modName == `LeanSweProofs then
      if let some data := env.header.moduleData[i]? then
        for imp in data.imports do
          if !isAllowedProjectDirectImport false modName imp.module then
            errors := errors.push s!"FORBIDDEN_IMPORT: {modName} imports {imp.module}"
        for c in data.constants do
          if let .axiomInfo _ := c then
            if !allowedAxioms.contains c.name then
              errors := errors.push s!"CUSTOM_AXIOM_FORBIDDEN: {c.name} in {modName}"
          if (Lean.getExportNameFor? env c.name).isSome then
            errors := errors.push s!"FORBIDDEN_EXPORT: {c.name} in {modName}"
          if (Lean.regularInitAttr.getParam? env c.name).isSome then
            errors := errors.push s!"FORBIDDEN_INIT: {c.name} in {modName}"
          if (Lean.builtinInitAttr.getParam? env c.name).isSome then
            errors := errors.push s!"FORBIDDEN_BUILTIN_INIT: {c.name} in {modName}"
        for scEntry in Lean.Compiler.CSimp.ext.ext.getModuleEntries env i do
          let entry := match scEntry with | .global e => e | .scoped _ e => e
          errors := errors.push s!"FORBIDDEN_CSIMP: {entry.fromDeclName} -> {entry.toDeclName} (thm={entry.thmName}, mod={modName})"
    if isProjectModule modName then
      visited := visited.insert modName
      pubClosureCount := pubClosureCount + 1
  if hasProofsTree then
    let knownPkgsL1 := discoverDagPackages env.header.moduleNames
    let l1Reach := reachableModIndices env `LeanSwe
    for idx in l1Reach do
      if let some m := env.header.moduleNames[idx]? then
        if m.getRoot == `LeanSweProofs || m.components.contains `Aeneas then
          errors := errors.push s!"LAYER1_CLOSURE_VIOLATION: LeanSwe transitively imports {m}"
          pubClosureErrs := pubClosureErrs + 1
        else if m.getRoot == `LeanSwe && m != `LeanSwe then
          let r := dagRoleOf knownPkgsL1 m
          if r == .model || r == .proofs || r == .properties ||
              r == .specTests || r == .specMutants then
            errors := errors.push s!"LAYER1_CLOSURE_VIOLATION: LeanSwe transitively imports Layer 2 module {m} ({r.label})"
            pubClosureErrs := pubClosureErrs + 1
  IO.println s!"PUBLIC_CLOSURE: modules={pubClosureCount} verified_roots={verifiedRoots.size} errors={pubClosureErrs}"

  let mut extraProjectMods : Array Name := #[]
  let mut runtimeTestMods : Array Name := #[]
  let mut seenSourceMods : Std.HashMap Name System.FilePath := {}
  let pushDiscovered (m : Name) (arr : Array Name) : Array Name :=
    if arr.contains m then arr else arr.push m
  for (lsDir, rootMod) in leanSweDirs do
    for entry in (← System.FilePath.walkDir lsDir) do
      if !(← entry.isDir) && entry.extension == some "lean" then
        let modName := moduleNameUnderRoot lsDir entry rootMod
        let normMod := normalizeLeanSweMod modName
        if let some prev := seenSourceMods.get? normMod then
          errors := errors.push s!"DUPLICATE_MODULE_SOURCE: {normMod} exists in both {prev} and {entry}"
        else
          seenSourceMods := seenSourceMods.insert normMod entry
        extraProjectMods := pushDiscovered modName extraProjectMods
        if nameLastStr modName == "RuntimeTests" then
          runtimeTestMods := pushDiscovered modName runtimeTestMods
        if !visited.contains modName && !pfModNames.contains modName.toString then
          if entry.fileName == some "SpecTests.lean" then
            errors := errors.push s!"UNIMPORTED_SPECTESTS: {entry} (module {modName} is not imported by LeanSwe)"
          else if isMutantModule modName then
            errors := errors.push s!"UNIMPORTED_SPECMUTANTS: {entry} (module {modName} is not imported by LeanSwe)"
          else
            errors := errors.push s!"UNIMPORTED_LEANSWE_MODULE: {entry} (module {modName} is not imported by LeanSwe)"
  for entry in (← System.FilePath.walkDir coreDir) do
    if !(← entry.isDir) && entry.extension == some "lean" then
      let modName := moduleNameUnderRoot coreDir entry `Core
      extraProjectMods := pushDiscovered modName extraProjectMods
      if !visited.contains modName then
        errors := errors.push s!"UNIMPORTED_CORE_MODULE: {entry} (module {modName} is not imported by LeanSwe)"

  let mut importableExtraMods : Array Name := #[]
  for m in extraProjectMods do
    if !visited.contains m && !pfModNames.contains m.toString then
      let oleanPath ← resolveModuleOleanPath libDirs m
      if ← oleanPath.pathExists then
        importableExtraMods := importableExtraMods.push m
      else
        errors := errors.push s!"MISSING_OLEAN_FOR_SOURCE: {m} ({oleanPath})"

  let rootUmbrellaPaths :=
    if hasProofsTree then #[(`LeanSwe, repoDir / "LeanSwe.lean"), (`LeanSweProofs, repoDir / "proofs" / "LeanSweProofs.lean")]
    else #[(`LeanSwe, repoDir / "LeanSwe.lean")]
  for (uMod, uPath) in rootUmbrellaPaths do
    match ← parseModuleCommands env uPath with
    | .error err => errors := errors.push s!"ROOT_PARSE_ERROR: {uMod} ({err})"
    | .ok cmds =>
      for stx in cmds do
        if hasSyntaxKind ``Lean.Parser.Command.initialize stx then
          errors := errors.push s!"FORBIDDEN_INIT_SYNTAX: {uPath} uses initialize"
          break
        if let some metaErr := checkForbiddenMetaOrAttr uPath stx then
          errors := errors.push metaErr
          break

  let (rtParseEnv, extraDagRep) ← if !importableExtraMods.isEmpty then do
    enableInitializersExecution
    let extraEnv ← importModules (importableExtraMods.map fun m => { module := m }) {} (loadExts := true)
    let extraKnownPkgs := discoverDagPackages extraEnv.header.moduleNames
    for h : i in [0 : extraEnv.header.moduleNames.size] do
      let m := extraEnv.header.moduleNames[i]
      if !isProjectModule m || visited.contains m then continue
      let some data := extraEnv.header.moduleData[i]? | continue
      for imp in data.imports do
        if !isAllowedProjectDirectImport false m imp.module then
          errors := errors.push s!"FORBIDDEN_IMPORT: {m} imports {imp.module}"
      for c in data.constants do
        if let .axiomInfo _ := c then
          if !allowedAxioms.contains c.name then
            errors := errors.push s!"CUSTOM_AXIOM_FORBIDDEN: {c.name} in {m}"
        if (Lean.getExportNameFor? extraEnv c.name).isSome then
          errors := errors.push s!"FORBIDDEN_EXPORT: {c.name} in {m}"
        if let some initFn := Lean.regularInitAttr.getParam? extraEnv c.name then
          let ifaceInitOk := manifestRes.toOption.map (fun man => isAllowedInterfaceInitFn extraEnv extraKnownPkgs man m c.name initFn) |>.getD false
          if !isAllowedCoreInitFn extraEnv m c.name initFn && !ifaceInitOk then
            errors := errors.push s!"FORBIDDEN_INIT: {c.name} in {m}"
        if (Lean.builtinInitAttr.getParam? extraEnv c.name).isSome then
          errors := errors.push s!"FORBIDDEN_BUILTIN_INIT: {c.name} in {m}"
      for scEntry in Lean.Compiler.CSimp.ext.ext.getModuleEntries extraEnv i do
        let entry := match scEntry with | .global e => e | .scoped _ e => e
        errors := errors.push s!"FORBIDDEN_CSIMP: {entry.fromDeclName} -> {entry.toDeclName} in {m}"
    for extraMod in importableExtraMods do
      let extraPath ← resolveModuleFilePath repoDir extraMod
      match ← parseModuleCommands extraEnv extraPath with
      | .error err => errors := errors.push s!"EXTRA_MOD_PARSE_ERROR: {extraMod} ({err})"
      | .ok cmds =>
        for stx in cmds do
          if hasSyntaxKind ``Lean.Parser.Command.initialize stx then
            errors := errors.push s!"FORBIDDEN_INIT_SYNTAX: {extraPath} uses initialize"
            break
          if let some metaErr := checkForbiddenMetaOrAttr extraPath stx then
            errors := errors.push metaErr
            break
    let exDag := auditImportDagEnv extraEnv
      (fun m => !visited.contains m && !isAnyVerifiedOnlyMod m) {} {} true (manifestRes.toOption.map manifestDirectDeps) hasProofsTree
    pure (extraEnv, exDag)
  else
    pure (env, {})

  for rtMod in runtimeTestMods do
    let rtPath ← resolveModuleFilePath repoDir rtMod
    match ← parseModuleCommands rtParseEnv rtPath with
    | .error err => errors := errors.push s!"RUNTIMETESTS_PARSE_ERROR: {rtMod} ({err})"
    | .ok cmds =>
      for stx in cmds do
        if hasAttrNameInStx #["export"] stx then
          errors := errors.push s!"FORBIDDEN_EXPORT_IN_RUNTIMETESTS: {rtPath} uses @[export]"
          break
        if hasAttrNameInStx #["implemented_by", "csimp"] stx then
          errors := errors.push s!"FORBIDDEN_ATTR_IN_RUNTIMETESTS: {rtPath} uses @[implemented_by] or @[csimp]"
          break
        if hasSyntaxKind ``Lean.Parser.Command.initialize stx then
          errors := errors.push s!"FORBIDDEN_INIT_IN_RUNTIMETESTS: {rtPath} uses initialize"
          break
        if closureForbiddenMetaSyntaxKinds.any (hasSyntaxKind · stx) then
          errors := errors.push s!"FORBIDDEN_SYNTAX_IN_RUNTIMETESTS: {rtPath} uses forbidden meta/eval command"
          break

  let mut auxFiles : Array (String × System.FilePath) := #[]
  let fuzzDir := repoDir / "harness" / "Fuzz"
  if ← fuzzDir.pathExists then
    auxFiles := auxFiles ++ (← collectLeanRelFiles fuzzDir "harness/Fuzz")
  let mutDir := repoDir / "harness" / "ModelMutants"
  if ← mutDir.pathExists then
    auxFiles := auxFiles ++ (← collectLeanRelFiles mutDir "harness/ModelMutants")
  let unitDir := repoDir / "harness" / "UnitTests"
  if ← unitDir.pathExists then
    auxFiles := auxFiles ++ (← collectLeanRelFiles unitDir "harness/UnitTests")
  let unitRoot := repoDir / "harness" / "UnitTests.lean"
  if ← unitRoot.pathExists then
    auxFiles := auxFiles.push ("harness/UnitTests.lean", unitRoot)
  for (relPath, filePath) in auxFiles do
    match ← parseModuleCommands rtParseEnv filePath (allowMacroRecovery := true) with
    | .error _ => pure ()
    | .ok cmds =>
      if cmds.any (hasAttrNameInStx #["export"]) then
        errors := errors.push s!"FORBIDDEN_EXPORT_ATTR: {relPath} uses @[export]"
  if !importableExtraMods.isEmpty then
    rtParseEnv.freeRegions

  let rep1 ← auditPromisesEnv libDirs repoDir env manifestRes.toOption (fun m => !isAnyVerifiedOnlyMod m)
  let eErrs1 := rep1.errors
  let sCnt1 := rep1.specModCount
  let sMods1 := rep1.specMods
  let mutOk1 := rep1.mutantModsWithAllPass
  let prom1 := rep1.promises
  let ap1 := rep1.allPass
  let cr1 := rep1.canReach
  let wAss1 := rep1.assumesCount

  let mainDagRep := auditImportDagEnv env (fun m => !isAnyVerifiedOnlyMod m) ap1 cr1 false (manifestRes.toOption.map manifestDirectDeps) hasProofsTree
  let combinedDagRep := mergeDagReports (mergeDagReports mainDagRep pfDagRep) extraDagRep
  let dagErrs := formatDagAuditErrors combinedDagRep
  let totalSigHits := combinedDagRep.sigProofCounts.fold (init := 0) fun acc _ (cnt, _) => acc + cnt
  IO.println s!"IMPORT_DAG_CHECK: modules={combinedDagRep.checkedModules} edges_obs={combinedDagRep.violations.size} sig_keys_obs={combinedDagRep.sigProofCounts.size} sig_hits_obs={totalSigHits} errors={dagErrs.size}"

  let (closureErrs, manifestErrs) ← match manifestRes with
    | .error err =>
      IO.println s!"MANIFEST_WIRING_CHECK: status=parse_error errors=1"
      pure (#[], #[err])
    | .ok manifest =>
      let (cErrs, cMods) ← checkManifestTrustedClosures repoDir env manifest (fun m => !isAnyVerifiedOnlyMod m) (strictSplitRoot := hasProofsTree)
      IO.println s!"TRUSTED_CLOSURE: modules={cMods} packages={manifest.packages.size} errors={cErrs.size}"
      let rawManifestRep ← auditManifestAndWiring env manifest
      let mut mergedModelObs := rawManifestRep.modelPresenceObs
      let mut mergedHookObs := rawManifestRep.middleHookObs
      let mut mergedSynthObs := rawManifestRep.obeysSynthObs
      let mut baseSynthCnt := rawManifestRep.checkedSynthPkgs
      for vm in verifiedRoots do
        let vPkg := (normalizeLeanSweMod vm).getPrefix
        mergedModelObs := mergedModelObs.erase s!"MISSING_OBEYS_MODEL|{vPkg}"
        mergedHookObs := mergedHookObs.erase s!"MIDDLE_HOOK|{vPkg}"
        mergedSynthObs := mergedSynthObs.erase s!"OBEYS_SYNTH|{vPkg}"
        if (manifest.packages.get? vPkg |>.map (·.kind == "property") |>.getD false) && baseSynthCnt > 0 then
          baseSynthCnt := baseSynthCnt - 1
      for (k, v) in pfMModel do
        mergedModelObs := recordManifestObs mergedModelObs k v
      for (k, v) in pfMHook do
        mergedHookObs := recordManifestObs mergedHookObs k v
      for (k, v) in pfMSynth do
        mergedSynthObs := recordManifestObs mergedSynthObs k v
      let manifestRep : ManifestAuditReport :=
        { rawManifestRep with
          hardErrors := rawManifestRep.hardErrors ++ pfMHard
          modelPresenceObs := mergedModelObs
          middleHookObs := mergedHookObs
          obeysSynthObs := mergedSynthObs
          checkedSynthPkgs := baseSynthCnt + pfMSynthCnt }
      let mErrs := formatManifestAuditErrors manifestRep
      IO.println s!"MANIFEST_WIRING_CHECK: model_pkgs={manifestRep.checkedModelPkgs} wired_pkgs={manifestRep.checkedWiredPkgs} synth_pkgs={manifestRep.checkedSynthPkgs} model_obs={manifestRep.modelPresenceObs.size} hook_obs={manifestRep.middleHookObs.size} synth_obs={manifestRep.obeysSynthObs.size} hard_errs={manifestRep.hardErrors.size} errors={mErrs.size}"
      pure (cErrs, mErrs)

  let specModCount := sCnt1 + sCnt2
  let specModStrs := (sMods1.map (·.toString)) ++ sMods2
  let mutOkAll : Std.HashSet String := mutOk1.fold (fun acc m => acc.insert m.toString) mutOk2
  let allMutStrs := (rep1.allMutMods.map (·.toString)) ++ allMut2
  errors := errors ++ checkSpecMutantsParity specModStrs mutOkAll allMutStrs

  let promCount := prom1.size + prom2Count
  let withAssumeCount := wAss1 + wAss2
  errors := errors ++ eErrs1 ++ eErrs2 ++ closureErrs ++ dagErrs ++ manifestErrs
  if runSelfTest then
    let selfTestOut ← IO.Process.output {
      cmd := leanExe.toString
      args := #["-DwarningAsError=true", "--run", (repoDir / "scripts" / "CheckPromisesTest.lean").toString]
      cwd := some repoDir
    }
    if !selfTestOut.stdout.isEmpty then
      IO.print selfTestOut.stdout
    if selfTestOut.exitCode != 0 then
      errors := errors.push s!"CHECK_PROMISES_SELF_TEST_FAILED: exit={selfTestOut.exitCode} stderr={selfTestOut.stderr.trimAscii.toString}"
  IO.println s!"PROMISE_CHECK: spec_modules={specModCount} promises={promCount} with_assume={withAssumeCount} errors={errors.size}"
  if errors.isEmpty then
    return 0
  else
    for err in errors do
      IO.eprintln err
    return 1
