import Lean

open Lean
open Std (HashMap HashSet)

inductive Role where
  | types | model | impl | iface | proofs | properties | umbrella | other
  deriving BEq, Inhabited

inductive SourceScope where
  | layer1 | proofs | harness
  deriving BEq

structure PkgEntry where
  deps : Array Name := #[]
  extBoundary : Bool := false
  fuzzSuite? : Option String := none
  deriving Inhabited

structure ModInfo where
  idx : Nat
  name : Name
  data : ModuleData
  consts : HashMap Name ConstantInfo

structure LoadedProject where
  env : Environment
  builtin : SearchPath
  projPath : SearchPath
  rootLib : System.FilePath
  proofsLib : System.FilePath
  projMods : Array ModInfo

abbrev ErrM := StateM (Array String)

def emit (msg : String) : ErrM Unit := modify (·.push msg)
def emitIf (cond : Bool) (msg : String) : ErrM Unit := if cond then emit msg else pure ()
def runErrM (m : ErrM α) : α × Array String := m.run #[]

def reservedRoles := #["Types", "Interface", "Impl", "Model", "Proofs", "Properties", "Internal"]
def isProjectMod (m : Name) : Bool := m.getRoot == `LeanSwe || m.getRoot == `LeanSweProofs
def isRootUmbrella (m : Name) : Bool := m == `LeanSwe || m == `LeanSweProofs
def isSharedWorldMod (m : Name) : Bool := m.components.take 2 == [`LeanSweProofs, `World]
def isProjectDecl (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).any fun i => (env.header.moduleNames[i]?).any isProjectMod
def isNsPkg (ns p : Name) : Bool :=
  match p.components with | `LeanSwe :: k :: _ :: _ => k == ns | _ => false
def isAsciiIdentChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_'
def isValidExternSym (pfx sym : String) : Bool :=
  sym.startsWith pfx && sym.length > pfx.length && sym.all isAsciiIdentChar
def isValidSuiteKey (s : String) : Bool :=
  match s.toList with
  | c :: r => isAsciiIdentChar c && c != '_' && r.all fun ch => isAsciiIdentChar ch || ch == '-' || ch == '.'
  | [] => false
def sortStr (f : α → String) (xs : Array α) : Array α := xs.qsort (f · < f ·)

def requireFile (p : System.FilePath) : IO Unit := do
  unless (← p.pathExists) && !(← p.isDir) do throw (IO.userError s!"MISSING_REQUIRED_FILE: {p}")

def checkOleanResolution (projPath : SearchPath) (m : Name) (expected : System.FilePath) : IO (Option String) := do
  if !(← expected.pathExists) || (← expected.isDir) then
    return some s!"MISSING_REQUIRED_FILE: {expected}"
  let some resolved ← projPath.findModuleWithExt "olean" m
    | return some s!"SHADOWED_OLEAN: {m} (unresolved != {expected})"
  if (← IO.FS.realPath resolved) != (← IO.FS.realPath expected) then
    return some s!"SHADOWED_OLEAN: {m} ({resolved} != {expected})"
  return none

def walkLeanFiles (dir : System.FilePath) : IO (System.FilePath × Array System.FilePath) := do
  unless ← dir.isDir do throw (IO.userError s!"MISSING_SOURCE_DIR: {dir}")
  let real ← IO.FS.realPath dir
  let mut files : Array System.FilePath := #[]
  for e in sortStr toString (← System.FilePath.walkDir real) do
    if e.extension == some "lean" && !(← e.isDir) then files := files.push e
  return (real, files)

def modExtEntries [Inhabited σ] (ext : PersistentEnvExtension α β σ) (env : Environment) (i : Nat) : Array α :=
  ext.getModuleEntries env i ++ ext.getModuleIREntries env i

def dedupBy [BEq K] [Hashable K] (key : α → K) (xs : Array α) : Array α :=
  (xs.foldl (init := (({} : HashSet K), #[])) fun (seen, out) x =>
    let k := key x
    if seen.contains k then (seen, out) else (seen.insert k, out.push x)).2

def dfsReach [BEq K] [Hashable K] (fuel : Nat) (safeCache : HashSet K)
    (step : K → Except E (Array K)) (roots : Array K) (fuelErr : E) : Option E × HashSet K :=
  let pushNew (st : Array K × HashSet K) (n : K) : Array K × HashSet K :=
    if safeCache.contains n || st.2.contains n then st else (st.1.push n, st.2.insert n)
  let rec go : Nat → Array K → HashSet K → HashSet K → Option E × HashSet K
    | 0, w, _, vis => if w.isEmpty then (none, vis.fold (·.insert ·) safeCache) else (some fuelErr, safeCache)
    | f + 1, w, queued, vis =>
      if h : w.size = 0 then (none, vis.fold (·.insert ·) safeCache)
      else
        let cur := w[w.size - 1]
        let w := w.pop
        match step cur with
        | .error e => (some e, safeCache)
        | .ok nexts =>
          let vis := vis.insert cur
          let (w, queued) := nexts.foldl pushNew (w, queued)
          go f w queued vis
  let (w0, q0) := roots.foldl pushNew (#[], {})
  go fuel w0 q0 {}

def reachSet [BEq K] [Hashable K] (fuel : Nat) (next : K → Array K) (roots : Array K) : Option (HashSet K) :=
  match dfsReach fuel {} (fun k => (.ok (next k) : Except Unit (Array K))) roots () with
  | (none, s) => some s
  | (some (), _) => none

def instZero (ci : ConstantInfo) (e : Expr) : Expr :=
  e.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero)

def constRefs (ci : ConstantInfo) : Array Name :=
  let val := match ci with
    | .defnInfo v => v.value.getUsedConstants
    | .thmInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | _ => #[]
  let extra := match ci with
    | .ctorInfo v => #[v.induct]
    | .recInfo v => v.all.toArray
    | .inductInfo v => (v.all ++ v.ctors).toArray
    | _ => #[]
  ci.type.getUsedConstants ++ val ++ extra

def whnfPeel (env : Environment) : Nat → LocalContext → Nat → Expr → Option (LocalContext × Expr)
  | 0, _, _, _ => none
  | f + 1, lctx, k, e =>
    match Kernel.whnf env lctx e with
    | .ok (.forallE n d b bi) =>
      let fv : FVarId := { name := .num `_aud k }
      whnfPeel env f (lctx.mkLocalDecl fv n d bi .default) (k + 1) (b.instantiate1 (.fvar fv))
    | .ok w => some (lctx, w)
    | .error _ => none

def pkgOf (pkgs : Array Name) (m : Name) : Option Name :=
  if !isProjectMod m || isRootUmbrella m || isSharedWorldMod m then none
  else
    let mc := (if m.getRoot == `LeanSweProofs then m.replacePrefix `LeanSweProofs `LeanSwe else m).components
    (pkgs.foldl (init := (none : Option (Nat × Name))) fun acc p =>
      let pc := p.components
      if pc.length ≤ mc.length && mc.take pc.length == pc && acc.all (pc.length > ·.1) then some (pc.length, p)
      else acc).map Prod.snd

def roleOf (pkgs : Array Name) (m : Name) : Role :=
  if isRootUmbrella m then .umbrella
  else match pkgOf pkgs m with
    | none => .other
    | some pkg => match m.components.drop pkg.components.length with
      | [] => .umbrella
      | rem =>
        if rem.contains `Proofs then .proofs
        else if rem.contains `Properties then .properties
        else if rem.contains `Model then .model
        else if m.getRoot == `LeanSwe then
          match rem.head! with | `Types => .types | `Interface => .iface | `Impl => .impl | _ => .other
        else .other

def checkObjKeys (tag ctx : String) (j : Json) (allowed : Array String) : Except String Unit := do
  let .obj o := j | throw s!"{tag}: {ctx} must be object"
  for (k, _) in o do
    if !allowed.contains k then throw s!"{tag}: {ctx} unknown key '{k}'"

def parseManifest (raw : String) : Except String (HashMap Name PkgEntry) := do
  let tag := "MALFORMED_MANIFEST"
  let validPkg (s : String) :=
    let segs := s.splitOn "."
    segs.length ≥ 2 && segs.head? == some "LeanSwe" && segs.all fun seg =>
      !reservedRoles.contains seg && match seg.toList with
        | c :: r => isAsciiIdentChar c && !('0' ≤ c && c ≤ '9') && r.all isAsciiIdentChar
        | [] => false
  let j ← Json.parse raw |>.mapError (s!"{tag}: {·}")
  checkObjKeys tag "root" j #["version", "packages"]
  let .ok (.num n) := j.getObjVal? "version" | throw s!"{tag}: missing integer 'version'"
  if n.mantissa != 1 || n.exponent != 0 then throw s!"{tag}: 'version' must be integer 1"
  let .ok (.obj kvs) := j.getObjVal? "packages" | throw s!"{tag}: missing 'packages' object"
  kvs.foldlM (init := {}) fun out k v => do
    if !validPkg k then throw s!"{tag}: invalid package name '{k}'"
    checkObjKeys tag s!"'{k}'" v #["deps", "external_boundary", "fuzz_suite"]
    let .ok eb := v.getObjValAs? Bool "external_boundary" | throw s!"{tag}: '{k}' missing bool 'external_boundary'"
    let .ok (.arr da) := v.getObjVal? "deps" | throw s!"{tag}: '{k}' missing array 'deps'"
    let deps ← da.mapM fun d => do
      let .ok ds := d.getStr? | throw s!"{tag}: '{k}' non-string dep"
      if !validPkg ds then throw s!"{tag}: '{k}' invalid dep '{ds}'"
      pure ds.toName
    let fuzzSuite? ← match v.getObjVal? "fuzz_suite" with
      | .error _ => pure none
      | .ok fv =>
        let .ok fs := fv.getStr? | throw s!"{tag}: '{k}' non-string 'fuzz_suite'"
        if !isValidSuiteKey fs then throw s!"{tag}: '{k}' invalid 'fuzz_suite' '{fs}'"
        pure (some fs)
    return out.insert k.toName { deps, extBoundary := eb, fuzzSuite? }

def parseSuites (raw : String) : Except String (HashSet String) := do
  let tag := "MALFORMED_SUITES_JSON"
  let j ← Json.parse raw |>.mapError (s!"{tag}: {·}")
  checkObjKeys tag "root" j #["suites"]
  let .ok (.obj kvs) := j.getObjVal? "suites" | throw s!"{tag}: missing 'suites' object"
  kvs.foldlM (init := {}) fun out k v => do
    if !isValidSuiteKey k then throw s!"{tag}: invalid suite name '{k}'"
    let .obj _ := v | throw s!"{tag}: suite '{k}' must be object"
    pure (out.insert k)

def hasCycleFrom (manifest : HashMap Name PkgEntry) :
    Nat → Name → HashMap Name UInt8 → Bool × HashMap Name UInt8
  | 0, _, colors => (true, colors)
  | f + 1, node, colors =>
    match colors.getD node 0 with
    | 1 => (true, colors)
    | 2 => (false, colors)
    | _ =>
      let deps := (manifest.get? node).map (·.deps) |>.getD #[]
      let (cycled, next) := deps.foldl (init := (false, colors.insert node 1)) fun (hit, st) d =>
        if hit then (true, st) else hasCycleFrom manifest f d st
      (cycled, if cycled then next else next.insert node 2)

def checkManifest (env : Environment) (manifest : HashMap Name PkgEntry)
    (validSuites : HashSet String) (pkgs : Array Name) : Nat × Array String := runErrM do
  let rec splitRole (pkg : Name) : List Name → Option Name
    | .str _ s :: rest =>
      if s == "Types" || s == "Interface" || s == "Impl" then
        if rest.all fun | .str _ _ => true | _ => false then some pkg else none
      else if reservedRoles.contains s then none
      else splitRole (Name.mkStr pkg s) rest
    | _ => none
  let nonRoot := env.header.moduleNames.filter fun m => isProjectMod m && !isRootUmbrella m
  let knownPkgs := nonRoot.foldl (init := ({} : HashSet Name)) fun s m =>
    match m.components with
    | `LeanSwe :: ns :: .str _ h :: rest =>
      if (ns == `Pure || ns == `Io) && !reservedRoles.contains h then
        (splitRole (Name.mkStr (`LeanSwe ++ ns) h) rest).elim s s.insert
      else s
    | _ => s
  let projSet := HashSet.ofArray nonRoot
  let mut colors : HashMap Name UInt8 := {}
  let mut suiteOwners : HashMap String Name := {}
  let mut extSuites : HashSet String := {}
  for p in pkgs do
    let isPure := isNsPkg `Pure p
    let isIo := isNsPkg `Io p
    if p.components.take 2 == [`LeanSwe, `World] then emit s!"RESERVED_WORLD_PKG: {p}"
    else emitIf (!isPure && !isIo) s!"INVALID_BOUNDARY_NAMESPACE: {p}"
    emitIf (!knownPkgs.contains p) s!"ORPHAN_MANIFEST_PKG: {p}"
    let entry := manifest.getD p {}
    emitIf (isPure && entry.extBoundary) s!"INVALID_BOUNDARY_NAMESPACE: {p} (Pure forbids external_boundary=true)"
    emitIf (isIo && !entry.extBoundary) s!"INVALID_BOUNDARY_NAMESPACE: {p} (Io requires external_boundary=true)"
    let mut seen : HashSet Name := {}
    for d in entry.deps do
      if seen.contains d then emit s!"DUP_DEP: {p} -> {d}"
      else
        seen := seen.insert d
        if d == p then emit s!"SELF_DEP: {p}"
        else if !manifest.contains d then emit s!"UNKNOWN_DEP: {p} -> {d}"
        else emitIf (!entry.extBoundary && (manifest.getD d {}).extBoundary) s!"FORBIDDEN_PURE_TO_IO_DEP: {p} -> {d}"
    match entry.fuzzSuite? with
    | some s =>
      emitIf (!entry.extBoundary) s!"INVALID_PURE_FUZZ_SUITE: {p} -> '{s}'"
      emitIf (!validSuites.contains s) s!"UNKNOWN_FUZZ_SUITE: {p} -> '{s}'"
      match suiteOwners.get? s with
      | some prev => emit s!"DUPLICATE_FUZZ_SUITE: '{s}' in {prev} and {p}"
      | none => suiteOwners := suiteOwners.insert s p
      if entry.extBoundary then extSuites := extSuites.insert s
    | none => emitIf entry.extBoundary s!"MISSING_FUZZ_SUITE: {p}"
    if entry.extBoundary then
      let modelMod := Name.str (p.replacePrefix `LeanSwe `LeanSweProofs) "Model"
      emitIf (!projSet.contains modelMod) s!"MISSING_MODEL_MODULE: {p} expects {modelMod}"
    let (cycled, next) := hasCycleFrom manifest (manifest.size + 1) p colors
    colors := next
    emitIf cycled s!"DEP_CYCLE: {p}"
  for s in sortStr id validSuites.toArray do emitIf (!extSuites.contains s) s!"ORPHAN_FUZZ_SUITE: '{s}'"
  for kp in sortStr toString knownPkgs.toArray do emitIf (!manifest.contains kp) s!"MISSING_MANIFEST_PKG: {kp}"
  for m in sortStr toString nonRoot do
    emitIf (!isSharedWorldMod m && (pkgOf pkgs m).isNone) s!"UNDECLARED_MODULE_PKG: {m}"
  return nonRoot.size

def checkImportsAndDiscover (env : Environment) (projPath : SearchPath) (rootLib proofsLib : System.FilePath) :
    IO (Nat × Array (System.FilePath × SourceScope) × Array String) := do
  requireFile "LeanSwe.lean"
  requireFile "proofs/LeanSweProofs.lean"
  let mut adj : HashMap Name (Array Name) := {}
  for h : i in [0 : env.header.moduleNames.size] do
    if let some md := env.header.moduleData[i]? then
      adj := adj.insert env.header.moduleNames[i] (md.imports.map (·.module))
  let mut errs : Array String := #[]
  let mut sources : Array (System.FilePath × SourceScope) :=
    #[("LeanSwe.lean", .layer1), ("proofs/LeanSweProofs.lean", .proofs)]
  let mut walked : HashSet Name := {}
  let mut checked := 0
  for (dp, rootMod, libDir, scope) in #[
      (("LeanSwe" : System.FilePath), `LeanSwe, rootLib, SourceScope.layer1),
      ("proofs/LeanSweProofs", `LeanSweProofs, proofsLib, .proofs)] do
    let reach? := reachSet (adj.size * 16 + 1024) (fun m => adj.getD m #[]) #[rootMod]
    if reach?.isNone then errs := errs.push s!"IMPORTS_FUEL_EXHAUSTED: {rootMod}"
    let (real, files) ← walkLeanFiles dp
    for e in files do
      checked := checked + 1
      let m := ((e.withExtension "").components.drop real.components.length).foldl (init := rootMod) fun a s =>
        if s == "." || s.isEmpty then a else Name.str a s
      walked := walked.insert m
      sources := sources.push (e, scope)
      if let some reach := reach? then
        if !reach.contains m then errs := errs.push s!"UNIMPORTED_MODULE: {e} ({m})"
      let ol := (m.components.foldl (init := libDir) fun p s => p / s.toString).withExtension "olean"
      if let some err ← checkOleanResolution projPath m ol then errs := errs.push err
  for m in env.header.moduleNames do
    if isProjectMod m && !isRootUmbrella m && !walked.contains m then
      errs := errs.push s!"ORPHAN_OLEAN: {m}"
  if ← System.FilePath.pathExists "harness/Fuzz.lean" then
    errs := errs.push "FORBIDDEN_HARNESS_ROOT: harness/Fuzz.lean"
  let (_, fuzzFiles) ← walkLeanFiles "harness/Fuzz"
  for e in fuzzFiles do sources := sources.push (e, .harness)
  return (checked, sources, sortStr id errs)

def isAllowedAttr (scope : SourceScope) (stx : Syntax) : Bool :=
  stx.getNumArgs == 2 &&
    let ak := stx.getArg 0
    let body := stx.getArg 1
    ak.getKind == `Lean.Parser.Term.attrKind && ak.getNumArgs == 1 && (ak.getArg 0).isNone &&
      match body.getKind with
      | `Lean.Parser.Attr.simple =>
        body.getNumArgs == 2 && match body.getArg 0 with
          | .ident _ _ `inline _ => (body.getArg 1).getNumArgs == 0
          | _ => false
      | `Lean.Parser.Attr.extern =>
        scope != .proofs && body.getNumArgs == 2 && (body.getArg 1).getNumArgs == 1 &&
          let ent := (body.getArg 1).getArg 0
          let pfx := if scope == .harness then "leanswe_fuzz_" else "leanswe_"
          ent.getKind == `Lean.Parser.Attr.externEntry && ent.getNumArgs == 3 &&
            (ent.getArg 0).isNone && (ent.getArg 1).isNone && ((ent.getArg 2).isStrLit?.any (isValidExternSym pfx))
      | _ => false

def checkSourceFile (envStd : Environment) (path : System.FilePath) (scope : SourceScope) : IO (Array String) := do
  let cmd (s : String) : Name := .str `Lean.Parser.Command s
  let allowedCmds := HashSet.ofList <|
    ["declaration", "end", "eoi", "moduleDoc", "namespace", "open", "section"].map cmd
  let baseDecls := #["abbrev", "definition", "inductive", "instance", "structure"].map cmd
  let badToks := HashSet.ofList [
    "set_option", "unsafe", "sorry", "admit", "sorryAx", "native_decide", "bv_decide",
    "bv_decide?", "bv_check", "partial_fixpoint", "run_tac", "run_cmd", "run_meta", "run_elab", "by_elab"]
  let skipKinds := HashSet.ofList [
    strLitKind, charLitKind, interpolatedStrLitKind, cmd "docComment", cmd "moduleDoc"]
  let hasBadSeg (n : Name) := match n.eraseMacroScopes with | .str _ s => badToks.contains s | _ => false
  let okDecide (s : Syntax) :=
    s.getNumArgs == 2 && (s.getArg 1).getNumArgs == 1 &&
      let it := (s.getArg 1).getArg 0
      it.getNumArgs == 0 || (it.getNumArgs == 1 && match it.getArg 0 with
        | .node _ `Lean.Parser.Tactic.configItem
            #[.node _ `Lean.Parser.Tactic.posConfigItem #[.atom _ "+", .ident _ _ `kernel _]] => true
        | _ => false)
  let rec walkStx : Nat → Array Syntax → Array String → Array String
    | 0, st, es => if st.isEmpty then es else es.push s!"FORBIDDEN_SOURCE_SYNTAX: {path}: walk fuel exhausted"
    | f + 1, st, es =>
      if h : st.size = 0 then es
      else
        let s := st[st.size - 1]
        let st := st.pop
        if skipKinds.contains s.getKind then walkStx f st es
        else match s with
          | .atom _ v =>
            let bad := (v.startsWith "#" && v != "#" && v != "#[") || v == "meta" || badToks.contains v ||
              (scope != .harness && v == "partial") || (scope == .layer1 && v == "noncomputable")
            walkStx f st (if bad then es.push s!"FORBIDDEN_SOURCE_SYNTAX: {path}: '{v}'" else es)
          | .ident _ _ val _ =>
            walkStx f st (if hasBadSeg val then es.push s!"FORBIDDEN_SOURCE_SYNTAX: {path}: '{val}'" else es)
          | .node _ kind args =>
            if kind == `Lean.Parser.Term.attrInstance then
              walkStx f st (if isAllowedAttr scope s then es else es.push s!"FORBIDDEN_SOURCE_ATTR: {path}: {s.prettyPrint}")
            else
              let badK := kind == `Lean.byElab || kind == cmd "meta" || hasBadSeg kind
              let es := if badK then es.push s!"FORBIDDEN_SOURCE_SYNTAX: {path}: {kind}" else es
              let es := if kind == `Lean.Parser.Tactic.decide && !okDecide s then
                es.push s!"FORBIDDEN_SOURCE_SYNTAX: {path}: non-kernel decide" else es
              walkStx f (args.foldl Array.push st) es
          | .missing => walkStx f st es
  let src ← IO.FS.readFile path
  let ic := Parser.mkInputContext src path.toString
  let (hdr, ps0, ml0) ← Parser.parseHeader ic
  if ml0.hasErrors then return #[s!"SOURCE_PARSE_ERROR: {path}: header parse error"]
  let mut errs : Array String := #[]
  let hr := hdr.raw
  if hr.getKind != `Lean.Parser.Module.header || hr.getNumArgs != 3 ||
      !(hr.getArg 0).isNone || !(hr.getArg 1).isNone then
    errs := errs.push s!"FORBIDDEN_SOURCE_HEADER: {path}: disallowed module header"
  for imp in (hr.getArg 2).getArgs do
    match imp with
    | .node _ `Lean.Parser.Module.import #[a0, a1, .atom _ "import", a3, .ident _ _ m _, a5] =>
      let r := m.getRoot
      let okR := r == `Init || r == `Std || isProjectMod m || (scope == .harness && r == `Fuzz && m != `Fuzz)
      if !(a0.isNone && a1.isNone && a3.isNone && a5.isNone && okR) then
        errs := errs.push s!"FORBIDDEN_SOURCE_IMPORT: {path}: {m}"
    | _ => errs := errs.push s!"FORBIDDEN_SOURCE_IMPORT: {path}: non-canonical import"
  let allowedDecl (k : Name) :=
    baseDecls.contains k || (scope != .proofs && k == cmd "opaque") || (scope != .layer1 && k == cmd "theorem")
  let rec loop : Nat → Parser.ModuleParserState → MessageLog → Array String → Array String
    | 0, _, _, es => es.push s!"SOURCE_PARSE_ERROR: {path}: command loop fuel exhausted"
    | f + 1, ps, ml, es =>
      let (stx, ps', ml') := Parser.parseCommand ic { env := envStd, options := {} } ps ml
      let k := stx.getKind
      let es :=
        if !allowedCmds.contains k then es.push s!"FORBIDDEN_SOURCE_CMD: {path}: {k}"
        else if k == cmd "section" &&
            ((stx.getArg 0).getKind != cmd "sectionHeader" || !(stx.getArg 0).getArgs.all (·.getNumArgs == 0)) then
          es.push s!"FORBIDDEN_SOURCE_SECTION: {path}: non-empty section header"
        else if k == cmd "declaration" && !allowedDecl (stx.getArg 1).getKind then
          es.push s!"FORBIDDEN_SOURCE_DECL: {path}: {(stx.getArg 1).getKind}"
        else es
      let es := walkStx 200000 #[stx] es
      if ml'.hasErrors then es.push s!"SOURCE_PARSE_ERROR: {path}: command parse error"
      else if Parser.isTerminalCommand stx then es
      else if ps'.pos.byteIdx ≤ ps.pos.byteIdx then es.push s!"SOURCE_PARSE_ERROR: {path}: parser stalled"
      else loop f ps' ml' es
  return loop (src.utf8ByteSize + 1) ps0 ml0 errs

def isIoOrBaseIoRet (env : Environment) (ty : Expr) : Bool :=
  match whnfPeel env 1024 {} 0 ty with
  | none => false
  | some (lctx, ret) =>
    let world := Expr.const ``IO.RealWorld []
    match if lctx.decls.size > 0 then lctx.lastDecl else none with
    | none => false
    | some last =>
      Kernel.isDefEqGuarded env lctx last.type (.app (.const ``ST.Internal.Void []) world) &&
        let r := ret.consumeMData
        (r.isAppOfArity ``EST.Out 3 &&
          Kernel.isDefEqGuarded env lctx (r.getArg! 0) (.const ``IO.Error []) &&
          Kernel.isDefEqGuarded env lctx (r.getArg! 1) world) ||
        (r.isAppOfArity ``ST.Out 2 && Kernel.isDefEqGuarded env lctx (r.getArg! 0) world)

def collectExterns (env : Environment) (manifest : HashMap Name PkgEntry)
    (pkgs : Array Name) (projMods : Array ModInfo) : HashMap Name String × Array String :=
  Prod.map id (dedupBy id) <| runErrM do
  let pfxOf : Name → Option String
    | .str _ s => if s.isEmpty then none else some s!"leanswe_{s.toLower}_"
    | _ => none
  let mut pfxs : Array (Name × String) := #[]
  for pkg in pkgs do
    if (manifest.getD pkg {}).extBoundary then
      match pfxOf pkg with
      | some pfx => pfxs := pfxs.push (pkg, pfx)
      | none => emit s!"EXTERN_BAD_PREFIX: {pkg}"
  for h1 : i in [0 : pfxs.size] do
    for h2 : j in [i + 1 : pfxs.size] do
      let ((p1, x1), (p2, x2)) := (pfxs[i], pfxs[j])
      emitIf (x1.startsWith x2 || x2.startsWith x1) s!"OVERLAPPING_EXTERN_PREFIX: {p1} ('{x1}') and {p2} ('{x2}')"
  let mut valid : HashMap Name String := {}
  let mut poisoned : HashSet Name := {}
  for mi in projMods do
    for (name, ed) in sortStr (toString ·.1) (modExtEntries Lean.externAttr.ext env mi.idx) do
      let check : Except String String := do
        let bad {α} (r : String) : Except String α := throw s!"INVALID_EXTERN: {name} in {mi.name} ({r})"
        let some c := mi.consts.get? name | bad "not declared in module"
        if mi.name.getRoot != `LeanSwe then bad "not in LeanSwe"
        let some pkg := pkgOf pkgs mi.name | bad "undeclared package"
        if !isNsPkg `Io pkg || (manifest.get? pkg).map (·.extBoundary) != some true then
          bad s!"package {pkg} lacks external_boundary=true"
        if mi.name != Name.str pkg "Interface" then bad s!"must live in {Name.str pkg "Interface"}"
        if privatePrefix? c.name != some (Name.mkNum (privateHeader ++ mi.name) 0) then bad "must be module-private"
        if !(c matches .opaqueInfo _) then bad "must be opaque"
        let urec := Name.str c.name "_unsafe_rec"
        if mi.consts.contains urec || env.contains urec then bad "cannot be partial"
        let some pfx := pfxOf pkg | bad "invalid extern symbol"
        let [.standard `all sym] := ed.entries | bad "must have single standard all entry"
        if !sym.all isAsciiIdentChar then bad "invalid extern symbol"
        if !isValidExternSym pfx sym then
          throw s!"EXTERN_BAD_PREFIX: {name} in {mi.name} ('{sym}' must match '{pfx}<name>')"
        if !isIoOrBaseIoRet env c.type then bad "must return IO or BaseIO"
        return sym
      match check with
      | .error e =>
        poisoned := poisoned.insert name
        valid := valid.erase name
        emit e
      | .ok sym =>
        if !poisoned.contains name then
          match valid.get? name with
          | none => valid := valid.insert name sym
          | some prev =>
            if prev != sym then
              poisoned := poisoned.insert name
              valid := valid.erase name
              emit s!"CONFLICTING_EXTERN_ATTR: {name} in {mi.name} ('{prev}' vs '{sym}')"
  return valid

def isValidCtorIdxPair (env : Environment) (mi : ModInfo) (p : Name) : Bool :=
  let rec peelLams : Nat → Expr → Option Expr
    | 0, e => some e
    | k + 1, .lam _ _ b _ => peelLams k b
    | _, _ => none
  let bvars hi count := (Array.range count).map fun k => Expr.bvar (hi - k)
  let ctorName := Name.str p "ctorIdx"
  let implName := Name.str ctorName "_impl"
  let ok? : Option Unit := do
    guard (p != .anonymous && env.getModuleIdxFor? p == some mi.idx)
    let some (.inductInfo iv) := mi.consts.get? p | failure
    guard (!iv.isUnsafe && iv.numCtors != 1 && iv.ctors.length == iv.numCtors)
    let (_, .sort u) ← whnfPeel env 1024 {} 0 iv.type | failure
    guard (!u.isAlwaysZero && (u.isNeverZero || iv.numCtors == 0))
    let some (.defnInfo dv) := mi.consts.get? ctorName | failure
    let some (.defnInfo impl) := mi.consts.get? implName | failure
    guard ((declRangeExt.find? env ctorName).isNone && (declRangeExt.find? env implName).isNone &&
      dv.safety == .safe && impl.safety == .unsafe &&
      dv.levelParams == iv.levelParams && impl.levelParams == iv.levelParams && dv.type == impl.type)
    let (pN, iN) := (iv.numParams, iv.numIndices)
    let n := pN + iN + 1
    let us := iv.levelParams.map Level.param
    let .app (.app (.const tag [uTag]) ty) (.bvar 0) ← peelLams n impl.value | failure
    guard (tag == ``getObjTagNat && ty == mkAppN (.const iv.name us) (bvars (n - 1) (pN + iN)) &&
      uTag.normalize == u.normalize)
    let body ← peelLams n dv.value
    let args := body.getAppArgs
    guard (body.getAppFn == .const (Name.str iv.name "casesOn") (.succ .zero :: us) &&
      args.size == pN + iN + 2 + iv.numCtors && args.extract 0 pN == bvars (n - 1) pN &&
      (args[pN]?.bind (peelLams (iN + 1))) == some (.const ``Nat []) &&
      args.extract (pN + 1) (pN + 1 + iN) == bvars iN iN && args[pN + 1 + iN]? == some (.bvar 0))
    for (ctor, k) in iv.ctors.zipIdx do
      let some (.ctorInfo cv) := mi.consts.get? ctor | failure
      guard (cv.cidx == k && (args[pN + 2 + iN + k]?.bind (peelLams cv.numFields)) == some (.lit (.natVal k)))
  ok?.isSome

def checkReach (cache : HashSet Name) (step : Name → Except E (Array Name)) (roots : Array Name)
    (fuelErr : E) (fmt : E → String) : ErrM (HashSet Name) := do
  let (hit?, cache') := dfsReach 500000 cache step roots fuelErr
  if let some h := hit? then emit (fmt h)
  return cache'

def checkHonesty (env : Environment) (externs : HashMap Name String)
    (projMods : Array ModInfo) : Nat × Array String := runErrM do
  let allowedAx := HashSet.ofList [``propext, ``Classical.choice, ``Quot.sound]
  let axStep (n : Name) : Except Name (Array Name) :=
    if allowedAx.contains n then .ok #[]
    else match env.find? n with | some (.axiomInfo _) | none => .error n | some ci => .ok (constRefs ci)
  let unsafeStep (n : Name) : Except Name (Array Name) :=
    match env.find? n with | some ci => if ci.isUnsafe then .error n else .ok (constRefs ci) | none => .error n
  let partialStep (n : Name) : Except Name (Array Name) :=
    if n == ``Lean.Order.fix then .error n
    else match env.find? n with
      | none => .error n
      | some ci@(.opaqueInfo _) =>
        if isProjectDecl env n && !externs.contains n then .error n else .ok (constRefs ci)
      | some ci => .ok (constRefs ci)
  let pairLt (a b : Name × Name) : Bool :=
    if a.1 != b.1 then a.1.toString < b.1.toString else a.2.toString < b.2.toString
  let mut (safeAx, safeU, safeP) : HashSet Name × HashSet Name × HashSet Name := ({}, {}, {})
  let mut constN := 0
  for mi in projMods do
    let m := mi.name
    for t in sortStr toString <| dedupBy id <| (modExtEntries Compiler.CSimp.ext.ext env mi.idx).map fun
        | .global e | .scoped _ e => e.fromDeclName do
      emit s!"FORBIDDEN_CSIMP: {t} in {m}"
    for c in mi.data.constants do
      constN := constN + 1
      emitIf (isMarkedMeta env c.name) s!"FORBIDDEN_META: {c.name} in {m}"
      if c matches .axiomInfo _ then emit s!"CUSTOM_AXIOM: {c.name} in {m}"
      else safeAx ← checkReach safeAx axStep (constRefs c) c.name (s!"UNALLOWED_AXIOM: {c.name} in {m} uses {·}")
      let skip := match c.name with | .str (.str p "ctorIdx") "_impl" => isValidCtorIdxPair env mi p | _ => false
      if !skip then
        safeU ← checkReach safeU unsafeStep #[c.name] c.name (s!"FORBIDDEN_UNSAFE: {c.name} in {m} uses {·}")
      safeP ← checkReach safeP partialStep #[c.name] c.name (s!"FORBIDDEN_OPAQUE_OR_PARTIAL: {c.name} in {m} uses {·}")
    for (name, _) in (dedupBy id (modExtEntries Lean.exportAttr.ext env mi.idx)).qsort pairLt do
      emit s!"FORBIDDEN_EXPORT: {name} in {m}"
    for (name, impl) in (dedupBy id (modExtEntries Compiler.implementedByAttr.ext env mi.idx)).qsort pairLt do
      let ok := match name with | .str p "ctorIdx" => impl == Name.str name "_impl" && isValidCtorIdxPair env mi p | _ => false
      emitIf (!ok) s!"FORBIDDEN_IMPLEMENTED_BY: {name} -> {impl} in {m}"
  return constN

def collectIrCalls (fuel : Nat) (root : IR.FnBody) : Option (Array Name) :=
  let rec go : Nat → Array IR.FnBody → Array Name → Option (Array Name)
    | 0, st, out => if st.isEmpty then some out else none
    | f + 1, st, out =>
      if h : st.size = 0 then some out
      else
        let b := st[st.size - 1]
        let st := st.pop
        match b with
        | .vdecl _ _ e rest => go f (st.push rest) (match e with | .fap fn _ | .pap fn _ => out.push fn | _ => out)
        | .jdecl _ _ val rest => go f ((st.push rest).push val) out
        | .set _ _ _ r | .setTag _ _ r | .uset _ _ _ r | .sset _ _ _ _ _ r
        | .inc _ _ _ _ r | .dec _ _ _ _ r | .del _ r => go f (st.push r) out
        | .case _ _ _ alts =>
          go f (alts.foldl (init := st) fun s a => match a with | .ctor _ bd | .default bd => s.push bd) out
        | .ret _ | .jmp _ _ | .unreachable => go f st out
  go fuel #[root] #[]

def checkExternAndIr (env : Environment) (manifest : HashMap Name PkgEntry)
    (pkgs : Array Name) (externs : HashMap Name String) (projMods : Array ModInfo) : Nat × Array String := runErrM do
  let impurePrims := HashSet.ofList [
    ``dbgTrace, ``dbgSleep, ``dbgStackTrace, ``dbgTraceIfShared, ``Task.spawn, ``Task.map, ``Task.bind,
    ``System.Platform.Internal.getHardwareConcurrency, ``withPtrAddr, ``withPtrEq, ``withPtrEqDecEq,
    ``withIsExclusive, ``ptrAddrUnsafe, ``isExclusiveUnsafe]
  let panicTargets := HashSet.ofList [
    ``panicCore, ``Array.get!Internal, ``Array.get!InternalBorrowed, ``Array.set!, ``List.get!Internal,
    ``Option.get!, ``String.Pos.Raw.get!, `String.get!, `Array.markLinear, `ByteArray.markLinear,
    `FloatArray.markLinear, `String.markLinear]
  let hasIoConst (e : Expr) : Bool :=
    e.getUsedConstants.any fun c => c == ``IO.RealWorld || c == ``EST.Out || c == ``ST.Out
  let isTyExpr (lctx : LocalContext) (k : Nat) (e : Expr) : Option Bool := do
    let ty ← (Kernel.check env lctx e).toOption
    let (_, s) ← whnfPeel env 1024 lctx k ty
    return match s.consumeMData with | .sort l => l.normalize != .zero | _ => false
  let rec exprMentionsRealWorld : Nat → LocalContext → Nat → Expr → Bool
    | 0, _, _, _ => true
    | f + 1, lctx, k, e =>
      if hasIoConst e then true
      else match whnfPeel env 1024 lctx k e with
        | none => true
        | some (lctx', ret) =>
          let r := ret.consumeMData
          let k' := lctx'.decls.size
          hasIoConst r ||
            ((Array.range (k' - k)).any fun off =>
              (lctx'.find? { name := .num `_aud (k + off) }).any fun d =>
                exprMentionsRealWorld f lctx' k' d.type) ||
            match r with
            | .lam n d b bi =>
              let fv : FVarId := { name := .num `_aud k' }
              exprMentionsRealWorld f lctx' k' d ||
                exprMentionsRealWorld f (lctx'.mkLocalDecl fv n d bi .default) (k' + 1) (b.instantiate1 (.fvar fv))
            | .proj _ _ b => exprMentionsRealWorld f lctx' k' b
            | _ => r.getAppArgs.any fun arg =>
              (isTyExpr lctx' k' arg).elim true fun isTy =>
                if isTy then exprMentionsRealWorld f lctx' k' arg else hasIoConst arg
  let isNonProjIoExt (n : Name) : Bool :=
    (env.find? n).elim true fun ci => exprMentionsRealWorld 32 {} 0 (instZero ci ci.type)
  let rwStep (n : Name) : Except Name (Array Name) :=
    if n == ``IO.RealWorld then .error n
    else
      let base := (env.find? n).map constRefs |>.getD #[]
      .ok <| (Compiler.getImplementedBy? env n).elim base base.push
  let matchesExtern (name : Name) (ed : ExternAttrData) : Bool :=
    match externs.get? name, ed.entries with
    | some sym, [.standard `all sym'] => sym == sym'
    | _, _ => false
  let irStep (allowProjExt : Bool) (cur : Name) : Except (String × Name) (Array Name) :=
    let ioTag := if allowProjExt then "FORBIDDEN_STDLIB_IO" else "FORBIDDEN_PURE_IO"
    if panicTargets.contains cur then .error ("FORBIDDEN_PANIC", cur)
    else if impurePrims.contains cur then .error (ioTag, cur)
    else
      let d? := IR.findEnvDecl env cur
      if Lean.isExtern env cur || (d? matches some (.extern ..)) then
        if isProjectDecl env cur then
          let okExt := match d? with
            | some (.extern _ _ _ ed) => matchesExtern cur ed
            | _ => false
          if !okExt then .error ("INVALID_EXTERN", cur)
          else if !allowProjExt then .error ("FORBIDDEN_PURE_IO", cur) else .ok #[]
        else if isNonProjIoExt cur then .error (ioTag, cur) else .ok #[]
      else match d? with
        | some (.fdecl _ _ _ body _) =>
          (collectIrCalls 10000 body).elim (.error ("IR_FUEL_EXHAUSTED", cur)) .ok
        | _ => .ok #[]
  let mut (safeRw, safeIrIo, safeIrPure) : HashSet Name × HashSet Name × HashSet Name := ({}, {}, {})
  let mut totalSeeds := 0
  for mi in projMods do
    if mi.name.getRoot != `LeanSwe then continue
    let isIoIface := (pkgOf pkgs mi.name).any fun p =>
      (manifest.get? p).map (·.extBoundary) == some true && mi.name == Name.str p "Interface"
    if !isIoIface then
      for c in mi.data.constants do
        safeRw ← checkReach safeRw rwStep #[c.name] c.name (s!"FORBIDDEN_PURE_IO: {c.name} in {mi.name} (uses {·})")
    let allIr := sortStr (toString ·.name) <|
      IR.declMapExt.getModuleIREntries env mi.idx ++ IR.declMapExt.getModuleEntries env mi.idx
    let mut badIrExt : HashSet Name := {}
    let mut seenIrExt : HashSet Name := {}
    for d in allIr do
      match d with
      | .extern _ _ _ ed =>
        if matchesExtern d.name ed then
          seenIrExt := seenIrExt.insert d.name
        else if !badIrExt.contains d.name then
          badIrExt := badIrExt.insert d.name
          let reason := if externs.contains d.name then "IR extern payload mismatch" else "unvalidated IR extern"
          emit s!"INVALID_EXTERN: {d.name} in {mi.name} ({reason})"
      | .fdecl .. =>
        if externs.contains d.name && !badIrExt.contains d.name then
          badIrExt := badIrExt.insert d.name
          emit s!"INVALID_EXTERN: {d.name} in {mi.name} (extern has compiled IR body)"
    for (name, _) in sortStr (toString ·.1) externs.toArray do
      if mi.consts.contains name && !seenIrExt.contains name && !badIrExt.contains name then
        badIrExt := badIrExt.insert name
        emit s!"INVALID_EXTERN: {name} in {mi.name} (missing compiled IR extern)"
    let seeds := dedupBy (·.name) allIr
    totalSeeds := totalSeeds + seeds.size
    for d in seeds do
      if !badIrExt.contains d.name then
        let cache := if isIoIface then safeIrIo else safeIrPure
        let cache' ← checkReach cache (irStep isIoIface) #[d.name] ("IR_FUEL_EXHAUSTED", d.name) fun (t, h) =>
          s!"{t}: {d.name} in {mi.name} (IR calls {h})"
        if isIoIface then safeIrIo := cache' else safeIrPure := cache'
  return totalSeeds

def isAllowedCrossMod (pkgs : Array Name) (manifest : HashMap Name PkgEntry)
    (transDeps : HashMap Name (HashSet Name)) (forConstRef : Bool) (m t : Name) : Bool :=
  if m.getRoot == `LeanSwe && t.getRoot == `LeanSweProofs then false
  else match pkgOf pkgs m, pkgOf pkgs t with
  | some pm, some pt =>
    if pm == pt then true
    else if t.components.contains `Internal then false
    else if !(manifest.getD pm {}).extBoundary && (manifest.getD pt {}).extBoundary then false
    else
      let (rm, rt) := (roleOf pkgs m, roleOf pkgs t)
      let l1Pub := t.getRoot == `LeanSwe && (rt == .types || rt == .iface)
      let l2Mod := t.getRoot == `LeanSweProofs && rt == .model
      let topProof :=
        let rem := t.components.drop pt.components.length
        t.getRoot == `LeanSweProofs && (rem == [`Proofs] || rem == [`Properties])
      let depOk :=
        if forConstRef && (l1Pub || l2Mod) then (transDeps.get? pm).any (·.contains pt)
        else (manifest.get? pm).any (·.deps.contains pt)
      if !depOk then false
      else if m.getRoot == `LeanSwe then l1Pub
      else match rm with
        | .model => (t.getRoot == `LeanSwe && rt == .types) || l2Mod
        | .proofs => l1Pub || l2Mod || topProof
        | _ => l1Pub || l2Mod
  | some _, none => !(isSharedWorldMod t && t.components.contains `Internal)
  | none, _ => !(isSharedWorldMod m && isProjectMod t && !isSharedWorldMod t)

def checkLayers (env : Environment) (builtin : SearchPath) (manifest : HashMap Name PkgEntry)
    (pkgs : Array Name) (projMods : Array ModInfo) : IO (Array String) := do
  let mut nonBuiltin : Array String := #[]
  for m in env.header.moduleNames do
    if !isProjectMod m && (← builtin.findModuleWithExt "olean" m).isNone then
      nonBuiltin := nonBuiltin.push s!"FORBIDDEN_NON_BUILTIN_MODULE: {m}"
  let (_, layerErrs) := runErrM do
    let baseEdge (m t : Name) (tag : String) : Option String :=
      let r := t.getRoot
      let isL2 := r == `LeanSweProofs || (r != `Init && r != `Std &&
        t.components.any fun s => s == `Model || s == `Proofs || s == `Properties)
      if r != `Init && r != `Std && !isProjectMod t then some s!"FORBIDDEN_IMPORT_ROOT: {m} -> {t}"
      else if m.getRoot == `LeanSwe && isL2 then some s!"{tag}: {m} -> {t}"
      else if !isRootUmbrella m && isRootUmbrella t then some s!"FORBIDDEN_UMBRELLA_IMPORT: {m} -> {t}"
      else none
    let withinBad : Role → Role → Bool
      | .types, t => t != .types
      | .model, t => t != .types && t != .model
      | .impl, t => t != .types && t != .impl
      | .iface, t => t != .types && t != .impl && t != .iface
      | _, _ => false
    let mut transDeps : HashMap Name (HashSet Name) := {}
    for p in pkgs do
      match reachSet (pkgs.size * 16 + 64) (fun x => (manifest.getD x {}).deps) (manifest.getD p {}).deps with
      | some s => transDeps := transDeps.insert p s
      | none => emit s!"LAYER_FUEL_EXHAUSTED: transDeps {p}"
    let n := env.header.moduleNames.size
    let mut idxMap : HashMap Name Nat := HashMap.emptyWithCapacity n
    for h : i in [0 : n] do idxMap := idxMap.insert env.header.moduleNames[i] i
    for mi in projMods do
      let m := mi.name
      if isRootUmbrella m then
        for c in mi.data.constants do emit s!"FORBIDDEN_UMBRELLA_DECL: {c.name} in {m}"
      let mut (directSet, directArr) : HashSet Nat × Array Nat := ({}, #[])
      for imp in mi.data.imports do
        let t := imp.module
        let (pm?, pt?) := (pkgOf pkgs m, pkgOf pkgs t)
        if let some e := baseEdge m t "LAYER1_IMPORTS_LAYER2" then emit e
        else if imp.importAll && (pm?.isNone || pm? != pt?) then emit s!"CROSS_IMPORT_ALL: {m} uses import all on {t}"
        else match pm?, pt? with
          | some pm, some pt =>
            if pm != pt then
              if !(manifest.getD pm {}).extBoundary && (manifest.getD pt {}).extBoundary then
                emit s!"FORBIDDEN_PURE_TO_IO_IMPORT: {m} -> {t}"
              else if !(manifest.get? pm).any (·.deps.contains pt) then
                emit s!"UNDECLARED_CROSS_DEP: {m} -> {t} ({pt} not in {pm} deps)"
              else emitIf (!isAllowedCrossMod pkgs manifest transDeps false m t) s!"FORBIDDEN_CROSS_IMPORT: {m} -> {t}"
          | none, _ => emitIf (!isAllowedCrossMod pkgs manifest transDeps false m t) s!"FORBIDDEN_WORLD_IMPORT: {m} -> {t}"
          | some _, none => emitIf (!isAllowedCrossMod pkgs manifest transDeps false m t) s!"FORBIDDEN_CROSS_IMPORT: {m} -> {t}"
        if let some j := idxMap.get? t then
          directSet := directSet.insert j
          directArr := directArr.push j
      match reachSet (n * 16 + 1024) (fun j =>
        if isProjectMod env.header.moduleNames[j]! then
          ((env.header.moduleData[j]?).map (·.imports) |>.getD #[]).filterMap (idxMap.get? ·.module)
        else #[]) directArr with
      | none => emit s!"LAYER_FUEL_EXHAUSTED: imports {m}"
      | some reached =>
        for j in reached do
          let t := env.header.moduleNames[j]!
          if m == t then continue
          let isDir := directSet.contains j
          if !isDir then if let some e := baseEdge m t "LAYER1_TRANS_LAYER2" then emit e
          if let (some pm, some pt) := (pkgOf pkgs m, pkgOf pkgs t) then
            let (rm, rt) := (roleOf pkgs m, roleOf pkgs t)
            if pm == pt then emitIf (withinBad rm rt) s!"WITHIN_DAG_VIOLATION: {m} -> {t}"
            else if !isDir && !(manifest.getD pm {}).extBoundary && (manifest.getD pt {}).extBoundary then
              emit s!"FORBIDDEN_PURE_TO_IO_TRANS_IMPORT: {m} -> {t}"
            else if rm == .model && !((t.getRoot == `LeanSwe && rt == .types) ||
                (t.getRoot == `LeanSweProofs && rt == .model)) then
              emit s!"CROSS_MODEL_TRANS_LEAK: {m} -> {t}"
      for c in mi.data.constants do
        for r in dedupBy id (constRefs c) do
          if let some j := env.getModuleIdxFor? r then
            let t := env.header.moduleNames[j]!
            emitIf (j != mi.idx && isProjectMod t && !isAllowedCrossMod pkgs manifest transDeps true m t)
              s!"CROSS_PKG_INTERNAL_REF: {c.name} in {m} -> {r} in {t}"
  return nonBuiltin ++ layerErrs

def primitiveRuntimeTypes := HashSet.ofList [
  ``Char, ``String, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize,
  ``Int8, ``Int16, ``Int32, ``Int64, ``ISize, ``BitVec, ``Float, ``Float32]

def isSortZero : Expr → Bool | .sort l => l.normalize == .zero | _ => false

def isPropOrProof (env : Environment) (c : ConstantInfo) : Bool :=
  match whnfPeel env 1024 {} 0 (instZero c c.type) with
  | some (_, .sort l) => l.normalize == .zero
  | some (lctx, w) =>
    let res : Option Bool := do
      let s ← (Kernel.check env lctx w).toOption
      return isSortZero (← (Kernel.whnf env lctx s).toOption)
    res.getD true
  | none => true

def collectDropped : Expr → Bool × Array Expr × Option Expr
  | .const n _ => (n == ``autoParam, #[], none)
  | .app f a => let (isAuto, args, b?) := collectDropped f; (isAuto, args.push a, b?)
  | .mdata _ b | .proj _ _ b => collectDropped b
  | x@(.letE ..) | x@(.lam ..) => (false, #[], some x)
  | _ => (false, #[], none)

def hasForbiddenProofType (env : Environment) (safeInds : HashSet (Name × List Level)) (root : Expr) :
    Bool × HashSet (Name × List Level) :=
  let rec go (fuel : Nat) (lctx : LocalContext) (k : Nat) (e : Expr) :
      ExceptT Unit (StateM (HashSet (Name × List Level))) Unit := do
    match fuel with
    | 0 => throw ()
    | f + 1 =>
      if e.consumeMData.isConstOf ``autoParam then throw ()
      let .ok w := Kernel.whnf env lctx e | throw ()
      let checkBinder : Expr → ExceptT Unit (StateM (HashSet (Name × List Level))) Unit
        | .letE nm t v b _ => do
          go f lctx k t
          go f lctx k v
          let fv : FVarId := { name := .num `_l1 k }
          go f (lctx.mkLetDecl fv nm t v) (k + 1) (b.instantiate1 (.fvar fv))
        | .lam nm d b bi | .forallE nm d b bi => do
          go f lctx k d
          let fv : FVarId := { name := .num `_l1 k }
          go f (lctx.mkLocalDecl fv nm d bi .default) (k + 1) (b.instantiate1 (.fvar fv))
        | _ => pure ()
      if w != e then
        let (isAuto, args, b?) := collectDropped e
        if isAuto then throw ()
        for a in args do go f lctx k a
        if let some bx := b? then checkBinder bx
      if let .sort l := w then if l.normalize == .zero then throw () else return
      let .ok ty := Kernel.check env lctx w | throw ()
      let .ok tyW := Kernel.whnf env lctx ty | throw ()
      if isSortZero tyW then throw ()
      let .ok s := Kernel.check env lctx ty | throw ()
      let .ok sW := Kernel.whnf env lctx s | throw ()
      if isSortZero sW then throw ()
      let checkInd (indName : Name) (us : List Level) := do
        if primitiveRuntimeTypes.contains indName then return
        let key := (indName, us.map Level.normalize)
        if safeInds.contains key || (← get).contains key then return
        let some (.inductInfo iv) := env.find? indName | throw ()
        if us.length != iv.levelParams.length then throw ()
        modify (·.insert key)
        go f {} 0 (iv.type.instantiateLevelParams iv.levelParams us)
        for cn in iv.ctors do
          let some (.ctorInfo cv) := env.find? cn | throw ()
          go f {} 0 (cv.type.instantiateLevelParams cv.levelParams us)
      match w with
      | .const n us => match env.find? n with
        | none | some (.quotInfo _) => throw ()
        | some (.inductInfo _) => checkInd n us
        | some (.ctorInfo cv) => checkInd cv.induct us
        | some (.recInfo rv) =>
          for indName in rv.all do
            let some (.inductInfo iv) := env.find? indName | throw ()
            if rv.levelParams.length < iv.levelParams.length || us.length != rv.levelParams.length then throw ()
            checkInd indName (us.drop (rv.levelParams.length - iv.levelParams.length))
        | _ => pure ()
      | .forallE .. | .lam .. | .letE .. => checkBinder w
      | .app fn arg => do go f lctx k fn; go f lctx k arg
      | .mdata _ b | .proj _ _ b => go f lctx k b
      | .fvar _ | .lit _ | .sort _ => pure ()
      | .bvar _ | .mvar _ => throw ()
  termination_by fuel
  match ((go 64 {} 0 root).run).run {} with
  | (.error (), _) => (true, safeInds)
  | (.ok (), vis) => (false, vis.fold (·.insert ·) safeInds)

def isDerivedDecidableEq (env : Environment) (modIdx : Nat) (modInsts : HashSet Name) (c : ConstantInfo) : Bool :=
  let posLe (a b : Position) := a.line < b.line || (a.line == b.line && a.column ≤ b.column)
  let checkTarget (instName ind : Name) (us : List Level) : Bool :=
    let ok? : Option Unit := do
      guard (modInsts.contains instName && env.getModuleIdxFor? ind == some modIdx)
      let (.str ns iseg, .str ns' tseg) := (instName, ind) | failure
      guard (ns == ns' && iseg == "instDecidableEq" ++ tseg)
      let some ci@(.inductInfo iv) := env.find? ind | failure
      let (some ir, some cr) := (declRangeExt.find? env ind, declRangeExt.find? env c.name) | failure
      guard (c.levelParams == iv.levelParams && us == iv.levelParams.map Level.param &&
        !isPropOrProof env ci && posLe ir.range.pos cr.range.pos && posLe cr.range.endPos ir.range.endPos)
    ok?.isSome
  match c.type with
  | .app (.const ``DecidableEq [_]) (.const ind us) => checkTarget c.name ind us
  | .forallE _ (.const i1 u1) (.forallE _ (.const i2 u2)
      (.app (.const ``Decidable []) (.app (.app (.app (.const ``Eq [_]) (.const i3 u3)) (.bvar 1)) (.bvar 0))) _) _ =>
    i1 == i2 && i2 == i3 && u1 == u2 && u2 == u3 &&
      match c.name with | .str inst "decEq" => checkTarget inst i1 u1 | _ => false
  | _ => false

def checkLayer1NoProofs (env : Environment) (projMods : Array ModInfo) : (Nat × Nat) × Array String := runErrM do
  let isTypeLevel (ty0 : Expr) : Bool :=
    let res : Option Bool := do
      let s ← (Kernel.check env {} ty0).toOption
      let .sort l ← (Kernel.whnf env {} s).toOption | return true
      let ln : Level := l.normalize
      return ln != Level.zero && ln != Level.succ Level.zero
    res.getD true
  let mut safeInds : HashSet (Name × List Level) := {}
  let mut (modN, constN) := (0, 0)
  for mi in projMods do
    let m := mi.name
    if m.getRoot != `LeanSwe then continue
    modN := modN + 1
    let modInsts := (Meta.instanceExtension.ext.getModuleEntries env mi.idx).foldl (init := ({} : HashSet Name))
      fun s e => (match e with | .global x | .scoped _ x => x).globalName?.elim s s.insert
    let mut seenMacro : HashSet Name := {}
    for c in mi.data.constants do
      constN := constN + 1
      if (constRefs c).any fun r => r == ``Lean.Macro || r == ``Lean.MacroM then
        seenMacro := seenMacro.insert c.name
        emit s!"FORBIDDEN_LAYER1_MACRO: {c.name} in {m}"
      let finalSeg := match c.name with | .str _ s => s | _ => ""
      if finalSeg == "_autoParam" then emit s!"FORBIDDEN_LAYER1_AUTOPARAM: {c.name} in {m}"
      else if (declRangeExt.find? env c.name).isSome ||
          finalSeg == "_default" || finalSeg == "_inherited_default" then
        if isNoncomputable env c.name then emit s!"FORBIDDEN_LAYER1_NONCOMPUTABLE: {c.name} in {m}"
        else if (c matches .thmInfo _) || isPropOrProof env c then emit s!"FORBIDDEN_LAYER1_THEOREM: {c.name} in {m}"
        else if !isDerivedDecidableEq env mi.idx modInsts c then
          let ty0 := instZero c c.type
          let (hitTy, s1) := hasForbiddenProofType env safeInds ty0
          safeInds := s1
          if hitTy then emit s!"FORBIDDEN_LAYER1_PROOF_TYPE: {c.name} in {m}"
          else match c with
            | .defnInfo dv =>
              if isTypeLevel ty0 then
                let (hv, s2) := hasForbiddenProofType env safeInds (instZero c dv.value)
                safeInds := s2
                emitIf hv s!"FORBIDDEN_LAYER1_PROOF_TYPE: {c.name} in {m}"
            | .inductInfo iv =>
              let (hi, s2) := hasForbiddenProofType env safeInds (.const iv.name (iv.levelParams.map fun _ => .zero))
              safeInds := s2
              emitIf hi s!"FORBIDDEN_LAYER1_PROOF_TYPE: {c.name} in {m}"
            | _ => pure ()
    for decl in dedupBy id ((modExtEntries Elab.macroAttribute.ext.ext env mi.idx).map fun
        | .global e | .scoped _ e => e.declName) do
      emitIf (!seenMacro.contains decl) s!"FORBIDDEN_LAYER1_MACRO: {decl} in {m}"
  return (modN, constN)

def findProjectHooks (env : Environment) (projMods : Array ModInfo) : Array String :=
  sortStr id <| (runErrM do
    for mi in projMods do
      let inits := modExtEntries regularInitAttr.ext env mi.idx ++ modExtEntries builtinInitAttr.ext env mi.idx
      for d in dedupBy id (inits.map Prod.fst) do emit s!"FORBIDDEN_INITIALIZER: {mi.name} {d}"
      for d in dedupBy id (modExtEntries Compiler.LCNF.passManagerExt env mi.idx) do
        emit s!"FORBIDDEN_COMPILER_HOOK: {mi.name} cpass {d}"
      for d in dedupBy id ((modExtEntries Compiler.LCNF.Simp.ConstantFold.folderExt env mi.idx).map (·.folderDeclName)) do
        emit s!"FORBIDDEN_COMPILER_HOOK: {mi.name} folder {d}").2

def loadProject (args : List String) : IO (Option LoadedProject) := do
  if let arg :: _ := args then throw (IO.userError s!"UNEXPECTED_ARG: {arg}")
  let (rootLib, proofsLib) : System.FilePath × System.FilePath := (".lake/build/lib/lean", "proofs/.lake/build/lib/lean")
  requireFile (rootLib / "LeanSwe.olean")
  requireFile (proofsLib / "LeanSweProofs.olean")
  let builtin ← getBuiltinSearchPath (← findSysroot)
  let projPath : SearchPath := builtin ++ [rootLib, proofsLib]
  for (m, foreign, expected) in #[
      (`LeanSweProofs, rootLib / "LeanSweProofs.olean", proofsLib / "LeanSweProofs.olean"),
      (`LeanSweProofs, rootLib / "LeanSweProofs", proofsLib / "LeanSweProofs"),
      (`LeanSwe, proofsLib / "LeanSwe.olean", rootLib / "LeanSwe.olean"),
      (`LeanSwe, proofsLib / "LeanSwe", rootLib / "LeanSwe")] do
    if ← foreign.pathExists then
      throw (IO.userError s!"SHADOWED_OLEAN: {m} ({foreign} != {expected})")
  for (m, expected) in #[(`LeanSwe, rootLib / "LeanSwe.olean"), (`LeanSweProofs, proofsLib / "LeanSweProofs.olean")] do
    if let some err ← checkOleanResolution projPath m expected then
      throw (IO.userError err)
  searchPathRef.set projPath
  let env ← importModules #[{ module := `LeanSwe }, { module := `LeanSweProofs }] {} (loadExts := false)
  let mut projMods : Array ModInfo := #[]
  for h : i in [0 : env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if isProjectMod m then
      if let some md := env.header.moduleData[i]? then
        let consts := md.constants.foldl (init := HashMap.emptyWithCapacity md.constants.size) fun a c => a.insert c.name c
        projMods := projMods.push { idx := i, name := m, data := md, consts }
  let hookErrs := findProjectHooks env projMods
  if !hookErrs.isEmpty then
    for e in hookErrs do IO.eprintln e
    return none
  searchPathRef.set builtin
  return some { env, builtin, projPath, rootLib, proofsLib, projMods }

def runAudit (proj : LoadedProject) : IO UInt32 := do
  let envStd ← importModules #[{ module := `Init }, { module := `Std }] {} (loadExts := true)
  requireFile "scripts/package_manifest.json"
  let manifest ← IO.ofExcept (parseManifest (← IO.FS.readFile "scripts/package_manifest.json"))
  requireFile "harness/Fuzz/suites.json"
  let suites ← IO.ofExcept (parseSuites (← IO.FS.readFile "harness/Fuzz/suites.json"))
  let pkgs := sortStr toString manifest.keysArray
  let (mMods, mErrs) := checkManifest proj.env manifest suites pkgs
  let (impFiles, sources, impErrs) ← checkImportsAndDiscover proj.env proj.projPath proj.rootLib proj.proofsLib
  let mut srcErrs : Array String := #[]
  for (p, scope) in sources do srcErrs := srcErrs ++ (← checkSourceFile envStd p scope)
  let (externs, extAttrErrs) := collectExterns proj.env manifest pkgs proj.projMods
  let (hConsts, hErrs) := checkHonesty proj.env externs proj.projMods
  let (irSeeds, irErrs) := checkExternAndIr proj.env manifest pkgs externs proj.projMods
  let lErrs ← checkLayers proj.env proj.builtin manifest pkgs proj.projMods
  let ((l1Mods, l1Consts), l1Errs) := checkLayer1NoProofs proj.env proj.projMods
  let mut ok := true
  for (lbl, es) in #[
      (s!"CHECK_MANIFEST: packages={manifest.size} modules={mMods}", mErrs),
      (s!"CHECK_IMPORTS_COMPLETE: files={impFiles}", impErrs),
      (s!"CHECK_SOURCE: files={sources.size}", srcErrs),
      (s!"CHECK_HONESTY: modules={proj.projMods.size} constants={hConsts}", hErrs),
      (s!"CHECK_EXTERN: modules={proj.projMods.size} externs={externs.size} ir_seeds={irSeeds}", extAttrErrs ++ irErrs),
      (s!"CHECK_LAYERS: modules={proj.projMods.size}", lErrs),
      (s!"CHECK_LAYER1_NO_PROOFS: modules={l1Mods} constants={l1Consts}", l1Errs)] do
    IO.println s!"{lbl} errors={es.size}"
    for e in es do IO.eprintln e
    if !es.isEmpty then ok := false
  if ok then
    IO.println "ALL_CHECKS: ok"
    return 0
  return 1

unsafe def main (args : List String) : IO UInt32 := do
  try
    let some proj ← loadProject args | return 1
    enableInitializersExecution
    runAudit proj
  catch e =>
    IO.eprintln e
    return 1
