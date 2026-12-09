import Lean

open Lean
open Std (HashMap HashSet)

inductive Role where | types | model | impl | iface | proofs | umbrella | other deriving BEq, Inhabited
inductive SourceScope where | layer1 | proofs | fuzz | fuzzCommon deriving BEq
inductive DeclKind where | proof | typeFormer | runtime deriving BEq
inductive TraceMode where | ir | term deriving BEq, Hashable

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
def isModPrivate (modName declName : Name) : Bool :=
  privatePrefix? declName == some (.mkNum (privateHeader ++ modName) 0)
def isNsPkg (ns p : Name) : Bool := match p.components with | `LeanSwe :: k :: _ :: _ => k == ns | _ => false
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

def walkLeanFiles (dir : System.FilePath) : IO (System.FilePath × Array System.FilePath) := do
  unless ← dir.isDir do throw (IO.userError s!"MISSING_SOURCE_DIR: {dir}")
  let real ← IO.FS.realPath dir
  let files ← (sortStr toString (← System.FilePath.walkDir real)).filterM fun e =>
    return e.extension == some "lean" && !(← e.isDir)
  return (real, files)

def dedupBy [BEq K] [Hashable K] (key : α → K) (xs : Array α) : Array α :=
  (xs.foldl (init := (({} : HashSet K), #[])) fun (seen, out) x =>
    let k := key x
    if seen.contains k then (seen, out) else (seen.insert k, out.push x)).2

def dfsReach [BEq K] [Hashable K] (fuel : Nat) (safeCache : HashSet K)
    (step : K → Except E (Array K)) (roots : Array K) (fuelErr : E) : Option E × HashSet K :=
  let pushNew (st : Array K × HashSet K) (n : K) :=
    if safeCache.contains n || st.2.contains n then st else (st.1.push n, st.2.insert n)
  let rec go : Nat → Array K → HashSet K → HashSet K → Option E × HashSet K
    | 0, w, _, vis => if w.isEmpty then (none, vis.fold (·.insert ·) safeCache) else (some fuelErr, safeCache)
    | f + 1, w, queued, vis =>
      if h : w.size = 0 then (none, vis.fold (·.insert ·) safeCache)
      else match step w[w.size - 1] with
        | .error e => (some e, safeCache)
        | .ok nexts =>
          let (w', queued') := nexts.foldl pushNew (w.pop, queued)
          go f w' queued' (vis.insert w[w.size - 1])
  let (w0, q0) := roots.foldl pushNew (#[], {})
  go fuel w0 q0 {}

def reachSet [BEq K] [Hashable K] (fuel : Nat) (next : K → Array K) (roots : Array K) : Option (HashSet K) :=
  match dfsReach fuel {} (fun k => (.ok (next k) : Except Unit (Array K))) roots () with
  | (none, s) => some s
  | (some (), _) => none

def checkReach [BEq K] [Hashable K] (cache : HashSet K) (step : K → Except E (Array K)) (roots : Array K)
    (fuelErr : E) (fmt : E → String) : ErrM (HashSet K) := do
  let (hit?, cache') := dfsReach 500000 cache step roots fuelErr
  if let some h := hit? then emit (fmt h)
  return cache'

def instLevel (lvl : Level) (ci : ConstantInfo) (e : Expr) : Expr :=
  e.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => lvl)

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

def isSortZero : Expr → Bool | .sort l => l.normalize == .zero | _ => false

def hasImax : Level → Bool
  | .succ l => hasImax l
  | .max l1 l2 => hasImax l1 || hasImax l2
  | .imax _ _ => true
  | _ => false

def zeroLevelParams : Level → Level
  | .succ l => .succ (zeroLevelParams l)
  | .max l1 l2 => .max (zeroLevelParams l1) (zeroLevelParams l2)
  | .imax l1 l2 => .imax (zeroLevelParams l1) (zeroLevelParams l2)
  | .param _ => .zero
  | l => l

def classifyType (env : Environment) (onErr : DeclKind) (ty : Expr) : DeclKind :=
  match whnfPeel env 1024 {} 0 ty with
  | some (_, .sort l) => if l.normalize == .zero then .proof else .typeFormer
  | some (lctx, w) =>
    let isProp? : Option Bool := do
      return isSortZero (← (Kernel.whnf env lctx (← (Kernel.check env lctx w).toOption)).toOption)
    match isProp? with
    | some true => .proof
    | some false => .runtime
    | none => onErr
  | none => onErr

def carriesType (env : Environment) (ty : Expr) : Bool :=
  let sortOf (lctx : LocalContext) (e : Expr) : Option Level := do
    let t ← (Kernel.check env lctx e).toOption
    match ← (Kernel.whnf env lctx t).toOption with
    | .sort l => return l.normalize
    | _ => none
  let badSort (l : Level) : Bool :=
    l == .zero || hasImax l || (zeroLevelParams l).normalize != .succ .zero
  match whnfPeel env 1024 {} 0 ty with
  | none | some (_, .sort _) => true
  | some (lctx, ret) =>
    match sortOf lctx ret with
    | none => true
    | some rl =>
      badSort rl || lctx.decls.any fun
        | none => false
        | some d =>
          match whnfPeel env 1024 lctx 0 d.type with
          | none => true
          | some (_, .sort l) => badSort l.normalize
          | some _ => (sortOf lctx d.type).map badSort |>.getD true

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
        if m.getRoot == `LeanSwe then
          match rem with | `Types :: _ => .types | `Interface :: _ => .iface | `Impl :: _ => .impl | _ => .other
        else if rem.contains `Proofs || rem.contains `Properties then .proofs
        else if rem.contains `Model then .model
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
    let .ok extBoundary := v.getObjValAs? Bool "external_boundary" | throw s!"{tag}: '{k}' missing bool 'external_boundary'"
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
    return out.insert k.toName { deps, extBoundary, fuzzSuite? }

def parseSuites (raw : String) : Except String (HashSet String) := do
  let tag := "MALFORMED_SUITES_JSON"
  let j ← Json.parse raw |>.mapError (s!"{tag}: {·}")
  checkObjKeys tag "root" j #["suites"]
  let .ok (.obj kvs) := j.getObjVal? "suites" | throw s!"{tag}: missing 'suites' object"
  kvs.foldlM (init := {}) fun out k v => do
    if !isValidSuiteKey k then throw s!"{tag}: invalid suite name '{k}'"
    let .obj _ := v | throw s!"{tag}: suite '{k}' must be object"
    pure (out.insert k)

def buildTransDeps (manifest : HashMap Name PkgEntry) (pkgs : Array Name) :
    HashMap Name (HashSet Name) × Array String := runErrM do
  let depsOf x := (manifest.getD x {}).deps.filter manifest.contains
  let mut out : HashMap Name (HashSet Name) := {}
  for p in pkgs do
    match reachSet manifest.size depsOf (depsOf p) with
    | some s => out := out.insert p s
    | none => emit s!"LAYER_FUEL_EXHAUSTED: transDeps {p}"
  return out

def checkManifest (env : Environment) (manifest : HashMap Name PkgEntry)
    (transDeps : HashMap Name (HashSet Name)) (validSuites : HashSet String) (pkgs : Array Name) :
    Nat × Array String := runErrM do
  let rec splitRole (pkg : Name) : List Name → Option Name
    | .str _ s :: rest =>
      if s == "Types" || s == "Interface" || s == "Impl" then
        if rest.all fun | .str _ _ => true | _ => false then some pkg else none
      else if reservedRoles.contains s then none
      else splitRole (.mkStr pkg s) rest
    | _ => none
  let nonRoot := env.header.moduleNames.filter fun m => isProjectMod m && !isRootUmbrella m
  let knownPkgs := nonRoot.foldl (init := ({} : HashSet Name)) fun s m =>
    match m.components with
    | `LeanSwe :: ns :: .str _ h :: rest =>
      if (ns == `Pure || ns == `Io) && !reservedRoles.contains h then
        (splitRole (.mkStr (`LeanSwe ++ ns) h) rest).elim s s.insert
      else s
    | _ => s
  let projSet := HashSet.ofArray nonRoot
  let mut suiteOwners : HashMap String Name := {}
  let mut extSuites : HashSet String := {}
  for p in pkgs do
    let (isPure, isIo) := (isNsPkg `Pure p, isNsPkg `Io p)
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
      if let some prev := suiteOwners.get? s then emit s!"DUPLICATE_FUZZ_SUITE: '{s}' in {prev} and {p}"
      else suiteOwners := suiteOwners.insert s p
      if entry.extBoundary then extSuites := extSuites.insert s
    | none => emitIf entry.extBoundary s!"MISSING_FUZZ_SUITE: {p}"
    if entry.extBoundary then
      let modelMod := Name.str (p.replacePrefix `LeanSwe `LeanSweProofs) "Model"
      emitIf (!projSet.contains modelMod) s!"MISSING_MODEL_MODULE: {p} expects {modelMod}"
    emitIf ((transDeps.get? p).any (·.contains p)) s!"DEP_CYCLE: {p}"
  for s in sortStr id validSuites.toArray do emitIf (!extSuites.contains s) s!"ORPHAN_FUZZ_SUITE: '{s}'"
  for kp in sortStr toString knownPkgs.toArray do emitIf (!manifest.contains kp) s!"MISSING_MANIFEST_PKG: {kp}"
  for m in sortStr toString nonRoot do
    emitIf (!isSharedWorldMod m && (pkgOf pkgs m).isNone) s!"UNDECLARED_MODULE_PKG: {m}"
  return nonRoot.size

def checkImportsAndDiscover (env : Environment) :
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
  for (dp, rootMod, scope) in #[
      (("LeanSwe" : System.FilePath), `LeanSwe, SourceScope.layer1),
      ("proofs/LeanSweProofs", `LeanSweProofs, .proofs)] do
    let reach? := reachSet (adj.size * 16 + 1024) (adj.getD · #[]) #[rootMod]
    if reach?.isNone then errs := errs.push s!"IMPORTS_FUEL_EXHAUSTED: {rootMod}"
    let (real, files) ← walkLeanFiles dp
    for e in files do
      checked := checked + 1
      let m := ((e.withExtension "").components.drop real.components.length).foldl (init := rootMod) fun a s =>
        if s == "." || s.isEmpty then a else .str a s
      walked := walked.insert m
      sources := sources.push (e, scope)
      if let some reach := reach? then
        if !reach.contains m then errs := errs.push s!"UNIMPORTED_MODULE: {e} ({m})"
  for m in env.header.moduleNames do
    if isProjectMod m && !isRootUmbrella m && !walked.contains m then errs := errs.push s!"ORPHAN_OLEAN: {m}"
  for p in #[("fuzz/Fuzz.lean" : System.FilePath), "fuzz/Fuzz/Common.lean", "fuzz/Fuzz/Common",
      "scripts/fuzz/Fuzz.lean", "scripts/fuzz/Fuzz/Common.lean"] do
    if ← p.pathExists then errs := errs.push s!"FORBIDDEN_FUZZ_ROOT: {p}"
  for (dir, scope) in #[(("fuzz/Fuzz" : System.FilePath), SourceScope.fuzz), ("scripts/fuzz", .fuzzCommon)] do
    let (_, files) ← walkLeanFiles dir
    for e in files do sources := sources.push (e, scope)
  return (checked, sources, sortStr id errs)

def isAllowedAttr (scope : SourceScope) (stx : Syntax) : Bool :=
  match stx with
  | .node _ _ #[.node _ `Lean.Parser.Term.attrKind #[ak], body] =>
    ak.isNone && match body with
      | .node _ `Lean.Parser.Attr.simple #[.ident _ _ `inline _, rest] => rest.getNumArgs == 0
      | .node _ `Lean.Parser.Attr.extern #[_, ents] =>
        let pfx := if scope == .fuzz || scope == .fuzzCommon then "leanswe_fuzz_" else "leanswe_"
        scope != .proofs && match ents.getArgs with
          | #[.node _ `Lean.Parser.Attr.externEntry #[a0, a1, sym]] =>
            a0.isNone && a1.isNone && sym.isStrLit?.any (isValidExternSym pfx)
          | _ => false
      | _ => false
  | _ => false

def checkSourceFile (envStd : Environment) (path : System.FilePath) (scope : SourceScope) : IO (Array String) := do
  let cmd (s : String) : Name := .str `Lean.Parser.Command s
  let allowedCmds := HashSet.ofList <|
    ["declaration", "end", "eoi", "moduleDoc", "namespace", "open", "section"].map cmd
  let baseDecls := #["abbrev", "definition", "inductive", "instance", "structure"].map cmd
  let badToks := HashSet.ofList [
    "set_option", "unsafe", "sorry", "admit", "sorryAx", "native_decide", "bv_decide",
    "bv_decide?", "bv_check", "partial_fixpoint", "run_tac", "run_cmd", "run_meta", "run_elab", "by_elab", "autoParam"]
  let skipKinds := HashSet.ofList [
    strLitKind, charLitKind, interpolatedStrLitKind, cmd "docComment", cmd "moduleDoc"]
  let hasBadSeg (n : Name) := n.eraseMacroScopes.components.any fun | .str _ s => badToks.contains s | _ => false
  let okDecide : Syntax → Bool
    | .node _ _ #[.atom _ "decide", .node _ `Lean.Parser.Tactic.optConfig #[.node _ k items]] =>
      k == nullKind && match items with
        | #[] => true
        | #[.node _ `Lean.Parser.Tactic.configItem
            #[.node _ `Lean.Parser.Tactic.posConfigItem #[.atom _ "+", .ident _ _ `kernel _]]] => true
        | _ => false
    | _ => false
  let rec walkStx : Nat → Array Syntax → Array String → Array String
    | 0, st, es => if st.isEmpty then es else es.push s!"FORBIDDEN_SOURCE_SYNTAX: {path}: walk fuel exhausted"
    | f + 1, st, es =>
      if h : st.size = 0 then es
      else
        let s := st[st.size - 1]
        if skipKinds.contains s.getKind then walkStx f st.pop es
        else match s with
          | .atom _ v =>
            let bad := (v.startsWith "#" && v != "#" && v != "#[") || v == "meta" || badToks.contains v ||
              (scope != .fuzz && scope != .fuzzCommon && v == "partial") || (scope == .layer1 && v == "noncomputable")
            walkStx f st.pop (if bad then es.push s!"FORBIDDEN_SOURCE_SYNTAX: {path}: '{v}'" else es)
          | .ident _ _ val _ =>
            walkStx f st.pop (if hasBadSeg val then es.push s!"FORBIDDEN_SOURCE_SYNTAX: {path}: '{val}'" else es)
          | .node _ kind args =>
            if kind == `Lean.Parser.Term.attrInstance then
              walkStx f st.pop (if isAllowedAttr scope s then es else es.push s!"FORBIDDEN_SOURCE_ATTR: {path}: {s.prettyPrint}")
            else
              let es := if kind == `Lean.byElab || kind == cmd "meta" || hasBadSeg kind
                then es.push s!"FORBIDDEN_SOURCE_SYNTAX: {path}: {kind}" else es
              let es := if kind == `Lean.Parser.Tactic.decide && !okDecide s
                then es.push s!"FORBIDDEN_SOURCE_SYNTAX: {path}: non-kernel decide" else es
              walkStx f (args.foldl Array.push st.pop) es
          | .missing => walkStx f st.pop es
  let src ← IO.FS.readFile path
  let ic := Parser.mkInputContext src path.toString
  let (hdr, ps0, ml0) ← Parser.parseHeader ic
  if ml0.hasErrors then return #[s!"SOURCE_PARSE_ERROR: {path}: header parse error"]
  let mut errs : Array String := #[]
  let hr := hdr.raw
  if hr.getKind != `Lean.Parser.Module.header || hr.getNumArgs != 3 || !(hr.getArg 0).isNone || !(hr.getArg 1).isNone then
    errs := errs.push s!"FORBIDDEN_SOURCE_HEADER: {path}: disallowed module header"
  for imp in (hr.getArg 2).getArgs do
    match imp with
    | .node _ `Lean.Parser.Module.import #[a0, a1, .atom _ "import", a3, .ident _ _ m _, a5] =>
      let r := m.getRoot
      let okR := match scope with
        | .fuzzCommon => r == `Init || r == `Std || (r == `Fuzz && m.components.take 2 == [`Fuzz, `Common] && m != `Fuzz.Common)
        | .fuzz => r == `Init || r == `Std || isProjectMod m || (r == `Fuzz && m != `Fuzz && m != `Fuzz.Common)
        | .layer1 | .proofs => r == `Init || r == `Std || isProjectMod m
      if !(a0.isNone && a1.isNone && a3.isNone && a5.isNone && okR) then
        errs := errs.push s!"FORBIDDEN_SOURCE_IMPORT: {path}: {m}"
    | _ => errs := errs.push s!"FORBIDDEN_SOURCE_IMPORT: {path}: non-canonical import"
  let isBarePrivateMod : Syntax → Bool
    | .node _ k #[_, _, a2, a3, a4, a5, a6] =>
      k == cmd "declModifiers" && a2.getKind == nullKind &&
        a3.isNone && a4.isNone && a5.isNone && a6.isNone &&
        match a2.getArgs with
        | #[.node _ pk #[.atom _ "private"]] => pk == cmd "private"
        | _ => false
    | _ => false
  let allowedDecl (stx : Syntax) :=
    let k := (stx.getArg 1).getKind
    baseDecls.contains k || (scope != .proofs && k == cmd "opaque") ||
      (k == cmd "theorem" && (scope != .layer1 || isBarePrivateMod (stx.getArg 0)))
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
        else if k == cmd "declaration" && !allowedDecl stx then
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
    (if lctx.decls.size > 0 then lctx.lastDecl else none).any fun last =>
      Kernel.isDefEqGuarded env lctx last.type (.app (.const ``ST.Internal.Void []) world) &&
        let r := ret.consumeMData
        (r.isAppOfArity ``EST.Out 3 &&
          Kernel.isDefEqGuarded env lctx (r.getArg! 0) (.const ``IO.Error []) &&
          Kernel.isDefEqGuarded env lctx (r.getArg! 1) world) ||
        (r.isAppOfArity ``ST.Out 2 && Kernel.isDefEqGuarded env lctx (r.getArg! 0) world)

def collectExterns (env : Environment) (manifest : HashMap Name PkgEntry)
    (pkgs : Array Name) (projMods : Array ModInfo) : HashMap Name String × Array String :=
  Prod.map id (dedupBy id) <| runErrM do
    let pfxOf : Name → Option String | .str _ s => if s.isEmpty then none else some s!"leanswe_{s.toLower}_" | _ => none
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
    for mi in projMods do
      for (name, ed) in sortStr (toString ·.1) (Lean.externAttr.ext.getModuleEntries env mi.idx) do
        let check : Except String String := do
          let bad {α} (r : String) : Except String α := throw s!"INVALID_EXTERN: {name} in {mi.name} ({r})"
          let some c := mi.consts.get? name | bad "not declared in module"
          if mi.name.getRoot != `LeanSwe then bad "not in LeanSwe"
          let some pkg := pkgOf pkgs mi.name | bad "undeclared package"
          if !isNsPkg `Io pkg || (manifest.get? pkg).map (·.extBoundary) != some true then
            bad s!"package {pkg} lacks external_boundary=true"
          if mi.name != .str pkg "Interface" then bad s!"must live in {Name.str pkg "Interface"}"
          if !isModPrivate mi.name c.name then bad "must be module-private"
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
        | .error e => valid := valid.erase name; emit e
        | .ok sym => valid := valid.insert name sym
    return valid

def isValidCtorImpl (env : Environment) (mi : ModInfo) (p : Name) : Bool :=
  let ctor := Name.str p "ctorIdx"
  let impl := Name.str ctor "_impl"
  p != .anonymous && env.getModuleIdxFor? p == some mi.idx &&
    (declRangeExt.find? env ctor).isNone && (declRangeExt.find? env impl).isNone &&
    match mi.consts.get? p, mi.consts.get? ctor, mi.consts.get? impl with
    | some (.inductInfo iv), some (.defnInfo dv), some (.defnInfo implv) =>
      !iv.isUnsafe && dv.safety == .safe && implv.safety == .unsafe
    | _, _, _ => false

def checkHonesty (env : Environment) (externs : HashMap Name String)
    (projMods : Array ModInfo) : Nat × Array String := runErrM do
  let allowedAx := HashSet.ofList [``propext, ``Classical.choice, ``Quot.sound]
  let honestyStep (n : Name) : Except (String × Name) (Array Name) :=
    if allowedAx.contains n then .ok #[]
    else if n == ``Lean.Order.fix then .error ("FORBIDDEN_OPAQUE_OR_PARTIAL", n)
    else match env.find? n with
      | none | some (.axiomInfo _) => .error ("UNALLOWED_AXIOM", n)
      | some ci =>
        if ci.isUnsafe then .error ("FORBIDDEN_UNSAFE", n)
        else if (ci matches .opaqueInfo _) && isProjectDecl env n && !externs.contains n then
          .error ("FORBIDDEN_OPAQUE_OR_PARTIAL", n)
        else .ok (constRefs ci)
  let pairLt (a b : Name × Name) : Bool :=
    if a.1 != b.1 then a.1.toString < b.1.toString else a.2.toString < b.2.toString
  let mut safe : HashSet Name := {}
  let mut constN := 0
  for mi in projMods do
    let m := mi.name
    for t in sortStr toString <| dedupBy id <| (Compiler.CSimp.ext.ext.getModuleEntries env mi.idx).map fun
        | .global e | .scoped _ e => e.fromDeclName do
      emit s!"FORBIDDEN_CSIMP: {t} in {m}"
    for c in mi.data.constants do
      constN := constN + 1
      let isCtorImpl := (env.find? ``getObjTagNat).isSome &&
        (match c.name with | .str (.str p "ctorIdx") "_impl" => isValidCtorImpl env mi p | _ => false)
      emitIf (isMarkedMeta env c.name) s!"FORBIDDEN_META: {c.name} in {m}"
      emitIf (c matches .axiomInfo _) s!"CUSTOM_AXIOM: {c.name} in {m}"
      emitIf (c.isUnsafe && !isCtorImpl) s!"FORBIDDEN_UNSAFE: {c.name} in {m} uses {c.name}"
      emitIf ((c matches .opaqueInfo _) && !externs.contains c.name)
        s!"FORBIDDEN_OPAQUE_OR_PARTIAL: {c.name} in {m} uses {c.name}"
      let roots := if isCtorImpl then (constRefs c).filter (· != ``getObjTagNat) else constRefs c
      safe ← checkReach safe honestyStep roots ("UNALLOWED_AXIOM", c.name) fun (t, h) =>
        s!"{t}: {c.name} in {m} uses {h}"
    for (name, _) in (dedupBy id (Lean.exportAttr.ext.getModuleEntries env mi.idx)).qsort pairLt do
      emit s!"FORBIDDEN_EXPORT: {name} in {m}"
    for (name, impl) in (dedupBy id (Compiler.implementedByAttr.ext.getModuleEntries env mi.idx)).qsort pairLt do
      let ok := match name with | .str p "ctorIdx" => impl == .str name "_impl" && isValidCtorImpl env mi p | _ => false
      emitIf (!ok) s!"FORBIDDEN_IMPLEMENTED_BY: {name} -> {impl} in {m}"
  return constN

def collectIrCalls (fuel : Nat) (root : IR.FnBody) : Option (Array Name) :=
  let rec go : Nat → Array IR.FnBody → Array Name → Option (Array Name)
    | 0, st, out => if st.isEmpty then some out else none
    | f + 1, st, out =>
      if h : st.size = 0 then some out
      else match st[st.size - 1] with
        | .vdecl _ _ e rest => go f (st.pop.push rest) (match e with | .fap fn _ | .pap fn _ => out.push fn | _ => out)
        | .jdecl _ _ val rest => go f ((st.pop.push rest).push val) out
        | .set _ _ _ r | .setTag _ _ r | .uset _ _ _ r | .sset _ _ _ _ _ r
        | .inc _ _ _ _ r | .dec _ _ _ _ r | .del _ r => go f (st.pop.push r) out
        | .case _ _ _ alts =>
          go f (alts.foldl (init := st.pop) fun s a => match a with | .ctor _ bd | .default bd => s.push bd) out
        | .ret _ | .jmp _ _ | .unreachable => go f st.pop out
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
  let ioStep (k : Name) : Except Name (Array Name) :=
    if k == ``IO.RealWorld || k == ``EST.Out || k == ``ST.Out then .error k
    else (env.find? k).elim (.error k) (.ok <| constRefs ·)
  let isNonProjIoExt (n : Name) : Bool :=
    (env.find? n).elim true fun ci => (dfsReach 500000 {} ioStep ci.type.getUsedConstants n).1.isSome
  let mut irOwner : HashMap Name (Nat × IR.Decl) := {}
  let mut (dupIr, shadowIr) : HashSet Name × HashSet Name := ({}, {})
  for h : i in [0 : env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    for d in IR.declMapExt.getModuleIREntries env i do
      if let some (prevIdx, _) := irOwner.get? d.name then
        dupIr := dupIr.insert d.name
        emit s!"DUPLICATE_IR_DECL: {d.name} in {m} (also in {env.header.moduleNames[prevIdx]!})"
      else
        irOwner := irOwner.insert d.name (i, d)
        if let some declIdx := env.getModuleIdxFor? d.name then
          if declIdx != i then
            shadowIr := shadowIr.insert d.name
            emit s!"SHADOWED_IR_DECL: {d.name} in {m} (declared in {env.header.moduleNames[declIdx]!})"
  let matchesExtern (name : Name) (ed : ExternAttrData) :=
    match externs.get? name, ed.entries with | some sym, [.standard `all sym'] => sym == sym' | _, _ => false
  let traceStep (allowProjExt : Bool) : TraceMode × Name → Except (String × Name) (Array (TraceMode × Name))
    | (.term, cur) =>
      if cur == ``IO.RealWorld then .error ("FORBIDDEN_PURE_IO", cur)
      else match env.find? cur with
        | none => .error ("FORBIDDEN_PURE_IO", cur)
        | some ci =>
          let base := constRefs ci
          .ok (((Compiler.getImplementedBy? env cur).elim base base.push).map (.term, ·))
    | (.ir, cur) =>
      let ioTag := if allowProjExt then "FORBIDDEN_STDLIB_IO" else "FORBIDDEN_PURE_IO"
      if panicTargets.contains cur then .error ("FORBIDDEN_PANIC", cur)
      else if impurePrims.contains cur then .error (ioTag, cur)
      else if dupIr.contains cur then .error ("DUPLICATE_IR_DECL", cur)
      else if shadowIr.contains cur then .error ("SHADOWED_IR_DECL", cur)
      else
        let entry? := irOwner.get? cur
        let isProj := isProjectDecl env cur || entry?.any fun (oi, _) => isProjectMod env.header.moduleNames[oi]!
        let implNext := if isProj then #[] else (Compiler.getImplementedBy? env cur).toArray.map (.ir, ·)
        if Lean.isExtern env cur || (entry? matches some (_, .extern ..)) then
          if isProj then
            let okExt := match entry? with
              | some (oi, .extern _ _ _ ed) => env.getModuleIdxFor? cur == some oi && matchesExtern cur ed
              | _ => false
            if !okExt then .error ("INVALID_EXTERN", cur)
            else if !allowProjExt then .error ("FORBIDDEN_PURE_IO", cur) else .ok #[]
          else if isNonProjIoExt cur then .error (ioTag, cur) else .ok implNext
        else match entry? with
          | some (_, .fdecl _ _ _ body _) =>
            (collectIrCalls 10000 body).elim (.error ("IR_FUEL_EXHAUSTED", cur)) fun cs =>
              .ok (cs.map (.ir, ·) ++ implNext)
          | some (_, .extern ..) => .error ("INVALID_EXTERN", cur)
          | none => if implNext.isEmpty then .error ("UNRESOLVED_IR_CALLEE", cur) else .ok implNext
  let mut (safePure, safeIo) : HashSet (TraceMode × Name) × HashSet (TraceMode × Name) := ({}, {})
  let mut totalSeeds := 0
  for mi in projMods do
    emitIf mi.data.isModule s!"FORBIDDEN_MODULE_ARTIFACT: {mi.name}"
    for c in mi.data.constants do
      if let some (oi, _) := irOwner.get? c.name then
        emitIf (oi != mi.idx && !shadowIr.contains c.name) s!"SHADOWED_IR_DECL: {c.name} in {mi.name} (IR owned by {env.header.moduleNames[oi]!})"
    let allIr := sortStr (toString ·.name) (IR.declMapExt.getModuleIREntries env mi.idx)
    let mut (badIrExt, seenIrExt, localIr) : HashSet Name × HashSet Name × HashSet Name := ({}, {}, {})
    for d in allIr do
      localIr := localIr.insert d.name
      match d with
      | .extern _ _ _ ed =>
        if mi.consts.contains d.name && matchesExtern d.name ed then seenIrExt := seenIrExt.insert d.name
        else if !badIrExt.contains d.name then
          badIrExt := badIrExt.insert d.name
          let reason :=
            if !mi.consts.contains d.name then "IR extern not declared in module"
            else if externs.contains d.name then "IR extern payload mismatch"
            else "unvalidated IR extern"
          emit s!"INVALID_EXTERN: {d.name} in {mi.name} ({reason})"
      | .fdecl .. =>
        if externs.contains d.name && !badIrExt.contains d.name then
          badIrExt := badIrExt.insert d.name
          emit s!"INVALID_EXTERN: {d.name} in {mi.name} (extern has compiled IR body)"
    for (name, _) in sortStr (toString ·.1) externs.toArray do
      if mi.consts.contains name && !seenIrExt.contains name && !badIrExt.contains name then
        badIrExt := badIrExt.insert name
        emit s!"INVALID_EXTERN: {name} in {mi.name} (missing compiled IR extern)"
    if mi.name.getRoot != `LeanSwe then continue
    let isIoIface := (pkgOf pkgs mi.name).any fun p =>
      (manifest.get? p).map (·.extBoundary) == some true && mi.name == .str p "Interface"
    for c in mi.data.constants do
      if !isIoIface then
        safePure ← checkReach safePure (traceStep false) #[(.term, c.name)] ("FORBIDDEN_PURE_IO", c.name) fun (t, h) =>
          s!"{t}: {c.name} in {mi.name} (uses {h})"
      if (declRangeExt.find? env c.name).isSome && !externs.contains c.name && !Lean.isExtern env c.name then
        -- Structure projections are lowered inline without standalone IR entries.
        let isRuntimeDef := (c matches .defnInfo _) && !isNoncomputable env c.name && !c.isUnsafe &&
          (env.getProjectionFnInfo? c.name).isNone &&
          classifyType env .runtime (instLevel (.succ .zero) c c.type) == .runtime
        emitIf (isRuntimeDef && !localIr.contains c.name) s!"MISSING_IR_DECL: {c.name} in {mi.name}"
        emitIf (!isRuntimeDef && localIr.contains c.name) s!"SHADOWED_IR_DECL: {c.name} in {mi.name} (collides with local IR)"
    let seeds := dedupBy (·.name) allIr
    totalSeeds := totalSeeds + seeds.size
    for d in seeds do
      if !badIrExt.contains d.name && !dupIr.contains d.name && !shadowIr.contains d.name then
        let cache := if isIoIface then safeIo else safePure
        let cache' ← checkReach cache (traceStep isIoIface) #[(.ir, d.name)] ("IR_FUEL_EXHAUSTED", d.name) fun (t, h) =>
          s!"{t}: {d.name} in {mi.name} (IR calls {h})"
        if isIoIface then safeIo := cache' else safePure := cache'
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
      let depOk :=
        if forConstRef then (transDeps.get? pm).any (·.contains pt)
        else (manifest.get? pm).any (·.deps.contains pt)
      let (rm, rt) := (roleOf pkgs m, roleOf pkgs t)
      let l1Types := t.getRoot == `LeanSwe && rt == .types
      let l1Pub := l1Types || (t.getRoot == `LeanSwe && rt == .iface)
      let l2Mod := t.getRoot == `LeanSweProofs && rt == .model
      let rem := t.components.drop pt.components.length
      let topProof := t.getRoot == `LeanSweProofs && (rem == [`Proofs] || rem == [`Properties])
      depOk && match rm with
        | .types => l1Types
        | .model => l1Types || l2Mod
        | .proofs => l1Pub || l2Mod || topProof
        | _ => if m.getRoot == `LeanSwe then l1Pub else l1Pub || l2Mod
  | some _, none => !(isSharedWorldMod t && t.components.contains `Internal)
  | none, _ => !(isSharedWorldMod m && isProjectMod t && !isSharedWorldMod t)

def checkLayers (env : Environment) (manifest : HashMap Name PkgEntry)
    (transDeps : HashMap Name (HashSet Name)) (pkgs : Array Name) (projMods : Array ModInfo) : Array String :=
  (runErrM do
    let baseEdge (m t : Name) : Option String :=
      let r := t.getRoot
      let isL2 := r == `LeanSweProofs || (r != `Init && r != `Std &&
        t.components.any fun s => s == `Model || s == `Proofs || s == `Properties)
      if r != `Init && r != `Std && !isProjectMod t then some s!"FORBIDDEN_IMPORT_ROOT: {m} -> {t}"
      else if m.getRoot == `LeanSwe && isL2 then some s!"LAYER1_IMPORTS_LAYER2: {m} -> {t}"
      else if !isRootUmbrella m && isRootUmbrella t then some s!"FORBIDDEN_UMBRELLA_IMPORT: {m} -> {t}"
      else none
    let withinBad : Role → Role → Bool
      | .types, t => t != .types
      | .model, t => t != .types && t != .model
      | .impl, t => t != .types && t != .impl
      | .iface, t => t != .types && t != .impl && t != .iface
      | _, _ => false
    for mi in projMods do
      let m := mi.name
      if isRootUmbrella m then
        for c in mi.data.constants do emit s!"FORBIDDEN_UMBRELLA_DECL: {c.name} in {m}"
      else if m.getRoot == `LeanSwe then
        let rm := roleOf pkgs m
        emitIf (rm != .types && rm != .iface && rm != .impl) s!"FORBIDDEN_LAYER1_ROLE: {m}"
      for imp in mi.data.imports do
        let t := imp.module
        if let some e := baseEdge m t then emit e
        else match pkgOf pkgs m, pkgOf pkgs t with
          | some pm, some pt =>
            if pm == pt then emitIf (withinBad (roleOf pkgs m) (roleOf pkgs t)) s!"WITHIN_DAG_VIOLATION: {m} -> {t}"
            else if !(manifest.getD pm {}).extBoundary && (manifest.getD pt {}).extBoundary then
              emit s!"FORBIDDEN_PURE_TO_IO_IMPORT: {m} -> {t}"
            else if !(manifest.get? pm).any (·.deps.contains pt) then
              emit s!"UNDECLARED_CROSS_DEP: {m} -> {t} ({pt} not in {pm} deps)"
            else emitIf (!isAllowedCrossMod pkgs manifest transDeps false m t) s!"FORBIDDEN_CROSS_IMPORT: {m} -> {t}"
          | none, _ => emitIf (!isAllowedCrossMod pkgs manifest transDeps false m t) s!"FORBIDDEN_WORLD_IMPORT: {m} -> {t}"
          | some _, none => emitIf (!isAllowedCrossMod pkgs manifest transDeps false m t) s!"FORBIDDEN_CROSS_IMPORT: {m} -> {t}"
      for c in mi.data.constants do
        for r in dedupBy id (constRefs c) do
          if let some j := env.getModuleIdxFor? r then
            let t := env.header.moduleNames[j]!
            emitIf (j != mi.idx && isProjectMod t && !isAllowedCrossMod pkgs manifest transDeps true m t)
              s!"CROSS_PKG_INTERNAL_REF: {c.name} in {m} -> {r} in {t}").2

def hasPropSig (env : Environment) (root : Expr) : Option String :=
  let rec peel : Expr → List Expr → Expr × List Expr
    | .mdata _ b, args => peel b args
    | .app f a, args => peel f (a :: args)
    | fn, args => (fn, args)
  let rec go : Nat → Array (LocalContext × Expr) → Nat → Option String
    | 0, w, _ => if w.isEmpty then none else some "FORBIDDEN_LAYER1_PROOF_TYPE"
    | f + 1, w, k =>
      if h : w.size = 0 then none
      else
        let (lctx, e) := w[w.size - 1]
        let w := w.pop
        match peel e [] with
        | (.const ``autoParam _, _) => some "FORBIDDEN_LAYER1_AUTOPARAM"
        | (.const ``optParam _, [ty, dv]) =>
          match whnfPeel env 1024 lctx 0 ty with
          | none => some "FORBIDDEN_LAYER1_PROOF_TYPE"
          | some (_, .sort _) => go f ((w.push (lctx, dv)).push (lctx, ty)) k
          | some _ => go f (w.push (lctx, ty)) k
        | (.letE _ _ v b _, args) => go f (w.push (lctx, args.foldl .app (b.instantiate1 v))) k
        | (.lam _ _ b _, a :: rest) => go f (w.push (lctx, rest.foldl .app (b.instantiate1 a))) k
        | _ =>
          match Kernel.whnf env lctx e with
          | .error _ => some "FORBIDDEN_LAYER1_PROOF_TYPE"
          | .ok (.sort l) => if l.normalize == .zero then some "FORBIDDEN_LAYER1_PROOF_TYPE" else go f w k
          | .ok r =>
            let badTy : Option Bool := do
              let ty ← (Kernel.check env lctx r).toOption
              if isSortZero (← (Kernel.whnf env lctx ty).toOption) then return true
              let s ← (Kernel.check env lctx ty).toOption
              return isSortZero (← (Kernel.whnf env lctx s).toOption)
            if badTy.getD true then some "FORBIDDEN_LAYER1_PROOF_TYPE"
            else match r with
              | .forallE n d b bi | .lam n d b bi =>
                let fv : FVarId := { name := .num `_l1 k }
                go f ((w.push (lctx.mkLocalDecl fv n d bi .default, b.instantiate1 (.fvar fv))).push (lctx, d)) (k + 1)
              | .app fn a => match peel r [] with
                | (.const ``Decidable _, [p]) => match peel p [] with
                  | (.const ``Eq _, [α, x, y]) => go f (((w.push (lctx, α)).push (lctx, x)).push (lctx, y)) k
                  | _ => go f ((w.push (lctx, fn)).push (lctx, a)) k
                | _ => go f ((w.push (lctx, fn)).push (lctx, a)) k
              | _ => go f w k
  go 4096 #[({}, root)] 0

def checkLayer1NoProofs (env : Environment) (projMods : Array ModInfo) : (Nat × Nat) × Array String := runErrM do
  let mut (modN, constN) := (0, 0)
  for mi in projMods do
    let m := mi.name
    if m.getRoot != `LeanSwe then continue
    modN := modN + 1
    let isEffPrivate (c : ConstantInfo) : Bool :=
      isModPrivate m c.name && match c with
        | .ctorInfo v => isModPrivate m v.induct
        | _ => (env.getProjectionFnInfo? c.name).all fun pi =>
          match env.find? pi.ctorName with
          | some (.ctorInfo cv) => isModPrivate m cv.induct
          | _ => false
    let mut (seenMacro, privProofs) : HashSet Name × HashSet Name := ({}, {})
    let mut ctorProjs : HashMap Name (Array Name) := {}
    let mut pubSigChecks : Array (Name × Array Name) := #[]
    let mut liveRoots : Array Name := #[]
    for c in mi.data.constants do
      constN := constN + 1
      if let some pi := env.getProjectionFnInfo? c.name then
        ctorProjs := ctorProjs.alter pi.ctorName fun xs => some ((xs.getD #[]).push c.name)
      if (constRefs c).any fun r => r == ``Lean.Macro || r == ``Lean.MacroM then
        seenMacro := seenMacro.insert c.name
        emit s!"FORBIDDEN_LAYER1_MACRO: {c.name} in {m}"
      let finalSeg := match c.name with | .str _ s => s | _ => ""
      let hasRange := (declRangeExt.find? env c.name).isSome
      if finalSeg == "_autoParam" || (!hasRange && finalSeg.startsWith "_auto_" && c.type.consumeMData.isConstOf ``Lean.Syntax) then
        emit s!"FORBIDDEN_LAYER1_AUTOPARAM: {c.name} in {m}"
      else if hasRange || finalSeg == "_default" || finalSeg == "_inherited_default" then
        if isNoncomputable env c.name then emit s!"FORBIDDEN_LAYER1_NONCOMPUTABLE: {c.name} in {m}"
        else
          let priv := isEffPrivate c
          let ty0 := instLevel .zero c c.type
          let kind := classifyType env .proof ty0
          let sigTag? := hasPropSig env ty0
          let bodyTag? := match c with
            | .defnInfo dv => if kind == .typeFormer then hasPropSig env (instLevel .zero c dv.value) else none
            | _ => none
          let ctorErrs := match c with
            | .inductInfo iv => iv.ctors.toArray.filterMap fun cn =>
              if priv || (declRangeExt.find? env cn).isNone || !mi.consts.contains cn then
                match env.find? cn with
                | some ci@(.ctorInfo _) => (hasPropSig env (instLevel .zero ci ci.type)).map (cn, ·)
                | _ => some (cn, "FORBIDDEN_LAYER1_PROOF_TYPE")
              else none
            | _ => #[]
          let headTag? :=
            if (c matches .thmInfo _) || kind == .proof then some "FORBIDDEN_LAYER1_THEOREM"
            else sigTag? <|> bodyTag?
          if priv then
            emitIf (sigTag? == some "FORBIDDEN_LAYER1_AUTOPARAM" || bodyTag? == some "FORBIDDEN_LAYER1_AUTOPARAM")
              s!"FORBIDDEN_LAYER1_AUTOPARAM: {c.name} in {m}"
            for (cn, tag) in ctorErrs do
              emitIf (tag == "FORBIDDEN_LAYER1_AUTOPARAM" && ((declRangeExt.find? env cn).isNone || !mi.consts.contains cn))
                s!"FORBIDDEN_LAYER1_AUTOPARAM: {cn} in {m}"
            if headTag?.isSome || !ctorErrs.isEmpty then
              privProofs := privProofs.insert c.name
          else if let some tag := headTag? then
            emit s!"{tag}: {c.name} in {m}"
          else
            for (cn, tag) in ctorErrs do
              emit s!"{tag}: {cn} in {m}"
            let sRoots := c.type.getUsedConstants ++ match c with
              | .defnInfo dv => if carriesType env c.type then dv.value.getUsedConstants else #[]
              | .inductInfo iv => iv.ctors.foldl (init := #[]) fun acc cn =>
                acc ++ ((env.find? cn).map (·.type.getUsedConstants) |>.getD #[])
              | _ => #[]
            pubSigChecks := pubSigChecks.push (c.name, sRoots)
            if let .defnInfo dv := c then
              if kind == .runtime && !carriesType env c.type then
                liveRoots := liveRoots ++ dv.value.getUsedConstants
    if !privProofs.isEmpty then
      let sigLeakStep (n : Name) : Except Name (Array Name) :=
        if privProofs.contains n then .error n
        else match mi.consts.get? n with
          | some ci =>
            if !isEffPrivate ci then .ok #[]
            else if (ci matches .inductInfo _) || (ci matches .ctorInfo _) || (ci matches .recInfo _) || carriesType env ci.type then
              .ok (constRefs ci)
            else .ok ci.type.getUsedConstants
          | none => .ok #[]
      let mut safeSig : HashSet Name := {}
      for (pn, sRoots) in pubSigChecks do
        safeSig ← checkReach safeSig sigLeakStep sRoots pn fun h =>
          s!"FORBIDDEN_LAYER1_PRIVATE_LEAK: {pn} in {m} (leaks {h})"
      let liveNext (n : Name) := ((mi.consts.get? n).map constRefs |>.getD #[]) ++ ctorProjs.getD n #[]
      match reachSet 500000 liveNext liveRoots with
      | none => emit s!"LAYER1_PROOF_FUEL_EXHAUSTED: {m}"
      | some live =>
        for n in sortStr toString privProofs.toArray do
          emitIf (!live.contains n) s!"UNUSED_LAYER1_PRIVATE_PROOF: {n} in {m}"
    for decl in dedupBy id ((Elab.macroAttribute.ext.ext.getModuleEntries env mi.idx).map fun
        | .global e | .scoped _ e => e.declName) do
      emitIf (!seenMacro.contains decl) s!"FORBIDDEN_LAYER1_MACRO: {decl} in {m}"
  return (modN, constN)

unsafe def main (args : List String) : IO UInt32 := do
  try
    if let arg :: _ := args then throw (IO.userError s!"UNEXPECTED_ARG: {arg}")
    let (rootLib, proofsLib) : System.FilePath × System.FilePath := (".lake/build/lib/lean", "proofs/.lake/build/lib/lean")
    requireFile (rootLib / "LeanSwe.olean")
    requireFile (proofsLib / "LeanSweProofs.olean")
    let builtin ← getBuiltinSearchPath (← findSysroot)
    searchPathRef.set (builtin ++ [rootLib, proofsLib])
    let env ← importModules #[{ module := `LeanSwe }, { module := `LeanSweProofs }] {} (loadExts := false)
    let mut projMods : Array ModInfo := #[]
    for h : i in [0 : env.header.moduleNames.size] do
      let m := env.header.moduleNames[i]
      if isProjectMod m then
        if let some md := env.header.moduleData[i]? then
          let consts := md.constants.foldl (init := HashMap.emptyWithCapacity md.constants.size) fun a c => a.insert c.name c
          projMods := projMods.push { idx := i, name := m, data := md, consts }
    let hookErrs := sortStr id <| (runErrM do
      for mi in projMods do
        let inits := regularInitAttr.ext.getModuleEntries env mi.idx ++ builtinInitAttr.ext.getModuleEntries env mi.idx
        for d in dedupBy id (inits.map Prod.fst) do emit s!"FORBIDDEN_INITIALIZER: {mi.name} {d}"
        for d in dedupBy id (Compiler.LCNF.passManagerExt.getModuleEntries env mi.idx) do
          emit s!"FORBIDDEN_COMPILER_HOOK: {mi.name} cpass {d}"
        for d in dedupBy id ((Compiler.LCNF.Simp.ConstantFold.folderExt.getModuleEntries env mi.idx).map (·.folderDeclName)) do
          emit s!"FORBIDDEN_COMPILER_HOOK: {mi.name} folder {d}").2
    if !hookErrs.isEmpty then
      for e in hookErrs do IO.eprintln e
      return 1
    searchPathRef.set builtin
    enableInitializersExecution
    let envStd ← importModules #[{ module := `Init }, { module := `Std }] {} (loadExts := true)
    requireFile "scripts/package_manifest.json"
    let manifest ← IO.ofExcept (parseManifest (← IO.FS.readFile "scripts/package_manifest.json"))
    requireFile "fuzz/Fuzz/suites.json"
    let suites ← IO.ofExcept (parseSuites (← IO.FS.readFile "fuzz/Fuzz/suites.json"))
    let pkgs := sortStr toString manifest.keysArray
    let (transDeps, transErrs) := buildTransDeps manifest pkgs
    let (mMods, mErrs) := checkManifest env manifest transDeps suites pkgs
    let (impFiles, sources, impErrs) ← checkImportsAndDiscover env
    let srcErrs ← sources.foldlM (init := #[]) fun acc (p, scope) => return acc ++ (← checkSourceFile envStd p scope)
    let (externs, extAttrErrs) := collectExterns env manifest pkgs projMods
    let (hConsts, hErrs) := checkHonesty env externs projMods
    let (irSeeds, irErrs) := checkExternAndIr env manifest pkgs externs projMods
    let lErrs := transErrs ++ checkLayers env manifest transDeps pkgs projMods
    let ((l1Mods, l1Consts), l1Errs) := checkLayer1NoProofs env projMods
    let mut ok := true
    for (lbl, es) in #[
        (s!"CHECK_MANIFEST: packages={manifest.size} modules={mMods}", mErrs),
        (s!"CHECK_IMPORTS_COMPLETE: files={impFiles}", impErrs),
        (s!"CHECK_SOURCE: files={sources.size}", srcErrs),
        (s!"CHECK_HONESTY: modules={projMods.size} constants={hConsts}", hErrs),
        (s!"CHECK_EXTERN: modules={projMods.size} externs={externs.size} ir_seeds={irSeeds}", extAttrErrs ++ irErrs),
        (s!"CHECK_LAYERS: modules={projMods.size}", lErrs),
        (s!"CHECK_LAYER1_NO_PROOFS: modules={l1Mods} constants={l1Consts}", l1Errs)] do
      IO.println s!"{lbl} errors={es.size}"
      for e in es do IO.eprintln e
      if !es.isEmpty then ok := false
    if ok then IO.println "ALL_CHECKS: ok"; return 0
    return 1
  catch e =>
    IO.eprintln e
    return 1
