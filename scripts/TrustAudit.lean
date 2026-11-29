import Lean

/-!
Slim `.olean` trust-boundary and daily fuzz-log audit (`scripts/TrustAudit.lean`).
Enforces: fail-closed CLI & required `.olean`s; complete `Core`/`LeanSwe`/`LeanSweProofs` import
coverage & manifest parity/DAG; standard axioms only, zero custom axioms/`@[export]`/`@[csimp]`/
`unsafe`/`@[implemented_by]` (except Lean 4.36 `*.ctorIdx` -> `*.ctorIdx._impl`), strict `@[extern]`
boundaries, and daily `--require-fuzz-equiv` coverage logs.
-/

open Lean Meta

private def allowedAxioms : Std.HashSet Name :=
  ({} : Std.HashSet Name).insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound
private def roleMarkers : Array String := #["Types", "Interface", "Impl", "SysBridge"]
private def allowedManifestKeys : Array String :=
  #["kind", "purity", "deps", "external_boundary", "fuzz_suite", "spec_style", "unmodeled_pure_ops"]

private structure CliCfg where
  selfTest : Bool := false
  rootLib? : Option System.FilePath := none
  proofsLib? : Option System.FilePath := none
  nonce? : Option String := none
  requireFuzz : Bool := false
  covLogs : Array System.FilePath := #[]
  repoDir : System.FilePath := "."

private def parseArgs (args : List String) : Except String CliCfg := do
  let bad (v : String) := v.trimAscii.toString.isEmpty || v.startsWith "-"
  let rec go (cfg : CliCfg) (hasRepo : Bool) : List String → Except String CliCfg
    | [] => .ok cfg
    | "--self-test" :: r => go { cfg with selfTest := true } hasRepo r
    | "--require-fuzz-equiv" :: r => go { cfg with requireFuzz := true } hasRepo r
    | "--root-lib" :: v :: r => if bad v then throw "MISSING_VALUE: --root-lib" else go { cfg with rootLib? := some ⟨v⟩ } hasRepo r
    | "--proofs-lib" :: v :: r => if bad v then throw "MISSING_VALUE: --proofs-lib" else go { cfg with proofsLib? := some ⟨v⟩ } hasRepo r
    | "--nonce" :: v :: r => if bad v then throw "MISSING_VALUE: --nonce" else go { cfg with nonce? := some v } hasRepo r
    | "--coverage-log" :: v :: r => if bad v then throw "MISSING_VALUE: --coverage-log" else go { cfg with covLogs := cfg.covLogs.push ⟨v⟩ } hasRepo r
    | arg :: r =>
      if arg == "--root-lib" || arg == "--proofs-lib" || arg == "--nonce" || arg == "--coverage-log" then throw s!"MISSING_VALUE: {arg}"
      else if arg.startsWith "-" then throw s!"UNKNOWN_FLAG: {arg}"
      else if !hasRepo then go { cfg with repoDir := ⟨arg⟩ } true r
      else throw s!"UNEXPECTED_ARG: {arg}"
  let cfg ← go {} false args
  if cfg.selfTest then
    if args != ["--self-test"] then throw "CONFLICTING_FLAGS: --self-test cannot be combined with other arguments"
  else
    if (!cfg.covLogs.isEmpty || cfg.requireFuzz) && cfg.nonce?.isNone then throw "MISSING_NONCE: --coverage-log/--require-fuzz-equiv require --nonce"
    if cfg.requireFuzz && cfg.covLogs.isEmpty then throw "MISSING_COVERAGE_LOG: --require-fuzz-equiv requires >= 1 --coverage-log"
  return cfg

private structure PkgEntry where
  deps : Array Name := #[]
  extBoundary : Bool := false
  fuzzSuite? : Option String := none
  deriving Inhabited

private def isValidPkgKey (s : String) : Bool :=
  let segs := s.splitOn "."
  segs.length >= 2 && segs.head? == some "LeanSwe" && segs.all fun seg => !seg.isEmpty && seg.all fun c => c.isAlphanum || c == '_'
private def discoverKnownPkgs (leanSweMods : Array Name) : Std.HashSet Name :=
  leanSweMods.foldl (init := {}) fun pkgs m => match m with
    | .str p seg => if p.getRoot == `LeanSwe && roleMarkers.contains seg && p != `LeanSwe && !p.components.any (fun c => c.isStr && roleMarkers.contains c.getString!) then pkgs.insert p else pkgs
    | _ => pkgs
private def normalizeProofMod : Name → Name
  | .str p s => if p == .anonymous && s == "LeanSweProofs" then `LeanSwe else Name.str (normalizeProofMod p) s
  | .num p n => Name.num (normalizeProofMod p) n | .anonymous => .anonymous
private def mapModToPkg? (manifestPkgs : Array Name) (m : Name) : Option Name :=
  let mc := (normalizeProofMod m).components
  (manifestPkgs.foldl (init := (none : Option (Nat × Name))) fun best p =>
    let pc := p.components
    if pc.length <= mc.length && mc.take pc.length == pc && best.all (pc.length > ·.1) then some (pc.length, p) else best).map Prod.snd

private def parseSuitesJson (raw : String) : Except String (Std.HashSet String) := do
  let j ← Lean.Json.parse raw |>.mapError (s!"MALFORMED_SUITES_JSON: {·}")
  let .ok (.obj kvs) := j.getObjVal? "suites" | throw "MALFORMED_SUITES_JSON: missing 'suites' object"
  kvs.foldlM (init := {}) fun out k v => match v with | .obj _ => pure (out.insert k) | _ => throw s!"MALFORMED_SUITES_JSON: suite '{k}' must be object"
private def parseManifestJson (raw : String) : Except String (Std.HashMap Name PkgEntry) := do
  let j ← Lean.Json.parse raw |>.mapError (s!"MALFORMED_MANIFEST: {·}")
  let .obj rootObj := j | throw "MALFORMED_MANIFEST: root must be object"
  for (rk, _) in rootObj do if rk != "version" && rk != "packages" then throw s!"MALFORMED_MANIFEST: unknown root key '{rk}'"
  let .ok (.obj kvs) := j.getObjVal? "packages" | throw "MALFORMED_MANIFEST: missing 'packages' object"
  if kvs.isEmpty then throw "MALFORMED_MANIFEST: 'packages' object must be non-empty"
  kvs.foldlM (init := {}) fun out k v => do
    if !isValidPkgKey k then throw s!"MALFORMED_MANIFEST: invalid package name '{k}'"
    let .obj entryObj := v | throw s!"MALFORMED_MANIFEST: '{k}' must be object"
    for (fk, _) in entryObj do if !allowedManifestKeys.contains fk then throw s!"MALFORMED_MANIFEST: '{k}' unknown key '{fk}'"
    let .ok eb := v.getObjValAs? Bool "external_boundary" | throw s!"MALFORMED_MANIFEST: '{k}' missing bool 'external_boundary'"
    let .ok (.arr depArr) := v.getObjVal? "deps" | throw s!"MALFORMED_MANIFEST: '{k}' missing array 'deps'"
    let deps ← depArr.mapM fun d => do
      let .ok ds := d.getStr? | throw s!"MALFORMED_MANIFEST: '{k}' non-string dep"
      if !isValidPkgKey ds then throw s!"MALFORMED_MANIFEST: '{k}' invalid dep '{ds}'" else pure ds.toName
    let fuzzSuite? ← match v.getObjVal? "fuzz_suite" with
      | .error _ => pure none
      | .ok fv =>
        let .ok fs := fv.getStr? | throw s!"MALFORMED_MANIFEST: '{k}' non-string 'fuzz_suite'"
        if fs.isEmpty || fs.trimAscii.toString != fs then throw s!"MALFORMED_MANIFEST: '{k}' invalid 'fuzz_suite'" else pure (some fs)
    return out.insert k.toName { deps, extBoundary := eb, fuzzSuite? }

private partial def hasCycleFrom (manifest : Std.HashMap Name PkgEntry) (node : Name)
    (colors : Std.HashMap Name UInt8) : Bool × Std.HashMap Name UInt8 :=
  match colors.getD node 0 with
  | 1 => (true, colors) | 2 => (false, colors)
  | _ =>
    let (cycled, c1) := ((manifest.get? node).map (·.deps) |>.getD #[]).foldl
      (init := (false, colors.insert node 1)) fun (hit, st) d => if hit then (true, st) else hasCycleFrom manifest d st
    (cycled, if cycled then c1 else c1.insert node 2)
private def checkManifestParityAndGraph (knownPkgs : Std.HashSet Name) (compiledLeanSweMods : Array Name)
    (manifest : Std.HashMap Name PkgEntry) (validSuites : Std.HashSet String) : Array String := Id.run do
  let mut (errs, colors) := ((#[] : Array String), ({} : Std.HashMap Name UInt8))
  let manifestPkgs := manifest.toList.toArray.map Prod.fst |>.qsort (·.toString < ·.toString)
  for p in manifestPkgs do
    if !knownPkgs.contains p then errs := errs.push s!"ORPHAN_MANIFEST_PKG: {p}"
    let entry := manifest.getD p {}
    for d in entry.deps do
      if d == p then errs := errs.push s!"SELF_DEP: {p}" else if !manifest.contains d then errs := errs.push s!"UNKNOWN_DEP: {p} -> {d}"
    if let some s := entry.fuzzSuite? then if !validSuites.contains s then errs := errs.push s!"UNKNOWN_FUZZ_SUITE: {p} -> '{s}'"
    let (cycled, nextColors) := hasCycleFrom manifest p colors; colors := nextColors
    if cycled then errs := errs.push s!"DEP_CYCLE: {p}"
  for kp in knownPkgs.toArray.qsort (·.toString < ·.toString) do if !manifest.contains kp then errs := errs.push s!"MISSING_MANIFEST_PKG: {kp}"
  for m in compiledLeanSweMods.qsort (·.toString < ·.toString) do if (mapModToPkg? manifestPkgs m).isNone then errs := errs.push s!"UNDECLARED_MODULE_PKG: {m}"
  return errs

private def isProjectMod (m : Name) : Bool := m.getRoot == `Core || m.getRoot == `LeanSwe || m.getRoot == `LeanSweProofs
private def isCompilerCtorIdx (env : Environment) (n : Name) : Bool :=
  (Lean.declRangeExt.find? env n).isNone && match n with | .str p "ctorIdx" => p != .anonymous | _ => false
private def isCompilerCtorIdxImpl (env : Environment) (n : Name) : Bool :=
  (Lean.declRangeExt.find? env n).isNone && match n with | .str (.str p "ctorIdx") "_impl" => p != .anonymous | _ => false
private def hasValidLeansweExternSyms (ed : ExternAttrData) : Bool :=
  !ed.entries.isEmpty && ed.entries.all fun
    | .standard b s => (b == `all || b == `c) && s.startsWith "leanswe_" && s.length > 8 && s.all fun c => c.isAlphanum || c == '_'
    | _ => false

private structure AxCache where
  safe : Std.HashSet Name := {}
  bad : Std.HashMap Name Name := {}

private def findBadAxiom (env : Environment) (start : Name) : StateM AxCache (Option Name) := do
  let st ← get
  if allowedAxioms.contains start || st.safe.contains start then return none
  if let some b := st.bad.get? start then return some b
  let mut (work, seen, bad?) := (#[start], ({} : Std.HashSet Name), (none : Option Name))
  while !work.isEmpty && bad?.isNone do
    let cur := work.back!; work := work.pop
    if allowedAxioms.contains cur || st.safe.contains cur || seen.contains cur then continue
    if let some b := st.bad.get? cur then bad? := some b; break
    seen := seen.insert cur
    let some ci := env.find? cur | do bad? := some cur; break
    if ci matches .axiomInfo _ then bad? := some cur; break
    let valUsed := match ci with | .defnInfo v => v.value.getUsedConstants | .thmInfo v => v.value.getUsedConstants | .opaqueInfo v => v.value.getUsedConstants | _ => #[]
    let extra : Array Name := match ci with | .ctorInfo v => #[v.induct] | .recInfo v => v.all.toArray | .inductInfo v => (v.all ++ v.ctors).toArray | _ => #[]
    for u in ci.type.getUsedConstants ++ valUsed ++ extra do if !seen.contains u && !st.safe.contains u then work := work.push u
  if let some b := bad? then modify fun s => { s with bad := s.bad.insert start b }; return some b
  modify fun s => { s with safe := seen.fold (init := s.safe) fun acc n => acc.insert n }; return none

private def isIoOrBaseIoRet (ty : Expr) : MetaM Bool :=
  forallTelescopeReducing ty fun xs ret => do
    let r := (← whnf ret).consumeMData
    let lastWorld ← if h : xs.size > 0 then
        let lt := (← withTransparency .reducible (whnf (← inferType xs[xs.size - 1]))).consumeMData
        pure (lt.isConstOf ``IO.RealWorld || (lt.isAppOfArity ``Void 1 && (lt.getArg! 0).consumeMData.isConstOf ``IO.RealWorld))
      else pure false
    return lastWorld &&
      ((r.isAppOfArity ``EST.Out 3 && (r.getArg! 0).consumeMData.isConstOf ``IO.Error && (r.getArg! 1).consumeMData.isConstOf ``IO.RealWorld) ||
       (r.isAppOfArity ``ST.Out 2 && (r.getArg! 0).consumeMData.isConstOf ``IO.RealWorld))

private def validateCoverageLogs (nonce : String) (requireFuzz : Bool) (manifest : Std.HashMap Name PkgEntry)
    (logs : Array (String × String)) (validErrHit : Name → Name → Bool := fun _ _ => true) : Array String := Id.run do
  let mut (errs, passing, errHitsN) := ((#[] : Array String), ({} : Std.HashSet Name), (0 : Nat))
  let clean (s : String) := !s.isEmpty && s.trimAscii.toString == s
  for (label, txt) in logs do
    let lines := (txt.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    if lines.length < 2 || lines.head? != some s!"{nonce}|LOG_INIT" || lines.getLast? != some s!"{nonce}|LOG_CLOSE" then
      errs := errs.push s!"INVALID_LOG_FRAMING: {label}"; continue
    for ln in (lines.drop 1).dropLast do
      match ln.splitOn "|" with
      | [n, "ERR_HIT", op, kind, mode] =>
        if n != nonce || !clean op || !clean kind || !(mode == "real" || mode == "fault_injected" || mode == "mocked") then
          errs := errs.push s!"INVALID_ERR_HIT: {label}: {ln}"
        else if !validErrHit op.toName kind.toName then errs := errs.push s!"UNKNOWN_ERR_HIT_SYMBOL: {label}: {op}/{kind}"
        else errHitsN := errHitsN + 1
      | [n, "FUZZ_EQUIV", pkg, suite, stepsStr, bucketsStr, okField] =>
        let buckets? := match bucketsStr.splitOn "/" with
          | [hS, tS] => match hS.toNat?, tS.toNat? with | some h, some t => if h <= t then some (h, t) else none | _, _ => none
          | _ => none
        let ok? := if okField == "ok=true" then some true else if okField == "ok=false" then some false else none
        match stepsStr.toNat?, buckets?, ok? with
        | some steps, some (hit, tot), some okVal =>
          if n != nonce || !clean pkg || !clean suite then errs := errs.push s!"INVALID_FUZZ_EQUIV: {label}: {ln}"
          else if !okVal then errs := errs.push s!"FUZZ_EQUIV_FAILED: {pkg} ({suite})"
          else if !(steps > 0 && tot > 0 && hit == tot) then errs := errs.push s!"FUZZ_EQUIV_INCOMPLETE: {pkg} ({suite}) steps={steps} {hit}/{tot}"
          else if (manifest.get? pkg.toName).bind (·.fuzzSuite?) == some suite then passing := passing.insert pkg.toName
        | _, _, _ => errs := errs.push s!"MALFORMED_FUZZ_EQUIV: {label}: {ln}"
      | _ => errs := errs.push s!"MALFORMED_LOG_LINE: {label}: {ln}"
  if requireFuzz then
    let req := manifest.toList.toArray.filterMap (fun (p, e) => e.fuzzSuite?.map (p, ·)) |>.qsort (·.1.toString < ·.1.toString)
    if req.isEmpty then errs := errs.push "NO_MANIFEST_FUZZ_SUITES: --require-fuzz-equiv requires >= 1 manifest fuzz_suite"
    if errHitsN == 0 then errs := errs.push "EMPTY_COVERAGE_ERR_HITS: no ERR_HIT records observed"
    for (p, s) in req do if !passing.contains p then errs := errs.push s!"MISSING_FUZZ_EQUIV: {p} (suite={s})"
  return errs

private def buildTransImps (env : Environment) (root : Name) : Std.HashSet Name := Id.run do
  let mut adj : Std.HashMap Name (Array Name) := {}
  for h : i in [0 : env.header.moduleNames.size] do
    if let some md := env.header.moduleData[i]? then adj := adj.insert env.header.moduleNames[i] (md.imports.map (·.module))
  let mut (work, seen) := (#[root], ({} : Std.HashSet Name))
  while !work.isEmpty do
    let cur := work.back!; work := work.pop
    if !seen.contains cur then
      seen := seen.insert cur
      for nxt in adj.getD cur #[] do if !seen.contains nxt then work := work.push nxt
  return seen
private def modNameOfFile (rootDir entry : System.FilePath) (rootMod : Name) : Name :=
  ((entry.withExtension "").components.drop rootDir.components.length).foldl
    (fun acc seg => if seg == "." || seg.isEmpty then acc else Name.str acc seg) rootMod

private def runSelfTest : IO UInt32 := do
  let hasErr (es : Array String) (pfx : String) := es.any (·.startsWith pfx)
  let validJson := "{\"version\":1,\"packages\":{\"LeanSwe.A\":{\"kind\":\"model\",\"purity\":\"pure\",\"deps\":[],\"external_boundary\":false,\"fuzz_suite\":\"sa\",\"spec_style\":\"pure_eq\",\"unmodeled_pure_ops\":[]},\"LeanSwe.B\":{\"deps\":[\"LeanSwe.A\"],\"external_boundary\":true}}}"
  let cycJson := "{\"packages\":{\"LeanSwe.A\":{\"deps\":[\"LeanSwe.B\"],\"external_boundary\":false},\"LeanSwe.B\":{\"deps\":[\"LeanSwe.A\"],\"external_boundary\":false}}}"
  let selfJson := "{\"packages\":{\"LeanSwe.A\":{\"deps\":[\"LeanSwe.A\"],\"external_boundary\":false}}}"
  let (suites, mods, modsA) := (({} : Std.HashSet String).insert "sa", #[`LeanSwe.A.Types, `LeanSwe.A.Interface, `LeanSwe.B.Types, `LeanSweProofs.A.Proofs], #[`LeanSwe.A.Types])
  let (known, knownA) := (discoverKnownPkgs mods, discoverKnownPkgs modsA)
  let logOk := "tok|LOG_INIT\ntok|ERR_HIT|LeanSwe.A.op|LeanSwe.A.Err.e|real\ntok|FUZZ_EQUIV|LeanSwe.A|sa|100|4/4|ok=true\ntok|LOG_CLOSE\n"
  let mut checks : Array (String × Bool) := #[
    ("args_valid", (parseArgs ["--root-lib", "r", "--proofs-lib", "p", "--nonce", "n1", "--require-fuzz-equiv", "--coverage-log", "a.log", "."]).isOk),
    ("args_selftest_only", (parseArgs ["--self-test"]).isOk), ("args_selftest_mixed", !(parseArgs ["--self-test", "--nonce", "n1"]).isOk),
    ("args_unknown_flag", !(parseArgs ["--bogus"]).isOk), ("args_flag_as_val", !(parseArgs ["--nonce", "--require-fuzz-equiv"]).isOk),
    ("args_missing_nonce", !(parseArgs ["--require-fuzz-equiv", "--coverage-log", "a.log"]).isOk), ("args_missing_log", !(parseArgs ["--nonce", "n1", "--require-fuzz-equiv"]).isOk),
    ("manifest_empty", !(parseManifestJson "{\"packages\":{}}").isOk), ("manifest_unknown_key", !(parseManifestJson "{\"packages\":{\"LeanSwe.A\":{\"deps\":[],\"external_boundary\":false,\"fuzz_suites\":\"sa\"}}}").isOk),
    ("extern_cpp_rejected", !hasValidLeansweExternSyms { entries := [.standard `cpp "leanswe_foo"] }), ("extern_all_ok", hasValidLeansweExternSyms { entries := [.standard `all "leanswe_foo"] })]
  match parseManifestJson validJson with
  | .error _ => checks := checks.push ("manifest_parse", false)
  | .ok m => checks := checks ++ #[
      ("manifest_valid", (checkManifestParityAndGraph known mods m suites).isEmpty),
      ("manifest_undeclared_mod", hasErr (checkManifestParityAndGraph known (mods.push `LeanSwe.Rogue.Foo) m suites) "UNDECLARED_MODULE_PKG:"),
      ("manifest_undeclared_proof_mod", hasErr (checkManifestParityAndGraph known (mods.push `LeanSweProofs.Rogue.Proofs) m suites) "UNDECLARED_MODULE_PKG:"),
      ("manifest_orphan", hasErr (checkManifestParityAndGraph (known.erase `LeanSwe.B) mods m suites) "ORPHAN_MANIFEST_PKG:"),
      ("manifest_bad_suite", hasErr (checkManifestParityAndGraph known mods m {}) "UNKNOWN_FUZZ_SUITE:"),
      ("fuzz_ok", (validateCoverageLogs "tok" true m #[("ok", logOk)]).isEmpty),
      ("fuzz_wrong_nonce", hasErr (validateCoverageLogs "other" true m #[("bad", logOk)]) "INVALID_LOG_FRAMING:"),
      ("fuzz_missing_close", hasErr (validateCoverageLogs "tok" true m #[("bad", "tok|LOG_INIT\ntok|FUZZ_EQUIV|LeanSwe.A|sa|100|4/4|ok=true\n")]) "INVALID_LOG_FRAMING:"),
      ("fuzz_partial_buckets", hasErr (validateCoverageLogs "tok" true m #[("bad", "tok|LOG_INIT\ntok|ERR_HIT|Op|K|real\ntok|FUZZ_EQUIV|LeanSwe.A|sa|100|2/4|ok=true\ntok|LOG_CLOSE\n")]) "FUZZ_EQUIV_INCOMPLETE:"),
      ("fuzz_wrong_suite", hasErr (validateCoverageLogs "tok" true m #[("bad", "tok|LOG_INIT\ntok|ERR_HIT|Op|K|real\ntok|FUZZ_EQUIV|LeanSwe.A|sb|100|4/4|ok=true\ntok|LOG_CLOSE\n")]) "MISSING_FUZZ_EQUIV:"),
      ("fuzz_padded_err", hasErr (validateCoverageLogs "tok" true m #[("bad", "tok|LOG_INIT\ntok|ERR_HIT| Op |Kind|real\ntok|FUZZ_EQUIV|LeanSwe.A|sa|100|4/4|ok=true\ntok|LOG_CLOSE\n")]) "INVALID_ERR_HIT:"),
      ("fuzz_no_err_hits", hasErr (validateCoverageLogs "tok" true m #[("bad", "tok|LOG_INIT\ntok|FUZZ_EQUIV|LeanSwe.A|sa|100|4/4|ok=true\ntok|LOG_CLOSE\n")]) "EMPTY_COVERAGE_ERR_HITS:")]
  match parseManifestJson cycJson, parseManifestJson selfJson with
  | .ok cm, .ok sm => checks := checks ++ #[
      ("manifest_cycle", hasErr (checkManifestParityAndGraph known mods cm suites) "DEP_CYCLE:"),
      ("manifest_self_dep", hasErr (checkManifestParityAndGraph knownA modsA sm suites) "SELF_DEP:"),
      ("fuzz_no_suites", hasErr (validateCoverageLogs "tok" true cm #[("ok", "tok|LOG_INIT\ntok|ERR_HIT|Op|K|real\ntok|LOG_CLOSE\n")]) "NO_MANIFEST_FUZZ_SUITES:")]
  | _, _ => checks := checks.push ("manifest_cycle_parse", false)
  let failed := checks.filter (!·.2)
  for (name, _) in failed do IO.eprintln s!"SELF_TEST_FAIL: {name}"
  if failed.isEmpty then IO.println s!"TRUST_AUDIT_SELF_TEST: ok ({checks.size} checks)"; return 0 else return 1

/-- Audit compiled `.olean` soundness, manifest parity, `@[extern]` boundary, and fuzz logs. -/
unsafe def main (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args with | .ok c => pure c | .error e => IO.eprintln e; return 1
  if cfg.selfTest then return ← runSelfTest
  let (rootLib, proofsLib) := (cfg.rootLib?.getD (cfg.repoDir / ".lake" / "build" / "lib" / "lean"), cfg.proofsLib?.getD (cfg.repoDir / "proofs" / ".lake" / "build" / "lib" / "lean"))
  let (manifestPath, suitesPath) := (cfg.repoDir / "scripts" / "package_manifest.json", cfg.repoDir / "harness" / "Fuzz" / "suites.json")
  for p in #[rootLib / "LeanSwe.olean", proofsLib / "LeanSweProofs.olean", manifestPath, suitesPath] do unless ← p.pathExists do IO.eprintln s!"MISSING_REQUIRED_FILE: {p}"; return 1
  for d in #[cfg.repoDir / "Core", cfg.repoDir / "LeanSwe", cfg.repoDir / "proofs" / "LeanSweProofs"] do unless ← d.isDir do IO.eprintln s!"MISSING_SOURCE_DIR: {d}"; return 1
  let manifest ← match parseManifestJson (← IO.FS.readFile manifestPath) with | .ok m => pure m | .error e => IO.eprintln e; return 1
  let validSuites ← match parseSuitesJson (← IO.FS.readFile suitesPath) with | .ok s => pure s | .error e => IO.eprintln e; return 1
  Lean.enableInitializersExecution; Lean.searchPathRef.set ([rootLib, proofsLib] ++ (← Lean.getBuiltinSearchPath (← findSysroot)))
  let env ← importModules #[{ module := `LeanSwe }, { module := `LeanSweProofs }] {} (loadExts := true)
  let (leanSweImps, proofsImps) := (buildTransImps env `LeanSwe, buildTransImps env `LeanSweProofs)
  let mut errors : Array String := #[]
  for (dir, rootMod, imps) in #[(cfg.repoDir / "Core", `Core, leanSweImps),
      (cfg.repoDir / "LeanSwe", `LeanSwe, leanSweImps), (cfg.repoDir / "proofs" / "LeanSweProofs", `LeanSweProofs, proofsImps)] do
    for entry in (← System.FilePath.walkDir dir) do
      if entry.extension == some "lean" && !(← entry.isDir) then
        let m := modNameOfFile dir entry rootMod
        if !imps.contains m then errors := errors.push s!"UNIMPORTED_MODULE: {entry} ({m})"
  let compiledLeanSweMods := env.header.moduleNames.filter fun m => m.getRoot == `LeanSwe && m != `LeanSwe
  let compiledProjMods := env.header.moduleNames.filter fun m => (m.getRoot == `LeanSwe && m != `LeanSwe) || (m.getRoot == `LeanSweProofs && m != `LeanSweProofs)
  let manifestPkgs := manifest.toList.toArray.map Prod.fst |>.qsort (·.toString < ·.toString)
  errors := errors ++ checkManifestParityAndGraph (discoverKnownPkgs compiledLeanSweMods) compiledProjMods manifest validSuites
  let csimpMap := (Lean.Compiler.CSimp.ext.getState env).map
  let ctx : Core.Context := { fileName := "<TrustAudit>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 8192 }
  let ((soundErrs, modCount, extCount), _) ← (Meta.MetaM.run' do
    let mut (errs, axCache, modsN, extN) := ((#[] : Array String), ({} : AxCache), (0 : Nat), (0 : Nat))
    for h : i in [0 : env.header.moduleNames.size] do
      let m := env.header.moduleNames[i]; if !isProjectMod m then continue
      modsN := modsN + 1
      if !(Lean.Compiler.CSimp.ext.ext.getModuleEntries env i).isEmpty then errs := errs.push s!"FORBIDDEN_CSIMP: module {m}"
      let some md := env.header.moduleData[i]? | continue
      for c in md.constants do
        if c matches .axiomInfo _ then errs := errs.push s!"CUSTOM_AXIOM: {c.name} in {m}"
        if (Lean.getExportNameFor? env c.name).isSome then errs := errs.push s!"FORBIDDEN_EXPORT: {c.name} in {m}"
        if csimpMap.contains c.name then errs := errs.push s!"FORBIDDEN_CSIMP: {c.name} in {m}"
        if c.isUnsafe && !isCompilerCtorIdxImpl env c.name then errs := errs.push s!"FORBIDDEN_UNSAFE: {c.name} in {m}"
        if let some impl := Lean.Compiler.getImplementedBy? env c.name then
          if !(isCompilerCtorIdx env c.name && impl == Name.str c.name "_impl" && isCompilerCtorIdxImpl env impl) then
            errs := errs.push s!"FORBIDDEN_IMPLEMENTED_BY: {c.name} -> {impl} in {m}"
        let (badAx?, nextCache) := (findBadAxiom env c.name).run axCache; axCache := nextCache
        if let some b := badAx? then errs := errs.push s!"UNALLOWED_AXIOM: {c.name} in {m} uses {b}"
        if let some ed := getExternAttrData? env c.name then
          extN := extN + 1
          let okExt ← match if m.getRoot == `LeanSwe then mapModToPkg? manifestPkgs m else none with
            | some pkg =>
              if (manifest.get? pkg).map (·.extBoundary) == some true && m == Name.str pkg "Interface" &&
                  Lean.privatePrefix? c.name == some (Name.mkNum (Lean.privateHeader ++ m) 0) && (c matches .opaqueInfo _) &&
                  !env.contains (Name.str c.name "_unsafe_rec") && hasValidLeansweExternSyms ed then isIoOrBaseIoRet c.type else pure false
            | none => pure false
          if !okExt then errs := errs.push s!"INVALID_EXTERN: {c.name} in {m}"
    return (errs, modsN, extN)).toIO ctx { env }
  errors := errors ++ soundErrs
  if !cfg.covLogs.isEmpty then
    let mut loaded : Array (String × String) := #[]
    for lp in cfg.covLogs do
      if ← lp.pathExists then loaded := loaded.push (lp.toString, ← IO.FS.readFile lp) else errors := errors.push s!"MISSING_COVERAGE_LOG: {lp}"
    let checkHit (op kind : Name) : Bool := env.contains op && match env.find? kind with | some (.ctorInfo _) => true | _ => false
    errors := errors ++ validateCoverageLogs (cfg.nonce?.getD "") cfg.requireFuzz manifest loaded checkHit
  IO.println s!"TRUST_AUDIT: modules={modCount} packages={manifest.size} externs={extCount} errors={errors.size}"
  if errors.isEmpty then return 0
  for e in errors do IO.eprintln e
  return 1
