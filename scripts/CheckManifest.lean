import AuditCommon

/-!
Validate `scripts/package_manifest.json` and `harness/Fuzz/suites.json` against compiled
`LeanSwe` and `LeanSweProofs` modules. Enforces package discovery parity, module ownership
(exempting the package-independent `LeanSweProofs.World` namespace and reserving `LeanSwe.World`),
strict `LeanSwe.Io.*` (`external_boundary == true`) and `LeanSwe.Pure.*`
(`external_boundary == false`) partitioning, acyclic unique dependencies, 1-to-1 `fuzz_suite`
ownership (no duplicates or unreferenced suites), and a compiled `Model` module for every
`external_boundary == true` package.
-/

open Lean

private def roleMarkers : Array String := #["Types", "Interface", "Impl"]

private def parseSuitesJson (raw : String) : Except String (Std.HashSet String) := do
  let j ← Lean.Json.parse raw |>.mapError (s!"MALFORMED_SUITES_JSON: {·}")
  let .obj rootObj := j | throw "MALFORMED_SUITES_JSON: root must be object"
  for (rk, _) in rootObj do
    if rk != "suites" then throw s!"MALFORMED_SUITES_JSON: unknown root key '{rk}'"
  let .ok (.obj kvs) := j.getObjVal? "suites"
    | throw "MALFORMED_SUITES_JSON: missing 'suites' object"
  kvs.foldlM (init := {}) fun out k v => do
    if !AuditCommon.isValidSuiteKey k then
      throw s!"MALFORMED_SUITES_JSON: invalid suite name '{k}'"
    match v with
    | .obj _ => pure (out.insert k)
    | _ => throw s!"MALFORMED_SUITES_JSON: suite '{k}' must be object"

private def loadSuites (path : System.FilePath := "harness/Fuzz/suites.json") :
    IO (Except String (Std.HashSet String)) := do
  try
    AuditCommon.requireFile path
    return parseSuitesJson (← IO.FS.readFile path)
  catch e =>
    return .error e.toString

private def discoverKnownPkgs (leanSweMods : Array Name) : Std.HashSet Name :=
  leanSweMods.foldl (init := {}) fun pkgs m =>
    match m with
    | .str p seg =>
      let hasRolePrefix := p.components.any fun
        | .str _ s => roleMarkers.contains s
        | _ => false
      if p.getRoot == `LeanSwe && p != `LeanSwe && roleMarkers.contains seg && !hasRolePrefix then
        pkgs.insert p
      else pkgs
    | _ => pkgs

private partial def hasCycleFrom (manifest : Std.HashMap Name AuditCommon.PkgEntry) (node : Name)
    (colors : Std.HashMap Name UInt8) : Bool × Std.HashMap Name UInt8 :=
  match colors.getD node 0 with
  | 1 => (true, colors)
  | 2 => (false, colors)
  | _ =>
    let deps := (manifest.get? node).map (·.deps) |>.getD #[]
    let (cycled, nextColors) :=
      deps.foldl (init := (false, colors.insert node 1)) fun (hit, st) d =>
        if hit then (true, st) else hasCycleFrom manifest d st
    (cycled, if cycled then nextColors else nextColors.insert node 2)

private def checkParityAndGraph (knownPkgs : Std.HashSet Name) (projMods : Array Name)
    (manifest : Std.HashMap Name AuditCommon.PkgEntry) (validSuites : Std.HashSet String) :
    Array String := Id.run do
  let mut errs : Array String := #[]
  let mut colors : Std.HashMap Name UInt8 := {}
  let mut suiteOwners : Std.HashMap String Name := {}
  let mut extSuites : Std.HashSet String := {}
  let projModSet : Std.HashSet Name := projMods.foldl (init := {}) fun s m => s.insert m
  let manifestPkgs := manifest.keysArray.qsort (·.toString < ·.toString)
  for p in manifestPkgs do
    if p.components.take 2 == [`LeanSwe, `World] then
      errs := errs.push s!"RESERVED_WORLD_PKG: {p}"
    else if !AuditCommon.isPurePkg p && !AuditCommon.isIoPkg p then
      errs := errs.push
        s!"INVALID_BOUNDARY_NAMESPACE: {p} (must be under LeanSwe.Pure or LeanSwe.Io)"
    if !knownPkgs.contains p then errs := errs.push s!"ORPHAN_MANIFEST_PKG: {p}"
    let entry := manifest.getD p {}
    if AuditCommon.isPurePkg p && entry.extBoundary then
      errs := errs.push s!"INVALID_BOUNDARY_NAMESPACE: {p} (Pure forbids external_boundary=true)"
    if AuditCommon.isIoPkg p && !entry.extBoundary then
      errs := errs.push s!"INVALID_BOUNDARY_NAMESPACE: {p} (Io requires external_boundary=true)"
    let mut seenDeps : Std.HashSet Name := {}
    for d in entry.deps do
      if seenDeps.contains d then errs := errs.push s!"DUP_DEP: {p} -> {d}"
      else
        seenDeps := seenDeps.insert d
        if d == p then errs := errs.push s!"SELF_DEP: {p}"
        else if !manifest.contains d then errs := errs.push s!"UNKNOWN_DEP: {p} -> {d}"
    match entry.fuzzSuite? with
    | some s =>
      if !validSuites.contains s then errs := errs.push s!"UNKNOWN_FUZZ_SUITE: {p} -> '{s}'"
      match suiteOwners.get? s with
      | some prev => errs := errs.push s!"DUPLICATE_FUZZ_SUITE: '{s}' in {prev} and {p}"
      | none => suiteOwners := suiteOwners.insert s p
      if entry.extBoundary then extSuites := extSuites.insert s
    | none =>
      if entry.extBoundary then errs := errs.push s!"MISSING_FUZZ_SUITE: {p}"
    if entry.extBoundary then
      let modelMod := Name.str (p.replacePrefix `LeanSwe `LeanSweProofs) "Model"
      if !projModSet.contains modelMod then
        errs := errs.push s!"MISSING_MODEL_MODULE: {p} expects {modelMod}"
    let (cycled, nextColors) := hasCycleFrom manifest p colors
    colors := nextColors
    if cycled then errs := errs.push s!"DEP_CYCLE: {p}"
  for s in validSuites.toArray.qsort (· < ·) do
    if !extSuites.contains s then errs := errs.push s!"ORPHAN_FUZZ_SUITE: '{s}'"
  for kp in knownPkgs.toArray.qsort (·.toString < ·.toString) do
    if !manifest.contains kp then errs := errs.push s!"MISSING_MANIFEST_PKG: {kp}"
  for m in projMods.qsort (·.toString < ·.toString) do
    if !AuditCommon.isSharedWorldMod m && (AuditCommon.pkgOf manifestPkgs m).isNone then
      errs := errs.push s!"UNDECLARED_MODULE_PKG: {m}"
  return errs

/-- Entry point for `CheckManifest`. -/
unsafe def main (args : List String) : IO UInt32 := do
  let some env ← AuditCommon.loadProjectEnv args | return 1
  let manifest ← match ← AuditCommon.loadManifest with
    | .ok m => pure m
    | .error msg =>
      IO.eprintln msg
      return 1
  let validSuites ← match ← loadSuites with
    | .ok s => pure s
    | .error msg =>
      IO.eprintln msg
      return 1
  let projMods := env.header.moduleNames.filter fun m =>
    AuditCommon.isProjectMod m && m != `LeanSwe && m != `LeanSweProofs
  let leanSweMods := projMods.filter (·.getRoot == `LeanSwe)
  let errors := checkParityAndGraph (discoverKnownPkgs leanSweMods) projMods manifest validSuites
  let summary := s!"packages={manifest.size} modules={projMods.size} errors={errors.size}"
  IO.println s!"CHECK_MANIFEST: {summary}"
  for err in errors do IO.eprintln err
  return if errors.isEmpty then 0 else 1
