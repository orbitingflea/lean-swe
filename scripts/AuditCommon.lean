import Lean

/-!
Shared loader, project-module helpers, and strict manifest parser for audit scripts.
-/

namespace AuditCommon

open Lean

/-- Manifest metadata for one `LeanSwe.*` package. -/
structure PkgEntry where
  deps : Array Name := #[]
  extBoundary : Bool := false
  fuzzSuite? : Option String := none
  deriving Inhabited

/-- Throw `MISSING_REQUIRED_FILE` when `p` does not exist or is a directory. -/
def requireFile (p : System.FilePath) : IO Unit := do
  unless (← p.pathExists) && !(← p.isDir) do
    throw (IO.userError s!"MISSING_REQUIRED_FILE: {p}")

/-- Return whether `m` belongs to `LeanSwe` or `LeanSweProofs`. -/
def isProjectMod (m : Name) : Bool :=
  m.getRoot == `LeanSwe || m.getRoot == `LeanSweProofs

/-- Return whether `m` is in the package-independent `LeanSweProofs.World` namespace. -/
def isSharedWorldMod (m : Name) : Bool :=
  match m.components with
  | `LeanSweProofs :: `World :: _ => true
  | _ => false

/-- Return whether `p` is a package under the `LeanSwe.Io` namespace (`LeanSwe.Io.<...>`). -/
def isIoPkg (p : Name) : Bool :=
  match p.components with
  | `LeanSwe :: `Io :: _ :: _ => true
  | _ => false

/-- Return whether `p` is a package under the `LeanSwe.Pure` namespace (`LeanSwe.Pure.<...>`). -/
def isPurePkg (p : Name) : Bool :=
  match p.components with
  | `LeanSwe :: `Pure :: _ :: _ => true
  | _ => false

/-- Return direct constant references in a declaration's type, value, and inductive family. -/
def constRefs (ci : ConstantInfo) : Array Name :=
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

private def isAsciiAlpha (c : Char) : Bool :=
  ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z')

private def isAsciiAlnum (c : Char) : Bool :=
  isAsciiAlpha c || ('0' <= c && c <= '9')

/-- Return whether `c` is an ASCII identifier character (`[A-Za-z0-9_]`). -/
def isAsciiIdentChar (c : Char) : Bool :=
  isAsciiAlnum c || c == '_'

private def isValidPkgKey (s : String) : Bool :=
  let segs := s.splitOn "."
  segs.length >= 2 && segs.head? == some "LeanSwe" &&
    segs.all fun seg => match seg.toList with
      | c :: rest => (isAsciiAlpha c || c == '_') && rest.all isAsciiIdentChar
      | [] => false

/-- Return whether `s` is a valid ASCII fuzz suite key (`[A-Za-z0-9][A-Za-z0-9_.-]*`). -/
def isValidSuiteKey (s : String) : Bool :=
  match s.toList with
  | c :: rest =>
    isAsciiAlnum c && rest.all fun ch => isAsciiIdentChar ch || ch == '-' || ch == '.'
  | [] => false

private def allowedEntryKeys : Array String := #["deps", "external_boundary", "fuzz_suite"]

private def parseManifestJson (raw : String) : Except String (Std.HashMap Name PkgEntry) := do
  let j ← Lean.Json.parse raw |>.mapError (s!"MALFORMED_MANIFEST: {·}")
  let .obj rootObj := j | throw "MALFORMED_MANIFEST: root must be object"
  for (rk, _) in rootObj do
    if rk != "version" && rk != "packages" then
      throw s!"MALFORMED_MANIFEST: unknown root key '{rk}'"
  match j.getObjVal? "version" with
  | .ok (.num n) =>
    if n.mantissa != 1 || n.exponent != 0 then
      throw "MALFORMED_MANIFEST: 'version' must be integer 1"
  | _ => throw "MALFORMED_MANIFEST: missing integer 'version'"
  let .ok (.obj kvs) := j.getObjVal? "packages"
    | throw "MALFORMED_MANIFEST: missing 'packages' object"
  kvs.foldlM (init := {}) fun out k v => do
    if !isValidPkgKey k then throw s!"MALFORMED_MANIFEST: invalid package name '{k}'"
    let .obj entryObj := v | throw s!"MALFORMED_MANIFEST: '{k}' must be object"
    for (fk, _) in entryObj do
      if !allowedEntryKeys.contains fk then
        throw s!"MALFORMED_MANIFEST: '{k}' unknown key '{fk}'"
    let .ok eb := v.getObjValAs? Bool "external_boundary"
      | throw s!"MALFORMED_MANIFEST: '{k}' missing bool 'external_boundary'"
    let .ok (.arr depArr) := v.getObjVal? "deps"
      | throw s!"MALFORMED_MANIFEST: '{k}' missing array 'deps'"
    let deps ← depArr.mapM fun d => do
      let .ok ds := d.getStr? | throw s!"MALFORMED_MANIFEST: '{k}' non-string dep"
      if !isValidPkgKey ds then throw s!"MALFORMED_MANIFEST: '{k}' invalid dep '{ds}'"
      pure ds.toName
    let fuzzSuite? ← match v.getObjVal? "fuzz_suite" with
      | .error _ => pure none
      | .ok fv =>
        let .ok fs := fv.getStr? | throw s!"MALFORMED_MANIFEST: '{k}' non-string 'fuzz_suite'"
        if !isValidSuiteKey fs then
          throw s!"MALFORMED_MANIFEST: '{k}' invalid 'fuzz_suite' '{fs}'"
        pure (some fs)
    return out.insert k.toName { deps, extBoundary := eb, fuzzSuite? }

/-- Read and validate `package_manifest.json` (parsed via standard `Lean.Json.parse`). -/
def loadManifest (path : System.FilePath := "scripts/package_manifest.json") :
    IO (Except String (Std.HashMap Name PkgEntry)) := do
  try
    requireFile path
    return parseManifestJson (← IO.FS.readFile path)
  catch e =>
    return .error e.toString

/-- Return the longest-prefix manifest package for a non-umbrella project module. -/
def pkgOf (manifestPkgs : Array Name) (m : Name) : Option Name :=
  if !isProjectMod m || m == `LeanSwe || m == `LeanSweProofs || isSharedWorldMod m then none
  else
    let norm :=
      if m.getRoot == `LeanSweProofs then m.replacePrefix `LeanSweProofs `LeanSwe else m
    let mc := norm.components
    let best := manifestPkgs.foldl (init := (none : Option (Nat × Name))) fun acc p =>
      let pc := p.components
      if pc.length <= mc.length && mc.take pc.length == pc && acc.all (pc.length > ·.1) then
        some (pc.length, p)
      else acc
    best.map Prod.snd

private unsafe def findProjectInitializers (roots : Array Import) : IO (Array String) :=
  Lean.withImportModules roots {} fun env => do
    let mut errs : Array String := #[]
    for h : i in [0 : env.header.moduleNames.size] do
      let m := env.header.moduleNames[i]
      if !isProjectMod m then continue
      let mut seen : Std.HashSet Name := {}
      for ext in #[Lean.regularInitAttr.ext, Lean.builtinInitAttr.ext] do
        for (decl, _) in ext.getModuleEntries env i ++ ext.getModuleIREntries env i do
          if !seen.contains decl then
            seen := seen.insert decl
            errs := errs.push s!"FORBIDDEN_INITIALIZER: {m} {decl}"
    return errs.qsort (· < ·)

/-- Validate empty CLI args, reject project initializers before enabling execution, and load
`LeanSwe` and `LeanSweProofs` with extensions. -/
unsafe def loadProjectEnv (args : List String) : IO (Option Environment) := do
  try
    if let arg :: _ := args then
      throw (IO.userError s!"UNEXPECTED_ARG: {arg}")
    let rootLib : System.FilePath := ".lake/build/lib/lean"
    let proofsLib : System.FilePath := "proofs/.lake/build/lib/lean"
    requireFile (rootLib / "LeanSwe.olean")
    requireFile (proofsLib / "LeanSweProofs.olean")
    let builtin ← Lean.getBuiltinSearchPath (← Lean.findSysroot)
    Lean.searchPathRef.set ([rootLib, proofsLib] ++ builtin)
    let roots : Array Import := #[{ module := `LeanSwe }, { module := `LeanSweProofs }]
    let initErrs ← findProjectInitializers roots
    if !initErrs.isEmpty then
      for err in initErrs do IO.eprintln err
      return none
    Lean.enableInitializersExecution
    let env ← importModules roots {} (loadExts := true)
    return some env
  catch e =>
    IO.eprintln e
    return none

end AuditCommon
