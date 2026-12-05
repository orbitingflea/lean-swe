import Lean

namespace AuditCommon

open Lean

structure PkgEntry where
  deps : Array Name := #[]
  extBoundary : Bool := false
  fuzzSuite? : Option String := none
  deriving Inhabited

def requireFile (p : System.FilePath) : IO Unit := do
  unless (← p.pathExists) && !(← p.isDir) do
    throw (IO.userError s!"MISSING_REQUIRED_FILE: {p}")

def isProjectMod (m : Name) : Bool :=
  m.getRoot == `LeanSwe || m.getRoot == `LeanSweProofs

def isAllowedImportRoot (r : Name) : Bool :=
  r == `Init || r == `Std || r == `LeanSwe || r == `LeanSweProofs

def reservedRoleSegs : Array String :=
  #["Types", "Interface", "Impl", "Model", "Proofs", "Properties", "Internal"]

private def isStrName : Name → Bool
  | .str _ _ => true
  | _ => false

def splitRoleMod? (m : Name) : Option (Name × Name) :=
  let rec go (pkg : Name) : List Name → Option (Name × Name)
    | .str _ s :: rest =>
      if s == "Types" || s == "Interface" || s == "Impl" then
        if rest.all isStrName then some (pkg, Name.mkSimple s) else none
      else if reservedRoleSegs.contains s then none
      else go (Name.mkStr pkg s) rest
    | _ => none
  match m.components with
  | `LeanSwe :: ns :: .str _ head :: rest =>
    if (ns == `Pure || ns == `Io) && !reservedRoleSegs.contains head then
      go (Name.mkStr (`LeanSwe ++ ns) head) rest
    else none
  | _ => none

partial def whnfPeel (env : Environment) (lams : Bool) (lctx : LocalContext) (k : Nat)
    (e : Expr) : Option (LocalContext × Expr) :=
  let step n d b bi :=
    let fv : FVarId := { name := .num `_l1p k }
    whnfPeel env lams (lctx.mkLocalDecl fv n d bi .default) (k + 1) (b.instantiate1 (.fvar fv))
  match Lean.Kernel.whnf env lctx e with
  | .ok (.forallE n d b bi) => if lams then some (lctx, .forallE n d b bi) else step n d b bi
  | .ok (.lam n d b bi) => if lams then step n d b bi else some (lctx, .lam n d b bi)
  | .ok w => some (lctx, w)
  | .error _ => none

def dedupModulePairs (pairs : Array (Name × Name)) : Array (Name × Name) := Id.run do
  let mut seen : Std.HashSet (Name × Name) := {}
  let mut out : Array (Name × Name) := #[]
  for p in pairs do
    if !seen.contains p then
      seen := seen.insert p
      out := out.push p
  return out.qsort fun a b =>
    if a.1 != b.1 then a.1.toString < b.1.toString else a.2.toString < b.2.toString

def isSharedWorldMod (m : Name) : Bool :=
  match m.components with
  | `LeanSweProofs :: `World :: _ => true
  | _ => false

def isIoPkg (p : Name) : Bool :=
  match p.components with
  | `LeanSwe :: `Io :: _ :: _ => true
  | _ => false

def isPurePkg (p : Name) : Bool :=
  match p.components with
  | `LeanSwe :: `Pure :: _ :: _ => true
  | _ => false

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

def isAsciiIdentChar (c : Char) : Bool :=
  isAsciiAlnum c || c == '_'

private def isValidPkgKey (s : String) : Bool :=
  let segs := s.splitOn "."
  segs.length >= 2 && segs.head? == some "LeanSwe" &&
    segs.all fun seg =>
      !reservedRoleSegs.contains seg &&
        match seg.toList with
        | c :: rest => (isAsciiAlpha c || c == '_') && rest.all isAsciiIdentChar
        | [] => false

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

def loadManifest (path : System.FilePath := "scripts/package_manifest.json") :
    IO (Except String (Std.HashMap Name PkgEntry)) := do
  try
    requireFile path
    return parseManifestJson (← IO.FS.readFile path)
  catch e =>
    return .error e.toString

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

private def findProjectHooks (env : Environment) : Array String := Id.run do
  let mut errs : Array String := #[]
  let passExt := Lean.Compiler.LCNF.passManagerExt
  let folderExt := Lean.Compiler.LCNF.Simp.ConstantFold.folderExt
  for h : i in [0 : env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if !isProjectMod m then continue
    let mut seenInit : Std.HashSet Name := {}
    for ext in #[Lean.regularInitAttr.ext, Lean.builtinInitAttr.ext] do
      for (decl, _) in ext.getModuleEntries env i ++ ext.getModuleIREntries env i do
        if !seenInit.contains decl then
          seenInit := seenInit.insert decl
          errs := errs.push s!"FORBIDDEN_INITIALIZER: {m} {decl}"
    let mut seenPass : Std.HashSet Name := {}
    for decl in passExt.getModuleEntries env i ++ passExt.getModuleIREntries env i do
      if !seenPass.contains decl then
        seenPass := seenPass.insert decl
        errs := errs.push s!"FORBIDDEN_COMPILER_HOOK: {m} cpass {decl}"
    let mut seenFolder : Std.HashSet Name := {}
    for entry in folderExt.getModuleEntries env i ++ folderExt.getModuleIREntries env i do
      let decl := entry.folderDeclName
      if !seenFolder.contains decl then
        seenFolder := seenFolder.insert decl
        errs := errs.push s!"FORBIDDEN_COMPILER_HOOK: {m} folder {decl}"
  return errs.qsort (· < ·)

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
    let env ← importModules roots {} (loadExts := false)
    let hookErrs := findProjectHooks env
    if !hookErrs.isEmpty then
      for err in hookErrs do IO.eprintln err
      return none
    return some env
  catch e =>
    IO.eprintln e
    return none

end AuditCommon
