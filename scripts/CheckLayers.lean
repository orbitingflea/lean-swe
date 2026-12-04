import AuditCommon

/-!
Verify module-layer isolation and cross-package import boundaries across compiled `LeanSwe`
and `LeanSweProofs` modules. Enforces one-way Layer 1 / Layer 2 separation, no non-root
umbrella imports, no cross-package `import all`, declared package membership (allowing the
package-independent `LeanSweProofs.World` namespace for Layer 2 only), within-package import DAG,
manifest-declared cross-package imports, no `external_boundary == false` dependencies on or imports
of `external_boundary == true` packages, and no cross-package `Model` leaks.
-/

open Lean

private def buildTransDeps (manifest : Std.HashMap Name AuditCommon.PkgEntry) :
    Std.HashMap Name (Std.HashSet Name) := Id.run do
  let mut out : Std.HashMap Name (Std.HashSet Name) := {}
  for (pkg, entry) in manifest.toList do
    let mut work := entry.deps
    let mut seen : Std.HashSet Name := {}
    while !work.isEmpty do
      let d := work.back!
      work := work.pop
      if !seen.contains d then
        seen := seen.insert d
        if let some de := manifest.get? d then
          for nxt in de.deps do
            if !seen.contains nxt then work := work.push nxt
    out := out.insert pkg seen
  return out

private inductive Role where
  | types | model | impl | iface | proofs | properties | umbrella | other
  deriving BEq, Inhabited

private def isRootUmbrella (m : Name) : Bool :=
  m == `LeanSwe || m == `LeanSweProofs

private def isStdlibRoot (r : Name) : Bool :=
  r == `Init || r == `Std || r == `Lean

private def roleOf (pkgs : Array Name) (m : Name) : Role :=
  if isRootUmbrella m then .umbrella
  else match AuditCommon.pkgOf pkgs m with
    | none => .other
    | some pkg =>
      match m.components.drop pkg.components.length with
      | [] => .umbrella
      | rem =>
        if rem.contains `Proofs then .proofs
        else if rem.contains `Properties then .properties
        else if rem.contains `Model then .model
        else if m.getRoot == `LeanSwe then
          match rem.head! with
          | `Types => .types
          | `Interface => .iface
          | `Impl => .impl
          | _ => .other
        else .other

private def isLayer2Mod (t : Name) : Bool :=
  t.getRoot == `LeanSweProofs ||
    (!isStdlibRoot t.getRoot &&
      t.components.any fun s => s == `Model || s == `Proofs || s == `Properties)

private def isTopLevelProofOrProp (t pkgT : Name) : Bool :=
  let rem := t.components.drop pkgT.components.length
  t.getRoot == `LeanSweProofs && (rem == [`Proofs] || rem == [`Properties])

private def isL1PublicRole (t : Name) (roleT : Role) : Bool :=
  t.getRoot == `LeanSwe && (roleT == .types || roleT == .iface)

private def isAllowedCrossModelTarget (t : Name) (roleT : Role) : Bool :=
  (t.getRoot == `LeanSwe && (roleT == .types || roleT == .iface || roleT == .impl)) ||
    (t.getRoot == `LeanSweProofs && roleT == .model)

private def withinForbidden : Role → Role → Bool
  | .types, t => t != .types
  | .model, t => t != .types && t != .model
  | .impl, t | .iface, t => t != .types && t != .impl && t != .iface
  | _, _ => false

private def checkBaseEdge (m t : Name) (layerTag : String) : Option String :=
  if m.getRoot == `LeanSwe && isLayer2Mod t then some s!"{layerTag}: {m} -> {t}"
  else if !isRootUmbrella m && isRootUmbrella t then some s!"FORBIDDEN_UMBRELLA_IMPORT: {m} -> {t}"
  else none

private def checkDirectImport (pkgs : Array Name)
    (manifest : Std.HashMap Name AuditCommon.PkgEntry)
    (transDeps : Std.HashMap Name (Std.HashSet Name)) (m : Name) (imp : Import) : Option String :=
  let t := imp.module
  if let some err := checkBaseEdge m t "LAYER1_IMPORTS_LAYER2" then some err
  else
    let pkgM? := AuditCommon.pkgOf pkgs m
    let pkgT? := AuditCommon.pkgOf pkgs t
    if imp.importAll && (pkgM?.isNone || pkgM? != pkgT?) then
      some s!"CROSS_IMPORT_ALL: {m} uses import all on {t}"
    else match pkgM?, pkgT? with
      | some pkgM, some pkgT =>
        if pkgM == pkgT then none
        else if !(manifest.getD pkgM {}).extBoundary && (manifest.getD pkgT {}).extBoundary then
          some s!"FORBIDDEN_PURE_TO_IO_IMPORT: {m} -> {t}"
        else if !(transDeps.get? pkgM |>.map (·.contains pkgT)).getD false then
          some s!"UNDECLARED_CROSS_DEP: {m} -> {t} ({pkgT} not in {pkgM} deps)"
        else
          let roleT := roleOf pkgs t
          let directOk := (manifest.get? pkgM |>.map (·.deps.contains pkgT)).getD false
          let targetOk :=
            if m.getRoot == `LeanSwe then isL1PublicRole t roleT
            else isL1PublicRole t roleT || (t.getRoot == `LeanSweProofs && roleT == .model) ||
              (roleOf pkgs m == .proofs && directOk && isTopLevelProofOrProp t pkgT)
          if !t.components.contains `Internal && targetOk then none
          else some s!"FORBIDDEN_CROSS_IMPORT: {m} -> {t}"
      | none, _ =>
        if AuditCommon.isSharedWorldMod m && AuditCommon.isProjectMod t &&
            !AuditCommon.isSharedWorldMod t then
          some s!"FORBIDDEN_WORLD_IMPORT: {m} -> {t}"
        else none
      | some _, none =>
        if AuditCommon.isSharedWorldMod t && t.components.contains `Internal then
          some s!"FORBIDDEN_CROSS_IMPORT: {m} -> {t}"
        else none

private def checkTransImport (pkgs : Array Name)
    (manifest : Std.HashMap Name AuditCommon.PkgEntry) (isDirect : Bool) (m t : Name) :
    Option String :=
  if m == t then none
  else
    let base? := if isDirect then none else checkBaseEdge m t "LAYER1_TRANS_LAYER2"
    base?.orElse fun _ =>
      match AuditCommon.pkgOf pkgs m, AuditCommon.pkgOf pkgs t with
      | some pkgM, some pkgT =>
        let roleM := roleOf pkgs m
        let roleT := roleOf pkgs t
        if pkgM == pkgT then
          if withinForbidden roleM roleT then some s!"WITHIN_DAG_VIOLATION: {m} -> {t}" else none
        else if !isDirect &&
            !(manifest.getD pkgM {}).extBoundary && (manifest.getD pkgT {}).extBoundary then
          some s!"FORBIDDEN_PURE_TO_IO_TRANS_IMPORT: {m} -> {t}"
        else if roleM == .model && !isAllowedCrossModelTarget t roleT then
          some s!"CROSS_MODEL_TRANS_LEAK: {m} -> {t}"
        else none
      | _, _ => none

private def checkEnv (env : Environment) (manifest : Std.HashMap Name AuditCommon.PkgEntry) :
    Nat × Array String := Id.run do
  let pkgs := manifest.keysArray.qsort (·.toString < ·.toString)
  let transDeps := buildTransDeps manifest
  let n := env.header.moduleNames.size
  let mut idxMap : Std.HashMap Name Nat := Std.HashMap.emptyWithCapacity n
  for h : i in [0 : n] do
    idxMap := idxMap.insert env.header.moduleNames[i] i
  let mut errors : Array String := #[]
  for p in pkgs do
    if !(manifest.getD p {}).extBoundary then
      for d in (manifest.getD p {}).deps do
        if (manifest.getD d {}).extBoundary then
          errors := errors.push s!"FORBIDDEN_PURE_TO_IO_DEP: {p} -> {d}"
  let mut modCount : Nat := 0
  for h : i in [0 : n] do
    let m := env.header.moduleNames[i]
    if !AuditCommon.isProjectMod m then continue
    let some md := env.header.moduleData[i]? | continue
    modCount := modCount + 1
    if !isRootUmbrella m && !AuditCommon.isSharedWorldMod m &&
        (AuditCommon.pkgOf pkgs m).isNone then
      errors := errors.push s!"UNDECLARED_MODULE_PKG: {m}"
    let mut directSet : Std.HashSet Nat := {}
    let mut work : Array Nat := #[]
    for imp in md.imports do
      if let some err := checkDirectImport pkgs manifest transDeps m imp then
        errors := errors.push err
      if let some j := idxMap.get? imp.module then
        directSet := directSet.insert j
        work := work.push j
    let mut seen : Std.HashSet Nat := {}
    while !work.isEmpty do
      let j := work.back!
      work := work.pop
      if seen.contains j then continue
      seen := seen.insert j
      let t := env.header.moduleNames[j]!
      if let some err := checkTransImport pkgs manifest (directSet.contains j) m t then
        errors := errors.push err
      if !isStdlibRoot t.getRoot then
        if let some tmd := env.header.moduleData[j]? then
          for timp in tmd.imports do
            if let some k := idxMap.get? timp.module then
              if !seen.contains k then work := work.push k
  return (modCount, errors)

/-- Entry point for `CheckLayers`. -/
unsafe def main (args : List String) : IO UInt32 := do
  let some env ← AuditCommon.loadProjectEnv args | return 1
  let manifest ← match ← AuditCommon.loadManifest with
    | .ok m => pure m
    | .error msg =>
      IO.eprintln msg
      return 1
  let (modCount, errors) := checkEnv env manifest
  IO.println s!"CHECK_LAYERS: modules={modCount} errors={errors.size}"
  for err in errors do IO.eprintln err
  return if errors.isEmpty then 0 else 1
