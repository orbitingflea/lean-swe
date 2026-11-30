import AuditCommon

/-!
Verify that every `.lean` source file under `LeanSwe/` is transitively imported by `LeanSwe`
and every `.lean` source file under `proofs/LeanSweProofs/` is transitively imported by
`LeanSweProofs`.
-/

open Lean

private def buildAdj (env : Environment) : Std.HashMap Name (Array Name) := Id.run do
  let mut adj : Std.HashMap Name (Array Name) := {}
  for h : i in [0 : env.header.moduleNames.size] do
    if let some md := env.header.moduleData[i]? then
      adj := adj.insert env.header.moduleNames[i] (md.imports.map (·.module))
  return adj

private def reachable (adj : Std.HashMap Name (Array Name)) (root : Name) :
    Std.HashSet Name := Id.run do
  let mut work : Array Name := #[root]
  let mut seen : Std.HashSet Name := {}
  while !work.isEmpty do
    let cur := work.back!
    work := work.pop
    if !seen.contains cur then
      seen := seen.insert cur
      for nxt in adj.getD cur #[] do
        if !seen.contains nxt then work := work.push nxt
  return seen

private def modNameOfFile (rootDir entry : System.FilePath) (rootMod : Name) : Name :=
  let rel := (entry.withExtension "").components.drop rootDir.components.length
  rel.foldl (init := rootMod) fun acc seg =>
    if seg == "." || seg.isEmpty then acc else Name.str acc seg

private def checkImports (env : Environment) : IO (Nat × Array String) := do
  let dirs : Array (System.FilePath × Name) :=
    #[("LeanSwe", `LeanSwe), ("proofs/LeanSweProofs", `LeanSweProofs)]
  for (dir, _) in dirs do
    unless ← dir.isDir do
      throw (IO.userError s!"MISSING_SOURCE_DIR: {dir}")
  let adj := buildAdj env
  let mut checked : Nat := 0
  let mut errors : Array String := #[]
  for (dir, rootMod) in dirs do
    let imps := reachable adj rootMod
    let dirReal ← IO.FS.realPath dir
    for entry in (← System.FilePath.walkDir dirReal) do
      if entry.extension == some "lean" && !(← entry.isDir) then
        checked := checked + 1
        let m := modNameOfFile dirReal entry rootMod
        if !imps.contains m then
          errors := errors.push s!"UNIMPORTED_MODULE: {entry} ({m})"
  return (checked, errors.qsort (· < ·))

/-- Entry point for `CheckImportsComplete`. -/
unsafe def main (args : List String) : IO UInt32 := do
  let some env ← AuditCommon.loadProjectEnv args | return 1
  try
    let (checked, errors) ← checkImports env
    IO.println s!"CHECK_IMPORTS_COMPLETE: files={checked} errors={errors.size}"
    for err in errors do IO.eprintln err
    return if errors.isEmpty then 0 else 1
  catch e =>
    IO.eprintln e
    return 1
