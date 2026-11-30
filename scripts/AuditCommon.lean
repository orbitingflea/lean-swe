import Lean

/-! Shared loader for compiled `LeanSwe` and `LeanSweProofs` `.olean` environments. -/

namespace AuditCommon

open Lean

private def requireFile (p : System.FilePath) : IO Unit := do
  unless (← p.pathExists) && !(← p.isDir) do
    throw (IO.userError s!"MISSING_REQUIRED_FILE: {p}")

/-- Validate empty CLI args and load `LeanSwe` and `LeanSweProofs` with extensions. -/
unsafe def loadProjectEnv (args : List String) : IO (Option Environment) := do
  try
    if let arg :: _ := args then
      throw (IO.userError s!"UNEXPECTED_ARG: {arg}")
    let rootLib : System.FilePath := ".lake/build/lib/lean"
    let proofsLib : System.FilePath := "proofs/.lake/build/lib/lean"
    requireFile (rootLib / "LeanSwe.olean")
    requireFile (proofsLib / "LeanSweProofs.olean")
    Lean.enableInitializersExecution
    let builtin ← Lean.getBuiltinSearchPath (← Lean.findSysroot)
    Lean.searchPathRef.set ([rootLib, proofsLib] ++ builtin)
    let env ← importModules #[{ module := `LeanSwe }, { module := `LeanSweProofs }] {}
      (loadExts := true)
    return some env
  catch e =>
    IO.eprintln e
    return none

end AuditCommon
