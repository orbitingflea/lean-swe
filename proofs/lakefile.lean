import Lake
open Lake DSL

#eval (do
  let t := System.Platform.target
  let ok :=
    !System.Platform.isWindows && !System.Platform.isOSX && !System.Platform.isEmscripten &&
      (t.startsWith "x86_64-" || t.startsWith "aarch64-") &&
      ((t.splitOn "-linux-").length > 1 || t.endsWith "-linux") &&
      (t.splitOn "-android").length == 1
  if !ok then
    Lean.throwError s!"LeanSwe proofs require Linux (x86_64 or aarch64), got target '{t}'"
  : Lean.Elab.Command.CommandElabM Unit)

package «lean-swe-proofs» where
  packagesDir := "../.lake/packages"
  moreLinkArgs := #["-Wl,-z,now"]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`warningAsError, true⟩,
    ⟨`weak.linter.unusedVariables, true⟩
  ]

require «lean-swe» from ".."

@[default_target]
lean_lib LeanSweProofs where
  globs := #[.one `LeanSweProofs, .submodules `LeanSweProofs]
