import Lake
open Lake DSL

#eval (if System.Platform.isWindows || System.Platform.isOSX then
    Lean.throwError "LeanSwe requires Linux (x86_64 or aarch64)"
  else pure () : Lean.Elab.Command.CommandElabM Unit)

package «lean-swe» where
  moreLinkArgs := #["-Wl,-z,now"]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`warningAsError, true⟩,
    ⟨`weak.linter.unusedVariables, true⟩
  ]

@[default_target]
lean_lib LeanSwe where
  globs := #[.one `LeanSwe, .submodules `LeanSwe]

target random.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "random.o"
  let srcJob ← inputTextFile <| pkg.dir / "LeanSwe" / "Io" / "Random" / "random.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let traceArgs := #["-fPIC", "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror"]
  buildO oFile srcJob weakArgs traceArgs

@[default_target]
extern_lib libleanswe_random pkg := do
  let oJob ← random.o.fetch
  let name := nameToStaticLib "leanswe_random"
  buildStaticLib (pkg.staticLibDir / name) #[oJob]
