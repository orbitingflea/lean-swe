import Lake
open Lake DSL

#eval (if System.Platform.isWindows || System.Platform.isOSX then
    Lean.throwError "LeanSwe harness requires Linux (x86_64 or aarch64)"
  else pure () : Lean.Elab.Command.CommandElabM Unit)

package «lean-swe-harness» where
  packagesDir := "../.lake/packages"
  moreLinkArgs := #["-Wl,-z,now"]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`warningAsError, true⟩,
    ⟨`weak.linter.unusedVariables, true⟩
  ]

require «lean-swe-proofs» from "../proofs"
require «lean-swe» from ".."

@[default_target]
lean_lib Fuzz where
  globs := #[.submodules `Fuzz]

target clock_fuzz.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "clock_fuzz.o"
  let srcJob ← inputTextFile <| pkg.dir / "Fuzz" / "Clock" / "clock_fuzz.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let traceArgs := #["-fPIC", "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror"]
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

@[default_target]
extern_lib libleanswe_clock_fuzz pkg := do
  let oJob ← clock_fuzz.o.fetch
  let name := nameToStaticLib "leanswe_clock_fuzz"
  buildStaticLib (pkg.staticLibDir / name) #[oJob]

target exec_env.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "exec_env.o"
  let srcJob ← inputTextFile <| pkg.dir / "Fuzz" / "EnvVars" / "exec_env.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let traceArgs := #["-fPIC", "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror"]
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

@[default_target]
extern_lib libleanswe_fuzz_exec_env pkg := do
  let oJob ← exec_env.o.fetch
  let name := nameToStaticLib "leanswe_fuzz_exec_env"
  buildStaticLib (pkg.staticLibDir / name) #[oJob]

@[default_target]
lean_exe «leanswe-envvars-probe» where
  root := `Fuzz.EnvVars.Probe

target stdio_fuzz.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "stdio_fuzz.o"
  let srcJob ← inputTextFile <| pkg.dir / "Fuzz" / "Stdio" / "stdio_fuzz.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let traceArgs := #["-fPIC", "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror"]
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

@[default_target]
extern_lib libleanswe_stdio_fuzz pkg := do
  let oJob ← stdio_fuzz.o.fetch
  let name := nameToStaticLib "leanswe_stdio_fuzz"
  buildStaticLib (pkg.staticLibDir / name) #[oJob]

@[default_target]
lean_exe «leanswe-stdio-probe» where
  root := `Fuzz.Stdio.Probe

@[default_target]
lean_exe «leanswe-fuzz» where
  root := `Fuzz.Main
  needs := #[«leanswe-envvars-probe», «leanswe-stdio-probe»]
