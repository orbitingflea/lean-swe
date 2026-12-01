import Lake
open Lake DSL

#eval (if System.Platform.isWindows || System.Platform.isOSX then
    Lean.throwError "LeanSwe harness requires Linux (x86_64 or aarch64)"
  else pure () : Lean.Elab.Command.CommandElabM Unit)

package «lean-swe-harness» where
  packagesDir := "../.lake/packages"
  moreLinkArgs := #["-Wl,-z,now", "-lpthread"]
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

extern_lib «leanswe_envvars_fuzz» pkg := do
  let oFile := pkg.buildDir / "c" / "envvars_fuzz_env.o"
  let srcJob ← inputTextFile (pkg.dir / "Fuzz" / "EnvVars" / "c" / "envvars_fuzz_env.c")
  let lean ← getLeanInstall
  let oJob ← buildO oFile srcJob
    #["-I", lean.includeDir.toString]
    #["-O2", "-DNDEBUG", "-DLEAN_EXPORTING", "-fPIC", "-fvisibility=hidden", "-Wall", "-Wextra", "-Werror"]
  let name := nameToStaticLib "leanswe_envvars_fuzz"
  buildStaticLib (pkg.staticLibDir / name) #[oJob]

extern_lib «leanswe_linux_timerand_fuzz» pkg := do
  let oFile := pkg.buildDir / "c" / "timerand_fuzz_sig.o"
  let srcJob ← inputTextFile (pkg.dir / "Fuzz" / "LinuxSyscall" / "c" / "timerand_fuzz_sig.c")
  let lean ← getLeanInstall
  let oJob ← buildO oFile srcJob
    #["-I", lean.includeDir.toString]
    #["-O2", "-DNDEBUG", "-DLEAN_EXPORTING", "-fPIC", "-fvisibility=hidden", "-Wall", "-Wextra", "-Werror", "-pthread"]
  let name := nameToStaticLib "leanswe_linux_timerand_fuzz"
  buildStaticLib (pkg.staticLibDir / name) #[oJob]

extern_lib «leanswe_postfork_fuzz» pkg := do
  let oFile := pkg.buildDir / "c" / "postfork_fuzz_env.o"
  let srcJob ← inputTextFile (pkg.dir / "Fuzz" / "PostFork" / "c" / "postfork_fuzz_env.c")
  let hdrTrace : JobM BuildTrace :=
    computeTrace (TextFilePath.mk (pkg.dir / ".." / "LeanSwe" / "LinuxSyscall" / "c" / "fd_box.h"))
  let lean ← getLeanInstall
  let oJob ← buildO oFile srcJob
    #["-I", lean.includeDir.toString]
    #["-O2", "-DNDEBUG", "-DLEAN_EXPORTING", "-fPIC", "-fvisibility=hidden", "-Wall", "-Wextra", "-Werror", "-pthread"]
    (extraDepTrace := hdrTrace)
  let name := nameToStaticLib "leanswe_postfork_fuzz"
  buildStaticLib (pkg.staticLibDir / name) #[oJob]

@[default_target]
lean_exe «leanswe-fuzz» where
  root := `Fuzz.Main
