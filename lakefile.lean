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

extern_lib «leanswe_envvars» pkg := do
  let oFile := pkg.buildDir / "c" / "envvars_shim.o"
  let srcJob ← inputTextFile (pkg.dir / "LeanSwe" / "EnvVars" / "c" / "envvars_shim.c")
  let lean ← getLeanInstall
  let oJob ← buildO oFile srcJob
    #["-I", lean.includeDir.toString]
    #["-O2", "-DNDEBUG", "-DLEAN_EXPORTING", "-fPIC", "-fvisibility=hidden", "-Wall", "-Wextra", "-Werror"]
  let name := nameToStaticLib "leanswe_envvars"
  buildStaticLib (pkg.staticLibDir / name) #[oJob]

extern_lib «leanswe_linux_timerand» pkg := do
  let oFile := pkg.buildDir / "c" / "timerand_shim.o"
  let srcJob ← inputTextFile (pkg.dir / "LeanSwe" / "LinuxSyscall" / "c" / "timerand_shim.c")
  let lean ← getLeanInstall
  let oJob ← buildO oFile srcJob
    #["-I", lean.includeDir.toString]
    #["-O2", "-DNDEBUG", "-DLEAN_EXPORTING", "-fPIC", "-fvisibility=hidden", "-Wall", "-Wextra", "-Werror"]
  let name := nameToStaticLib "leanswe_linux_timerand"
  buildStaticLib (pkg.staticLibDir / name) #[oJob]

extern_lib «leanswe_postfork» pkg := do
  let oFile := pkg.buildDir / "c" / "postfork_shim.o"
  let srcJob ← inputTextFile (pkg.dir / "LeanSwe" / "PostFork" / "c" / "postfork_shim.c")
  let hdrTrace : JobM BuildTrace :=
    computeTrace (TextFilePath.mk (pkg.dir / "LeanSwe" / "LinuxSyscall" / "c" / "fd_box.h"))
  let lean ← getLeanInstall
  let oJob ← buildO oFile srcJob
    #["-I", lean.includeDir.toString]
    #["-O2", "-DNDEBUG", "-DLEAN_EXPORTING", "-fPIC", "-fvisibility=hidden", "-Wall", "-Wextra", "-Werror", "-pthread"]
    (extraDepTrace := hdrTrace)
  let name := nameToStaticLib "leanswe_postfork"
  buildStaticLib (pkg.staticLibDir / name) #[oJob]
