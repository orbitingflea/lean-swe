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

target clock.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "clock.o"
  let srcJob ← inputTextFile <| pkg.dir / "LeanSwe" / "Io" / "Clock" / "clock.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let flags := #["-O2", "-fPIC", "-std=c11", "-Wall", "-Wextra", "-Werror"]
  buildO oFile srcJob weakArgs flags "cc" getLeanTrace

@[default_target]
extern_lib libleanswe_clock pkg := do
  let clockO ← clock.o.fetch
  let name := nameToStaticLib "leanswe_clock"
  buildStaticLib (pkg.staticLibDir / name) #[clockO]

target random.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "random.o"
  let srcJob ← inputTextFile <| pkg.dir / "LeanSwe" / "Io" / "Random" / "random.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let traceArgs := #["-fPIC", "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror"]
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

@[default_target]
extern_lib libleanswe_random pkg := do
  let oJob ← random.o.fetch
  let name := nameToStaticLib "leanswe_random"
  buildStaticLib (pkg.staticLibDir / name) #[oJob]

target envvars.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "envvars.o"
  let srcJob ← inputTextFile <| pkg.dir / "LeanSwe" / "Io" / "EnvVars" / "envvars.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let traceArgs := #["-fPIC", "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror"]
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

@[default_target]
extern_lib libleanswe_envvars pkg := do
  let oJob ← envvars.o.fetch
  let name := nameToStaticLib "leanswe_envvars"
  buildStaticLib (pkg.staticLibDir / name) #[oJob]

target fs.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "fs.o"
  let srcJob ← inputTextFile <| pkg.dir / "LeanSwe" / "Io" / "Fs" / "fs.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let traceArgs := #["-O2", "-fPIC", "-std=c11", "-Wall", "-Wextra", "-Werror"]
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

@[default_target]
extern_lib libleanswe_fs pkg := do
  let oJob ← fs.o.fetch
  let name := nameToStaticLib "leanswe_fs"
  buildStaticLib (pkg.staticLibDir / name) #[oJob]

target process.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "process.o"
  let srcJob ← inputTextFile <| pkg.dir / "LeanSwe" / "Io" / "Process" / "process.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let traceArgs := #["-O2", "-fPIC", "-std=c11", "-Wall", "-Wextra", "-Werror"]
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

@[default_target]
extern_lib libleanswe_process pkg := do
  let oJob ← process.o.fetch
  let name := nameToStaticLib "leanswe_process"
  buildStaticLib (pkg.staticLibDir / name) #[oJob]

target stdio.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "stdio.o"
  let srcJob ← inputTextFile <| pkg.dir / "LeanSwe" / "Io" / "Stdio" / "stdio.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let traceArgs := #["-fPIC", "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror"]
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

@[default_target]
extern_lib libleanswe_stdio pkg := do
  let oJob ← stdio.o.fetch
  let name := nameToStaticLib "leanswe_stdio"
  buildStaticLib (pkg.staticLibDir / name) #[oJob]
