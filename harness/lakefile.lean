import Lake
open Lake DSL

#eval (if System.Platform.isWindows || System.Platform.isOSX then
    Lean.throwError "LeanSwe harness requires Linux (x86_64 or aarch64)"
  else pure () : Lean.Elab.Command.CommandElabM Unit)

package «lean-swe-harness» where
  packagesDir := "../.lake/packages"
  moreLinkArgs := #["-Wl,-z,now", "-Wl,--wrap=getrandom"]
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

target sig_pump.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "sig_pump.o"
  let srcJob ← inputTextFile <| pkg.dir / "Fuzz" / "Common" / "sig_pump.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let traceArgs := #["-fPIC", "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror"]
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

@[default_target]
extern_lib libleanswe_fuzz_sig pkg := do
  let oJob ← sig_pump.o.fetch
  let name := nameToStaticLib "leanswe_fuzz_sig"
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

target fs_fuzz.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "fs_fuzz.o"
  let srcJob ← inputTextFile <| pkg.dir / "Fuzz" / "Fs" / "fs_fuzz.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let traceArgs := #["-O2", "-fPIC", "-std=c11", "-Wall", "-Wextra", "-Werror"]
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

@[default_target]
extern_lib libleanswe_fs_fuzz pkg := do
  let oJob ← fs_fuzz.o.fetch
  let name := nameToStaticLib "leanswe_fs_fuzz"
  buildStaticLib (pkg.staticLibDir / name) #[oJob]

@[default_target]
lean_exe «leanswe-fs-probe» where
  root := `Fuzz.Fs.Probe

@[default_target]
target «leanswe-process-probe» pkg : System.FilePath := do
  let binFile := pkg.binDir / "leanswe-process-probe"
  let srcJob ← inputTextFile <| pkg.dir / "Fuzz" / "Process" / "probe.c"
  let flags := #["-O2", "-std=c11", "-Wall", "-Wextra", "-Werror"]
  buildFileAfterDep binFile srcJob fun srcFile => do
    IO.FS.createDirAll pkg.binDir
    proc {
      cmd := "cc"
      args := flags ++ #["-o", binFile.toString, srcFile.toString]
    }

target rlimit.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "rlimit.o"
  let srcJob ← inputTextFile <| pkg.dir / "Fuzz" / "Process" / "rlimit.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let traceArgs := #["-fPIC", "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror"]
  buildO oFile srcJob weakArgs traceArgs "cc" getLeanTrace

@[default_target]
extern_lib libleanswe_process_rlimit pkg := do
  let oJob ← rlimit.o.fetch
  let name := nameToStaticLib "leanswe_process_rlimit"
  buildStaticLib (pkg.staticLibDir / name) #[oJob]

@[default_target]
lean_exe «leanswe-process-rlimit» where
  root := `Fuzz.Process.RlimitProbe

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
  needs := #[«leanswe-envvars-probe», «leanswe-process-probe», «leanswe-process-rlimit», «leanswe-stdio-probe», «leanswe-fs-probe»]
