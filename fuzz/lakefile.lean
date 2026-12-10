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
    Lean.throwError s!"LeanSwe fuzz requires Linux (x86_64 or aarch64), got target '{t}'"
  : Lean.Elab.Command.CommandElabM Unit)

package «lean-swe-fuzz» where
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

@[default_target]
lean_lib FuzzCommon where
  srcDir := "../scripts/fuzz"
  roots := #[`Fuzz.Common]
  globs := #[.submodules `Fuzz.Common]

private def buildCObj (pkg : Package) (obj : String) (src : System.FilePath) :
    FetchM (Job System.FilePath) := do
  let oFile := pkg.buildDir / "c" / obj
  let srcJob ← inputTextFile src
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let flags := #["-O2", "-fPIC", "-std=c11", "-Wall", "-Wextra", "-Werror"]
  buildO oFile srcJob weakArgs flags "cc" getLeanTrace

target sig_pump.o pkg : System.FilePath :=
  buildCObj pkg "sig_pump.o" (pkg.dir / ".." / "scripts" / "fuzz" / "Fuzz" / "Common" / "sig_pump.c")

@[default_target]
extern_lib libleanswe_fuzz_sig pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanswe_fuzz_sig") #[← sig_pump.o.fetch]

target exec_env.o pkg : System.FilePath :=
  buildCObj pkg "exec_env.o" (pkg.dir / "Fuzz" / "EnvVars" / "exec_env.c")

@[default_target]
extern_lib libleanswe_fuzz_exec_env pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanswe_fuzz_exec_env") #[← exec_env.o.fetch]

@[default_target]
lean_exe «leanswe-compress-probe» where
  root := `Fuzz.Compress.Probe

@[default_target]
lean_exe «leanswe-envvars-probe» where
  root := `Fuzz.EnvVars.Probe

target fs_fuzz.o pkg : System.FilePath :=
  buildCObj pkg "fs_fuzz.o" (pkg.dir / "Fuzz" / "Fs" / "fs_fuzz.c")

@[default_target]
extern_lib libleanswe_fs_fuzz pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanswe_fs_fuzz") #[← fs_fuzz.o.fetch]

@[default_target]
lean_exe «leanswe-fs-probe» where
  root := `Fuzz.Fs.Probe

@[default_target]
lean_exe «leanswe-git-probe» where
  root := `Fuzz.Git.Probe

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

target rlimit.o pkg : System.FilePath :=
  buildCObj pkg "rlimit.o" (pkg.dir / "Fuzz" / "Process" / "rlimit.c")

@[default_target]
extern_lib libleanswe_process_rlimit pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanswe_process_rlimit") #[← rlimit.o.fetch]

private def rlimitWrapLinkArgs : Array String :=
  #["-Wl,--wrap=ppoll", "-Wl,--wrap=__ppoll_chk", "-Wl,--wrap=write"]

@[default_target]
lean_exe «leanswe-process-rlimit» where
  root := `Fuzz.Process.RlimitProbe
  moreLinkArgs := rlimitWrapLinkArgs

@[default_target]
lean_exe «leanswe-processsandbox-probe» where
  root := `Fuzz.ProcessSandbox.Probe

target random_fuzz.o pkg : System.FilePath :=
  buildCObj pkg "random_fuzz.o" (pkg.dir / "Fuzz" / "Random" / "random_fuzz.c")

@[default_target]
extern_lib libleanswe_fuzz_random pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanswe_fuzz_random") #[← random_fuzz.o.fetch]

@[default_target]
lean_exe «leanswe-slotpool-probe» where
  root := `Fuzz.SlotPool.Probe

target stdio_fuzz.o pkg : System.FilePath :=
  buildCObj pkg "stdio_fuzz.o" (pkg.dir / "Fuzz" / "Stdio" / "stdio_fuzz.c")

@[default_target]
extern_lib libleanswe_stdio_fuzz pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanswe_stdio_fuzz") #[← stdio_fuzz.o.fetch]

@[default_target]
lean_exe «leanswe-stdio-probe» where
  root := `Fuzz.Stdio.Probe

@[default_target]
lean_exe «leanswe-tempdir-probe» where
  root := `Fuzz.TempDir.Probe

@[default_target]
lean_exe «leanswe-fuzz» where
  root := `Fuzz.Main
  moreLinkArgs := rlimitWrapLinkArgs ++ #["-Wl,--wrap=getrandom"]
  needs := #[«leanswe-compress-probe», «leanswe-envvars-probe», «leanswe-process-probe», «leanswe-process-rlimit», «leanswe-processsandbox-probe», «leanswe-slotpool-probe», «leanswe-stdio-probe», «leanswe-fs-probe», «leanswe-git-probe», «leanswe-tempdir-probe»]
