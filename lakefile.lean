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
    Lean.throwError s!"LeanSwe requires Linux (x86_64 or aarch64), got target '{t}'"
  : Lean.Elab.Command.CommandElabM Unit)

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

private def buildCObj (pkg : Package) (obj : String) (src : System.FilePath) :
    FetchM (Job System.FilePath) := do
  let oFile := pkg.buildDir / "c" / obj
  let srcJob ← inputTextFile src
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let flags := #["-O2", "-fPIC", "-std=c11", "-Wall", "-Wextra", "-Werror"]
  buildO oFile srcJob weakArgs flags "cc" getLeanTrace

target clock.o pkg : System.FilePath :=
  buildCObj pkg "clock.o" (pkg.dir / "LeanSwe" / "Io" / "Clock" / "clock.c")

@[default_target]
extern_lib libleanswe_clock pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanswe_clock") #[← clock.o.fetch]

target random.o pkg : System.FilePath :=
  buildCObj pkg "random.o" (pkg.dir / "LeanSwe" / "Io" / "Random" / "random.c")

@[default_target]
extern_lib libleanswe_random pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanswe_random") #[← random.o.fetch]

target envvars.o pkg : System.FilePath :=
  buildCObj pkg "envvars.o" (pkg.dir / "LeanSwe" / "Io" / "EnvVars" / "envvars.c")

@[default_target]
extern_lib libleanswe_envvars pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanswe_envvars") #[← envvars.o.fetch]

target fs.o pkg : System.FilePath :=
  buildCObj pkg "fs.o" (pkg.dir / "LeanSwe" / "Io" / "Fs" / "fs.c")

@[default_target]
extern_lib libleanswe_fs pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanswe_fs") #[← fs.o.fetch]

target process.o pkg : System.FilePath :=
  buildCObj pkg "process.o" (pkg.dir / "LeanSwe" / "Io" / "Process" / "process.c")

@[default_target]
extern_lib libleanswe_process pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanswe_process") #[← process.o.fetch]

target slotpool.o pkg : System.FilePath :=
  buildCObj pkg "slotpool.o" (pkg.dir / "LeanSwe" / "Io" / "SlotPool" / "slotpool.c")

@[default_target]
extern_lib libleanswe_slotpool pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanswe_slotpool") #[← slotpool.o.fetch]

target stdio.o pkg : System.FilePath :=
  buildCObj pkg "stdio.o" (pkg.dir / "LeanSwe" / "Io" / "Stdio" / "stdio.c")

@[default_target]
extern_lib libleanswe_stdio pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanswe_stdio") #[← stdio.o.fetch]

target tempdir.o pkg : System.FilePath :=
  buildCObj pkg "tempdir.o" (pkg.dir / "LeanSwe" / "Io" / "TempDir" / "tempdir.c")

@[default_target]
extern_lib libleanswe_tempdir pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leanswe_tempdir") #[← tempdir.o.fetch]
