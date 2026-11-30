import Fuzz.Common.Suite
import Fuzz.EnvVars.Suite
import Fuzz.LinuxSyscall.TimeRand.Suite
import Fuzz.PostFork.Suite
import Fuzz.Uuid.Suite

namespace Fuzz.Main

open Fuzz.Common

private structure CliOptions where
  suites : List String := []
  runAll : Bool := false
  listSuites : Bool := false
  showHelp : Bool := false
  config : FuzzConfig := {}
  coverageLog? : Option String := none
  nonce? : Option String := none

private def registeredSuites : List FuzzSuite := [
  Fuzz.EnvVars.suite,
  Fuzz.PostFork.suite,
  Fuzz.LinuxSyscall.TimeRand.suite,
  Fuzz.Uuid.suite
]

private def isMissingVal (v : String) : Bool :=
  v.trimAscii.toString.isEmpty || v.startsWith "-"

private def parseDigits (base : Nat) (chars : List Char) : Except String UInt64 := Id.run do
  if chars.isEmpty then
    return .error "empty"
  let mut acc : Nat := 0
  for c in chars do
    let digit? :=
      if '0' <= c && c <= '9' then some (c.toNat - '0'.toNat)
      else if base == 16 && 'a' <= c && c <= 'f' then some (10 + c.toNat - 'a'.toNat)
      else if base == 16 && 'A' <= c && c <= 'F' then some (10 + c.toNat - 'A'.toNat)
      else none
    let some d := digit? | return .error "invalid"
    acc := acc * base + d
    if acc >= UInt64.size then
      return .error "overflow"
  return .ok (UInt64.ofNat acc)

private def parsePositiveSteps (val : String) : Except String Nat := do
  if isMissingVal val then
    throw "MISSING_VALUE: --steps"
  match parseDigits 10 val.toList with
  | .ok u =>
    if u.toNat > 0 then
      return u.toNat
    throw s!"INVALID_STEPS: expected >= 1, got '{val}'"
  | .error "overflow" =>
    throw s!"INVALID_STEPS: out of UInt64 range, got '{val}'"
  | .error _ =>
    throw s!"INVALID_STEPS: expected positive integer, got '{val}'"

private def parseSeed (val : String) : Except String UInt64 := do
  if isMissingVal val then
    throw "MISSING_VALUE: --seed"
  let res :=
    if val.startsWith "0x" || val.startsWith "0X" then
      parseDigits 16 (val.toList.drop 2)
    else
      parseDigits 10 val.toList
  match res with
  | .ok u => return u
  | .error "overflow" => throw s!"INVALID_SEED: out of UInt64 range, got '{val}'"
  | .error _ => throw s!"INVALID_SEED: expected UInt64, got '{val}'"

private def parseArgs : List String → (opts : CliOptions := {}) → Except String CliOptions
  | [], opts => .ok opts
  | "--help" :: rest, opts | "-h" :: rest, opts =>
    parseArgs rest { opts with showHelp := true }
  | "--list-suites" :: rest, opts =>
    parseArgs rest { opts with listSuites := true }
  | "--all" :: rest, opts =>
    parseArgs rest { opts with runAll := true }
  | "--smoke" :: rest, opts =>
    parseArgs rest { opts with config := { opts.config with smoke := true } }
  | "--self-test-shrink" :: rest, opts =>
    parseArgs rest { opts with config := { opts.config with selfTestShrink := true } }
  | "--suite" :: v :: rest, opts => do
    if isMissingVal v then
      throw "MISSING_VALUE: --suite"
    if v.any fun c => c.isWhitespace || c == '|' then
      throw s!"INVALID_SUITE: invalid character in '{v}'"
    parseArgs rest { opts with suites := opts.suites ++ [v] }
  | "--steps" :: v :: rest, opts => do
    let n ← parsePositiveSteps v
    parseArgs rest { opts with config := { opts.config with steps := n } }
  | "--seed" :: v :: rest, opts => do
    let sd ← parseSeed v
    parseArgs rest { opts with config := { opts.config with seed := sd } }
  | "--coverage-log" :: v :: rest, opts => do
    if isMissingVal v then
      throw "MISSING_VALUE: --coverage-log"
    parseArgs rest { opts with coverageLog? := some v }
  | "--nonce" :: v :: rest, opts => do
    if isMissingVal v then
      throw "MISSING_VALUE: --nonce"
    if v.trimAscii.toString != v || v.any fun c => c == '|' || c == '\n' || c == '\r' then
      throw s!"INVALID_NONCE: '{v}'"
    parseArgs rest { opts with nonce? := some v }
  | arg :: _, _ =>
    if arg == "--suite" || arg == "--steps" || arg == "--seed" ||
        arg == "--coverage-log" || arg == "--nonce" then
      .error s!"MISSING_VALUE: {arg}"
    else if arg.startsWith "-" then
      .error s!"UNKNOWN_FLAG: {arg}"
    else
      .error s!"UNEXPECTED_ARG: {arg}"

private def selectSuites (opts : CliOptions) : Except String (List FuzzSuite) := do
  if opts.suites.isEmpty then
    return registeredSuites
  let mut selected : List FuzzSuite := []
  let mut seen : List String := []
  for name in opts.suites do
    if seen.contains name then
      continue
    match registeredSuites.find? (·.name == name) with
    | some suite =>
      selected := selected ++ [suite]
      seen := seen ++ [name]
    | none =>
      throw s!"UNKNOWN_SUITE: '{name}'"
  return selected

private def validateArgs (opts : CliOptions) : Except String Unit := do
  match opts.coverageLog?, opts.nonce? with
  | some _, none | none, some _ =>
    throw "INVALID_ARGS: --coverage-log and --nonce must be passed together"
  | _, _ => pure ()
  if opts.runAll && !opts.suites.isEmpty then
    throw "CONFLICTING_FLAGS: pass either --all or --suite, not both"
  let hasRunFlag := opts.runAll || opts.config.smoke || !opts.suites.isEmpty
  if opts.listSuites && (hasRunFlag || opts.coverageLog?.isSome) then
    throw "CONFLICTING_FLAGS: --list-suites cannot be combined with run flags"
  if !opts.showHelp && !opts.listSuites && !hasRunFlag then
    throw "MISSING_MODE: pass --smoke, --all, --suite <name>, --list-suites, or --help"

private def printUsage : IO Unit := do
  IO.println "Usage: leanswe-fuzz [OPTIONS]"
  IO.println "  --list-suites           List registered fuzz suites and exit"
  IO.println "  --suite <name>          Run a named fuzz suite (repeatable)"
  IO.println "  --all                   Run all registered fuzz suites"
  IO.println "  --smoke                 Run deterministic smoke checks"
  IO.println "  --steps <n>             Number of fuzz steps per suite (>= 1)"
  IO.println "  --seed <u64>            Deterministic seed (decimal or 0x hex)"
  IO.println "  --self-test-shrink      Run each suite's shrinker self-test"
  IO.println "  --coverage-log <path>   Write nonce-authenticated coverage records"
  IO.println "  --nonce <str>           Nonce paired with --coverage-log"
  IO.println "  -h, --help              Show this help message"

/-- CLI entry point for `leanswe-fuzz`. -/
def main (args : List String) : IO UInt32 := do
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr
  let opts ← match parseArgs args with
    | .ok o => pure o
    | .error msg =>
      IO.eprintln msg
      stderr.flush
      return 2
  match validateArgs opts with
  | .ok () => pure ()
  | .error msg =>
    IO.eprintln msg
    stderr.flush
    return 2
  if opts.showHelp then
    printUsage
    stdout.flush
    return 0
  if opts.listSuites then
    for suite in registeredSuites do
      IO.println suite.name
    stdout.flush
    return 0
  let selected ← match selectSuites opts with
    | .ok ss => pure ss
    | .error msg =>
      IO.eprintln msg
      stderr.flush
      return 2
  if let (some logPath, some nonce) := (opts.coverageLog?, opts.nonce?) then
    initCoverageLog logPath nonce
  let mut failed : Array String := #[]
  try
    if selected.isEmpty then
      IO.println "FUZZ: 0 suites run"
      stdout.flush
    else
      IO.println s!"SEED={opts.config.seed}"
      stdout.flush
      for suite in selected do
        resetSuiteBuckets
        let mut ok := true
        try
          if opts.config.smoke || opts.config.selfTestShrink then
            suite.selfTestShrink opts.config.seed
            stdout.flush
          if opts.config.smoke then
            suite.runSmoke opts.config
          else
            suite.runFuzz opts.config
          stdout.flush
        catch e =>
          ok := false
          stdout.flush
          IO.eprintln s!"FUZZ_SUITE_FAILED suite={suite.name}: {e}"
          stderr.flush
          failed := failed.push suite.name
        let (hit, total) ← getSuiteBuckets
        let steps ← getSuiteSteps opts.config.steps
        if total > 0 || !ok then
          logFuzzEquiv suite.name suite.name steps hit total ok
  finally
    closeCoverageLog
  if !failed.isEmpty then
    let names := ",".intercalate failed.toList
    IO.eprintln s!"FUZZ_RUN_FAILED failed={failed.size}/{selected.length} suites={names}"
    stderr.flush
    return 1
  return 0

end Fuzz.Main

/-- Top-level executable entry point for `leanswe-fuzz`. -/
def main (args : List String) : IO UInt32 :=
  Fuzz.Main.main args
