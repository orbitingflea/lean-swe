import Fuzz.Clock.Suite
import Fuzz.Common.Suite
import Fuzz.EnvVars.Suite
import Fuzz.Fs.Suite
import Fuzz.Process.Suite
import Fuzz.Random.Suite
import Fuzz.Stdio.Suite

open Fuzz.Common

private def suites : List FuzzSuite :=
  [Fuzz.Clock.suite, Fuzz.EnvVars.suite, Fuzz.Fs.suite, Fuzz.Process.suite, Fuzz.Random.suite,
    Fuzz.Stdio.suite]
private def usage : String :=
  "Usage:\n" ++
  "  leanswe-fuzz (-h | --help)\n" ++
  "  leanswe-fuzz --list-suites\n" ++
  "  leanswe-fuzz (--all | (--suite <name>)...) [--steps <n>] [--seed <u64>]"

private structure Cli where
  help : Bool := false
  list : Bool := false
  all : Bool := false
  suites : List String := []
  steps? : Option Nat := none
  seed? : Option UInt64 := none

private inductive Action where
  | help | list | run (selected : List FuzzSuite) (seed : UInt64) (steps : Nat)

private def parseU64 (base : Nat) : List Char → Option UInt64
  | [] => none
  | cs => cs.foldlM (init := 0) (fun acc c => do
    let d ←
      if '0' <= c && c <= '9' then some (c.toNat - '0'.toNat)
      else if base == 16 && 'a' <= c && c <= 'f' then some (10 + c.toNat - 'a'.toNat)
      else if base == 16 && 'A' <= c && c <= 'F' then some (10 + c.toNat - 'A'.toNat)
      else none
    if acc * base + d < UInt64.size then some (acc * base + d) else none)
    |>.map Nat.toUInt64

private def parseCli (reg : List FuzzSuite) (args : List String) (c : Cli := {}) :
    Except String Action := do
  let isMissingVal (v : String) :=
    v.isEmpty || v.startsWith "--" || v == "-h" || v.toList.all Char.isWhitespace
  match args with
  | [] =>
    if c.help then
      if c.list || c.all || !c.suites.isEmpty || c.steps?.isSome || c.seed?.isSome then
        throw "CONFLICTING_FLAGS: --help cannot be combined with other options"
      return .help
    if c.list then
      if c.all || !c.suites.isEmpty || c.steps?.isSome || c.seed?.isSome then
        throw "CONFLICTING_FLAGS: --list-suites cannot be combined with run options"
      return .list
    if c.all && !c.suites.isEmpty then throw "CONFLICTING_FLAGS: --all and --suite"
    if !c.all && c.suites.isEmpty then
      throw "MISSING_MODE: pass --list-suites, --all, or --suite <name>"
    let sel ←
      if c.all then pure reg
      else c.suites.mapM fun n => match reg.find? (·.name == n) with
        | some s => .ok s
        | none => .error s!"UNKNOWN_SUITE: {n}"
    return .run sel (c.seed?.getD 0x517cc1b727220a95) (c.steps?.getD 1000)
  | "-h" :: rest | "--help" :: rest =>
    if c.help then throw "DUPLICATE_FLAG: --help"
    parseCli reg rest { c with help := true }
  | "--list-suites" :: rest =>
    if c.list then throw "DUPLICATE_FLAG: --list-suites"
    parseCli reg rest { c with list := true }
  | "--all" :: rest =>
    if c.all then throw "DUPLICATE_FLAG: --all"
    parseCli reg rest { c with all := true }
  | "--suite" :: rest =>
    match rest with
    | v :: rest' =>
      if isMissingVal v || v.startsWith "-" then throw "MISSING_VALUE: --suite"
      let next := if c.suites.contains v then c.suites else c.suites ++ [v]
      parseCli reg rest' { c with suites := next }
    | [] => throw "MISSING_VALUE: --suite"
  | "--steps" :: rest =>
    if c.steps?.isSome then throw "DUPLICATE_FLAG: --steps"
    match rest with
    | v :: rest' =>
      if isMissingVal v then throw "MISSING_VALUE: --steps"
      let some n := parseU64 10 v.toList | throw s!"INVALID_STEPS: {v}"
      if n == 0 then throw s!"INVALID_STEPS: {v}"
      parseCli reg rest' { c with steps? := some n.toNat }
    | [] => throw "MISSING_VALUE: --steps"
  | "--seed" :: rest =>
    if c.seed?.isSome then throw "DUPLICATE_FLAG: --seed"
    match rest with
    | v :: rest' =>
      if isMissingVal v then throw "MISSING_VALUE: --seed"
      let parsed := match v.toList with
        | '0' :: 'x' :: xs | '0' :: 'X' :: xs => parseU64 16 xs
        | xs => parseU64 10 xs
      let some s := parsed | throw s!"INVALID_SEED: {v}"
      parseCli reg rest' { c with seed? := some s }
    | [] => throw "MISSING_VALUE: --seed"
  | tok :: _ =>
    throw s!"{if tok.startsWith "-" then "UNKNOWN_FLAG" else "UNEXPECTED_ARG"}: {tok}"

private def writeLine (h : IO.FS.Stream) (msg : String) : IO Unit := do
  h.putStrLn msg
  h.flush
private def exitMsg (h : IO.FS.Stream) (code : UInt32) (msg : String) : IO UInt32 := do
  writeLine h msg
  return code

def runWithSuites (reg : List FuzzSuite) (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  let err ← IO.getStderr
  match parseCli reg args with
  | .error e => exitMsg err 2 e
  | .ok .help => exitMsg out 0 usage
  | .ok .list =>
    for s in reg do out.putStrLn s.name
    out.flush
    return 0
  | .ok (.run [] _ _) => exitMsg out 0 "FUZZ: 0 suites run"
  | .ok (.run sel seed steps) =>
    writeLine out s!"SEED={seed} STEPS={steps}"
    let mut failed : List String := []
    for s in sel do
      try s.run seed steps
      catch e =>
        writeLine err s!"FUZZ_SUITE_FAILED suite={s.name}: {e}"
        failed := failed ++ [s.name]
    if failed.isEmpty then return 0
    let names := ", ".intercalate failed
    exitMsg err 1 s!"FUZZ_RUN_FAILED failed={failed.length}/{sel.length}: {names}"

def main (args : List String) : IO UInt32 := runWithSuites suites args
