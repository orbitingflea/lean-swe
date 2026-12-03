import LeanSweProofs.World

/-!
Logical behavior model for `LeanSwe.Io.EnvVars` (`listEnv`, `getEnv`) over `LeanSweProofs.World`.
- Infallible (`BaseIO`) and read-only (`World` is returned unchanged).
- `listEnv` returns `self`'s ordered `(key, value)` raw-byte entries (`selfEnv?`).
- `getEnv key` returns the first matching value, or `none` if absent or invalid (empty/`=`/NUL).
- `parseRawEnv` normalizes NUL-free raw `environ` strings at the first `'='` (`0x3d`), skipping
  entries lacking `'='` or with an empty key. Outside processes preserve `selfEnv?`.
-/

namespace LeanSweProofs.Io.EnvVars

open LeanSweProofs.World

/-- Callable operations on `LeanSwe.Io.EnvVars`. -/
inductive Op where
  | listEnv
  | getEnv (key : ByteArray)
  deriving BEq, DecidableEq

/-- Observable outcome of one `LeanSwe.Io.EnvVars` operation. -/
inductive Outcome where
  | list (entries : Array (ByteArray × ByteArray))
  | get (value? : Option ByteArray)
  deriving BEq, DecidableEq

/-- Parse one NUL-free raw `environ` entry at the first `'='`, skipping malformed entries. -/
def parseRawEntry (raw : ByteArray) : Option EnvEntry :=
  if raw.data.contains 0 then none
  else match raw.data.findIdx? (· == 0x3d) with
    | none | some 0 => none
    | some eq => some { key := raw.extract 0 eq, value := raw.extract (eq + 1) raw.size }

/-- Normalize raw `environ` byte strings into ordered valid entries for `World`. -/
def parseRawEnv (raw : Array ByteArray) : Array EnvEntry :=
  raw.filterMap parseRawEntry

/-- First value matching `key` in `env`, or `none` if absent or invalid. -/
def lookupEnv (env : Array EnvEntry) (key : ByteArray) : Option ByteArray :=
  if !isValidEnvKey key then none
  else env.findSome? fun e => if e.key == key then some e.value else none

/-- Construct a single-process `World` whose active `env` is `parseRawEnv raw`. -/
def worldOfRawEnv (raw : Array ByteArray) : World :=
  { procs := ProcsState.single 0 { env := parseRawEnv raw } }

/-- Validate one observed transition against a valid `World`, preserving `World`. -/
def step (w : World) (op : Op) (out : Outcome) : Option World := do
  guard w.isValid
  let env ← w.procs.selfEnv?
  let ok : Bool := match op, out with
    | .listEnv, .list entries => entries == env.map fun e => (e.key, e.value)
    | .getEnv key, .get value? => value? == lookupEnv env key
    | _, _ => false
  guard ok
  return w

end LeanSweProofs.Io.EnvVars
