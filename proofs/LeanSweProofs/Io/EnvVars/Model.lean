import LeanSweProofs.World

namespace LeanSweProofs.Io.EnvVars

open LeanSweProofs.World

inductive Op where
  | listEnv
  | getEnv (key : ByteArray)
  deriving BEq, DecidableEq

inductive Outcome where
  | list (entries : Array (ByteArray × ByteArray))
  | get (value? : Option ByteArray)
  deriving BEq, DecidableEq

def parseRawEntry (raw : ByteArray) : Option EnvEntry :=
  if raw.data.contains 0 then none
  else match raw.data.findIdx? (· == 0x3d) with
    | none | some 0 => none
    | some eq => some { key := raw.extract 0 eq, value := raw.extract (eq + 1) raw.size }

def parseRawEnv (raw : Array ByteArray) : Array EnvEntry :=
  raw.filterMap parseRawEntry

def lookupEnv (env : Array EnvEntry) (key : ByteArray) : Option ByteArray :=
  if !isValidEnvKey key then none
  else env.findSome? fun e => if e.key == key then some e.value else none

def worldOfRawEnv (raw : Array ByteArray) : World :=
  { procs := ProcsState.single 0 { env := parseRawEnv raw } }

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
