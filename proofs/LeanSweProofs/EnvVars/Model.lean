import LeanSwe.EnvVars.Types

/-!
Purely logical behavior model for the read-only POSIX environment boundary `LeanSwe.EnvVars`.
Covers every impure operation (`getEnv`, `listEnv`, `homeDir`, `listEnvironBytes`) over an ordered
sequence of raw NUL-free `environ(7)` byte slices (`#[]` when `environ == NULL`). Error outcomes
constrain `kind`, non-emptiness of `message`, and (when populated) consistency of the optional
`key` field, without fixing diagnostic wording or error-selection order across invalid entries.
-/

namespace LeanSweProofs.EnvVars.Model

open LeanSwe.EnvVars

/-- Logical state of the POSIX process environment (`environ(7)`): ordered raw byte slices. -/
structure EnvironState where
  /-- Ordered raw byte slices (`NAME=VALUE`, or malformed entries) in `environ(7)`. -/
  entries : Array ByteArray := #[]
  deriving BEq, Inhabited

/-- Return `true` iff `bs` contains no NUL (`0x00`) byte. -/
def isNulFree (bs : ByteArray) : Bool :=
  !bs.data.any (· == 0)

/-- Well-formedness domain of `EnvironState`: every entry is a NUL-free C-string payload. -/
def EnvironState.isWellFormed (s : EnvironState) : Bool :=
  s.entries.all isNulFree

/-- Return `true` iff `key` is a non-empty POSIX environment variable name without `'='` or NUL. -/
def isValidKey (key : String) : Bool :=
  !key.isEmpty && !key.any fun c => c == '=' || c == Char.ofNat 0

/-- Split a raw `NAME=VALUE` byte slice at the first `'='` (`0x3D`), returning `none` when `'='` is
    absent or the key prefix is empty. -/
def splitEntry (entry : ByteArray) : Option (ByteArray × ByteArray) :=
  let (k, rest) := entry.data.toList.span (· != 0x3D)
  match k, rest with
  | _ :: _, 0x3D :: v => some (ByteArray.mk k.toArray, ByteArray.mk v.toArray)
  | _, _ => none

/-- Return the raw value bytes of the first `NAME=VALUE` entry matching `keyBytes`. -/
def lookupRaw (entries : List ByteArray) (keyBytes : ByteArray) : Option ByteArray :=
  entries.findSome? fun entry =>
    match splitEntry entry with
    | some (k, v) => if k == keyBytes then some v else none
    | none => none

/-- Check that `err` carries `kind`, a non-empty diagnostic message, and an optional `key`
    satisfying `validKey` when populated (`none` is always allowed). -/
def matchesError (kind : EnvVarsErrorKind) (validKey : String → Bool) (err : EnvVarsError) : Bool :=
  err.kind == kind && !err.message.isEmpty &&
    match err.key with
    | none => true
    | some k => validKey k

/-- Check that a concrete `Except EnvVarsError α` matches a logical `Except EnvVarsErrorKind α`. -/
def matchesOutcome {α : Type} [BEq α] (validKey : String → Bool)
    (spec : Except EnvVarsErrorKind α) (actual : Except EnvVarsError α) : Bool :=
  match spec, actual with
  | .ok expected, .ok got => got == expected
  | .error kind, .error err => matchesError kind validKey err
  | _, _ => false

/-- Behavior model of `LeanSwe.EnvVars.getEnv`: validate `key`, look up the first matching entry
    in `environ(7)` order, and strictly decode its value bytes as UTF-8. -/
def getEnv (s : EnvironState) (key : String) : Except EnvVarsErrorKind (Option String) :=
  if !isValidKey key then
    .error .invalidKey
  else
    match lookupRaw s.entries.toList key.toUTF8 with
    | none => .ok none
    | some bs =>
      match String.fromUTF8? bs with
      | some v => .ok (some v)
      | none => .error .invalidEncoding

/-- Valid-UTF-8 keys among non-skipped entries whose value bytes are invalid UTF-8. -/
def invalidValueKeys (s : EnvironState) : List String :=
  (s.entries.toList.filterMap splitEntry).filterMap fun (kBytes, vBytes) =>
    match String.fromUTF8? kBytes, String.fromUTF8? vBytes with
    | some k, none => some k
    | _, _ => none

/-- Behavior model of `LeanSwe.EnvVars.listEnv`: skip entries without a non-empty key before `'='`,
    preserve entry order (including duplicates), and fail with `.invalidEncoding` if any
    non-skipped entry contains invalid UTF-8 in its key or value. -/
def listEnv (s : EnvironState) : Except EnvVarsErrorKind (Array (String × String)) := do
  let pairs := s.entries.toList.filterMap splitEntry
  let decoded ← pairs.mapM fun (kBytes, vBytes) => do
    let some k := String.fromUTF8? kBytes | throw .invalidEncoding
    let some v := String.fromUTF8? vBytes | throw .invalidEncoding
    pure (k, v)
  return decoded.toArray

/-- Behavior model of `LeanSwe.EnvVars.homeDir`: return the first `HOME` entry decoded as strict
    UTF-8, failing with `.notFound` if unset or empty and `.invalidEncoding` if invalid UTF-8. -/
def homeDir (s : EnvironState) : Except EnvVarsErrorKind String :=
  match getEnv s "HOME" with
  | .error e => .error e
  | .ok none | .ok (some "") => .error .notFound
  | .ok (some h) => .ok h

/-- Behavior model of `LeanSwe.EnvVars.listEnvironBytes`: snapshot raw entries in exact order. -/
def listEnvironBytes (s : EnvironState) : Array ByteArray :=
  s.entries

/-- Impure operations exposed by `LeanSwe.EnvVars`. -/
inductive StepReq where
  | getEnv (key : String)
  | listEnv
  | homeDir
  | listEnvironBytes
  deriving Repr, BEq, Inhabited

/-- Observed outputs of impure `LeanSwe.EnvVars` operations. -/
inductive StepOut where
  | getEnv (res : Except EnvVarsError (Option String))
  | listEnv (res : Except EnvVarsError (Array (String × String)))
  | homeDir (res : Except EnvVarsError String)
  | listEnvironBytes (res : Array ByteArray)
  deriving Inhabited

/-- Executable single-step relation: returns `some s` iff the read-only `LeanSwe.EnvVars` call
    produces an output satisfying the logical model without mutating `environ(7)`. -/
def allowedStep (s : EnvironState) (req : StepReq) (out : StepOut) : Option EnvironState :=
  let ok := match req, out with
    | .getEnv key, .getEnv res => matchesOutcome (· == key) (getEnv s key) res
    | .listEnv, .listEnv res => matchesOutcome (invalidValueKeys s).contains (listEnv s) res
    | .homeDir, .homeDir res => matchesOutcome (· == "HOME") (homeDir s) res
    | .listEnvironBytes, .listEnvironBytes res => res == listEnvironBytes s
    | _, _ => false
  if ok then some s else none

end LeanSweProofs.EnvVars.Model
