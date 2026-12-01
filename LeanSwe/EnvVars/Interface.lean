import LeanSwe.EnvVars.Types
import LeanSwe.EnvVars.Impl

namespace LeanSwe.EnvVars

@[extern "leanswe_envvars_getenv"]
private opaque rawGetEnvBytes (key : @& String) : BaseIO (Option ByteArray)

@[extern "leanswe_envvars_environ"]
private opaque rawListEnvironBytes : BaseIO (Array ByteArray)

/-- Validate `key` and look up its value in the process environment. -/
def getEnv (key : String) : IO (Except EnvVarsError (Option String)) := do
  if !Internal.isValidKey key then
    return .error
      { kind := .invalidKey
        key := some key
        message := "invalid environment variable name" }
  match ← rawGetEnvBytes key with
  | none => return .ok none
  | some bs =>
    match String.fromUTF8? bs with
    | some s => return .ok (some s)
    | none =>
      return .error
        { kind := .invalidEncoding
          key := some key
          message := "invalid UTF-8 in environment value" }

/-- Return all `(key, value)` entries from the process environment in order. -/
def listEnv : IO (Except EnvVarsError (Array (String × String))) := do
  return Internal.decodeEnviron (← rawListEnvironBytes)

/-- Return the non-empty `HOME` directory string, or `.notFound` if unset or empty. -/
def homeDir : IO (Except EnvVarsError String) := do
  match ← getEnv "HOME" with
  | .error e => return .error e
  | .ok none =>
    return .error
      { kind := .notFound
        key := some "HOME"
        message := "HOME environment variable is not set" }
  | .ok (some "") =>
    return .error
      { kind := .notFound
        key := some "HOME"
        message := "HOME environment variable is empty" }
  | .ok (some h) => return .ok h

/-- Snapshot raw NUL-free byte entries directly from `environ(7)` in order without UTF-8 decoding. -/
def listEnvironBytes : IO (Array ByteArray) :=
  rawListEnvironBytes

/-- Split a POSIX `:`-delimited search path, dropping empty segments (`""` yields `#[]`). -/
def splitSearchPath (path : String) : Array String :=
  Internal.splitSearchPath path

end LeanSwe.EnvVars
