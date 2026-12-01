import LeanSwe.EnvVars.Types

namespace LeanSwe.EnvVars.Internal

/-- Return `true` iff `key` is a valid non-empty POSIX environment variable name without `=` or NUL. -/
def isValidKey (key : String) : Bool :=
  !key.isEmpty && !key.any fun c => c == '=' || c == Char.ofNat 0

/-- Split a raw `NAME=VALUE` byte slice strictly at the first `'='` (`0x3D`), returning `none`
    when `'='` is absent or occurs at index `0` (empty key). -/
def splitFirstEqBytes (entry : ByteArray) : Option (ByteArray × ByteArray) :=
  match entry.data.findIdx? (· == 0x3D) with
  | some idx =>
    if idx == 0 then none
    else some (entry.extract 0 idx, entry.extract (idx + 1) entry.size)
  | none => none

/-- Decode raw `environ(7)` byte slices in order, skipping entries lacking `'='` or starting
    with `'='`, and failing with `.invalidEncoding` on the first non-skipped entry containing
    invalid UTF-8. -/
def decodeEnviron (entries : Array ByteArray) : Except EnvVarsError (Array (String × String)) := do
  let mut out : Array (String × String) := Array.mkEmpty entries.size
  for entry in entries do
    if let some (kBytes, vBytes) := splitFirstEqBytes entry then
      let some k := String.fromUTF8? kBytes
        | throw { kind := .invalidEncoding, key := none, message := "invalid UTF-8 in environment key" }
      let some v := String.fromUTF8? vBytes
        | throw { kind := .invalidEncoding, key := some k, message := "invalid UTF-8 in environment value" }
      out := out.push (k, v)
  return out

/-- Split a POSIX `:`-delimited search path into non-empty components. -/
def splitSearchPath (path : String) : Array String :=
  ((path.splitOn ":").filter (!·.isEmpty)).toArray

end LeanSwe.EnvVars.Internal
