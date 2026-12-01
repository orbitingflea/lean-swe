namespace LeanSwe.Json

/-- Classification of JSON parsing, navigation, and decoding failures. -/
inductive JsonErrorKind where
  /-- Input text was not valid RFC 8259 JSON syntax. -/
  | parseError
  /-- Expected object field was absent during lookup. -/
  | missingField
  /-- JSON value did not match the expected container or target shape (e.g. non-object or non-array). -/
  | typeMismatch
  /-- `Lean.FromJson` decoding failed on a JSON value. -/
  | decodeError
  deriving Repr, BEq, DecidableEq

/-- Typed error returned by `LeanSwe.Json` operations. -/
structure JsonError where
  /-- Machine-checkable error category. -/
  kind : JsonErrorKind
  /-- Non-empty human-readable diagnostic message. -/
  message : String
  /-- Optional JSON field name or dot-separated field path where the failure occurred. -/
  path : Option String := none
  deriving Repr, BEq, DecidableEq

end LeanSwe.Json
