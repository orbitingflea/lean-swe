namespace LeanSwe.EnvVars

/-- Classification of environment variable errors. -/
inductive EnvVarsErrorKind where
  /-- Invalid environment variable name (empty, contains `=`, or contains NUL). -/
  | invalidKey
  /-- Invalid UTF-8 encoding in an environment variable entry or value. -/
  | invalidEncoding
  /-- Required environment variable (`HOME` in `homeDir`) is unset or empty. -/
  | notFound
  deriving Repr, BEq, DecidableEq

/-- Typed environment error returned by `LeanSwe.EnvVars` operations. -/
structure EnvVarsError where
  /-- Machine-checkable error category. -/
  kind : EnvVarsErrorKind
  /-- Environment variable name associated with the error, when available. -/
  key : Option String := none
  /-- Non-empty human-readable diagnostic message. -/
  message : String
  deriving Repr, BEq, DecidableEq

end LeanSwe.EnvVars
