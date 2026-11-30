namespace LeanSwe.Glob

/-- Classification of glob pattern syntax failures. -/
inductive GlobErrorKind where
  /-- A `[` character class was opened without a closing `]`. -/
  | unclosedClass
  /-- A character class `[]` or `[!]` contained no characters or ranges. -/
  | emptyClass
  /-- A character range `[lo-hi]` had `lo > hi`. -/
  | invalidRange
  /-- A trailing backslash `\` appeared with no character to escape. -/
  | trailingEscape
  deriving Repr, BEq, DecidableEq

/-- Typed error returned when parsing or validating a glob pattern fails. -/
structure GlobError where
  /-- Machine-checkable error category. -/
  kind : GlobErrorKind
  /-- Non-empty human-readable diagnostic message. -/
  message : String
  deriving Repr, BEq, DecidableEq

end LeanSwe.Glob
