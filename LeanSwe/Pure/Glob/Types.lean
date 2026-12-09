namespace LeanSwe.Pure.Glob

/-- Syntax error returned when compiling or validating a glob pattern. -/
inductive GlobError where
  /-- A `[` character class was opened without a closing `]`. -/
  | unclosedClass
  /-- A character class `[]` or `[!]` contained no items. -/
  | emptyClass
  /-- A character range `[lo-hi]` had `lo > hi`. -/
  | invalidRange
  /-- A trailing `\` had no character to escape. -/
  | trailingEscape
  deriving BEq, DecidableEq, Hashable, Ord, Repr, Inhabited

end LeanSwe.Pure.Glob
