import LeanSwe.Glob.Types
import LeanSwe.Glob.Impl

namespace LeanSwe.Glob

/-- Validate glob pattern syntax without matching against a path. -/
@[inline] def validate (pattern : String) : Except GlobError Unit :=
  Internal.validate pattern

/-- Return `true` iff `pattern` matches slash-separated `path`. -/
@[inline] def isMatch (pattern path : String) : Except GlobError Bool :=
  Internal.isMatch pattern path

/-- Filter `paths` in order, keeping elements matching `pattern`. -/
@[inline] def filter (pattern : String) (paths : Array String) : Except GlobError (Array String) :=
  Internal.filter pattern paths

/-- Count elements of `paths` matching `pattern`. -/
@[inline] def countMatches (pattern : String) (paths : Array String) : Except GlobError Nat :=
  Internal.countMatches pattern paths

/-- Escape glob metacharacters (`*`, `?`, `[`, `]`, `\`) while preserving `/` separators. -/
@[inline] def escape (literal : String) : String :=
  Internal.escape literal

end LeanSwe.Glob
