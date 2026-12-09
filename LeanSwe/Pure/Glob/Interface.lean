import LeanSwe.Pure.Glob.Types
import LeanSwe.Pure.Glob.Impl

namespace LeanSwe.Pure.Glob

/--
Validate glob `pattern` syntax without matching against a path.

Patterns are split on `/` before parsing segments, so an unescaped `\` (an odd run of trailing
backslashes immediately before `/`, since an even run escapes the backslash itself) fails with
`.trailingEscape` and a `[...]` class spanning `/` fails with `.unclosedClass`, unless an earlier
syntax error precedes `/`. Supports `*`, `?`, `[...]` / `[!...]` character classes with inclusive
ranges and literal leading or trailing `-`, `\` escapes, and whole-segment `**` wildcards.
Whole-segment `**` matches zero or more segments, except a trailing `/**` after a prefix and a
leading `**/` before `/` or end-of-pattern each require at least one segment so the adjacent `/`
stays anchored. Consecutive whole-segment `**` wildcards collapse, except a multi-segment pattern
made solely of `**` matches only paths containing at least one `/`.
-/
def validate (pattern : String) : Except GlobError Unit :=
  Impl.validate pattern

/--
Match slash-separated `path` against glob `pattern`, returning a `GlobError` if `pattern` is
malformed.
-/
def isMatch (pattern path : String) : Except GlobError Bool :=
  Impl.isMatch pattern path

/--
Return the elements of `paths` matching `pattern` in their original order, compiling `pattern`
once.
-/
def filter (pattern : String) (paths : Array String) : Except GlobError (Array String) :=
  Impl.filter pattern paths

/-- Escape glob metacharacters (`*`, `?`, `[`, `]`, `\`) with `\` while leaving `/` unchanged. -/
def escape (literal : String) : String :=
  Impl.escape literal

end LeanSwe.Pure.Glob
