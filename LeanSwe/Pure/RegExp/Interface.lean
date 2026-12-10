import LeanSwe.Pure.RegExp.Types
import LeanSwe.Pure.RegExp.Impl

namespace LeanSwe.Pure.RegExp

/--
Validate regular expression `pattern` syntax and expanded syntax-tree budget without matching against input.

Supports literals, `.` (any scalar except `'\n'`), strictly ASCII shorthands (`\d`, `\D`, `\w`,
`\W`, `\s`, `\S` where `\s` matches space, `'\t'`, `'\n'`, `'\r'`, `0x0B`, and `0x0C`), escapes
`\n`, `\r`, `\t`, and escaped metacharacters (`.`, `*`, `+`, `?`, `(`, `)`, `[`, `]`, `{`, `}`,
`|`, `^`, `$`, `\`, plus `-` inside classes), `[...]` and `[^...]` classes with inclusive ranges
where `-` is literal when trailing before `]`, or when leading or immediately after a completed
range and not immediately followed by `-` and a non-`]` scalar (so `[--a]` is a range and `[--!]`
yields `invalidRange`), non-capturing `(...)` groups, `|`, concatenation, greedy quantifiers `*`,
`+`, `?`, `{m}`, `{m,}`, and `{m,n}` bounded by `maxRepetitionCount`, and input anchors `^` (index
`0`) and `$` (the end of the input). Unescaped `]` outside a class is matched
literally. After syntax validation succeeds, rejects patterns whose unsimplified expanded
syntax-tree node count exceeds `maxExpandedNodes` with `.patternTooLarge` (empty, atom, `^`, and
`$` count as `1`; parentheses add no node; binary concatenation and alternation count as
`1 + size a + size b`; repetition of `body` with lower bound `min` and optional upper bound `max?`
counts as `1 + count * size body`, where `count` is `maxVal` for `some maxVal` and
`if min == 0 then 1 else min` for `none`).
-/
def validate (pattern : String) : Except RegexError Unit :=
  Impl.validate pattern

/-- Return whether `pattern` matches the entire `haystack` from index `0` to `haystack.length`. -/
def isFullMatch (pattern haystack : String) : Except RegexError Bool :=
  Impl.isFullMatch pattern haystack

/-- Return whether `pattern` matches anywhere in `haystack`. -/
def isMatch (pattern haystack : String) : Except RegexError Bool :=
  Impl.isMatch pattern haystack

/--
Return the POSIX leftmost-longest match of `pattern` in `haystack`, picking the smallest 0-based
Unicode scalar `start` that matches and the largest `stop` reachable from that `start`.
-/
def findFirst (pattern haystack : String) : Except RegexError (Option MatchSpan) :=
  Impl.findFirst pattern haystack

/--
Return all non-overlapping leftmost-longest matches of `pattern` in `haystack`. After a zero-width
match (`start == stop`), searching resumes at `stop + 1` and stops once the search position exceeds
`haystack.length`.
-/
def findAll (pattern haystack : String) : Except RegexError (Array MatchSpan) :=
  Impl.findAll pattern haystack

/--
Replace every span returned by `findAll pattern haystack` with literal `replacement`, without
interpreting backreferences or escape sequences in `replacement`.
-/
def replaceAll (pattern haystack replacement : String) : Except RegexError String :=
  Impl.replaceAll pattern haystack replacement

/-- Split `haystack` around the spans returned by `findAll pattern haystack`, always yielding at least one element. -/
def splitBy (pattern haystack : String) : Except RegexError (Array String) :=
  Impl.splitBy pattern haystack

end LeanSwe.Pure.RegExp
