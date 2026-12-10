namespace LeanSwe.Pure.RegExp

/-- Maximum repetition count accepted in `{m}`, `{m,}`, and `{m,n}` quantifiers. -/
def maxRepetitionCount : Nat := 1000

/--
Maximum expanded syntax-tree node count accepted for a parsed pattern.

Measured on the unsimplified syntax tree with parentheses adding no node: empty, atom, `^`, and
`$` count as `1`; binary concatenation `seq a b` and alternation `alt a b` count as
`1 + size a + size b`; and repetition `rep body min max?` counts as `1 + count * size body`, where
`count` is `maxVal` for `some maxVal` and `if min == 0 then 1 else min` for `none`.
-/
def maxExpandedNodes : Nat := 10000

/-- Contiguous match slice using 0-based Unicode scalar half-open bounds `[start, stop)`. -/
structure MatchSpan where
  matched : String
  start : Nat
  stop : Nat
  deriving BEq, DecidableEq, Hashable, Repr, Inhabited

/-- Error returned when validating or compiling a regex pattern, using 0-based Unicode scalar offsets. -/
inductive RegexError where
  /-- Pattern ended immediately after a bare `\` outside or inside a character class, when no earlier left-to-right error triggers before scanning the trailing `\` as an escape (for example `a{\` yields `invalidQuantifier` and `[\d-\` yields `invalidClass`). -/
  | unexpectedEof
  /-- Unsupported backslash escape sequence starting at `offset` (including `\-` outside a character class). -/
  | invalidEscape (offset : Nat)
  /-- Character class opened with `[` at `offset` reached end of pattern without a closing `]` (when no earlier left-to-right class error, such as `invalidClass` on `[\d-\` or `invalidRange` on `[z-a\`, fires first, ending immediately after a bare `\` yields `unexpectedEof`). -/
  | unclosedClass (offset : Nat)
  /-- Character class `[]` or `[^]` opened at `offset` contained no items. -/
  | emptyClass (offset : Nat)
  /-- Character class range whose lower-bound atom starts at `offset` has lower bound greater than upper bound. -/
  | invalidRange (offset : Nat)
  /-- Character class range endpoint starting at `offset` is a shorthand escape (`\d`, `\D`, `\w`, `\W`, `\s`, or `\S`). -/
  | invalidClass (offset : Nat)
  /-- Innermost unclosed `(` group opened at `offset` reached end of pattern without a matching `)`. -/
  | unclosedGroup (offset : Nat)
  /-- Closing `)` at `offset` has no matching opening `(`. -/
  | unmatchedCloseParen (offset : Nat)
  /-- Quantifier starting at `offset` is unattached (including after `^` or `$`), stacked on another quantifier, an unescaped lone `{` or `}`, a malformed or end-of-pattern-truncated `{...}` specifier, has `m > n`, or exceeds `maxRepetitionCount`. -/
  | invalidQuantifier (offset : Nat)
  /-- Syntactically valid pattern has expanded syntax-tree node count greater than `maxExpandedNodes`. -/
  | patternTooLarge
  deriving BEq, DecidableEq, Hashable, Ord, Repr, Inhabited

end LeanSwe.Pure.RegExp
