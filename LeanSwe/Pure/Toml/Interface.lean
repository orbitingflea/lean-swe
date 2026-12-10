import LeanSwe.Pure.Toml.Types
import LeanSwe.Pure.Toml.Impl

namespace LeanSwe.Pure.Toml

/--
Parse `input` according to TOML 1.0 syntax and table-scoping semantics.

Rejects bare carriage returns (`U+000D` not followed by `U+000A`) and disallowed raw control
scalars (`U+0000..U+0008`, `U+000B`, `U+000C`, `U+000E..U+001F`, `U+007F`) anywhere in the input
with `.invalidControl` before parsing statements. Normalizes CRLF line endings to LF, including
inside multiline basic and literal strings, and trims a single LF or CRLF directly following an
opening `"""` or `'''`.

Supports bare keys (`[A-Za-z0-9_-]+`), single-line basic and literal quoted keys, dotted keys,
`[table]` and `[[array_of_tables]]` headers tracking four table provenance states (explicitly
opened by header, implicitly created as a super-table of a header, created by a dotted key, and
closed inline), immutable single-line inline tables (allowing
newlines only inside nested multiline strings or arrays), mixed-type arrays with comments and
optional trailing commas, lowercase `true`/`false`, lowercase-prefixed `0x`/`0o`/`0b` and decimal
signed 64-bit integers via `LeanSwe.Pure.NumParse.parseInt64`, exact decimal `TomlFloat` literals
(preserving the sign bit on `-0.0`, keeping combined integer and fractional digits in `mantissa`
with `exponent = rawExp - fracLen`, and mapping `inf`/`+inf` to `.posInf`, `-inf` to `.negInf`,
and `nan`/`+nan`/`-nan` to `.nan`), and all four RFC 3339 date/time forms across proleptic
Gregorian years `0000..9999` with seconds `00..59`, offsets `Z`/`z`/`±HH:MM` (normalizing zero
offsets to `0`), and fractional seconds truncated beyond 9 digits to nanoseconds.

Error kinds map as follows (with 0-based Unicode scalar `offset`):
- `.invalidControl`: bare `U+000D` or disallowed raw control scalar anywhere in `input`.
- `.numericOverflow`: syntactically valid TOML 1.0 integer outside `[-2^63, 2^63 - 1]`.
- `.immutableInlineTable`: dotted-key extension, `[table]`/`[[...]]` header reopening, or header
  traversal targeting a closed inline table.
- `.redefinedTable`: reopening an explicit or dotted table, redefining a scalar, static array, or
  array of tables as `[...]`, redefining a scalar, static array, or non-inline table as `[[...]]`,
  extending an explicit table with a dotted key, or traversing a scalar or static array in a
  header.
- `.duplicateKey`: assigning an already-present final key segment (including overwriting an inline
  table binding directly), or dotted-key traversal through a scalar, static array, or array of
  tables.
- `.parseError`: all remaining syntax, escape, non-scalar `\u`/`\U`, uppercase base prefix
  (`0X`/`0O`/`0B`), and date/time range errors.
-/
def parse (input : String) : Except TomlError TomlTable :=
  Impl.parse input

/--
Render `doc` canonically as top-level `key = value\n` assignments (`""` for an empty table).

Non-empty ASCII `[A-Za-z0-9_-]+` keys are emitted bare; all other keys and string values are
emitted as single-line basic quoted strings escaping `\`, `"`, `\b`, `\t`, `\n`, `\f`, `\r`, and
all remaining scalars in `U+0000..U+001F` plus `U+007F` as uppercase `\u00XX`. Finite `TomlFloat`
values are emitted as `[-]<mantissa>e<exponent>` so `parse` recovers the exact `TomlFloat`
structure including sign and trailing zeros; infinities and NaN emit `inf`, `-inf`, and `nan`.
Integers use `LeanSwe.Pure.NumParse.formatInt`. Nested tables render as single-line inline tables
(`{}` or `{ k1 = v1, k2 = v2 }`), arrays render as `[v1, v2]`, offsets of `0` emit `Z`, and nonzero
nanoseconds emit trimmed `.frac` digits.

`render` is total. On well-formed tables (distinct keys in every table, date years in `0..9999`,
seconds in `0..59`, and offsets that are multiples of `60` in `[-86340, 86340]`), `parse (render
doc) = .ok doc`. On non-well-formed inputs, duplicate keys are emitted verbatim, negative years
are clamped to `0000` (via `Int.toNat`), years `≥ 10000` and fixed-width fields (including offset
hours `≥ 100`) are reduced modulo their fixed digit widths, and offset seconds are truncated toward
zero in minutes.
-/
def render (doc : TomlTable) : String :=
  Impl.render doc

/--
Return the first value bound to `key` in `table`, or `none` when absent.
-/
def getField (table : TomlTable) (key : String) : Option TomlValue :=
  Impl.getField table key

/--
Traverse nested tables starting at `table` following `keys` via `getField`.

Returns `some (.table table)` when `keys` is empty, `getField table key` for a single key, and
`none` if any intermediate key is missing or bound to a non-table value.
-/
def getPath (table : TomlTable) (keys : List String) : Option TomlValue :=
  Impl.getPath table keys

end LeanSwe.Pure.Toml
