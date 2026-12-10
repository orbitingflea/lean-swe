import Std.Time

namespace LeanSwe.Pure.Toml

/-- RFC 3339 date-time with a UTC offset (`Z`, `z`, `+00:00`, and `-00:00` normalize to `0`). -/
structure TomlOffsetDateTime where
  /-- Calendar date and wall-clock time-of-day components. -/
  dateTime : Std.Time.PlainDateTime
  /-- UTC offset in seconds. -/
  offset : Std.Time.TimeZone.Offset
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Exact decimal representation of a TOML 1.0 floating-point literal. -/
inductive TomlFloat where
  /-- Signed decimal digits stored in `mantissa` with base-10 `exponent`, without expanding `10^exponent`. -/
  | finite (negative : Bool) (mantissa : Nat) (exponent : Int)
  /-- Positive infinity (`inf` or `+inf`). -/
  | posInf
  /-- Negative infinity (`-inf`). -/
  | negInf
  /-- Not-a-number literal (`nan`, `+nan`, or `-nan`). -/
  | nan
  deriving BEq, DecidableEq, Hashable, Repr, Inhabited

/-- Category of syntax or semantic error returned by `parse`. -/
inductive TomlErrorKind where
  /-- Malformed syntax, uppercase integer base prefix (`0X`/`0O`/`0B`), invalid escape or non-scalar Unicode escape, or invalid calendar/time literal. -/
  | parseError
  /-- Repeated key assignment, or dotted-key traversal through a scalar, array, or array of tables. -/
  | duplicateKey
  /-- Redefining an explicit or dotted table, redefining a scalar, static array, or array of tables as `[...]`, redefining a scalar, static array, or non-inline table as `[[...]]`, extending an explicit table with a dotted key, or traversing a scalar or static array in a header. -/
  | redefinedTable
  /-- Extending, reopening, or traversing a closed inline table. -/
  | immutableInlineTable
  /-- Bare carriage return (`U+000D` not followed by `U+000A`) or disallowed raw control scalar (`U+0000..U+0008`, `U+000B`, `U+000C`, `U+000E..U+001F`, `U+007F`). -/
  | invalidControl
  /-- Syntactically valid TOML 1.0 integer literal outside signed 64-bit range `[-2^63, 2^63 - 1]`. -/
  | numericOverflow
  deriving BEq, DecidableEq, Hashable, Ord, Repr, Inhabited

/-- Error returned by `parse`, with a 0-based Unicode scalar offset into the input string. -/
structure TomlError where
  /-- Error category. -/
  kind : TomlErrorKind
  /-- 0-based Unicode scalar offset into the input string. -/
  offset : Nat
  deriving BEq, DecidableEq, Hashable, Ord, Repr, Inhabited

/-- TOML 1.0 value preserving array element order and table insertion order. -/
inductive TomlValue where
  | string (value : String)
  | int (value : Int64)
  | float (value : TomlFloat)
  | bool (value : Bool)
  | offsetDateTime (value : TomlOffsetDateTime)
  | localDateTime (value : Std.Time.PlainDateTime)
  | localDate (value : Std.Time.PlainDate)
  | localTime (value : Std.Time.PlainTime)
  | array (items : Array TomlValue)
  | table (entries : Array (String × TomlValue))
  deriving Inhabited

/-- Ordered sequence of TOML table key-value entries. -/
abbrev TomlTable := Array (String × TomlValue)

private def tomlValueBeq : TomlValue → TomlValue → Bool
  | .string a, .string b => a == b
  | .int a, .int b => a == b
  | .float a, .float b => a == b
  | .bool a, .bool b => a == b
  | .offsetDateTime a, .offsetDateTime b => a == b
  | .localDateTime a, .localDateTime b => a == b
  | .localDate a, .localDate b => a == b
  | .localTime a, .localTime b => a == b
  | .array a, .array b => goArr a.toList b.toList
  | .table a, .table b => goTbl a.toList b.toList
  | _, _ => false
where
  goArr : List TomlValue → List TomlValue → Bool
    | [], [] => true
    | x :: xs, y :: ys => tomlValueBeq x y && goArr xs ys
    | _, _ => false
  goTbl : List (String × TomlValue) → List (String × TomlValue) → Bool
    | [], [] => true
    | (k1, v1) :: xs, (k2, v2) :: ys => k1 == k2 && tomlValueBeq v1 v2 && goTbl xs ys
    | _, _ => false

/-- Structural boolean equality on `TomlValue`, comparing arrays and table entries in order. -/
instance : BEq TomlValue where
  beq := tomlValueBeq

private def tomlValueRepr : TomlValue → Nat → Std.Format
  | .string s, p => Repr.addAppParen ("LeanSwe.Pure.Toml.TomlValue.string " ++ reprArg s) p
  | .int n, p => Repr.addAppParen ("LeanSwe.Pure.Toml.TomlValue.int " ++ reprArg n) p
  | .float f, p => Repr.addAppParen ("LeanSwe.Pure.Toml.TomlValue.float " ++ reprArg f) p
  | .bool b, p => Repr.addAppParen ("LeanSwe.Pure.Toml.TomlValue.bool " ++ reprArg b) p
  | .offsetDateTime dt, p => Repr.addAppParen ("LeanSwe.Pure.Toml.TomlValue.offsetDateTime " ++ reprArg dt) p
  | .localDateTime dt, p => Repr.addAppParen ("LeanSwe.Pure.Toml.TomlValue.localDateTime " ++ reprArg dt) p
  | .localDate d, p => Repr.addAppParen ("LeanSwe.Pure.Toml.TomlValue.localDate " ++ reprArg d) p
  | .localTime t, p => Repr.addAppParen ("LeanSwe.Pure.Toml.TomlValue.localTime " ++ reprArg t) p
  | .array xs, p => Repr.addAppParen ("LeanSwe.Pure.Toml.TomlValue.array #[" ++ goArr xs.toList ++ "]") p
  | .table kvs, p => Repr.addAppParen ("LeanSwe.Pure.Toml.TomlValue.table #[" ++ goTbl kvs.toList ++ "]") p
where
  goArr : List TomlValue → Std.Format
    | [] => .nil
    | [x] => tomlValueRepr x 0
    | x :: xs => tomlValueRepr x 0 ++ ", " ++ goArr xs
  goTbl : List (String × TomlValue) → Std.Format
    | [] => .nil
    | [(k, v)] => "(" ++ repr k ++ ", " ++ tomlValueRepr v 0 ++ ")"
    | (k, v) :: xs => "(" ++ repr k ++ ", " ++ tomlValueRepr v 0 ++ "), " ++ goTbl xs

instance : Repr TomlValue where
  reprPrec := tomlValueRepr

end LeanSwe.Pure.Toml
