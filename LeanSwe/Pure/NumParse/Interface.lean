import LeanSwe.Pure.NumParse.Impl

namespace LeanSwe.Pure.NumParse

/--
Parse an ASCII integer literal into an exact `Int`, returning `none` on any malformed input.

Follows the TOML 1.0 integer grammar plus uppercase base prefixes `0X`, `0O`, and `0B`. Decimal
literals accept an optional `'+'` or `'-'` sign, forbid leading zeros, and map `"0"`, `"+0"`, and
`"-0"` to `0`. Prefixed `0x`/`0X`, `0o`/`0O`, and `0b`/`0B` literals are unsigned and allow leading
zeros after the prefix. Underscore `'_'` separators are permitted strictly between two digits of
the active base. Whitespace and non-ASCII UTF-8 bytes are rejected.
-/
def parseInt (s : String) : Option Int :=
  Impl.parseInt s

/--
Parse an ASCII integer literal into a signed 64-bit `Int64`, returning `none` if malformed or out
of range.

Accepts the same grammar as `parseInt` and enforces the inclusive range `[-2^63, 2^63 - 1]`
(`[-9223372036854775808, 9223372036854775807]`) during scanning so overflowing literals fail early.
-/
def parseInt64 (s : String) : Option Int64 :=
  Impl.parseInt64 s

/--
Format `n` as a canonical base-10 ASCII string.

Produces `"0"` for zero, `[1-9][0-9]*` for positive values, and `-[1-9][0-9]*` for negative values,
never emitting `'+'`, `"-0"`, leading zeros, or `'_'`.
-/
def formatInt (n : Int) : String :=
  Impl.formatInt n

end LeanSwe.Pure.NumParse
