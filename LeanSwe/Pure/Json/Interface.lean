import LeanSwe.Pure.Json.Types
import LeanSwe.Pure.Json.Impl

namespace LeanSwe.Pure.Json

/--
Parse `input` strictly according to RFC 8259 JSON syntax.

Accepts only space (`0x20`), horizontal tab (`0x09`), line feed (`0x0A`), and carriage return
(`0x0D`) as whitespace. Rejects unescaped control scalars below `0x20`, integer leading zeros,
leading `+`, leading or trailing decimal points, incomplete exponents, trailing commas, unknown
escapes, malformed `\uXXXX` escapes, unpaired or reversed UTF-16 surrogates (per the RFC 8259
Section 8.2 Unicode scalar-value restriction), and trailing non-whitespace input. Valid UTF-16
surrogate pairs are decoded into Unicode scalar values. Each parsed `JsonNumber` stores the
combined integer and fractional digits in `mantissa` (retaining trailing fractional zeros, with
`-0` mapped to `mantissa = 0`) and the adjusted base-10 exponent `rawExp - fracLen` without
evaluating `10^exponent`. Object members stay in input order.
-/
def parse (input : String) : Except JsonError Json :=
  Impl.parse input

/--
Render `value` as compact RFC 8259 JSON text with no extraneous whitespace.

Numbers with `exponent = 0` are formatted as their decimal mantissa, and numbers with nonzero
`exponent` are formatted as `<mantissa>e<exponent>`. Strings escape `"`, `\`, `\b`, `\f`, `\n`,
`\r`, and `\t`, escape any other scalar below `0x20` as lowercase `\u00XX`, and emit all remaining
scalars verbatim.
-/
def render (value : Json) : String :=
  Impl.render value

/--
Return the value bound to `key` in JSON object `value`, taking the last matching entry when keys
repeat, or `none` when `value` is not an object or does not contain `key`.
-/
def getField (value : Json) (key : String) : Option Json :=
  Impl.getField value key

/--
Return the element at 0-based `index` in JSON array `value`, or `none` when `value` is not an
array or `index` is out of bounds.
-/
def getIndex (value : Json) (index : Nat) : Option Json :=
  Impl.getIndex value index

/--
Traverse nested JSON objects starting at `value` following `keys` in order via `getField`,
returning `some value` when `keys` is empty and `none` if any lookup fails.
-/
def getPath (value : Json) (keys : List String) : Option Json :=
  Impl.getPath value keys

end LeanSwe.Pure.Json
