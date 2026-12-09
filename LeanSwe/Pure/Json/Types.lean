namespace LeanSwe.Pure.Json

/--
Arbitrary-precision decimal JSON number representing `mantissa * 10^exponent`.
Equality and hashing compare `mantissa` and `exponent` structurally rather than by numeric value.
-/
structure JsonNumber where
  /-- Scaled integer significand, with parsed negative zero normalized to `0`. -/
  mantissa : Int
  /-- Base-10 exponent stored without expanding `10^exponent`. -/
  exponent : Int
  deriving BEq, DecidableEq, Hashable, Repr, Inhabited

/-- RFC 8259 JSON value preserving array and object member order. -/
inductive Json where
  | null
  | bool (value : Bool)
  | num (value : JsonNumber)
  /-- Decoded JSON string value. -/
  | str (value : String)
  | arr (items : Array Json)
  /-- Ordered JSON object key-value members, retaining duplicate keys. -/
  | obj (fields : Array (String × Json))
  deriving Inhabited

private def jsonBeq : Json → Json → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | .arr a, .arr b => goArr a.toList b.toList
  | .obj a, .obj b => goObj a.toList b.toList
  | _, _ => false
where
  goArr : List Json → List Json → Bool
    | [], [] => true
    | x :: xs, y :: ys => jsonBeq x y && goArr xs ys
    | _, _ => false
  goObj : List (String × Json) → List (String × Json) → Bool
    | [], [] => true
    | (k1, v1) :: xs, (k2, v2) :: ys => k1 == k2 && jsonBeq v1 v2 && goObj xs ys
    | _, _ => false

/-- Structural boolean equality on `Json`, comparing arrays and object members in order. -/
instance : BEq Json where
  beq := jsonBeq

private def jsonRepr : Json → Nat → Std.Format
  | .null, _ => "LeanSwe.Pure.Json.Json.null"
  | .bool b, p => Repr.addAppParen ("LeanSwe.Pure.Json.Json.bool " ++ reprArg b) p
  | .num n, p => Repr.addAppParen ("LeanSwe.Pure.Json.Json.num " ++ reprArg n) p
  | .str s, p => Repr.addAppParen ("LeanSwe.Pure.Json.Json.str " ++ reprArg s) p
  | .arr xs, p => Repr.addAppParen ("LeanSwe.Pure.Json.Json.arr #[" ++ goArr xs.toList ++ "]") p
  | .obj kvs, p => Repr.addAppParen ("LeanSwe.Pure.Json.Json.obj #[" ++ goObj kvs.toList ++ "]") p
where
  goArr : List Json → Std.Format
    | [] => .nil
    | [x] => jsonRepr x 0
    | x :: xs => jsonRepr x 0 ++ ", " ++ goArr xs
  goObj : List (String × Json) → Std.Format
    | [] => .nil
    | [(k, v)] => "(" ++ repr k ++ ", " ++ jsonRepr v 0 ++ ")"
    | (k, v) :: xs => "(" ++ repr k ++ ", " ++ jsonRepr v 0 ++ "), " ++ goObj xs

instance : Repr Json where
  reprPrec := jsonRepr

/-- Syntax error returned by `parse`, with 0-based Unicode scalar offsets into the input. -/
inductive JsonError where
  /-- Input ended before a token, string, or container finished, or immediately after a bare `\`. -/
  | unexpectedEof
  /-- Unexpected scalar value or unescaped control scalar below `0x20` at `offset`. -/
  | unexpectedChar (offset : Nat)
  /-- Unsupported backslash escape sequence starting at `offset`. -/
  | invalidEscape (offset : Nat)
  /-- Malformed or end-of-input-truncated `\uXXXX` escape, or unpaired or reversed UTF-16 surrogate, starting at `offset`. -/
  | invalidUnicode (offset : Nat)
  /-- Malformed or end-of-input-truncated number token beginning with `-` or an ASCII digit starting at `offset` (inputs like `+1` or `.5` yield `unexpectedChar`). -/
  | invalidNumber (offset : Nat)
  /-- Non-whitespace scalar value at `offset` following a complete top-level JSON value. -/
  | trailingInput (offset : Nat)
  deriving BEq, DecidableEq, Hashable, Ord, Repr, Inhabited

end LeanSwe.Pure.Json
