namespace LeanSwe.NumParse

/-- Classification of integer and floating-point parsing failures. -/
inductive NumParseErrorKind where
  /-- Input string was empty. -/
  | emptyInput
  /-- Input syntax did not form a valid numeric literal. -/
  | invalidSyntax
  /-- A `+` or `-` sign preceded a base-prefixed integer literal (`0x`, `0o`, `0b`). -/
  | invalidSignForBase
  /-- Decimal integer or float integer significand had a disallowed leading zero. -/
  | leadingZero
  /-- Underscore `_` separator appeared outside two valid digits in the active base. -/
  | invalidUnderscore
  /-- Parsed integer value fell outside the target signed 64-bit integer range `[-2^63, 2^63 - 1]`. -/
  | overflow
  /-- Valid numeric prefix was followed by unconsumed trailing characters. -/
  | trailingChars
  deriving Repr, BEq, DecidableEq

/-- Typed error returned by `LeanSwe.NumParse` parsing operations. -/
structure NumParseError where
  /-- Machine-checkable error category. -/
  kind : NumParseErrorKind
  /-- Non-empty human-readable diagnostic message. -/
  message : String
  deriving Repr, BEq, DecidableEq

end LeanSwe.NumParse
