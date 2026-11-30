namespace LeanSwe.RegExp

/-- Classification of regex compilation failures. -/
inductive RegexErrorKind where
  /-- Every parser failure except premature EOF (e.g. unexpected character, invalid range, bad repetition, or unsupported class). -/
  | invalidSyntax
  /-- Pattern terminated prematurely while expecting closing delimiter or escape. -/
  | unexpectedEof
  deriving Repr, BEq, DecidableEq

/-- Typed error returned when parsing a regex pattern fails. -/
structure RegexError where
  /-- Machine-checkable error category. -/
  kind : RegexErrorKind
  /-- Non-empty human-readable diagnostic message. -/
  message : String
  deriving Repr, BEq, DecidableEq

/-- Matched substring together with UTF-8 byte bounds `[startByte, stopByte)` inside haystack. -/
structure MatchSpan where
  /-- Copy of the matched substring. -/
  matched : String
  /-- Inclusive UTF-8 byte start offset in the searched string. -/
  startByte : Nat
  /-- Exclusive UTF-8 byte end offset in the searched string. -/
  stopByte : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

end LeanSwe.RegExp
