import LeanSwe.Pure.Toml.Types
import LeanSwe.Pure.NumParse.Interface

namespace LeanSwe.Pure.Toml.Impl

open LeanSwe.Pure.Toml

def isBareKeyChar (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '_' || c == '-'

def isValidBareKey (s : String) : Bool :=
  !s.isEmpty && s.toList.all isBareKeyChar

def isDisallowedControl (c : Char) : Bool :=
  let n := c.toNat
  n ≤ 0x08 || n == 0x0B || n == 0x0C || (0x0E ≤ n && n ≤ 0x1F) || n == 0x7F

def isHorizWs (c : Char) : Bool :=
  c == ' ' || c == '\t'

def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

def isAsciiDigit19 (c : Char) : Bool :=
  '1' ≤ c && c ≤ '9'

def digitVal (c : Char) : Nat :=
  c.toNat - 0x30

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 0x30)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 0x61 + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 0x41 + 10)
  else none

def mkErr (kind : TomlErrorKind) (offset : Nat) : TomlError :=
  { kind, offset }

def checkControl (pos : Nat) : List Char → Option TomlError
  | [] => none
  | '\r' :: '\n' :: rest => checkControl (pos + 2) rest
  | '\r' :: _ => some (mkErr .invalidControl pos)
  | c :: rest =>
    if isDisallowedControl c then some (mkErr .invalidControl pos)
    else checkControl (pos + 1) rest

def matchNewline (pos : Nat) : List Char → Option (List Char × Nat)
  | '\n' :: rest => some (rest, pos + 1)
  | '\r' :: '\n' :: rest => some (rest, pos + 2)
  | _ => none

def skipHorizWs (pos : Nat) : List Char → List Char × Nat
  | c :: rest => if isHorizWs c then skipHorizWs (pos + 1) rest else (c :: rest, pos)
  | [] => ([], pos)

def skipHorizAndNl (pos : Nat) : List Char → List Char × Nat
  | '\n' :: rest => skipHorizAndNl (pos + 1) rest
  | '\r' :: '\n' :: rest => skipHorizAndNl (pos + 2) rest
  | c :: rest => if isHorizWs c then skipHorizAndNl (pos + 1) rest else (c :: rest, pos)
  | [] => ([], pos)

def skipCommentBody (pos : Nat) : List Char → List Char × Nat
  | [] => ([], pos)
  | '\n' :: rest => ('\n' :: rest, pos)
  | '\r' :: rest => ('\r' :: rest, pos)
  | _ :: rest => skipCommentBody (pos + 1) rest

def skipHorizAndComment (pos : Nat) (cs : List Char) : List Char × Nat :=
  match skipHorizWs pos cs with
  | ('#' :: rest, p) => skipCommentBody (p + 1) rest
  | other => other

def skipTriviaNewlinesAux (inComment : Bool) (pos : Nat) : List Char → List Char × Nat
  | [] => ([], pos)
  | '\n' :: rest => skipTriviaNewlinesAux false (pos + 1) rest
  | '\r' :: '\n' :: rest => skipTriviaNewlinesAux false (pos + 2) rest
  | c :: rest =>
    if inComment then skipTriviaNewlinesAux true (pos + 1) rest
    else if isHorizWs c then skipTriviaNewlinesAux false (pos + 1) rest
    else if c == '#' then skipTriviaNewlinesAux true (pos + 1) rest
    else (c :: rest, pos)

def skipTriviaNewlines (pos : Nat) (cs : List Char) : List Char × Nat :=
  skipTriviaNewlinesAux false pos cs

def hex4Val (h1 h2 h3 h4 : Char) : Option Nat :=
  match hexVal h1, hexVal h2, hexVal h3, hexVal h4 with
  | some d1, some d2, some d3, some d4 => some (((d1 * 16 + d2) * 16 + d3) * 16 + d4)
  | _, _, _, _ => none

def simpleEscapeChar : Char → Option Char
  | 'b' => some (Char.ofNat 0x08)
  | 't' => some '\t'
  | 'n' => some '\n'
  | 'f' => some (Char.ofNat 0x0C)
  | 'r' => some '\r'
  | '"' => some '"'
  | '\\' => some '\\'
  | _ => none

def parseUnicodeCode (errPos nextPos code : Nat) (rest : List Char) :
    Except TomlError (Char × List Char × Nat) :=
  if h : Nat.isValidChar code then
    .ok (Char.ofNatAux code h, rest, nextPos)
  else
    .error (mkErr .parseError errPos)

def parseBasicEscape (escPos : Nat) : List Char → Except TomlError (Char × List Char × Nat)
  | 'u' :: h1 :: h2 :: h3 :: h4 :: rest =>
    match hex4Val h1 h2 h3 h4 with
    | some code => parseUnicodeCode escPos (escPos + 6) code rest
    | none => .error (mkErr .parseError escPos)
  | 'U' :: h1 :: h2 :: h3 :: h4 :: h5 :: h6 :: h7 :: h8 :: rest =>
    match hex4Val h1 h2 h3 h4, hex4Val h5 h6 h7 h8 with
    | some hi, some lo => parseUnicodeCode escPos (escPos + 10) (hi * 65536 + lo) rest
    | _, _ => .error (mkErr .parseError escPos)
  | c :: rest =>
    match simpleEscapeChar c with
    | some ch => .ok (ch, rest, escPos + 2)
    | none => .error (mkErr .parseError escPos)
  | [] => .error (mkErr .parseError escPos)

def parseBasicStringBody (pos : Nat) (acc : List Char) :
    List Char → Except TomlError (String × List Char × Nat)
  | [] => .error (mkErr .parseError pos)
  | '\n' :: _ => .error (mkErr .parseError pos)
  | '\r' :: _ => .error (mkErr .parseError pos)
  | '"' :: rest => .ok (String.ofList acc.reverse, rest, pos + 1)
  | '\\' :: rest =>
    match rest with
    | 'u' :: h1 :: h2 :: h3 :: h4 :: r =>
      match hex4Val h1 h2 h3 h4 with
      | some code =>
        if h : Nat.isValidChar code then
          parseBasicStringBody (pos + 6) (Char.ofNatAux code h :: acc) r
        else .error (mkErr .parseError pos)
      | none => .error (mkErr .parseError pos)
    | 'U' :: h1 :: h2 :: h3 :: h4 :: h5 :: h6 :: h7 :: h8 :: r =>
      match hex4Val h1 h2 h3 h4, hex4Val h5 h6 h7 h8 with
      | some hi, some lo =>
        let code := hi * 65536 + lo
        if h : Nat.isValidChar code then
          parseBasicStringBody (pos + 10) (Char.ofNatAux code h :: acc) r
        else .error (mkErr .parseError pos)
      | _, _ => .error (mkErr .parseError pos)
    | c :: r =>
      match simpleEscapeChar c with
      | some ch => parseBasicStringBody (pos + 2) (ch :: acc) r
      | none => .error (mkErr .parseError pos)
    | [] => .error (mkErr .parseError pos)
  | c :: rest => parseBasicStringBody (pos + 1) (c :: acc) rest

def parseLiteralStringBody (pos : Nat) (acc : List Char) :
    List Char → Except TomlError (String × List Char × Nat)
  | [] => .error (mkErr .parseError pos)
  | '\n' :: _ => .error (mkErr .parseError pos)
  | '\r' :: _ => .error (mkErr .parseError pos)
  | '\'' :: rest => .ok (String.ofList acc.reverse, rest, pos + 1)
  | c :: rest => parseLiteralStringBody (pos + 1) (c :: acc) rest

def parseMultilineBasicBodyFuel :
    Nat → Nat → List Char → List Char → Except TomlError (String × List Char × Nat)
  | 0, pos, _, _ => .error (mkErr .parseError pos)
  | _ + 1, pos, _, [] => .error (mkErr .parseError pos)
  | _ + 1, pos, _, '"' :: '"' :: '"' :: '"' :: '"' :: '"' :: _ => .error (mkErr .parseError pos)
  | _ + 1, pos, acc, '"' :: '"' :: '"' :: '"' :: '"' :: rest =>
    .ok (String.ofList ('"' :: '"' :: acc).reverse, rest, pos + 5)
  | _ + 1, pos, acc, '"' :: '"' :: '"' :: '"' :: rest =>
    .ok (String.ofList ('"' :: acc).reverse, rest, pos + 4)
  | _ + 1, pos, acc, '"' :: '"' :: '"' :: rest =>
    .ok (String.ofList acc.reverse, rest, pos + 3)
  | fuel + 1, pos, acc, '\r' :: '\n' :: rest =>
    parseMultilineBasicBodyFuel fuel (pos + 2) ('\n' :: acc) rest
  | fuel + 1, pos, acc, '\\' :: rest =>
    match parseBasicEscape pos rest with
    | .ok (ch, afterEsc, nextPos) => parseMultilineBasicBodyFuel fuel nextPos (ch :: acc) afterEsc
    | .error err =>
      let (afterWs, posWs) := skipHorizWs (pos + 1) rest
      match matchNewline posWs afterWs with
      | some (afterNl, posNl) =>
        let (afterTrim, posTrim) := skipHorizAndNl posNl afterNl
        parseMultilineBasicBodyFuel fuel posTrim acc afterTrim
      | none => .error err
  | fuel + 1, pos, acc, c :: rest => parseMultilineBasicBodyFuel fuel (pos + 1) (c :: acc) rest

def parseMultilineBasicString (fuel pos : Nat) (cs : List Char) :
    Except TomlError (String × List Char × Nat) :=
  let (body, bodyPos) :=
    match matchNewline pos cs with
    | some pair => pair
    | none => (cs, pos)
  parseMultilineBasicBodyFuel fuel bodyPos [] body

def parseMultilineLiteralBody (pos : Nat) (acc : List Char) :
    List Char → Except TomlError (String × List Char × Nat)
  | [] => .error (mkErr .parseError pos)
  | '\'' :: '\'' :: '\'' :: '\'' :: '\'' :: '\'' :: _ => .error (mkErr .parseError pos)
  | '\'' :: '\'' :: '\'' :: '\'' :: '\'' :: rest =>
    .ok (String.ofList ('\'' :: '\'' :: acc).reverse, rest, pos + 5)
  | '\'' :: '\'' :: '\'' :: '\'' :: rest =>
    .ok (String.ofList ('\'' :: acc).reverse, rest, pos + 4)
  | '\'' :: '\'' :: '\'' :: rest =>
    .ok (String.ofList acc.reverse, rest, pos + 3)
  | '\r' :: '\n' :: rest =>
    parseMultilineLiteralBody (pos + 2) ('\n' :: acc) rest
  | c :: rest => parseMultilineLiteralBody (pos + 1) (c :: acc) rest

def parseMultilineLiteralString (pos : Nat) (cs : List Char) :
    Except TomlError (String × List Char × Nat) :=
  let (body, bodyPos) :=
    match matchNewline pos cs with
    | some pair => pair
    | none => (cs, pos)
  parseMultilineLiteralBody bodyPos [] body

def takeBareKeyChars (pos : Nat) (acc : List Char) : List Char → List Char × List Char × Nat
  | c :: rest =>
    if isBareKeyChar c then takeBareKeyChars (pos + 1) (c :: acc) rest
    else (acc.reverse, c :: rest, pos)
  | [] => (acc.reverse, [], pos)

def parseKeySegment (pos : Nat) : List Char → Except TomlError (String × List Char × Nat)
  | '"' :: '"' :: '"' :: _ => .error (mkErr .parseError pos)
  | '\'' :: '\'' :: '\'' :: _ => .error (mkErr .parseError pos)
  | '"' :: rest => parseBasicStringBody (pos + 1) [] rest
  | '\'' :: rest => parseLiteralStringBody (pos + 1) [] rest
  | cs =>
    let (ks, rest, nextPos) := takeBareKeyChars pos [] cs
    if ks.isEmpty then .error (mkErr .parseError pos)
    else .ok (String.ofList ks, rest, nextPos)

def parseDottedKeyFuel :
    Nat → Nat → List String → List Char → Except TomlError (List String × List Char × Nat)
  | 0, pos, _, _ => .error (mkErr .parseError pos)
  | fuel + 1, pos, revAcc, cs =>
    match parseKeySegment pos cs with
    | .error e => .error e
    | .ok (k, r1, p1) =>
      let nextAcc := k :: revAcc
      match skipHorizWs p1 r1 with
      | ('.' :: r2, p2) =>
        let (r3, p3) := skipHorizWs (p2 + 1) r2
        parseDottedKeyFuel fuel p3 nextAcc r3
      | (other, p2) => .ok (nextAcc.reverse, other, p2)

def twoDigitsNat (c1 c2 : Char) : Option Nat :=
  if isAsciiDigit c1 && isAsciiDigit c2 then some (digitVal c1 * 10 + digitVal c2) else none

def fourDigitsNat (c1 c2 c3 c4 : Char) : Option Nat :=
  if isAsciiDigit c1 && isAsciiDigit c2 && isAsciiDigit c3 && isAsciiDigit c4 then
    some (((digitVal c1 * 10 + digitVal c2) * 10 + digitVal c3) * 10 + digitVal c4)
  else none

def hasDatePrefix : List Char → Bool
  | y1 :: y2 :: y3 :: y4 :: '-' :: m1 :: m2 :: '-' :: d1 :: d2 :: _ =>
    isAsciiDigit y1 && isAsciiDigit y2 && isAsciiDigit y3 && isAsciiDigit y4 &&
    isAsciiDigit m1 && isAsciiDigit m2 && isAsciiDigit d1 && isAsciiDigit d2
  | _ => false

def hasTimePrefix : List Char → Bool
  | h1 :: h2 :: ':' :: m1 :: m2 :: ':' :: s1 :: s2 :: _ =>
    isAsciiDigit h1 && isAsciiDigit h2 && isAsciiDigit m1 && isAsciiDigit m2 &&
    isAsciiDigit s1 && isAsciiDigit s2
  | _ => false

def takeDigits (acc : List Char) : List Char → List Char × List Char
  | c :: rest => if isAsciiDigit c then takeDigits (c :: acc) rest else (acc.reverse, c :: rest)
  | [] => (acc.reverse, [])

def fracDigitsToNanosAux : Nat → Nat → List Char → Nat
  | 0, acc, _ => acc
  | k + 1, acc, c :: rest => fracDigitsToNanosAux k (acc * 10 + digitVal c) rest
  | k + 1, acc, [] => fracDigitsToNanosAux k (acc * 10) []

def fracDigitsToNanos (ds : List Char) : Nat :=
  min 999999999 (fracDigitsToNanosAux 9 0 ds)

def parseDatePart (pos : Nat) : List Char → Except TomlError (Std.Time.PlainDate × List Char)
  | y1 :: y2 :: y3 :: y4 :: '-' :: m1 :: m2 :: '-' :: d1 :: d2 :: rest =>
    match fourDigitsNat y1 y2 y3 y4, twoDigitsNat m1 m2, twoDigitsNat d1 d2 with
    | some y, some m, some d =>
      if hm : 1 ≤ m ∧ m ≤ 12 then
        if hd : 1 ≤ d ∧ d ≤ 31 then
          match Std.Time.PlainDate.ofYearMonthDay?
              (Std.Time.Year.Offset.ofInt (Int.ofNat y))
              (Std.Time.Month.Ordinal.ofNat m hm)
              (Std.Time.Day.Ordinal.ofNat d hd) with
          | some date => .ok (date, rest)
          | none => .error (mkErr .parseError pos)
        else .error (mkErr .parseError pos)
      else .error (mkErr .parseError pos)
    | _, _, _ => .error (mkErr .parseError pos)
  | _ => .error (mkErr .parseError pos)

def parseTimePart (pos : Nat) : List Char → Except TomlError (Std.Time.PlainTime × List Char)
  | h1 :: h2 :: ':' :: m1 :: m2 :: ':' :: s1 :: s2 :: rest =>
    match twoDigitsNat h1 h2, twoDigitsNat m1 m2, twoDigitsNat s1 s2 with
    | some hh, some mm, some ss =>
      if hOk : hh ≤ 23 then
        if mOk : mm ≤ 59 then
          if sOk : ss ≤ 59 then
            match rest with
            | '.' :: fracStart =>
              let (fracDs, afterFrac) := takeDigits [] fracStart
              if fracDs.isEmpty then .error (mkErr .parseError pos)
              else
                let nano := fracDigitsToNanos fracDs
                let tm := Std.Time.PlainTime.mk
                  (Std.Time.Hour.Ordinal.ofNat hh hOk)
                  (Std.Time.Minute.Ordinal.ofNat mm mOk)
                  (Std.Time.Second.Ordinal.ofNat ss (Nat.le_trans sOk (by decide)))
                  (Std.Time.Nanosecond.Ordinal.ofNat nano (Nat.min_le_left _ _))
                .ok (tm, afterFrac)
            | other =>
              let tm := Std.Time.PlainTime.mk
                (Std.Time.Hour.Ordinal.ofNat hh hOk)
                (Std.Time.Minute.Ordinal.ofNat mm mOk)
                (Std.Time.Second.Ordinal.ofNat ss (Nat.le_trans sOk (by decide)))
                (Std.Time.Nanosecond.Ordinal.ofNat 0 (by decide))
              .ok (tm, other)
          else .error (mkErr .parseError pos)
        else .error (mkErr .parseError pos)
      else .error (mkErr .parseError pos)
    | _, _, _ => .error (mkErr .parseError pos)
  | _ => .error (mkErr .parseError pos)

def parseOffsetPart (pos : Nat) : List Char → Except TomlError Std.Time.TimeZone.Offset
  | ['Z'] | ['z'] => .ok (Std.Time.TimeZone.Offset.ofSeconds 0)
  | [sign, h1, h2, ':', m1, m2] =>
    if sign == '+' || sign == '-' then
      match twoDigitsNat h1 h2, twoDigitsNat m1 m2 with
      | some hh, some mm =>
        if hh ≤ 23 && mm ≤ 59 then
          let total : Int := Int.ofNat (hh * 3600 + mm * 60)
          let sec : Int := if total == 0 then 0 else if sign == '-' then -total else total
          .ok (Std.Time.TimeZone.Offset.ofSeconds (Std.Time.Second.Offset.ofInt sec))
        else .error (mkErr .parseError pos)
      | _, _ => .error (mkErr .parseError pos)
    else .error (mkErr .parseError pos)
  | _ => .error (mkErr .parseError pos)

def parseDateTimeChars (pos : Nat) (cs : List Char) : Option (Except TomlError TomlValue) :=
  if hasDatePrefix cs then
    match parseDatePart pos cs with
    | .error e => some (.error e)
    | .ok (date, []) => some (.ok (.localDate date))
    | .ok (date, sep :: timeCs) =>
      if sep == 'T' || sep == 't' || sep == ' ' then
        match parseTimePart pos timeCs with
        | .error e => some (.error e)
        | .ok (tm, []) => some (.ok (.localDateTime (Std.Time.PlainDateTime.mk date tm)))
        | .ok (tm, offCs) =>
          match parseOffsetPart pos offCs with
          | .error e => some (.error e)
          | .ok off => some (.ok (.offsetDateTime { dateTime := Std.Time.PlainDateTime.mk date tm, offset := off }))
      else some (.error (mkErr .parseError pos))
  else if hasTimePrefix cs then
    match parseTimePart pos cs with
    | .error e => some (.error e)
    | .ok (tm, []) => some (.ok (.localTime tm))
    | .ok (_, _ :: _) => some (.error (mkErr .parseError pos))
  else if cs.contains ':' then
    some (.error (mkErr .parseError pos))
  else
    none

def isUnquotedDelim (c : Char) : Bool :=
  isHorizWs c || c == '\n' || c == '\r' || c == '#' || c == ',' || c == ']' || c == '}'

def takeNonDelim (pos : Nat) (acc : List Char) : List Char → List Char × List Char × Nat
  | c :: rest =>
    if isUnquotedDelim c then (acc.reverse, c :: rest, pos)
    else takeNonDelim (pos + 1) (c :: acc) rest
  | [] => (acc.reverse, [], pos)

def takeUnquotedTokenChars (pos : Nat) (cs : List Char) : List Char × List Char × Nat :=
  match cs with
  | y1 :: y2 :: y3 :: y4 :: '-' :: m1 :: m2 :: '-' :: d1 :: d2 :: ' ' :: t0 :: rest =>
    if isAsciiDigit y1 && isAsciiDigit y2 && isAsciiDigit y3 && isAsciiDigit y4 &&
       isAsciiDigit m1 && isAsciiDigit m2 && isAsciiDigit d1 && isAsciiDigit d2 &&
       isAsciiDigit t0 then
      let pfx := [y1, y2, y3, y4, '-', m1, m2, '-', d1, d2, ' ', t0]
      let (tail, after, nextPos) := takeNonDelim (pos + 12) [] rest
      (pfx ++ tail, after, nextPos)
    else takeNonDelim pos [] cs
  | _ => takeNonDelim pos [] cs

def scanFloatDigits (acc count : Nat) (prevSep : Bool) :
    List Char → Option (Nat × Nat × List Char)
  | '_' :: rest =>
    if prevSep || count == 0 then none
    else scanFloatDigits acc count true rest
  | c :: rest =>
    if isAsciiDigit c then
      scanFloatDigits (acc * 10 + digitVal c) (count + 1) false rest
    else if prevSep || count == 0 then none
    else some (acc, count, c :: rest)
  | [] =>
    if prevSep || count == 0 then none
    else some (acc, count, [])

def parseFloatChars (pos : Nat) (cs : List Char) : Except TomlError TomlFloat :=
  match cs with
  | ['i', 'n', 'f'] | ['+', 'i', 'n', 'f'] => .ok .posInf
  | ['-', 'i', 'n', 'f'] => .ok .negInf
  | ['n', 'a', 'n'] | ['+', 'n', 'a', 'n'] | ['-', 'n', 'a', 'n'] => .ok .nan
  | _ =>
    let (neg, r0) :=
      match cs with
      | '+' :: rest => (false, rest)
      | '-' :: rest => (true, rest)
      | other => (false, other)
    let intPart : Option (Nat × List Char) :=
      match r0 with
      | '0' :: rest => some (0, rest)
      | c :: rest =>
        if isAsciiDigit19 c then
          match scanFloatDigits (digitVal c) 1 false rest with
          | some (mag, _, after) => some (mag, after)
          | none => none
        else none
      | [] => none
    match intPart with
    | none => .error (mkErr .parseError pos)
    | some (intMag, r1) =>
      let fracPart : Option (Bool × Nat × Nat × List Char) :=
        match r1 with
        | '.' :: rest =>
          match scanFloatDigits intMag 0 false rest with
          | some (mag, cnt, after) => some (true, mag, cnt, after)
          | none => none
        | other => some (false, intMag, 0, other)
      match fracPart with
      | none => .error (mkErr .parseError pos)
      | some (hasFrac, mag, fracLen, r2) =>
        let expPart : Option (Bool × Int × List Char) :=
          match r2 with
          | 'e' :: rest | 'E' :: rest =>
            let (expNeg, r3) :=
              match rest with
              | '+' :: r => (false, r)
              | '-' :: r => (true, r)
              | other => (false, other)
            match scanFloatDigits 0 0 false r3 with
            | some (expMag, _, after) =>
              some (true, if expNeg then -(Int.ofNat expMag) else Int.ofNat expMag, after)
            | none => none
          | other => some (false, 0, other)
        match expPart with
        | some (hasExp, rawExp, []) =>
          if hasFrac || hasExp then .ok (.finite neg mag (rawExp - Int.ofNat fracLen))
          else .error (mkErr .parseError pos)
        | _ => .error (mkErr .parseError pos)

def hasUppercaseBasePrefix : List Char → Bool
  | '0' :: 'X' :: _ | '0' :: 'O' :: _ | '0' :: 'B' :: _
  | '+' :: '0' :: 'X' :: _ | '+' :: '0' :: 'O' :: _ | '+' :: '0' :: 'B' :: _
  | '-' :: '0' :: 'X' :: _ | '-' :: '0' :: 'O' :: _ | '-' :: '0' :: 'B' :: _ => true
  | _ => false

def isFloatCandidate (cs : List Char) : Bool :=
  let isSpecial :=
    cs == ['i', 'n', 'f'] || cs == ['+', 'i', 'n', 'f'] || cs == ['-', 'i', 'n', 'f'] ||
    cs == ['n', 'a', 'n'] || cs == ['+', 'n', 'a', 'n'] || cs == ['-', 'n', 'a', 'n']
  let hasHexPrefix :=
    match cs with
    | '0' :: 'x' :: _ | '0' :: 'X' :: _
    | '+' :: '0' :: 'x' :: _ | '-' :: '0' :: 'x' :: _
    | '+' :: '0' :: 'X' :: _ | '-' :: '0' :: 'X' :: _ => true
    | _ => false
  isSpecial || (!hasHexPrefix && (cs.contains '.' || cs.contains 'e' || cs.contains 'E'))

def isBaseDigitChar (base : Nat) (c : Char) : Bool :=
  match hexVal c with
  | some d => d < base
  | none => false

def scanIntDigits (base : Nat) (prevSep : Bool) : List Char → Bool
  | [] => !prevSep
  | '_' :: rest => if prevSep then false else scanIntDigits base true rest
  | c :: rest => if isBaseDigitChar base c then scanIntDigits base false rest else false

def isValidDecChars : List Char → Bool
  | ['0'] => true
  | c :: rest => if isAsciiDigit19 c then scanIntDigits 10 false rest else false
  | [] => false

def isValidIntSyntax : List Char → Bool
  | [] => false
  | '+' :: rest | '-' :: rest => isValidDecChars rest
  | '0' :: 'x' :: rest | '0' :: 'X' :: rest => scanIntDigits 16 true rest
  | '0' :: 'o' :: rest | '0' :: 'O' :: rest => scanIntDigits 8 true rest
  | '0' :: 'b' :: rest | '0' :: 'B' :: rest => scanIntDigits 2 true rest
  | '0' :: _ :: _ => false
  | cs => isValidDecChars cs

def classifyScalar (pos : Nat) (cs : List Char) : Except TomlError TomlValue :=
  match cs with
  | [] => .error (mkErr .parseError pos)
  | ['t', 'r', 'u', 'e'] => .ok (.bool true)
  | ['f', 'a', 'l', 's', 'e'] => .ok (.bool false)
  | _ =>
    match parseDateTimeChars pos cs with
    | some res => res
    | none =>
      if isFloatCandidate cs then
        match parseFloatChars pos cs with
        | .ok f => .ok (.float f)
        | .error e => .error e
      else if hasUppercaseBasePrefix cs then
        .error (mkErr .parseError pos)
      else
        let tok := String.ofList cs
        match LeanSwe.Pure.NumParse.parseInt64 tok with
        | some n => .ok (.int n)
        | none =>
          if isValidIntSyntax cs then .error (mkErr .numericOverflow pos)
          else .error (mkErr .parseError pos)

inductive TableKind where
  | explicit
  | subtableImplicit
  | dotted
  | inline
  deriving Repr, BEq, DecidableEq

inductive RbColor where
  | red
  | black

inductive StrMap (α : Type) where
  | leaf
  | node (color : RbColor) (left : StrMap α) (key : String) (val : α) (right : StrMap α)

namespace StrMap

def get? {α : Type} (m : StrMap α) (k : String) : Option α :=
  match m with
  | .leaf => none
  | .node _ l mk mv r =>
    match compare k mk with
    | .lt => l.get? k
    | .eq => some mv
    | .gt => r.get? k

def balance {α : Type} : RbColor → StrMap α → String → α → StrMap α → StrMap α
  | .black, .node .red (.node .red a xk xv b) yk yv c, zk, zv, d
  | .black, .node .red a xk xv (.node .red b yk yv c), zk, zv, d
  | .black, a, xk, xv, .node .red (.node .red b yk yv c) zk zv d
  | .black, a, xk, xv, .node .red b yk yv (.node .red c zk zv d) =>
    .node .red (.node .black a xk xv b) yk yv (.node .black c zk zv d)
  | c, a, xk, xv, b => .node c a xk xv b

def ins {α : Type} (k : String) (v : α) : StrMap α → StrMap α
  | .leaf => .node .red .leaf k v .leaf
  | .node c l mk mv r =>
    match compare k mk with
    | .lt => balance c (ins k v l) mk mv r
    | .eq => .node c l k v r
    | .gt => balance c l mk mv (ins k v r)

def insert {α : Type} (m : StrMap α) (k : String) (v : α) : StrMap α :=
  match ins k v m with
  | .leaf => .leaf
  | .node _ l mk mv r => .node .black l mk mv r

end StrMap

instance {α : Type} : EmptyCollection (StrMap α) := ⟨.leaf⟩

inductive Node where
  | leaf (val : TomlValue)
  | table (kind : TableKind) (revKeys : List String) (values : StrMap Node)
  | aot (revElems : List (List String × StrMap Node))

abbrev NodeMap := StrMap Node

abbrev TableEntries := List String × NodeMap

def emptyTable : TableEntries := ([], ∅)

def collectTableEntries (revKeys : List String) (values : StrMap TomlValue)
    (acc : List (String × TomlValue)) : List (String × TomlValue) :=
  match revKeys with
  | [] => acc
  | k :: rest =>
    let nextAcc :=
      match values.get? k with
      | some v => (k, v) :: acc
      | none => acc
    collectTableEntries rest values nextAcc

def nodeToTomlValue (n : Node) : TomlValue :=
  match n with
  | .leaf v => v
  | .table _ revKeys values => .table (collectTableEntries revKeys (mapValues values) []).toArray
  | .aot revElems => .array (aotToTomlGo revElems []).toArray
termination_by sizeOf n
where
  mapValues : StrMap Node → StrMap TomlValue
    | .leaf => .leaf
    | .node c l k v r => .node c (mapValues l) k (nodeToTomlValue v) (mapValues r)
  termination_by m => sizeOf m
  aotToTomlGo (revElems : List TableEntries) (acc : List TomlValue) : List TomlValue :=
    match revElems with
    | [] => acc
    | (revKeys, values) :: rest =>
      aotToTomlGo rest (.table (collectTableEntries revKeys (mapValues values) []).toArray :: acc)
  termination_by sizeOf revElems

def entriesToTomlList (revKeys : List String) (values : NodeMap) : List (String × TomlValue) :=
  collectTableEntries revKeys (nodeToTomlValue.mapValues values) []

def valueToInlineNode : TomlValue → Node
  | .table t =>
    let (revKeys, values) := inlineEntriesGo t.toList [] ∅
    .table .inline revKeys values
  | other => .leaf other
where
  inlineEntriesGo : List (String × TomlValue) → List String → NodeMap → TableEntries
    | [], revKeys, values => (revKeys, values)
    | (k, v) :: rest, revKeys, values =>
      inlineEntriesGo rest (k :: revKeys) (values.insert k (valueToInlineNode v))

def insertDottedEntries (errPos : Nat) :
    TableEntries → List String → Node → Except TomlError TableEntries
  | _, [], _ => .error (mkErr .parseError errPos)
  | (revKeys, values), [k], newNode =>
    match values.get? k with
    | none => .ok (k :: revKeys, values.insert k newNode)
    | some _ => .error (mkErr .duplicateKey errPos)
  | (revKeys, values), k :: rest, newNode =>
    match values.get? k with
    | none =>
      match insertDottedEntries errPos emptyTable rest newNode with
      | .error e => .error e
      | .ok (subKeys, subVals) => .ok (k :: revKeys, values.insert k (.table .dotted subKeys subVals))
    | some (.table .inline _ _) => .error (mkErr .immutableInlineTable errPos)
    | some (.table .explicit _ _) => .error (mkErr .redefinedTable errPos)
    | some (.table .subtableImplicit subKeys subVals)
    | some (.table .dotted subKeys subVals) =>
      match insertDottedEntries errPos (subKeys, subVals) rest newNode with
      | .error e => .error e
      | .ok (nextKeys, nextVals) => .ok (revKeys, values.insert k (.table .dotted nextKeys nextVals))
    | some (.leaf _) | some (.aot _) => .error (mkErr .duplicateKey errPos)

def parseValueFuel :
    Nat → Nat → List Char → Except TomlError (TomlValue × List Char × Nat)
  | 0, pos, _ => .error (mkErr .parseError pos)
  | fuel + 1, pos, cs =>
    match cs with
    | '"' :: '"' :: '"' :: rest =>
      match parseMultilineBasicString fuel (pos + 3) rest with
      | .error e => .error e
      | .ok (s, after, p) => .ok (.string s, after, p)
    | '"' :: rest =>
      match parseBasicStringBody (pos + 1) [] rest with
      | .error e => .error e
      | .ok (s, after, p) => .ok (.string s, after, p)
    | '\'' :: '\'' :: '\'' :: rest =>
      match parseMultilineLiteralString (pos + 3) rest with
      | .error e => .error e
      | .ok (s, after, p) => .ok (.string s, after, p)
    | '\'' :: rest =>
      match parseLiteralStringBody (pos + 1) [] rest with
      | .error e => .error e
      | .ok (s, after, p) => .ok (.string s, after, p)
    | '[' :: rest => parseArrayFuel fuel (pos + 1) rest []
    | '{' :: rest =>
      match skipHorizWs (pos + 1) rest with
      | ('}' :: afterClose, p) => .ok (.table #[], afterClose, p + 1)
      | (other, p) => parseInlineTableFuel fuel p other emptyTable
    | _ =>
      let (tok, after, p) := takeUnquotedTokenChars pos cs
      match classifyScalar pos tok with
      | .error e => .error e
      | .ok v => .ok (v, after, p)
where
  parseArrayFuel :
      Nat → Nat → List Char → List TomlValue → Except TomlError (TomlValue × List Char × Nat)
    | 0, pos, _, _ => .error (mkErr .parseError pos)
    | fuel + 1, pos, cs, revAcc =>
      match skipTriviaNewlines pos cs with
      | (']' :: afterClose, p) => .ok (.array revAcc.reverse.toArray, afterClose, p + 1)
      | ([], p) => .error (mkErr .parseError p)
      | (cs1, p1) =>
        match parseValueFuel fuel p1 cs1 with
        | .error e => .error e
        | .ok (v, r1, p2) =>
          let nextAcc := v :: revAcc
          match skipTriviaNewlines p2 r1 with
          | (',' :: afterComma, p3) => parseArrayFuel fuel (p3 + 1) afterComma nextAcc
          | (']' :: afterClose, p3) => .ok (.array nextAcc.reverse.toArray, afterClose, p3 + 1)
          | (_, p3) => .error (mkErr .parseError p3)
  parseInlineTableFuel :
      Nat → Nat → List Char → TableEntries → Except TomlError (TomlValue × List Char × Nat)
    | 0, pos, _, _ => .error (mkErr .parseError pos)
    | fuel + 1, pos, cs, entries =>
      let (cs1, keyPos) := skipHorizWs pos cs
      match parseDottedKeyFuel (fuel + 1) keyPos [] cs1 with
      | .error e => .error e
      | .ok (relPath, r1, p1) =>
        match skipHorizWs p1 r1 with
        | ('=' :: r2, p2) =>
          let (r3, p3) := skipHorizWs (p2 + 1) r2
          match parseValueFuel fuel p3 r3 with
          | .error e => .error e
          | .ok (v, r4, p4) =>
            match insertDottedEntries keyPos entries relPath (valueToInlineNode v) with
            | .error e => .error e
            | .ok nextEntries =>
              match skipHorizWs p4 r4 with
              | (',' :: afterComma, p5) =>
                match skipHorizWs (p5 + 1) afterComma with
                | ('}' :: _, p6) => .error (mkErr .parseError p6)
                | (nextCs, p6) => parseInlineTableFuel fuel p6 nextCs nextEntries
              | ('}' :: afterClose, p5) =>
                .ok (.table (entriesToTomlList nextEntries.1 nextEntries.2).toArray, afterClose, p5 + 1)
              | (_, p5) => .error (mkErr .parseError p5)
        | (_, p2) => .error (mkErr .parseError p2)

inductive HeaderMode where
  | table
  | aot
  deriving BEq, DecidableEq

def applyHeaderLeaf (mode : HeaderMode) (errPos : Nat)
    (tbl : TableEntries) (k : String) : Except TomlError TableEntries :=
  let (revKeys, values) := tbl
  match mode, values.get? k with
  | .table, none => .ok (k :: revKeys, values.insert k (.table .explicit [] ∅))
  | .table, some (.table .subtableImplicit subKeys subVals) =>
    .ok (revKeys, values.insert k (.table .explicit subKeys subVals))
  | .table, some (.table .inline _ _) => .error (mkErr .immutableInlineTable errPos)
  | .table, some _ => .error (mkErr .redefinedTable errPos)
  | .aot, none => .ok (k :: revKeys, values.insert k (.aot [emptyTable]))
  | .aot, some (.aot revElems) => .ok (revKeys, values.insert k (.aot (emptyTable :: revElems)))
  | .aot, some (.table .inline _ _) => .error (mkErr .immutableInlineTable errPos)
  | .aot, some _ => .error (mkErr .redefinedTable errPos)

def applyHeader (mode : HeaderMode) (errPos : Nat) :
    TableEntries → List String → Except TomlError TableEntries
  | _, [] => .error (mkErr .parseError errPos)
  | tbl, [k] => applyHeaderLeaf mode errPos tbl k
  | (revKeys, values), k :: k' :: rest =>
    match values.get? k with
    | none =>
      match applyHeader mode errPos emptyTable (k' :: rest) with
      | .error e => .error e
      | .ok (subKeys, subVals) =>
        .ok (k :: revKeys, values.insert k (.table .subtableImplicit subKeys subVals))
    | some (.table .inline _ _) => .error (mkErr .immutableInlineTable errPos)
    | some (.table kind subKeys subVals) =>
      match applyHeader mode errPos (subKeys, subVals) (k' :: rest) with
      | .error e => .error e
      | .ok (nextKeys, nextVals) => .ok (revKeys, values.insert k (.table kind nextKeys nextVals))
    | some (.aot (last :: older)) =>
      match applyHeader mode errPos last (k' :: rest) with
      | .error e => .error e
      | .ok updated => .ok (revKeys, values.insert k (.aot (updated :: older)))
    | some (.aot []) => .error (mkErr .parseError errPos)
    | some (.leaf _) => .error (mkErr .redefinedTable errPos)

def insertAtActivePath (errPos : Nat) :
    TableEntries → List String → List String → Node → Except TomlError TableEntries
  | tbl, [], relPath, valNode => insertDottedEntries errPos tbl relPath valNode
  | (revKeys, values), k :: rest, relPath, valNode =>
    match values.get? k with
    | some (.table kind subKeys subVals) =>
      match insertAtActivePath errPos (subKeys, subVals) rest relPath valNode with
      | .error e => .error e
      | .ok (nextKeys, nextVals) => .ok (revKeys, values.insert k (.table kind nextKeys nextVals))
    | some (.aot (last :: older)) =>
      match insertAtActivePath errPos last rest relPath valNode with
      | .error e => .error e
      | .ok updated => .ok (revKeys, values.insert k (.aot (updated :: older)))
    | _ => .error (mkErr .parseError errPos)

def consumeStatementEnd (pos : Nat) (cs : List Char) : Except TomlError (List Char × Nat) :=
  match skipHorizAndComment pos cs with
  | ([], p) => .ok ([], p)
  | ('\n' :: rest, p) => .ok (rest, p + 1)
  | ('\r' :: '\n' :: rest, p) => .ok (rest, p + 2)
  | (_, p) => .error (mkErr .parseError p)

def parseDocumentFuel :
    Nat → Nat → List Char → List String → TableEntries → Except TomlError TableEntries
  | 0, pos, cs, _, root =>
    match skipTriviaNewlines pos cs with
    | ([], _) => .ok root
    | (_, p) => .error (mkErr .parseError p)
  | fuel + 1, pos, cs, activePath, root =>
    match skipTriviaNewlines pos cs with
    | ([], _) => .ok root
    | ('[' :: '[' :: rest, hdrPos) =>
      let (r0, p0) := skipHorizWs (hdrPos + 2) rest
      match parseDottedKeyFuel (fuel + 1) p0 [] r0 with
      | .error e => .error e
      | .ok (path, r1, p1) =>
        match skipHorizWs p1 r1 with
        | (']' :: ']' :: r2, p2) =>
          match consumeStatementEnd (p2 + 2) r2 with
          | .error e => .error e
          | .ok (nextCs, nextPos) =>
            match applyHeader .aot hdrPos root path with
            | .error e => .error e
            | .ok nextRoot => parseDocumentFuel fuel nextPos nextCs path nextRoot
        | (_, p2) => .error (mkErr .parseError p2)
    | ('[' :: rest, hdrPos) =>
      let (r0, p0) := skipHorizWs (hdrPos + 1) rest
      match parseDottedKeyFuel (fuel + 1) p0 [] r0 with
      | .error e => .error e
      | .ok (path, r1, p1) =>
        match skipHorizWs p1 r1 with
        | (']' :: r2, p2) =>
          match consumeStatementEnd (p2 + 1) r2 with
          | .error e => .error e
          | .ok (nextCs, nextPos) =>
            match applyHeader .table hdrPos root path with
            | .error e => .error e
            | .ok nextRoot => parseDocumentFuel fuel nextPos nextCs path nextRoot
        | (_, p2) => .error (mkErr .parseError p2)
    | (cs1, keyPos) =>
      match parseDottedKeyFuel (fuel + 1) keyPos [] cs1 with
      | .error e => .error e
      | .ok (relPath, r1, p1) =>
        match skipHorizWs p1 r1 with
        | ('=' :: r2, p2) =>
          let (r3, p3) := skipHorizWs (p2 + 1) r2
          match parseValueFuel fuel p3 r3 with
          | .error e => .error e
          | .ok (val, r4, p4) =>
            match consumeStatementEnd p4 r4 with
            | .error e => .error e
            | .ok (nextCs, nextPos) =>
              match insertAtActivePath keyPos root activePath relPath (valueToInlineNode val) with
              | .error e => .error e
              | .ok nextRoot => parseDocumentFuel fuel nextPos nextCs activePath nextRoot
        | (_, p2) => .error (mkErr .parseError p2)

def parse (input : String) : Except TomlError TomlTable :=
  let cs := input.toList
  match checkControl 0 cs with
  | some err => .error err
  | none =>
    match parseDocumentFuel (2 * cs.length + 1) 0 cs [] emptyTable with
    | .error e => .error e
    | .ok root => .ok (entriesToTomlList root.1 root.2).toArray

def digitChar (d : Nat) : Char :=
  Char.ofNat (0x30 + d)

def hexUpperChar (d : Nat) : Char :=
  Char.ofNat (if d < 10 then 0x30 + d else 0x41 + (d - 10))

def pushEscapedBasicChar (revAcc : List Char) (c : Char) : List Char :=
  let n := c.toNat
  if c == '\\' then '\\' :: '\\' :: revAcc
  else if c == '"' then '"' :: '\\' :: revAcc
  else if n == 0x08 then 'b' :: '\\' :: revAcc
  else if n == 0x09 then 't' :: '\\' :: revAcc
  else if n == 0x0A then 'n' :: '\\' :: revAcc
  else if n == 0x0C then 'f' :: '\\' :: revAcc
  else if n == 0x0D then 'r' :: '\\' :: revAcc
  else if n < 0x20 || n == 0x7F then
    hexUpperChar (n % 16) :: hexUpperChar (n / 16) :: '0' :: '0' :: 'u' :: '\\' :: revAcc
  else c :: revAcc

def pushEscapedBasicChars (revAcc : List Char) : List Char → List Char
  | [] => revAcc
  | c :: rest => pushEscapedBasicChars (pushEscapedBasicChar revAcc c) rest

def pushKeyChars (revAcc : List Char) (k : String) : List Char :=
  if isValidBareKey k then k.toList.reverseAux revAcc
  else '"' :: pushEscapedBasicChars ('"' :: revAcc) k.toList

def pushFloatChars (revAcc : List Char) : TomlFloat → List Char
  | .posInf => 'f' :: 'n' :: 'i' :: revAcc
  | .negInf => 'f' :: 'n' :: 'i' :: '-' :: revAcc
  | .nan => 'n' :: 'a' :: 'n' :: revAcc
  | .finite neg m e =>
    let revAcc := if neg then '-' :: revAcc else revAcc
    let revAcc := (LeanSwe.Pure.NumParse.formatInt (Int.ofNat m)).toList.reverseAux revAcc
    (LeanSwe.Pure.NumParse.formatInt e).toList.reverseAux ('e' :: revAcc)

def pad2Chars (n : Nat) : List Char :=
  [digitChar (n / 10 % 10), digitChar (n % 10)]

def pad4Chars (n : Nat) : List Char :=
  [digitChar (n / 1000 % 10), digitChar (n / 100 % 10), digitChar (n / 10 % 10), digitChar (n % 10)]

def pad9Chars (n : Nat) : List Char :=
  [ digitChar (n / 100000000 % 10), digitChar (n / 10000000 % 10), digitChar (n / 1000000 % 10),
    digitChar (n / 100000 % 10), digitChar (n / 10000 % 10), digitChar (n / 1000 % 10),
    digitChar (n / 100 % 10), digitChar (n / 10 % 10), digitChar (n % 10) ]

def trimTrailingZerosRev : List Char → List Char
  | '0' :: rest => trimTrailingZerosRev rest
  | other => other

def renderNanosChars (nano : Nat) : List Char :=
  if nano == 0 then []
  else '.' :: (trimTrailingZerosRev (pad9Chars nano).reverse).reverse

def renderDateChars (d : Std.Time.PlainDate) : List Char :=
  pad4Chars d.year.toNat ++ '-' :: pad2Chars d.month.val.toNat ++ '-' :: pad2Chars d.day.val.toNat

def renderTimeChars (t : Std.Time.PlainTime) : List Char :=
  pad2Chars t.hour.val.toNat ++ ':' :: pad2Chars t.minute.val.toNat ++
    ':' :: pad2Chars t.second.val.toNat ++ renderNanosChars t.nanosecond.val.toNat

def renderOffsetChars (o : Std.Time.TimeZone.Offset) : List Char :=
  let s := o.second.val
  if s == 0 then ['Z']
  else
    let sign := if s < 0 then '-' else '+'
    let mins := s.natAbs / 60
    sign :: pad2Chars (mins / 60) ++ ':' :: pad2Chars (mins % 60)

inductive RenderTask where
  | val (v : TomlValue)
  | arrRest (items : List TomlValue) (first : Bool)
  | inlineRest (entries : List (String × TomlValue)) (first : Bool)
  | docRest (entries : List (String × TomlValue)) (started : Bool)

private def tomlWeight : TomlValue → Nat
  | .array items => 1 + goArr items.toList
  | .table entries => 1 + goTbl entries.toList
  | _ => 1
where
  goArr : List TomlValue → Nat
    | [] => 1
    | x :: xs => tomlWeight x + 1 + goArr xs
  goTbl : List (String × TomlValue) → Nat
    | [] => 1
    | (_, v) :: xs => tomlWeight v + 1 + goTbl xs

private def taskWeight : RenderTask → Nat
  | .val v => tomlWeight v
  | .arrRest items _ => tomlWeight.goArr items
  | .inlineRest entries _ => tomlWeight.goTbl entries
  | .docRest entries _ => tomlWeight.goTbl entries

private def tasksWeight : List RenderTask → Nat
  | [] => 0
  | t :: ts => taskWeight t + tasksWeight ts

def renderGo (tasks : List RenderTask) (revAcc : List Char) : List Char :=
  match tasks with
  | [] => revAcc
  | .val (.string s) :: ts => renderGo ts ('"' :: pushEscapedBasicChars ('"' :: revAcc) s.toList)
  | .val (.int n) :: ts => renderGo ts ((LeanSwe.Pure.NumParse.formatInt n.toInt).toList.reverseAux revAcc)
  | .val (.float f) :: ts => renderGo ts (pushFloatChars revAcc f)
  | .val (.bool true) :: ts => renderGo ts ('e' :: 'u' :: 'r' :: 't' :: revAcc)
  | .val (.bool false) :: ts => renderGo ts ('e' :: 's' :: 'l' :: 'a' :: 'f' :: revAcc)
  | .val (.offsetDateTime dt) :: ts =>
    let revAcc := (renderDateChars dt.dateTime.date).reverseAux revAcc
    let revAcc := (renderTimeChars dt.dateTime.time).reverseAux ('T' :: revAcc)
    renderGo ts ((renderOffsetChars dt.offset).reverseAux revAcc)
  | .val (.localDateTime dt) :: ts =>
    let revAcc := (renderDateChars dt.date).reverseAux revAcc
    renderGo ts ((renderTimeChars dt.time).reverseAux ('T' :: revAcc))
  | .val (.localDate d) :: ts => renderGo ts ((renderDateChars d).reverseAux revAcc)
  | .val (.localTime t) :: ts => renderGo ts ((renderTimeChars t).reverseAux revAcc)
  | .val (.array items) :: ts => renderGo (.arrRest items.toList true :: ts) ('[' :: revAcc)
  | .val (.table entries) :: ts =>
    match _h : entries.toList with
    | [] => renderGo ts ('}' :: '{' :: revAcc)
    | kv :: rest => renderGo (.inlineRest (kv :: rest) true :: ts) (' ' :: '{' :: revAcc)
  | .arrRest [] _ :: ts => renderGo ts (']' :: revAcc)
  | .arrRest (v :: vs) first :: ts =>
    let revAcc' := if first then revAcc else ' ' :: ',' :: revAcc
    renderGo (.val v :: .arrRest vs false :: ts) revAcc'
  | .inlineRest [] _ :: ts => renderGo ts ('}' :: ' ' :: revAcc)
  | .inlineRest ((k, v) :: rest) first :: ts =>
    let revAcc' := if first then revAcc else ' ' :: ',' :: revAcc
    renderGo (.val v :: .inlineRest rest false :: ts) (' ' :: '=' :: ' ' :: pushKeyChars revAcc' k)
  | .docRest [] false :: ts => renderGo ts revAcc
  | .docRest [] true :: ts => renderGo ts ('\n' :: revAcc)
  | .docRest ((k, v) :: rest) started :: ts =>
    let revAcc' := if started then '\n' :: revAcc else revAcc
    renderGo (.val v :: .docRest rest true :: ts) (' ' :: '=' :: ' ' :: pushKeyChars revAcc' k)
termination_by tasksWeight tasks
decreasing_by
  all_goals
    simp_wf
    simp only [tasksWeight, taskWeight]
    first
    | omega
    | (simp only [tomlWeight]; omega)
    | (simp only [tomlWeight, tomlWeight.goArr]; omega)
    | (simp only [tomlWeight, tomlWeight.goTbl]; omega)
    | (simp_all only [tomlWeight]; omega)

def render (doc : TomlTable) : String :=
  String.ofList (renderGo [.docRest doc.toList false] []).reverse

def getFieldList (key : String) : List (String × TomlValue) → Option TomlValue
  | [] => none
  | (k, v) :: rest => if k == key then some v else getFieldList key rest

def getField (table : TomlTable) (key : String) : Option TomlValue :=
  getFieldList key table.toList

def getPath (table : TomlTable) : List String → Option TomlValue
  | [] => some (.table table)
  | [key] => getField table key
  | key :: rest =>
    match getField table key with
    | some (.table sub) => getPath sub rest
    | _ => none

end LeanSwe.Pure.Toml.Impl
