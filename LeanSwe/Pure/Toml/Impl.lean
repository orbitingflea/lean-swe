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

private def matchNewline (pos : Nat) : List Char → Option (List Char × Nat)
  | '\n' :: rest => some (rest, pos + 1)
  | '\r' :: '\n' :: rest => some (rest, pos + 2)
  | _ => none

def skipHorizWs (pos : Nat) : List Char → List Char × Nat
  | c :: rest => if isHorizWs c then skipHorizWs (pos + 1) rest else (c :: rest, pos)
  | [] => ([], pos)

private def skipHorizAndNl (pos : Nat) : List Char → List Char × Nat
  | '\n' :: rest => skipHorizAndNl (pos + 1) rest
  | '\r' :: '\n' :: rest => skipHorizAndNl (pos + 2) rest
  | c :: rest => if isHorizWs c then skipHorizAndNl (pos + 1) rest else (c :: rest, pos)
  | [] => ([], pos)

private def skipCommentBody (pos : Nat) : List Char → List Char × Nat
  | [] => ([], pos)
  | '\n' :: rest => ('\n' :: rest, pos)
  | '\r' :: rest => ('\r' :: rest, pos)
  | _ :: rest => skipCommentBody (pos + 1) rest

private def skipHorizAndComment (pos : Nat) (cs : List Char) : List Char × Nat :=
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

def takeHexDigits : Nat → Nat → List Char → Option (Nat × List Char)
  | 0, acc, rest => some (acc, rest)
  | k + 1, acc, c :: rest =>
    match hexVal c with
    | some d => takeHexDigits k (acc * 16 + d) rest
    | none => none
  | _ + 1, _, [] => none

def parseUnicodeHex (errPos pos count : Nat) (cs : List Char) :
    Except TomlError (Char × List Char × Nat) :=
  match takeHexDigits count 0 cs with
  | none => .error (mkErr .parseError errPos)
  | some (code, rest) =>
    if h : Nat.isValidChar code then
      .ok (Char.ofNatAux code h, rest, pos + count)
    else
      .error (mkErr .parseError errPos)

def parseBasicEscape (escPos : Nat) : List Char → Except TomlError (Char × List Char × Nat)
  | 'b' :: rest => .ok (Char.ofNat 0x08, rest, escPos + 2)
  | 't' :: rest => .ok ('\t', rest, escPos + 2)
  | 'n' :: rest => .ok ('\n', rest, escPos + 2)
  | 'f' :: rest => .ok (Char.ofNat 0x0C, rest, escPos + 2)
  | 'r' :: rest => .ok ('\r', rest, escPos + 2)
  | '"' :: rest => .ok ('"', rest, escPos + 2)
  | '\\' :: rest => .ok ('\\', rest, escPos + 2)
  | 'u' :: rest => parseUnicodeHex escPos (escPos + 2) 4 rest
  | 'U' :: rest => parseUnicodeHex escPos (escPos + 2) 8 rest
  | _ => .error (mkErr .parseError escPos)

def parseBasicStringBodyFuel :
    Nat → Nat → List Char → List Char → Except TomlError (String × List Char × Nat)
  | 0, pos, _, _ => .error (mkErr .parseError pos)
  | _ + 1, pos, _, [] => .error (mkErr .parseError pos)
  | _ + 1, pos, _, '\n' :: _ => .error (mkErr .parseError pos)
  | _ + 1, pos, _, '\r' :: _ => .error (mkErr .parseError pos)
  | _ + 1, pos, acc, '"' :: rest => .ok (String.ofList acc.reverse, rest, pos + 1)
  | fuel + 1, pos, acc, '\\' :: rest =>
    match parseBasicEscape pos rest with
    | .error e => .error e
    | .ok (ch, afterEsc, nextPos) => parseBasicStringBodyFuel fuel nextPos (ch :: acc) afterEsc
  | fuel + 1, pos, acc, c :: rest => parseBasicStringBodyFuel fuel (pos + 1) (c :: acc) rest

def parseBasicStringBody (pos : Nat) (cs : List Char) :
    Except TomlError (String × List Char × Nat) :=
  parseBasicStringBodyFuel (cs.length + 1) pos [] cs

private def parseLiteralStringBody (pos : Nat) (acc : List Char) :
    List Char → Except TomlError (String × List Char × Nat)
  | [] => .error (mkErr .parseError pos)
  | '\n' :: _ => .error (mkErr .parseError pos)
  | '\r' :: _ => .error (mkErr .parseError pos)
  | '\'' :: rest => .ok (String.ofList acc.reverse, rest, pos + 1)
  | c :: rest => parseLiteralStringBody (pos + 1) (c :: acc) rest

private def parseMultilineBasicBodyFuel :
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

private def parseMultilineBasicString (pos : Nat) (cs : List Char) :
    Except TomlError (String × List Char × Nat) :=
  let (body, bodyPos) :=
    match matchNewline pos cs with
    | some pair => pair
    | none => (cs, pos)
  parseMultilineBasicBodyFuel (body.length + 1) bodyPos [] body

private def parseMultilineLiteralBodyFuel :
    Nat → Nat → List Char → List Char → Except TomlError (String × List Char × Nat)
  | 0, pos, _, _ => .error (mkErr .parseError pos)
  | _ + 1, pos, _, [] => .error (mkErr .parseError pos)
  | _ + 1, pos, _, '\'' :: '\'' :: '\'' :: '\'' :: '\'' :: '\'' :: _ => .error (mkErr .parseError pos)
  | _ + 1, pos, acc, '\'' :: '\'' :: '\'' :: '\'' :: '\'' :: rest =>
    .ok (String.ofList ('\'' :: '\'' :: acc).reverse, rest, pos + 5)
  | _ + 1, pos, acc, '\'' :: '\'' :: '\'' :: '\'' :: rest =>
    .ok (String.ofList ('\'' :: acc).reverse, rest, pos + 4)
  | _ + 1, pos, acc, '\'' :: '\'' :: '\'' :: rest =>
    .ok (String.ofList acc.reverse, rest, pos + 3)
  | fuel + 1, pos, acc, '\r' :: '\n' :: rest =>
    parseMultilineLiteralBodyFuel fuel (pos + 2) ('\n' :: acc) rest
  | fuel + 1, pos, acc, c :: rest => parseMultilineLiteralBodyFuel fuel (pos + 1) (c :: acc) rest

private def parseMultilineLiteralString (pos : Nat) (cs : List Char) :
    Except TomlError (String × List Char × Nat) :=
  let (body, bodyPos) :=
    match matchNewline pos cs with
    | some pair => pair
    | none => (cs, pos)
  parseMultilineLiteralBodyFuel (body.length + 1) bodyPos [] body

def takeBareKeyChars (pos : Nat) (acc : List Char) : List Char → List Char × List Char × Nat
  | c :: rest =>
    if isBareKeyChar c then takeBareKeyChars (pos + 1) (c :: acc) rest
    else (acc.reverse, c :: rest, pos)
  | [] => (acc.reverse, [], pos)

def parseKeySegment (pos : Nat) : List Char → Except TomlError (String × List Char × Nat)
  | '"' :: '"' :: '"' :: _ => .error (mkErr .parseError pos)
  | '\'' :: '\'' :: '\'' :: _ => .error (mkErr .parseError pos)
  | '"' :: rest => parseBasicStringBody (pos + 1) rest
  | '\'' :: rest => parseLiteralStringBody (pos + 1) [] rest
  | cs =>
    let (ks, rest, nextPos) := takeBareKeyChars pos [] cs
    if ks.isEmpty then .error (mkErr .parseError pos)
    else .ok (String.ofList ks, rest, nextPos)

def parseDottedKeyFuel :
    Nat → Nat → List Char → Except TomlError (List String × List Char × Nat)
  | 0, pos, _ => .error (mkErr .parseError pos)
  | fuel + 1, pos, cs =>
    match parseKeySegment pos cs with
    | .error e => .error e
    | .ok (k, r1, p1) =>
      match skipHorizWs p1 r1 with
      | ('.' :: r2, p2) =>
        let (r3, p3) := skipHorizWs (p2 + 1) r2
        match parseDottedKeyFuel fuel p3 r3 with
        | .error e => .error e
        | .ok (restKeys, r4, p4) => .ok (k :: restKeys, r4, p4)
      | (other, p2) => .ok ([k], other, p2)

def parseDottedKey (pos : Nat) (cs : List Char) :
    Except TomlError (List String × List Char × Nat) :=
  parseDottedKeyFuel (cs.length + 1) pos cs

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
          match LeanSwe.Pure.NumParse.parseInt tok with
          | some _ => .error (mkErr .numericOverflow pos)
          | none => .error (mkErr .parseError pos)

inductive TableKind where
  | explicit
  | subtableImplicit
  | dotted
  | inline
  deriving Repr, BEq, DecidableEq

inductive Node where
  | leaf (val : TomlValue)
  | table (kind : TableKind) (entries : List (String × Node))
  | aot (elems : List (List (String × Node)))

def assocLookupNode (k : String) : List (String × Node) → Option Node
  | [] => none
  | (k', v) :: rest => if k == k' then some v else assocLookupNode k rest

def assocSetNode (k : String) (v : Node) : List (String × Node) → List (String × Node)
  | [] => [(k, v)]
  | (k', old) :: rest =>
    if k == k' then (k', v) :: rest
    else (k', old) :: assocSetNode k v rest

def nodeToTomlValue : Node → TomlValue
  | .leaf v => v
  | .table _ entries => .table (entriesToTomlList entries).toArray
  | .aot elems => .array (aotElemsToToml elems).toArray
where
  entriesToTomlList : List (String × Node) → List (String × TomlValue)
    | [] => []
    | (k, n) :: rest => (k, nodeToTomlValue n) :: entriesToTomlList rest
  aotElemsToToml : List (List (String × Node)) → List TomlValue
    | [] => []
    | e :: rest => .table (entriesToTomlList e).toArray :: aotElemsToToml rest

def valueToInlineNode : TomlValue → Node
  | .table t => .table .inline (inlineListToNodes t.toList)
  | other => .leaf other
where
  inlineListToNodes : List (String × TomlValue) → List (String × Node)
    | [] => []
    | (k, v) :: rest => (k, valueToInlineNode v) :: inlineListToNodes rest

def insertDottedEntries (errPos : Nat) :
    List (String × Node) → List String → Node → Except TomlError (List (String × Node))
  | _, [], _ => .error (mkErr .parseError errPos)
  | entries, [k], newNode =>
    match assocLookupNode k entries with
    | none => .ok (assocSetNode k newNode entries)
    | some _ => .error (mkErr .duplicateKey errPos)
  | entries, k :: rest, newNode =>
    match assocLookupNode k entries with
    | none =>
      match insertDottedEntries errPos [] rest newNode with
      | .error e => .error e
      | .ok sub => .ok (assocSetNode k (.table .dotted sub) entries)
    | some (.table .inline _) =>
      .error (mkErr .immutableInlineTable errPos)
    | some (.table .explicit _) =>
      .error (mkErr .redefinedTable errPos)
    | some (.table .subtableImplicit sub) | some (.table .dotted sub) =>
      match insertDottedEntries errPos sub rest newNode with
      | .error e => .error e
      | .ok nextSub => .ok (assocSetNode k (.table .dotted nextSub) entries)
    | some (.leaf _) | some (.aot _) =>
      .error (mkErr .duplicateKey errPos)

def parseValueFuel :
    Nat → Nat → List Char → Except TomlError (TomlValue × List Char × Nat)
  | 0, pos, _ => .error (mkErr .parseError pos)
  | fuel + 1, pos, cs =>
    match cs with
    | '"' :: '"' :: '"' :: rest =>
      match parseMultilineBasicString (pos + 3) rest with
      | .error e => .error e
      | .ok (s, after, p) => .ok (.string s, after, p)
    | '"' :: rest =>
      match parseBasicStringBody (pos + 1) rest with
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
      | (other, p) => parseInlineTableFuel fuel p other []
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
      Nat → Nat → List Char → List (String × Node) → Except TomlError (TomlValue × List Char × Nat)
    | 0, pos, _, _ => .error (mkErr .parseError pos)
    | fuel + 1, pos, cs, entries =>
      let (cs1, keyPos) := skipHorizWs pos cs
      match parseDottedKey keyPos cs1 with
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
                .ok (.table (nodeToTomlValue.entriesToTomlList nextEntries).toArray, afterClose, p5 + 1)
              | (_, p5) => .error (mkErr .parseError p5)
        | (_, p2) => .error (mkErr .parseError p2)

def parseValue (pos : Nat) (cs : List Char) : Except TomlError (TomlValue × List Char × Nat) :=
  parseValueFuel (2 * cs.length + 1) pos cs

private def mapLastAot (errPos : Nat)
    (f : List (String × Node) → Except TomlError (List (String × Node))) :
    List (List (String × Node)) → Except TomlError (List (List (String × Node)))
  | [] => .error (mkErr .parseError errPos)
  | [last] =>
    match f last with
    | .error e => .error e
    | .ok updated => .ok [updated]
  | hd :: tl =>
    match mapLastAot errPos f tl with
    | .error e => .error e
    | .ok rest => .ok (hd :: rest)

private inductive HeaderMode where
  | table
  | aot
  deriving BEq, DecidableEq

private def applyHeaderLeaf (mode : HeaderMode) (errPos : Nat)
    (entries : List (String × Node)) (k : String) : Except TomlError (List (String × Node)) :=
  match mode, assocLookupNode k entries with
  | .table, none => .ok (assocSetNode k (.table .explicit []) entries)
  | .table, some (.table .subtableImplicit sub) => .ok (assocSetNode k (.table .explicit sub) entries)
  | .table, some (.table .inline _) =>
    .error (mkErr .immutableInlineTable errPos)
  | .table, some _ => .error (mkErr .redefinedTable errPos)
  | .aot, none => .ok (assocSetNode k (.aot [[]]) entries)
  | .aot, some (.aot elems) => .ok (assocSetNode k (.aot (elems ++ [[]])) entries)
  | .aot, some (.table .inline _) =>
    .error (mkErr .immutableInlineTable errPos)
  | .aot, some _ => .error (mkErr .redefinedTable errPos)

private def applyHeader (mode : HeaderMode) (errPos : Nat) :
    List (String × Node) → List String → Except TomlError (List (String × Node))
  | _, [] => .error (mkErr .parseError errPos)
  | entries, [k] => applyHeaderLeaf mode errPos entries k
  | entries, k :: k' :: rest =>
    match assocLookupNode k entries with
    | none =>
      match applyHeader mode errPos [] (k' :: rest) with
      | .error e => .error e
      | .ok sub => .ok (assocSetNode k (.table .subtableImplicit sub) entries)
    | some (.table .inline _) =>
      .error (mkErr .immutableInlineTable errPos)
    | some (.table kind sub) =>
      match applyHeader mode errPos sub (k' :: rest) with
      | .error e => .error e
      | .ok nextSub => .ok (assocSetNode k (.table kind nextSub) entries)
    | some (.aot elems) =>
      match mapLastAot errPos (fun elem => applyHeader mode errPos elem (k' :: rest)) elems with
      | .error e => .error e
      | .ok nextElems => .ok (assocSetNode k (.aot nextElems) entries)
    | some (.leaf _) => .error (mkErr .redefinedTable errPos)

def insertAtActivePath (errPos : Nat) :
    List (String × Node) → List String → List String → Node → Except TomlError (List (String × Node))
  | entries, [], relPath, valNode => insertDottedEntries errPos entries relPath valNode
  | entries, k :: rest, relPath, valNode =>
    match assocLookupNode k entries with
    | some (.table kind sub) =>
      match insertAtActivePath errPos sub rest relPath valNode with
      | .error e => .error e
      | .ok nextSub => .ok (assocSetNode k (.table kind nextSub) entries)
    | some (.aot elems) =>
      match mapLastAot errPos (fun elem => insertAtActivePath errPos elem rest relPath valNode) elems with
      | .error e => .error e
      | .ok nextElems => .ok (assocSetNode k (.aot nextElems) entries)
    | _ => .error (mkErr .parseError errPos)

def consumeStatementEnd (pos : Nat) (cs : List Char) : Except TomlError (List Char × Nat) :=
  match skipHorizAndComment pos cs with
  | ([], p) => .ok ([], p)
  | ('\n' :: rest, p) => .ok (rest, p + 1)
  | ('\r' :: '\n' :: rest, p) => .ok (rest, p + 2)
  | (_, p) => .error (mkErr .parseError p)

def parseDocumentFuel :
    Nat → Nat → List Char → List String → List (String × Node) →
      Except TomlError (List (String × Node))
  | 0, pos, cs, _, root =>
    match skipTriviaNewlines pos cs with
    | ([], _) => .ok root
    | (_, p) => .error (mkErr .parseError p)
  | fuel + 1, pos, cs, activePath, root =>
    match skipTriviaNewlines pos cs with
    | ([], _) => .ok root
    | ('[' :: '[' :: rest, hdrPos) =>
      let (r0, p0) := skipHorizWs (hdrPos + 2) rest
      match parseDottedKey p0 r0 with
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
      match parseDottedKey p0 r0 with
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
      match parseDottedKey keyPos cs1 with
      | .error e => .error e
      | .ok (relPath, r1, p1) =>
        match skipHorizWs p1 r1 with
        | ('=' :: r2, p2) =>
          let (r3, p3) := skipHorizWs (p2 + 1) r2
          match parseValue p3 r3 with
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
    match parseDocumentFuel (cs.length + 1) 0 cs [] [] with
    | .error e => .error e
    | .ok root => .ok (nodeToTomlValue.entriesToTomlList root).toArray

def digitChar (d : Nat) : Char :=
  Char.ofNat (0x30 + d)

def hexUpperChar (d : Nat) : Char :=
  Char.ofNat (if d < 10 then 0x30 + d else 0x41 + (d - 10))

def escapeBasicChar (c : Char) : List Char :=
  let n := c.toNat
  if c == '\\' then ['\\', '\\']
  else if c == '"' then ['\\', '"']
  else if n == 0x08 then ['\\', 'b']
  else if n == 0x09 then ['\\', 't']
  else if n == 0x0A then ['\\', 'n']
  else if n == 0x0C then ['\\', 'f']
  else if n == 0x0D then ['\\', 'r']
  else if n < 0x20 || n == 0x7F then
    ['\\', 'u', '0', '0', hexUpperChar (n / 16), hexUpperChar (n % 16)]
  else [c]

def escapeBasicChars : List Char → List Char
  | [] => []
  | c :: rest => escapeBasicChar c ++ escapeBasicChars rest

def renderKeyChars (k : String) : List Char :=
  if isValidBareKey k then k.toList else '"' :: escapeBasicChars k.toList ++ ['"']

def renderFloatChars : TomlFloat → List Char
  | .posInf => ['i', 'n', 'f']
  | .negInf => ['-', 'i', 'n', 'f']
  | .nan => ['n', 'a', 'n']
  | .finite neg m e =>
    (if neg then ['-'] else []) ++ (LeanSwe.Pure.NumParse.formatInt (Int.ofNat m)).toList ++
      'e' :: (LeanSwe.Pure.NumParse.formatInt e).toList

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

def renderValueChars : TomlValue → List Char
  | .string s => '"' :: escapeBasicChars s.toList ++ ['"']
  | .int n => (LeanSwe.Pure.NumParse.formatInt n.toInt).toList
  | .float f => renderFloatChars f
  | .bool true => ['t', 'r', 'u', 'e']
  | .bool false => ['f', 'a', 'l', 's', 'e']
  | .offsetDateTime dt =>
    renderDateChars dt.dateTime.date ++ 'T' :: renderTimeChars dt.dateTime.time ++ renderOffsetChars dt.offset
  | .localDateTime dt => renderDateChars dt.date ++ 'T' :: renderTimeChars dt.time
  | .localDate d => renderDateChars d
  | .localTime t => renderTimeChars t
  | .array items => '[' :: renderArrayItemsChars items.toList ++ [']']
  | .table entries =>
    let body := renderInlineEntriesChars entries.toList
    if body.isEmpty then ['{', '}'] else '{' :: ' ' :: body ++ [' ', '}']
where
  renderArrayItemsChars : List TomlValue → List Char
    | [] => []
    | [v] => renderValueChars v
    | v :: vs => renderValueChars v ++ ',' :: ' ' :: renderArrayItemsChars vs
  renderInlineEntriesChars : List (String × TomlValue) → List Char
    | [] => []
    | [(k, v)] => renderKeyChars k ++ ' ' :: '=' :: ' ' :: renderValueChars v
    | (k, v) :: rest =>
      renderKeyChars k ++ ' ' :: '=' :: ' ' :: renderValueChars v ++
        ',' :: ' ' :: renderInlineEntriesChars rest

def renderDocChars : List (String × TomlValue) → List Char
  | [] => []
  | (k, v) :: rest =>
    renderKeyChars k ++ ' ' :: '=' :: ' ' :: renderValueChars v ++ '\n' :: renderDocChars rest

def render (doc : TomlTable) : String :=
  String.ofList (renderDocChars doc.toList)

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
