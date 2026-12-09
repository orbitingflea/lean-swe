import LeanSwe.Pure.Json.Types

namespace LeanSwe.Pure.Json.Impl

def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

def isDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

def isDigit19 (c : Char) : Bool :=
  '1' ≤ c && c ≤ '9'

def hexDigitVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 0x30)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 0x61 + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 0x41 + 10)
  else none

def skipWsGo (cs : Array Char) (i : Nat) : Nat → Nat
  | 0 => i
  | fuel + 1 =>
    match cs[i]? with
    | some c => if isWs c then skipWsGo cs (i + 1) fuel else i
    | none => i

def skipWs (cs : Array Char) (i : Nat) : Nat :=
  skipWsGo cs i (cs.size - i)

def scanHex4 (cs : Array Char) (i : Nat) : Option Nat := do
  let c0 ← cs[i]?
  let c1 ← cs[i + 1]?
  let c2 ← cs[i + 2]?
  let c3 ← cs[i + 3]?
  let d0 ← hexDigitVal c0
  let d1 ← hexDigitVal c1
  let d2 ← hexDigitVal c2
  let d3 ← hexDigitVal c3
  some (d0 * 4096 + d1 * 256 + d2 * 16 + d3)

def scanUnicode (cs : Array Char) (escIdx : Nat) : Except JsonError (Char × Nat) :=
  match scanHex4 cs (escIdx + 2) with
  | none => .error (.invalidUnicode escIdx)
  | some u1 =>
    if 0xD800 ≤ u1 && u1 ≤ 0xDBFF then
      if cs[escIdx + 6]? == some '\\' && cs[escIdx + 7]? == some 'u' then
        match scanHex4 cs (escIdx + 8) with
        | none => .error (.invalidUnicode escIdx)
        | some u2 =>
          if 0xDC00 ≤ u2 && u2 ≤ 0xDFFF then
            let cp := 0x10000 + (u1 - 0xD800) * 0x400 + (u2 - 0xDC00)
            if h : Nat.isValidChar cp then
              .ok (Char.ofNatAux cp h, escIdx + 12)
            else
              .error (.invalidUnicode escIdx)
          else
            .error (.invalidUnicode escIdx)
      else
        .error (.invalidUnicode escIdx)
    else if 0xDC00 ≤ u1 && u1 ≤ 0xDFFF then
      .error (.invalidUnicode escIdx)
    else if h : Nat.isValidChar u1 then
      .ok (Char.ofNatAux u1 h, escIdx + 6)
    else
      .error (.invalidUnicode escIdx)

def scanEscape (cs : Array Char) (escIdx : Nat) : Except JsonError (Char × Nat) :=
  match cs[escIdx + 1]? with
  | none => .error .unexpectedEof
  | some '"' => .ok ('"', escIdx + 2)
  | some '\\' => .ok ('\\', escIdx + 2)
  | some '/' => .ok ('/', escIdx + 2)
  | some 'b' => .ok (Char.ofNat 0x08, escIdx + 2)
  | some 'f' => .ok (Char.ofNat 0x0C, escIdx + 2)
  | some 'n' => .ok (Char.ofNat 0x0A, escIdx + 2)
  | some 'r' => .ok (Char.ofNat 0x0D, escIdx + 2)
  | some 't' => .ok (Char.ofNat 0x09, escIdx + 2)
  | some 'u' => scanUnicode cs escIdx
  | some _ => .error (.invalidEscape escIdx)

def scanStringGo (cs : Array Char) (i : Nat) (acc : String) :
    Nat → Except JsonError (String × Nat)
  | 0 => .error .unexpectedEof
  | fuel + 1 =>
    match cs[i]? with
    | none => .error .unexpectedEof
    | some '"' => .ok (acc, i + 1)
    | some '\\' =>
      match scanEscape cs i with
      | .error e => .error e
      | .ok (c, next) => scanStringGo cs next (acc.push c) fuel
    | some c =>
      if c.toNat < 0x20 then .error (.unexpectedChar i)
      else scanStringGo cs (i + 1) (acc.push c) fuel

def scanString (cs : Array Char) (start : Nat) : Except JsonError (String × Nat) :=
  scanStringGo cs (start + 1) "" (cs.size - start)

def scanDigitsGo (cs : Array Char) (i acc count : Nat) : Nat → Nat × Nat × Nat
  | 0 => (i, acc, count)
  | fuel + 1 =>
    match cs[i]? with
    | some c =>
      if isDigit c then scanDigitsGo cs (i + 1) (acc * 10 + (c.toNat - 0x30)) (count + 1) fuel
      else (i, acc, count)
    | none => (i, acc, count)

def scanDigits (cs : Array Char) (i acc : Nat) : Nat × Nat × Nat :=
  scanDigitsGo cs i acc 0 (cs.size - i)

def scanNumber (cs : Array Char) (start : Nat) : Except JsonError (JsonNumber × Nat) :=
  let (neg, i0) := if cs[start]? == some '-' then (true, start + 1) else (false, start)
  let intRes : Except JsonError (Nat × Nat) :=
    match cs[i0]? with
    | some '0' =>
      match cs[i0 + 1]? with
      | some c => if isDigit c then .error (.invalidNumber start) else .ok (i0 + 1, 0)
      | none => .ok (i0 + 1, 0)
    | some c =>
      if isDigit19 c then
        let (i1, mag, _) := scanDigits cs (i0 + 1) (c.toNat - 0x30)
        .ok (i1, mag)
      else
        .error (.invalidNumber start)
    | none => .error (.invalidNumber start)
  match intRes with
  | .error e => .error e
  | .ok (i1, mag1) =>
    let fracRes : Except JsonError (Nat × Nat × Nat) :=
      if cs[i1]? == some '.' then
        let (i2, mag2, cnt) := scanDigits cs (i1 + 1) mag1
        if cnt == 0 then .error (.invalidNumber start) else .ok (i2, mag2, cnt)
      else
        .ok (i1, mag1, 0)
    match fracRes with
    | .error e => .error e
    | .ok (i2, mag2, fracLen) =>
      let expRes : Except JsonError (Nat × Int) :=
        if cs[i2]? == some 'e' || cs[i2]? == some 'E' then
          let (expNeg, i3) :=
            match cs[i2 + 1]? with
            | some '+' => (false, i2 + 2)
            | some '-' => (true, i2 + 2)
            | _ => (false, i2 + 1)
          let (i4, expMag, cnt) := scanDigits cs i3 0
          if cnt == 0 then .error (.invalidNumber start)
          else .ok (i4, if expNeg then -(Int.ofNat expMag) else Int.ofNat expMag)
        else
          .ok (i2, 0)
      match expRes with
      | .error e => .error e
      | .ok (i4, rawExp) =>
        let mantissa : Int := if neg then -(Int.ofNat mag2) else Int.ofNat mag2
        .ok ({ mantissa, exponent := rawExp - Int.ofNat fracLen }, i4)

def scanLiteral (cs : Array Char) (i : Nat) : List Char → Except JsonError Nat
  | [] => .ok i
  | expected :: rest =>
    match cs[i]? with
    | none => .error .unexpectedEof
    | some c =>
      if c == expected then scanLiteral cs (i + 1) rest
      else .error (.unexpectedChar i)

def scanObjectKey (cs : Array Char) (i : Nat) : Except JsonError (String × Nat) :=
  match cs[i]? with
  | none => .error .unexpectedEof
  | some '"' =>
    match scanString cs i with
    | .error e => .error e
    | .ok (key, k1) =>
      let k2 := skipWs cs k1
      match cs[k2]? with
      | none => .error .unexpectedEof
      | some ':' => .ok (key, skipWs cs (k2 + 1))
      | some _ => .error (.unexpectedChar k2)
  | some _ => .error (.unexpectedChar i)

inductive Frame where
  | arr (items : Array Json)
  | obj (fields : Array (String × Json)) (key : String)

inductive Phase where
  | value
  | afterValue (val : Json)

def parseLoop (cs : Array Char) (i : Nat) (frames : List Frame) (phase : Phase) :
    Nat → Except JsonError Json
  | 0 => .error .unexpectedEof
  | fuel + 1 =>
    match phase with
    | .value =>
      match cs[i]? with
      | none => .error .unexpectedEof
      | some 'n' =>
        match scanLiteral cs (i + 1) ['u', 'l', 'l'] with
        | .error e => .error e
        | .ok next => parseLoop cs (skipWs cs next) frames (.afterValue .null) fuel
      | some 't' =>
        match scanLiteral cs (i + 1) ['r', 'u', 'e'] with
        | .error e => .error e
        | .ok next => parseLoop cs (skipWs cs next) frames (.afterValue (.bool true)) fuel
      | some 'f' =>
        match scanLiteral cs (i + 1) ['a', 'l', 's', 'e'] with
        | .error e => .error e
        | .ok next => parseLoop cs (skipWs cs next) frames (.afterValue (.bool false)) fuel
      | some '"' =>
        match scanString cs i with
        | .error e => .error e
        | .ok (s, next) => parseLoop cs (skipWs cs next) frames (.afterValue (.str s)) fuel
      | some '[' =>
        let j := skipWs cs (i + 1)
        if cs[j]? == some ']' then
          parseLoop cs (skipWs cs (j + 1)) frames (.afterValue (.arr #[])) fuel
        else
          parseLoop cs j (.arr #[] :: frames) .value fuel
      | some '{' =>
        let j := skipWs cs (i + 1)
        if cs[j]? == some '}' then
          parseLoop cs (skipWs cs (j + 1)) frames (.afterValue (.obj #[])) fuel
        else
          match scanObjectKey cs j with
          | .error e => .error e
          | .ok (key, next) => parseLoop cs next (.obj #[] key :: frames) .value fuel
      | some c =>
        if c == '-' || isDigit c then
          match scanNumber cs i with
          | .error e => .error e
          | .ok (n, next) => parseLoop cs (skipWs cs next) frames (.afterValue (.num n)) fuel
        else
          .error (.unexpectedChar i)
    | .afterValue val =>
      match frames with
      | [] =>
        if i < cs.size then .error (.trailingInput i)
        else .ok val
      | .arr items :: rest =>
        let items' := items.push val
        match cs[i]? with
        | none => .error .unexpectedEof
        | some ']' => parseLoop cs (skipWs cs (i + 1)) rest (.afterValue (.arr items')) fuel
        | some ',' => parseLoop cs (skipWs cs (i + 1)) (.arr items' :: rest) .value fuel
        | some _ => .error (.unexpectedChar i)
      | .obj fields key :: rest =>
        let fields' := fields.push (key, val)
        match cs[i]? with
        | none => .error .unexpectedEof
        | some '}' => parseLoop cs (skipWs cs (i + 1)) rest (.afterValue (.obj fields')) fuel
        | some ',' =>
          match scanObjectKey cs (skipWs cs (i + 1)) with
          | .error e => .error e
          | .ok (nextKey, next) => parseLoop cs next (.obj fields' nextKey :: rest) .value fuel
        | some _ => .error (.unexpectedChar i)

def parse (input : String) : Except JsonError Json :=
  let cs := input.toList.toArray
  parseLoop cs (skipWs cs 0) [] .value (cs.size + 1)

def digitChar (d : Nat) : Char :=
  Char.ofNat (0x30 + d)

def hexLowerChar (d : Nat) : Char :=
  Char.ofNat (if d < 10 then 0x30 + d else 0x61 + (d - 10))

def natDigitsGo (n : Nat) (acc : List Char) : List Char :=
  if h : n = 0 then acc
  else natDigitsGo (n / 10) (digitChar (n % 10) :: acc)
termination_by n

def appendNat (acc : String) (n : Nat) : String :=
  if n == 0 then acc.push '0'
  else acc ++ String.ofList (natDigitsGo n [])

def appendInt (acc : String) : Int → String
  | .ofNat n => appendNat acc n
  | .negSucc n => appendNat (acc.push '-') (n + 1)

def appendNumber (acc : String) (num : JsonNumber) : String :=
  let acc := appendInt acc num.mantissa
  if num.exponent == 0 then acc
  else appendInt (acc.push 'e') num.exponent

def appendEscapedChar (acc : String) (c : Char) : String :=
  let n := c.toNat
  if c == '"' then acc ++ "\\\""
  else if c == '\\' then acc ++ "\\\\"
  else if n == 0x08 then acc ++ "\\b"
  else if n == 0x0C then acc ++ "\\f"
  else if n == 0x0A then acc ++ "\\n"
  else if n == 0x0D then acc ++ "\\r"
  else if n == 0x09 then acc ++ "\\t"
  else if n < 0x20 then
    ((acc ++ "\\u00").push (hexLowerChar (n / 16))).push (hexLowerChar (n % 16))
  else
    acc.push c

def appendEscapedGo (cs : Array Char) (i : Nat) (acc : String) : Nat → String
  | 0 => acc
  | fuel + 1 =>
    match cs[i]? with
    | none => acc
    | some c => appendEscapedGo cs (i + 1) (appendEscapedChar acc c) fuel

def appendString (acc : String) (s : String) : String :=
  let cs := s.toList.toArray
  (appendEscapedGo cs 0 (acc.push '"') cs.size).push '"'

inductive RenderTask where
  | val (v : Json)
  | arrRest (items : Array Json) (idx : Nat)
  | objRest (fields : Array (String × Json)) (idx : Nat)

private def jsonWeight : Json → Nat
  | .arr items => 1 + goArr items.toList
  | .obj fields => 1 + goObj fields.toList
  | _ => 1
where
  goArr : List Json → Nat
    | [] => 1
    | x :: xs => jsonWeight x + 1 + goArr xs
  goObj : List (String × Json) → Nat
    | [] => 1
    | kv :: xs => jsonWeight kv.2 + 1 + goObj xs

private def taskWeight : RenderTask → Nat
  | .val v => jsonWeight v
  | .arrRest items idx => jsonWeight.goArr (items.toList.drop idx)
  | .objRest fields idx => jsonWeight.goObj (fields.toList.drop idx)

private def tasksWeight : List RenderTask → Nat
  | [] => 0
  | t :: ts => taskWeight t + tasksWeight ts

def renderGo (tasks : List RenderTask) (acc : String) : String :=
  match tasks with
  | [] => acc
  | .val .null :: ts => renderGo ts (acc ++ "null")
  | .val (.bool true) :: ts => renderGo ts (acc ++ "true")
  | .val (.bool false) :: ts => renderGo ts (acc ++ "false")
  | .val (.num n) :: ts => renderGo ts (appendNumber acc n)
  | .val (.str s) :: ts => renderGo ts (appendString acc s)
  | .val (.arr items) :: ts => renderGo (.arrRest items 0 :: ts) (acc.push '[')
  | .val (.obj fields) :: ts => renderGo (.objRest fields 0 :: ts) (acc.push '{')
  | .arrRest items idx :: ts =>
    if h : idx < items.size then
      let acc' := if idx == 0 then acc else acc.push ','
      have _ : jsonWeight items[idx] + jsonWeight.goArr (items.toList.drop (idx + 1)) <
          jsonWeight.goArr (items.toList.drop idx) := by
        rw [List.drop_eq_getElem_cons (i := idx) (l := items.toList) (by simpa using h)]
        simp only [jsonWeight.goArr, Array.getElem_toList]
        omega
      renderGo (.val items[idx] :: .arrRest items (idx + 1) :: ts) acc'
    else
      have _ : 0 < jsonWeight.goArr (items.toList.drop idx) := by
        cases items.toList.drop idx <;> simp only [jsonWeight.goArr] <;> omega
      renderGo ts (acc.push ']')
  | .objRest fields idx :: ts =>
    if h : idx < fields.size then
      let acc' := if idx == 0 then acc else acc.push ','
      have _ : jsonWeight fields[idx].2 + jsonWeight.goObj (fields.toList.drop (idx + 1)) <
          jsonWeight.goObj (fields.toList.drop idx) := by
        rw [List.drop_eq_getElem_cons (i := idx) (l := fields.toList) (by simpa using h)]
        simp only [jsonWeight.goObj, Array.getElem_toList]
        omega
      renderGo (.val fields[idx].2 :: .objRest fields (idx + 1) :: ts)
        ((appendString acc' fields[idx].1).push ':')
    else
      have _ : 0 < jsonWeight.goObj (fields.toList.drop idx) := by
        cases fields.toList.drop idx <;> simp only [jsonWeight.goObj] <;> omega
      renderGo ts (acc.push '}')
termination_by tasksWeight tasks
decreasing_by
  all_goals
    simp_wf
    simp only [tasksWeight, taskWeight]
    first
    | omega
    | (simp only [jsonWeight]; omega)
    | (simp only [jsonWeight, List.drop_zero]; omega)

def render (value : Json) : String :=
  renderGo [.val value] ""

def findFieldRev (fields : Array (String × Json)) (key : String) : Nat → Option Json
  | 0 => none
  | i + 1 =>
    match fields[i]? with
    | some (k, v) => if k == key then some v else findFieldRev fields key i
    | none => findFieldRev fields key i

def getField (value : Json) (key : String) : Option Json :=
  match value with
  | .obj fields => findFieldRev fields key fields.size
  | _ => none

def getIndex (value : Json) (index : Nat) : Option Json :=
  match value with
  | .arr items => items[index]?
  | _ => none

def getPath (value : Json) : List String → Option Json
  | [] => some value
  | key :: rest =>
    match getField value key with
    | some next => getPath next rest
    | none => none

end LeanSwe.Pure.Json.Impl
