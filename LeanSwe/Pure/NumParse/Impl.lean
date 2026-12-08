namespace LeanSwe.Pure.NumParse.Impl

def int64MaxMag : Nat := 9223372036854775807
def int64MinMag : Nat := 9223372036854775808

def strByteAt (s : String) (i : Nat) : UInt8 :=
  if h : i < s.utf8ByteSize then s.getUTF8Byte ⟨i⟩ h else 0

def rawDigit (c : UInt8) : Option Nat :=
  if 0x30 <= c && c <= 0x39 then some (c - 0x30).toNat
  else if 0x41 <= c && c <= 0x46 then some ((c - 0x41).toNat + 10)
  else if 0x61 <= c && c <= 0x66 then some ((c - 0x61).toNat + 10)
  else none

def digitVal (base : Nat) (c : UInt8) : Option Nat :=
  match rawDigit c with
  | some d => if d < base then some d else none
  | none => none

def withinLimit (limit? : Option Nat) (acc : Nat) : Bool :=
  match limit? with
  | none => true
  | some lim => acc <= lim

def scanDigits (s : String) (base : Nat) (limit? : Option Nat) (i : Nat) :
    Nat → Nat → Bool → Option Nat
  | 0, acc, prevSep => if prevSep then none else some acc
  | r + 1, acc, prevSep =>
    let c := strByteAt s i
    if c == 0x5f then
      if prevSep then none else scanDigits s base limit? (i + 1) r acc true
    else
      match digitVal base c with
      | none => none
      | some d =>
        let acc' := acc * base + d
        if withinLimit limit? acc' then
          scanDigits s base limit? (i + 1) r acc' false
        else none

def parseDecFrom (s : String) (limit? : Option Nat) (start n : Nat) : Option Nat :=
  if start < n then
    let d0 := strByteAt s start
    if d0 == 0x30 then
      if start + 1 == n then some 0 else none
    else if 0x31 <= d0 && d0 <= 0x39 then
      let d := (d0 - 0x30).toNat
      if withinLimit limit? d then
        scanDigits s 10 limit? (start + 1) (n - (start + 1)) d false
      else none
    else none
  else none

def parseSigned (s : String) (posLim? negLim? : Option Nat) : Option (Bool × Nat) :=
  let n := s.utf8ByteSize
  if n == 0 then none
  else
    let c0 := strByteAt s 0
    if c0 == 0x2b then
      (parseDecFrom s posLim? 1 n).map (false, ·)
    else if c0 == 0x2d then
      (parseDecFrom s negLim? 1 n).map (true, ·)
    else if c0 == 0x30 && 2 <= n then
      let c1 := strByteAt s 1
      if c1 == 0x78 || c1 == 0x58 then (scanDigits s 16 posLim? 2 (n - 2) 0 true).map (false, ·)
      else if c1 == 0x6f || c1 == 0x4f then (scanDigits s 8 posLim? 2 (n - 2) 0 true).map (false, ·)
      else if c1 == 0x62 || c1 == 0x42 then (scanDigits s 2 posLim? 2 (n - 2) 0 true).map (false, ·)
      else none
    else
      (parseDecFrom s posLim? 0 n).map (false, ·)

def parseInt (s : String) : Option Int :=
  (parseSigned s none none).map fun (neg, k) =>
    if neg then -(Int.ofNat k) else Int.ofNat k

def parseInt64 (s : String) : Option Int64 :=
  (parseSigned s (some int64MaxMag) (some int64MinMag)).map fun (neg, k) =>
    if neg then -Int64.ofNat k else Int64.ofNat k

def digitChar (d : Nat) : Char :=
  Char.ofNat (d + 48)

def formatNatAux (n : Nat) (acc : List Char) : List Char :=
  if h : n < 10 then
    digitChar n :: acc
  else
    formatNatAux (n / 10) (digitChar (n % 10) :: acc)
termination_by n
decreasing_by
  exact Nat.div_lt_self
    (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 9) (Nat.le_of_not_lt h))
    (Nat.succ_lt_succ (Nat.zero_lt_succ 8))

def formatInt : Int → String
  | .ofNat n => String.ofList (formatNatAux n [])
  | .negSucc k => String.ofList ('-' :: formatNatAux (k + 1) [])

end LeanSwe.Pure.NumParse.Impl
