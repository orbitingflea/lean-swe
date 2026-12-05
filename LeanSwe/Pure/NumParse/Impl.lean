namespace LeanSwe.Pure.NumParse.Impl

def int64Min : Int := -9223372036854775808
def int64Max : Int := 9223372036854775807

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

def scanDigits (s : String) (base i : Nat) : Nat → Nat → Bool → Option Nat
  | 0, acc, prevSep => if prevSep then none else some acc
  | r + 1, acc, prevSep =>
    let c := strByteAt s i
    if c == 0x5f then
      if prevSep then none else scanDigits s base (i + 1) r acc true
    else
      match digitVal base c with
      | none => none
      | some d => scanDigits s base (i + 1) r (acc * base + d) false

def parseDecFrom (s : String) (start n : Nat) : Option Nat :=
  if start < n then
    let d0 := strByteAt s start
    if d0 == 0x30 then
      if start + 1 == n then some 0 else none
    else if 0x31 <= d0 && d0 <= 0x39 then
      scanDigits s 10 (start + 1) (n - (start + 1)) (d0 - 0x30).toNat false
    else none
  else none

def parsePrefixed (s : String) (base n : Nat) : Option Nat :=
  if 2 < n then
    match digitVal base (strByteAt s 2) with
    | some d0 => scanDigits s base 3 (n - 3) d0 false
    | none => none
  else none

def parseInt (s : String) : Option Int :=
  let n := s.utf8ByteSize
  if n == 0 then none
  else
    let c0 := strByteAt s 0
    if c0 == 0x2b then
      (parseDecFrom s 1 n).map Int.ofNat
    else if c0 == 0x2d then
      (parseDecFrom s 1 n).map fun k => -(Int.ofNat k)
    else if c0 == 0x30 && 2 <= n then
      let c1 := strByteAt s 1
      if c1 == 0x78 || c1 == 0x58 then (parsePrefixed s 16 n).map Int.ofNat
      else if c1 == 0x6f || c1 == 0x4f then (parsePrefixed s 8 n).map Int.ofNat
      else if c1 == 0x62 || c1 == 0x42 then (parsePrefixed s 2 n).map Int.ofNat
      else none
    else
      (parseDecFrom s 0 n).map Int.ofNat

def parseInt64 (s : String) : Option Int64 :=
  match parseInt s with
  | none => none
  | some x => if int64Min <= x && x <= int64Max then some (Int64.ofInt x) else none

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
