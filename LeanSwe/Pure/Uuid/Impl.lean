import LeanSwe.Pure.Uuid.Types

namespace LeanSwe.Pure.Uuid.Impl

def bytesToU64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  (b0.toUInt64 <<< 56) ||| (b1.toUInt64 <<< 48) |||
  (b2.toUInt64 <<< 40) ||| (b3.toUInt64 <<< 32) |||
  (b4.toUInt64 <<< 24) ||| (b5.toUInt64 <<< 16) |||
  (b6.toUInt64 <<< 8) ||| b7.toUInt64

def fromBytes (bs : ByteArray) : Option Uuid :=
  if h : bs.size = 16 then
    some {
      hi := bytesToU64 bs[0] bs[1] bs[2] bs[3] bs[4] bs[5] bs[6] bs[7]
      lo := bytesToU64 bs[8] bs[9] bs[10] bs[11] bs[12] bs[13] bs[14] bs[15]
    }
  else
    none

def toBytes (u : Uuid) : ByteArray :=
  ByteArray.mk #[
    (u.hi >>> 56).toUInt8, (u.hi >>> 48).toUInt8,
    (u.hi >>> 40).toUInt8, (u.hi >>> 32).toUInt8,
    (u.hi >>> 24).toUInt8, (u.hi >>> 16).toUInt8,
    (u.hi >>> 8).toUInt8, u.hi.toUInt8,
    (u.lo >>> 56).toUInt8, (u.lo >>> 48).toUInt8,
    (u.lo >>> 40).toUInt8, (u.lo >>> 32).toUInt8,
    (u.lo >>> 24).toUInt8, (u.lo >>> 16).toUInt8,
    (u.lo >>> 8).toUInt8, u.lo.toUInt8
  ]

def v4FromBytes (bs : ByteArray) : Option Uuid :=
  (fromBytes bs).map fun u => {
    hi := (u.hi &&& 0xffffffffffff0fff) ||| 0x0000000000004000
    lo := (u.lo &&& 0x3fffffffffffffff) ||| 0x8000000000000000
  }

def isV4 (u : Uuid) : Bool :=
  ((u.hi >>> 12) &&& 0xf == 0x4) && (u.lo >>> 62 == 0x2)

def hexDigit (n : UInt64) : Char :=
  match n &&& 0xf with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

def hexN (x : UInt64) : Nat → List Char
  | 0 => []
  | k + 1 => hexDigit (x >>> (4 * k).toUInt64) :: hexN x k

def toChars (u : Uuid) : List Char :=
  hexN (u.hi >>> 32) 8 ++ ['-'] ++
  hexN (u.hi >>> 16) 4 ++ ['-'] ++
  hexN u.hi 4 ++ ['-'] ++
  hexN (u.lo >>> 48) 4 ++ ['-'] ++
  hexN u.lo 12

def toString (u : Uuid) : String :=
  String.ofList (toChars u)

def parseHexChar (c : Char) : Option UInt64 :=
  if '0' ≤ c && c ≤ '9' then some (c.val - '0'.val).toUInt64
  else if 'a' ≤ c && c ≤ 'f' then some (c.val - 'a'.val + 10).toUInt64
  else if 'A' ≤ c && c ≤ 'F' then some (c.val - 'A'.val + 10).toUInt64
  else none

def parseHexN : Nat → UInt64 → List Char → Option (UInt64 × List Char)
  | 0, acc, cs => some (acc, cs)
  | n + 1, acc, c :: cs =>
    match parseHexChar c with
    | some d => parseHexN n ((acc <<< 4) ||| d) cs
    | none => none
  | _ + 1, _, [] => none

def parseChars (cs : List Char) : Option Uuid := do
  let (h1, '-' :: r1) ← parseHexN 8 0 cs | none
  let (h2, '-' :: r2) ← parseHexN 4 h1 r1 | none
  let (hi, '-' :: r3) ← parseHexN 4 h2 r2 | none
  let (l1, '-' :: r4) ← parseHexN 4 0 r3 | none
  let (lo, []) ← parseHexN 12 l1 r4 | none
  some { hi, lo }

def parse (s : String) : Option Uuid :=
  if s.utf8ByteSize != 36 then none else parseChars s.toList

end LeanSwe.Pure.Uuid.Impl
