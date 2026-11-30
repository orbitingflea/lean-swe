import LeanSwe.LinuxSyscall.TimeRand.Interface
import LeanSwe.Uuid.Types

namespace LeanSwe.Uuid.Internal

open LeanSwe.LinuxSyscall (Errno)
open LeanSwe.LinuxSyscall.TimeRand (getrandom)
open LeanSwe.Uuid (UuidError Uuid)

/-- Maximum `getrandom(2)` attempts per 16-byte draw (up to 16 single-byte reads plus 16 `EINTR` retries). -/
private def maxGetrandomAttempts : Nat := 32

private def mkErrnoError (e : Errno) : UuidError :=
  { kind := .entropyFailed
    errnoCode := some e
    message := s!"getrandom failed with {Errno.name e} ({e})" }

/-- Gather 16 random bytes from `getrandom(2)` with bounded `EINTR` retry and partial-read accumulation. -/
private def gatherRandomBytes16 (fuel : Nat) (acc : ByteArray)
    (lastErrno? : Option Errno := none) : IO (Except UuidError ByteArray) := do
  match fuel with
  | 0 =>
    match lastErrno? with
    | some e => return .error (mkErrnoError e)
    | none =>
      return .error {
        kind := .entropyFailed
        message := s!"getrandom retry budget exhausted after {acc.size} of 16 bytes"
      }
  | fuel' + 1 =>
    let need := 16 - acc.size
    match ← getrandom (UInt32.ofNat need) {} with
    | .error e =>
      if e == Errno.EINTR then
        gatherRandomBytes16 fuel' acc (some e)
      else
        return .error (mkErrnoError e)
    | .ok chunk =>
      if chunk.size == 0 || chunk.size > need then
        return .error {
          kind := .entropyFailed
          message := s!"unexpected getrandom chunk length {chunk.size} (expected 1..{need})"
        }
      let nextAcc := if acc.size == 0 then chunk else acc ++ chunk
      if nextAcc.size == 16 then
        return .ok nextAcc
      else
        gatherRandomBytes16 fuel' nextAcc none

private def lowerHexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

private def hexCharToNibble (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (UInt8.ofNat (c.toNat - '0'.toNat))
  else if 'a' ≤ c && c ≤ 'f' then some (UInt8.ofNat (10 + (c.toNat - 'a'.toNat)))
  else if 'A' ≤ c && c ≤ 'F' then some (UInt8.ofNat (10 + (c.toNat - 'A'.toNat)))
  else none

private def byteToHexChars (b : UInt8) : List Char :=
  [lowerHexDigit (b.toNat / 16), lowerHexDigit (b.toNat % 16)]

private def hexCharsToByte (hi lo : Char) : Option UInt8 :=
  match hexCharToNibble hi, hexCharToNibble lo with
  | some h, some l => some (UInt8.ofNat (h.toNat * 16 + l.toNat))
  | _, _ => none

private def formatHexList (bs : List UInt8) : List Char :=
  bs.flatMap byteToHexChars

private def insertHyphens (cs : List Char) : List Char :=
  cs.take 8 ++ ['-'] ++
  (cs.drop 8).take 4 ++ ['-'] ++
  (cs.drop 12).take 4 ++ ['-'] ++
  (cs.drop 16).take 4 ++ ['-'] ++
  cs.drop 20

private def decodeHexPairs : List Char → Option (List UInt8)
  | [] => some []
  | hi :: lo :: rest =>
    match hexCharsToByte hi lo, decodeHexPairs rest with
    | some b, some bs => some (b :: bs)
    | _, _ => none
  | _ => none

private def validateV4BytesList (bs : List UInt8) : Except UuidError Uuid :=
  let ba := ByteArray.mk bs.toArray
  if ba.size != 16 then
    .error { kind := .invalidFormat, message := s!"expected 16 bytes for UUID, got {ba.size}" }
  else if (ba[6]! &&& (0xF0 : UInt8)) != (0x40 : UInt8) then
    .error { kind := .invalidVersion, message := "UUID version nibble must be 4" }
  else if (ba[8]! &&& (0xC0 : UInt8)) != (0x80 : UInt8) then
    .error { kind := .invalidVersion, message := "UUID variant bits must be RFC 9562/4122 (10xx)" }
  else
    .ok { bytes := ba }

private def parseHexChars (cs : List Char) : Except UuidError Uuid :=
  if cs.length != 32 then
    .error { kind := .invalidFormat, message := s!"expected 32 hex characters for UUID, got {cs.length}" }
  else
    match decodeHexPairs cs with
    | none => .error { kind := .invalidFormat, message := "UUID hex string contains non-hex characters" }
    | some bs => validateV4BytesList bs

private def stripCanonicalHyphens (cs : List Char) : Option (List Char) :=
  if cs.length != 36 then
    none
  else if cs[8]? != some '-' || cs[13]? != some '-' || cs[18]? != some '-' || cs[23]? != some '-' then
    none
  else
    some (cs.take 8 ++ (cs.drop 9).take 4 ++ (cs.drop 14).take 4 ++ (cs.drop 19).take 4 ++ cs.drop 24)

/-- Construct a UUIDv4 from 16 raw random bytes, setting RFC 9562/4122 version (`0x40`) and variant (`0x80`) bits. -/
def fromRandomBytes (bs : ByteArray) : Except UuidError Uuid :=
  if bs.size != 16 then
    .error { kind := .invalidLength, message := s!"expected 16 bytes for UUIDv4, got {bs.size}" }
  else
    let b6 := (bs[6]! &&& (0x0F : UInt8)) ||| (0x40 : UInt8)
    let b8 := (bs[8]! &&& (0x3F : UInt8)) ||| (0x80 : UInt8)
    .ok { bytes := (bs.set! 6 b6).set! 8 b8 }

/-- Format `Uuid` as canonical lowercase `8-4-4-4-12` (36 characters), or raw lowercase hex if `bytes.size ≠ 16`. -/
def toString (u : Uuid) : String :=
  let hex := formatHexList u.bytes.data.toList
  if u.bytes.size == 16 then String.ofList (insertHyphens hex)
  else String.ofList hex

/-- Format `Uuid` as compact lowercase hex (`32` characters for a 16-byte UUID). -/
def toHex (u : Uuid) : String :=
  String.ofList (formatHexList u.bytes.data.toList)

/-- Parse a strict canonical `8-4-4-4-12` UUIDv4 string (case-insensitive hex). -/
def parse (s : String) : Except UuidError Uuid :=
  let cs := s.toList
  if cs.length != 36 then
    .error { kind := .invalidFormat, message := s!"expected 36 characters for canonical UUID, got {cs.length}" }
  else
    match stripCanonicalHyphens cs with
    | none => .error { kind := .invalidFormat, message := "UUID must use canonical 8-4-4-4-12 hyphen separators" }
    | some hex => parseHexChars hex

/-- Parse a compact 32-character hex UUIDv4 string (case-insensitive hex). -/
def parseHex (s : String) : Except UuidError Uuid :=
  parseHexChars s.toList

/-- Return `true` iff `s` is a valid strict canonical `8-4-4-4-12` UUIDv4 string. -/
def isValid (s : String) : Bool :=
  (parse s).isOk

/-- Generate a fresh RFC 9562/4122 UUIDv4 using Linux `getrandom(2)`. -/
def getUuid : IO (Except UuidError Uuid) := do
  match ← gatherRandomBytes16 maxGetrandomAttempts ByteArray.empty with
  | .error err => return .error err
  | .ok bs => return fromRandomBytes bs

end LeanSwe.Uuid.Internal
