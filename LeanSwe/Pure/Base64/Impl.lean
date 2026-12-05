import LeanSwe.Pure.Base64.Types

namespace LeanSwe.Pure.Base64.Impl

def byteAt (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs[i] else 0

def strByteAt (s : String) (i : Nat) : UInt8 :=
  if h : i < s.utf8ByteSize then s.getUTF8Byte ⟨i⟩ h else 0

def encodeChar (v : Variant) (x : UInt8) : Char :=
  if x < 26 then Char.ofNat (x.toNat + 65)
  else if x < 52 then Char.ofNat (x.toNat + 71)
  else if x < 62 then Char.ofNat (x.toNat - 4)
  else if x == 62 then match v with | .standard => '+' | .urlSafe => '-'
  else match v with | .standard => '/' | .urlSafe => '_'

def decodeByte (v : Variant) (b : UInt8) : Option UInt8 :=
  if 0x41 <= b && b <= 0x5a then some (b - 0x41)
  else if 0x61 <= b && b <= 0x7a then some (b - 0x47)
  else if 0x30 <= b && b <= 0x39 then some (b + 0x04)
  else match v with
    | .standard => if b == 0x2b then some 62 else if b == 0x2f then some 63 else none
    | .urlSafe => if b == 0x2d then some 62 else if b == 0x5f then some 63 else none

def encodeLoop (v : Variant) (data : ByteArray) (i : Nat) : Nat → String → String
  | 0, acc => acc
  | r + 1, acc =>
    let b0 := byteAt data i
    let b1 := byteAt data (i + 1)
    let b2 := byteAt data (i + 2)
    let c0 := encodeChar v (b0 >>> 2)
    let c1 := encodeChar v (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4))
    let c2 := encodeChar v (((b1 &&& 0x0f) <<< 2) ||| (b2 >>> 6))
    let c3 := encodeChar v (b2 &&& 0x3f)
    encodeLoop v data (i + 3) r ((((acc.push c0).push c1).push c2).push c3)

def encodeWith (v : Variant) (data : ByteArray) : String :=
  let blocks := data.size / 3
  let base := 3 * blocks
  let acc := encodeLoop v data 0 blocks ""
  match data.size % 3 with
  | 1 =>
    let b0 := byteAt data base
    let acc := (acc.push (encodeChar v (b0 >>> 2))).push (encodeChar v ((b0 &&& 0x03) <<< 4))
    match v with
    | .standard => (acc.push '=').push '='
    | .urlSafe => acc
  | 2 =>
    let b0 := byteAt data base
    let b1 := byteAt data (base + 1)
    let acc :=
      ((acc.push (encodeChar v (b0 >>> 2))).push
        (encodeChar v (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)))).push
        (encodeChar v ((b1 &&& 0x0f) <<< 2))
    match v with
    | .standard => acc.push '='
    | .urlSafe => acc
  | _ => acc

def decodeLoop (v : Variant) (s : String) (i : Nat) : Nat → ByteArray → Option ByteArray
  | 0, acc => some acc
  | r + 1, acc =>
    match decodeByte v (strByteAt s i) with
    | none => none
    | some v0 =>
      match decodeByte v (strByteAt s (i + 1)) with
      | none => none
      | some v1 =>
        match decodeByte v (strByteAt s (i + 2)) with
        | none => none
        | some v2 =>
          match decodeByte v (strByteAt s (i + 3)) with
          | none => none
          | some v3 =>
            let b0 := (v0 <<< 2) ||| (v1 >>> 4)
            let b1 := ((v1 &&& 0x0f) <<< 4) ||| (v2 >>> 2)
            let b2 := ((v2 &&& 0x03) <<< 6) ||| v3
            decodeLoop v s (i + 4) r (((acc.push b0).push b1).push b2)

def decodeTail2 (v : Variant) (s : String) (i : Nat) (acc : ByteArray) : Option ByteArray :=
  match decodeByte v (strByteAt s i) with
  | none => none
  | some v0 =>
    match decodeByte v (strByteAt s (i + 1)) with
    | none => none
    | some v1 =>
      if (v1 &&& 0x0f) == 0 then
        some (acc.push ((v0 <<< 2) ||| (v1 >>> 4)))
      else
        none

def decodeTail3 (v : Variant) (s : String) (i : Nat) (acc : ByteArray) : Option ByteArray :=
  match decodeByte v (strByteAt s i) with
  | none => none
  | some v0 =>
    match decodeByte v (strByteAt s (i + 1)) with
    | none => none
    | some v1 =>
      match decodeByte v (strByteAt s (i + 2)) with
      | none => none
      | some v2 =>
        if (v2 &&& 0x03) == 0 then
          let b0 := (v0 <<< 2) ||| (v1 >>> 4)
          let b1 := ((v1 &&& 0x0f) <<< 4) ||| (v2 >>> 2)
          some ((acc.push b0).push b1)
        else
          none

def decodeWith (v : Variant) (s : String) : Option ByteArray :=
  let n := s.utf8ByteSize
  if n == 0 then
    some ByteArray.empty
  else
    match v with
    | .standard =>
      if n % 4 != 0 then
        none
      else
        let full := n / 4 - 1
        let tail := 4 * full
        let x2 := strByteAt s (tail + 2)
        let x3 := strByteAt s (tail + 3)
        let init := ByteArray.emptyWithCapacity ((3 * n) / 4)
        match decodeLoop .standard s 0 full init with
        | none => none
        | some acc =>
          if x2 == 0x3d && x3 == 0x3d then
            decodeTail2 .standard s tail acc
          else if x3 == 0x3d then
            decodeTail3 .standard s tail acc
          else
            decodeLoop .standard s tail 1 acc
    | .urlSafe =>
      if n % 4 == 1 then
        none
      else
        let full := n / 4
        let tail := 4 * full
        let init := ByteArray.emptyWithCapacity ((3 * n) / 4)
        match decodeLoop .urlSafe s 0 full init with
        | none => none
        | some acc =>
          match n % 4 with
          | 0 => some acc
          | 2 => decodeTail2 .urlSafe s tail acc
          | 3 => decodeTail3 .urlSafe s tail acc
          | _ => none

end LeanSwe.Pure.Base64.Impl
