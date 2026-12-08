import LeanSwe.Pure.CryptoHash.Types

namespace LeanSwe.Pure.CryptoHash.Impl

def byteAt (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs[i] else 0

@[inline] def readU32BEFn (f : Nat → UInt8) (off : Nat) : UInt32 :=
  ((f off).toUInt32 <<< 24) |||
  ((f (off + 1)).toUInt32 <<< 16) |||
  ((f (off + 2)).toUInt32 <<< 8) |||
  (f (off + 3)).toUInt32

@[inline] def readU64BEFn (f : Nat → UInt8) (off : Nat) : UInt64 :=
  ((f off).toUInt64 <<< 56) |||
  ((f (off + 1)).toUInt64 <<< 48) |||
  ((f (off + 2)).toUInt64 <<< 40) |||
  ((f (off + 3)).toUInt64 <<< 32) |||
  ((f (off + 4)).toUInt64 <<< 24) |||
  ((f (off + 5)).toUInt64 <<< 16) |||
  ((f (off + 6)).toUInt64 <<< 8) |||
  (f (off + 7)).toUInt64

structure State256 where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32
  h5 : UInt32
  h6 : UInt32
  h7 : UInt32

structure State512 where
  h0 : UInt64
  h1 : UInt64
  h2 : UInt64
  h3 : UInt64
  h4 : UInt64
  h5 : UInt64
  h6 : UInt64
  h7 : UInt64

def init256 : State256 :=
  { h0 := 0x6a09e667, h1 := 0xbb67ae85, h2 := 0x3c6ef372, h3 := 0xa54ff53a
    h4 := 0x510e527f, h5 := 0x9b05688c, h6 := 0x1f83d9ab, h7 := 0x5be0cd19 }

def k256 : Nat → UInt32
  | 0 => 0x428a2f98 | 1 => 0x71374491 | 2 => 0xb5c0fbcf | 3 => 0xe9b5dba5
  | 4 => 0x3956c25b | 5 => 0x59f111f1 | 6 => 0x923f82a4 | 7 => 0xab1c5ed5
  | 8 => 0xd807aa98 | 9 => 0x12835b01 | 10 => 0x243185be | 11 => 0x550c7dc3
  | 12 => 0x72be5d74 | 13 => 0x80deb1fe | 14 => 0x9bdc06a7 | 15 => 0xc19bf174
  | 16 => 0xe49b69c1 | 17 => 0xefbe4786 | 18 => 0x0fc19dc6 | 19 => 0x240ca1cc
  | 20 => 0x2de92c6f | 21 => 0x4a7484aa | 22 => 0x5cb0a9dc | 23 => 0x76f988da
  | 24 => 0x983e5152 | 25 => 0xa831c66d | 26 => 0xb00327c8 | 27 => 0xbf597fc7
  | 28 => 0xc6e00bf3 | 29 => 0xd5a79147 | 30 => 0x06ca6351 | 31 => 0x14292967
  | 32 => 0x27b70a85 | 33 => 0x2e1b2138 | 34 => 0x4d2c6dfc | 35 => 0x53380d13
  | 36 => 0x650a7354 | 37 => 0x766a0abb | 38 => 0x81c2c92e | 39 => 0x92722c85
  | 40 => 0xa2bfe8a1 | 41 => 0xa81a664b | 42 => 0xc24b8b70 | 43 => 0xc76c51a3
  | 44 => 0xd192e819 | 45 => 0xd6990624 | 46 => 0xf40e3585 | 47 => 0x106aa070
  | 48 => 0x19a4c116 | 49 => 0x1e376c08 | 50 => 0x2748774c | 51 => 0x34b0bcb5
  | 52 => 0x391c0cb3 | 53 => 0x4ed8aa4a | 54 => 0x5b9cca4f | 55 => 0x682e6ff3
  | 56 => 0x748f82ee | 57 => 0x78a5636f | 58 => 0x84c87814 | 59 => 0x8cc70208
  | 60 => 0x90befffa | 61 => 0xa4506ceb | 62 => 0xbef9a3f7 | 63 => 0xc67178f2
  | _ => 0

@[inline] private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] def ch32 (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

@[inline] def maj32 (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

@[inline] def bigS0_32 (x : UInt32) : UInt32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

@[inline] def bigS1_32 (x : UInt32) : UInt32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

@[inline] def smlS0_32 (x : UInt32) : UInt32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

@[inline] def smlS1_32 (x : UInt32) : UInt32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def rounds256 : Nat → Nat →
    UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 →
    UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 →
    UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 →
    State256
  | 0, _, a, b, c, d, e, f, g, h,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    { h0 := a, h1 := b, h2 := c, h3 := d, h4 := e, h5 := f, h6 := g, h7 := h }
  | rem + 1, idx, a, b, c, d, e, f, g, h,
    w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15 =>
    let t1 := h + bigS1_32 e + ch32 e f g + k256 idx + w0
    let t2 := bigS0_32 a + maj32 a b c
    let wn := smlS1_32 w14 + w9 + smlS0_32 w1 + w0
    rounds256 rem (idx + 1)
      (t1 + t2) a b c (d + t1) e f g
      w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 wn

@[inline] def compressBlockFn256 (s : State256) (f : Nat → UInt8) : State256 :=
  let r := rounds256 64 0
    s.h0 s.h1 s.h2 s.h3 s.h4 s.h5 s.h6 s.h7
    (readU32BEFn f 0) (readU32BEFn f 4) (readU32BEFn f 8) (readU32BEFn f 12)
    (readU32BEFn f 16) (readU32BEFn f 20) (readU32BEFn f 24) (readU32BEFn f 28)
    (readU32BEFn f 32) (readU32BEFn f 36) (readU32BEFn f 40) (readU32BEFn f 44)
    (readU32BEFn f 48) (readU32BEFn f 52) (readU32BEFn f 56) (readU32BEFn f 60)
  { h0 := s.h0 + r.h0, h1 := s.h1 + r.h1, h2 := s.h2 + r.h2, h3 := s.h3 + r.h3
    h4 := s.h4 + r.h4, h5 := s.h5 + r.h5, h6 := s.h6 + r.h6, h7 := s.h7 + r.h7 }

def compressFull256 (msg : ByteArray) : Nat → Nat → State256 → State256
  | 0, _, st => st
  | rem + 1, off, st =>
    compressFull256 msg rem (off + 64)
      (compressBlockFn256 st (fun j => byteAt msg (off + j)))

def tailByte256 (msg : ByteArray) (tailBase rem padLen bitLen j : Nat) : UInt8 :=
  if j < rem then byteAt msg (tailBase + j)
  else if j == rem then 0x80
  else if padLen - 8 ≤ j ∧ j < padLen then
    (UInt64.ofNat bitLen >>> UInt64.ofNat (8 * (padLen - 1 - j))).toUInt8
  else 0x00

def sha256WithState (st : State256) (prefixLen : Nat) (msg : ByteArray) : State256 :=
  let full := msg.size / 64
  let rem := msg.size % 64
  let tailBase := full * 64
  let padLen := if rem < 56 then 64 else 128
  let bitLen := (prefixLen + msg.size) * 8
  let st1 := compressFull256 msg full 0 st
  let st2 := compressBlockFn256 st1 (fun j => tailByte256 msg tailBase rem padLen bitLen j)
  if rem < 56 then st2
  else compressBlockFn256 st2 (fun j => tailByte256 msg tailBase rem padLen bitLen (64 + j))

def stateToDigest256 (s : State256) : Digest :=
  .sha256 s.h0 s.h1 s.h2 s.h3 s.h4 s.h5 s.h6 s.h7

def sha256 (msg : ByteArray) : Digest :=
  stateToDigest256 (sha256WithState init256 0 msg)

def init512 : State512 :=
  { h0 := 0x6a09e667f3bcc908, h1 := 0xbb67ae8584caa73b
    h2 := 0x3c6ef372fe94f82b, h3 := 0xa54ff53a5f1d36f1
    h4 := 0x510e527fade682d1, h5 := 0x9b05688c2b3e6c1f
    h6 := 0x1f83d9abfb41bd6b, h7 := 0x5be0cd19137e2179 }

def k512 : Nat → UInt64
  | 0 => 0x428a2f98d728ae22 | 1 => 0x7137449123ef65cd | 2 => 0xb5c0fbcfec4d3b2f
  | 3 => 0xe9b5dba58189dbbc | 4 => 0x3956c25bf348b538 | 5 => 0x59f111f1b605d019
  | 6 => 0x923f82a4af194f9b | 7 => 0xab1c5ed5da6d8118 | 8 => 0xd807aa98a3030242
  | 9 => 0x12835b0145706fbe | 10 => 0x243185be4ee4b28c | 11 => 0x550c7dc3d5ffb4e2
  | 12 => 0x72be5d74f27b896f | 13 => 0x80deb1fe3b1696b1 | 14 => 0x9bdc06a725c71235
  | 15 => 0xc19bf174cf692694 | 16 => 0xe49b69c19ef14ad2 | 17 => 0xefbe4786384f25e3
  | 18 => 0x0fc19dc68b8cd5b5 | 19 => 0x240ca1cc77ac9c65 | 20 => 0x2de92c6f592b0275
  | 21 => 0x4a7484aa6ea6e483 | 22 => 0x5cb0a9dcbd41fbd4 | 23 => 0x76f988da831153b5
  | 24 => 0x983e5152ee66dfab | 25 => 0xa831c66d2db43210 | 26 => 0xb00327c898fb213f
  | 27 => 0xbf597fc7beef0ee4 | 28 => 0xc6e00bf33da88fc2 | 29 => 0xd5a79147930aa725
  | 30 => 0x06ca6351e003826f | 31 => 0x142929670a0e6e70 | 32 => 0x27b70a8546d22ffc
  | 33 => 0x2e1b21385c26c926 | 34 => 0x4d2c6dfc5ac42aed | 35 => 0x53380d139d95b3df
  | 36 => 0x650a73548baf63de | 37 => 0x766a0abb3c77b2a8 | 38 => 0x81c2c92e47edaee6
  | 39 => 0x92722c851482353b | 40 => 0xa2bfe8a14cf10364 | 41 => 0xa81a664bbc423001
  | 42 => 0xc24b8b70d0f89791 | 43 => 0xc76c51a30654be30 | 44 => 0xd192e819d6ef5218
  | 45 => 0xd69906245565a910 | 46 => 0xf40e35855771202a | 47 => 0x106aa07032bbd1b8
  | 48 => 0x19a4c116b8d2d0c8 | 49 => 0x1e376c085141ab53 | 50 => 0x2748774cdf8eeb99
  | 51 => 0x34b0bcb5e19b48a8 | 52 => 0x391c0cb3c5c95a63 | 53 => 0x4ed8aa4ae3418acb
  | 54 => 0x5b9cca4f7763e373 | 55 => 0x682e6ff3d6b2b8a3 | 56 => 0x748f82ee5defb2fc
  | 57 => 0x78a5636f43172f60 | 58 => 0x84c87814a1f0ab72 | 59 => 0x8cc702081a6439ec
  | 60 => 0x90befffa23631e28 | 61 => 0xa4506cebde82bde9 | 62 => 0xbef9a3f7b2c67915
  | 63 => 0xc67178f2e372532b | 64 => 0xca273eceea26619c | 65 => 0xd186b8c721c0c207
  | 66 => 0xeada7dd6cde0eb1e | 67 => 0xf57d4f7fee6ed178 | 68 => 0x06f067aa72176fba
  | 69 => 0x0a637dc5a2c898a6 | 70 => 0x113f9804bef90dae | 71 => 0x1b710b35131c471b
  | 72 => 0x28db77f523047d84 | 73 => 0x32caab7b40c72493 | 74 => 0x3c9ebe0a15c9bebc
  | 75 => 0x431d67c49c100d4c | 76 => 0x4cc5d4becb3e42b6 | 77 => 0x597f299cfc657e2a
  | 78 => 0x5fcb6fab3ad6faec | 79 => 0x6c44198c4a475817
  | _ => 0

@[inline] private def rotr64 (x n : UInt64) : UInt64 :=
  (x >>> n) ||| (x <<< (64 - n))

@[inline] def ch64 (x y z : UInt64) : UInt64 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

@[inline] def maj64 (x y z : UInt64) : UInt64 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

@[inline] def bigS0_64 (x : UInt64) : UInt64 :=
  rotr64 x 28 ^^^ rotr64 x 34 ^^^ rotr64 x 39

@[inline] def bigS1_64 (x : UInt64) : UInt64 :=
  rotr64 x 14 ^^^ rotr64 x 18 ^^^ rotr64 x 41

@[inline] def smlS0_64 (x : UInt64) : UInt64 :=
  rotr64 x 1 ^^^ rotr64 x 8 ^^^ (x >>> 7)

@[inline] def smlS1_64 (x : UInt64) : UInt64 :=
  rotr64 x 19 ^^^ rotr64 x 61 ^^^ (x >>> 6)

def rounds512 : Nat → Nat →
    UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
    UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
    UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
    State512
  | 0, _, a, b, c, d, e, f, g, h,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    { h0 := a, h1 := b, h2 := c, h3 := d, h4 := e, h5 := f, h6 := g, h7 := h }
  | rem + 1, idx, a, b, c, d, e, f, g, h,
    w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15 =>
    let t1 := h + bigS1_64 e + ch64 e f g + k512 idx + w0
    let t2 := bigS0_64 a + maj64 a b c
    let wn := smlS1_64 w14 + w9 + smlS0_64 w1 + w0
    rounds512 rem (idx + 1)
      (t1 + t2) a b c (d + t1) e f g
      w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 wn

@[inline] def compressBlockFn512 (s : State512) (f : Nat → UInt8) : State512 :=
  let r := rounds512 80 0
    s.h0 s.h1 s.h2 s.h3 s.h4 s.h5 s.h6 s.h7
    (readU64BEFn f 0) (readU64BEFn f 8) (readU64BEFn f 16) (readU64BEFn f 24)
    (readU64BEFn f 32) (readU64BEFn f 40) (readU64BEFn f 48) (readU64BEFn f 56)
    (readU64BEFn f 64) (readU64BEFn f 72) (readU64BEFn f 80) (readU64BEFn f 88)
    (readU64BEFn f 96) (readU64BEFn f 104) (readU64BEFn f 112) (readU64BEFn f 120)
  { h0 := s.h0 + r.h0, h1 := s.h1 + r.h1, h2 := s.h2 + r.h2, h3 := s.h3 + r.h3
    h4 := s.h4 + r.h4, h5 := s.h5 + r.h5, h6 := s.h6 + r.h6, h7 := s.h7 + r.h7 }

def compressFull512 (msg : ByteArray) : Nat → Nat → State512 → State512
  | 0, _, st => st
  | rem + 1, off, st =>
    compressFull512 msg rem (off + 128)
      (compressBlockFn512 st (fun j => byteAt msg (off + j)))

def tailByte512 (msg : ByteArray) (tailBase rem padLen : Nat) (hi lo : UInt64) (j : Nat) : UInt8 :=
  if j < rem then byteAt msg (tailBase + j)
  else if j == rem then 0x80
  else if padLen - 16 ≤ j ∧ j < padLen - 8 then
    (hi >>> UInt64.ofNat (8 * (padLen - 9 - j))).toUInt8
  else if padLen - 8 ≤ j ∧ j < padLen then
    (lo >>> UInt64.ofNat (8 * (padLen - 1 - j))).toUInt8
  else 0x00

def sha512State (msg : ByteArray) : State512 :=
  let full := msg.size / 128
  let rem := msg.size % 128
  let tailBase := full * 128
  let padLen := if rem < 112 then 128 else 256
  let bitLen := msg.size * 8
  let hi := UInt64.ofNat (bitLen / 2 ^ 64)
  let lo := UInt64.ofNat bitLen
  let st1 := compressFull512 msg full 0 init512
  let st2 := compressBlockFn512 st1 (fun j => tailByte512 msg tailBase rem padLen hi lo j)
  if rem < 112 then st2
  else compressBlockFn512 st2 (fun j => tailByte512 msg tailBase rem padLen hi lo (128 + j))

private def stateToDigest512 (s : State512) : Digest :=
  .sha512 s.h0 s.h1 s.h2 s.h3 s.h4 s.h5 s.h6 s.h7

def sha512 (msg : ByteArray) : Digest :=
  stateToDigest512 (sha512State msg)

@[inline] def u32Byte (w shift : UInt32) : UInt8 :=
  (w >>> shift).toUInt8

@[inline] def u64Byte (w shift : UInt64) : UInt8 :=
  (w >>> shift).toUInt8

private def wordsToBytes32 (h0 h1 h2 h3 h4 h5 h6 h7 : UInt32) : ByteArray :=
  ByteArray.mk #[
    u32Byte h0 24, u32Byte h0 16, u32Byte h0 8, u32Byte h0 0,
    u32Byte h1 24, u32Byte h1 16, u32Byte h1 8, u32Byte h1 0,
    u32Byte h2 24, u32Byte h2 16, u32Byte h2 8, u32Byte h2 0,
    u32Byte h3 24, u32Byte h3 16, u32Byte h3 8, u32Byte h3 0,
    u32Byte h4 24, u32Byte h4 16, u32Byte h4 8, u32Byte h4 0,
    u32Byte h5 24, u32Byte h5 16, u32Byte h5 8, u32Byte h5 0,
    u32Byte h6 24, u32Byte h6 16, u32Byte h6 8, u32Byte h6 0,
    u32Byte h7 24, u32Byte h7 16, u32Byte h7 8, u32Byte h7 0]

private def wordsToBytes64 (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64) : ByteArray :=
  ByteArray.mk #[
    u64Byte h0 56, u64Byte h0 48, u64Byte h0 40, u64Byte h0 32,
    u64Byte h0 24, u64Byte h0 16, u64Byte h0 8, u64Byte h0 0,
    u64Byte h1 56, u64Byte h1 48, u64Byte h1 40, u64Byte h1 32,
    u64Byte h1 24, u64Byte h1 16, u64Byte h1 8, u64Byte h1 0,
    u64Byte h2 56, u64Byte h2 48, u64Byte h2 40, u64Byte h2 32,
    u64Byte h2 24, u64Byte h2 16, u64Byte h2 8, u64Byte h2 0,
    u64Byte h3 56, u64Byte h3 48, u64Byte h3 40, u64Byte h3 32,
    u64Byte h3 24, u64Byte h3 16, u64Byte h3 8, u64Byte h3 0,
    u64Byte h4 56, u64Byte h4 48, u64Byte h4 40, u64Byte h4 32,
    u64Byte h4 24, u64Byte h4 16, u64Byte h4 8, u64Byte h4 0,
    u64Byte h5 56, u64Byte h5 48, u64Byte h5 40, u64Byte h5 32,
    u64Byte h5 24, u64Byte h5 16, u64Byte h5 8, u64Byte h5 0,
    u64Byte h6 56, u64Byte h6 48, u64Byte h6 40, u64Byte h6 32,
    u64Byte h6 24, u64Byte h6 16, u64Byte h6 8, u64Byte h6 0,
    u64Byte h7 56, u64Byte h7 48, u64Byte h7 40, u64Byte h7 32,
    u64Byte h7 24, u64Byte h7 16, u64Byte h7 8, u64Byte h7 0]

def stateToBytes256 (s : State256) : ByteArray :=
  wordsToBytes32 s.h0 s.h1 s.h2 s.h3 s.h4 s.h5 s.h6 s.h7

def keyBlockByte (k0 : ByteArray) (pad : UInt8) (i : Nat) : UInt8 :=
  byteAt k0 i ^^^ pad

def hmacSha256 (key msg : ByteArray) : Digest :=
  let k0 := if key.size > 64 then stateToBytes256 (sha256WithState init256 0 key) else key
  let innerInit := compressBlockFn256 init256 (fun j => keyBlockByte k0 0x36 j)
  let innerState := sha256WithState innerInit 64 msg
  let outerInit := compressBlockFn256 init256 (fun j => keyBlockByte k0 0x5c j)
  stateToDigest256 (sha256WithState outerInit 64 (stateToBytes256 innerState))

def toBytes : Digest → ByteArray
  | .sha256 h0 h1 h2 h3 h4 h5 h6 h7 => wordsToBytes32 h0 h1 h2 h3 h4 h5 h6 h7
  | .sha512 h0 h1 h2 h3 h4 h5 h6 h7 => wordsToBytes64 h0 h1 h2 h3 h4 h5 h6 h7

def fromBytes (alg : HashAlg) (bs : ByteArray) : Option Digest :=
  match alg with
  | .sha256 =>
    if bs.size == 32 then
      some (.sha256
        (readU32BEFn (byteAt bs) 0) (readU32BEFn (byteAt bs) 4)
        (readU32BEFn (byteAt bs) 8) (readU32BEFn (byteAt bs) 12)
        (readU32BEFn (byteAt bs) 16) (readU32BEFn (byteAt bs) 20)
        (readU32BEFn (byteAt bs) 24) (readU32BEFn (byteAt bs) 28))
    else none
  | .sha512 =>
    if bs.size == 64 then
      some (.sha512
        (readU64BEFn (byteAt bs) 0) (readU64BEFn (byteAt bs) 8)
        (readU64BEFn (byteAt bs) 16) (readU64BEFn (byteAt bs) 24)
        (readU64BEFn (byteAt bs) 32) (readU64BEFn (byteAt bs) 40)
        (readU64BEFn (byteAt bs) 48) (readU64BEFn (byteAt bs) 56))
    else none

def hexDigit (n : UInt8) : Char :=
  match n &&& 0x0f with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

def u32HexChars (w : UInt32) (rest : List Char) : List Char :=
  hexDigit (w >>> 28).toUInt8 :: hexDigit (w >>> 24).toUInt8 ::
  hexDigit (w >>> 20).toUInt8 :: hexDigit (w >>> 16).toUInt8 ::
  hexDigit (w >>> 12).toUInt8 :: hexDigit (w >>> 8).toUInt8 ::
  hexDigit (w >>> 4).toUInt8 :: hexDigit w.toUInt8 :: rest

def u64HexChars (w : UInt64) (rest : List Char) : List Char :=
  u32HexChars (w >>> 32).toUInt32 (u32HexChars w.toUInt32 rest)

def toHex : Digest → String
  | .sha256 h0 h1 h2 h3 h4 h5 h6 h7 =>
    String.ofList
      (u32HexChars h0 (u32HexChars h1 (u32HexChars h2 (u32HexChars h3
        (u32HexChars h4 (u32HexChars h5 (u32HexChars h6 (u32HexChars h7 []))))))))
  | .sha512 h0 h1 h2 h3 h4 h5 h6 h7 =>
    String.ofList
      (u64HexChars h0 (u64HexChars h1 (u64HexChars h2 (u64HexChars h3
        (u64HexChars h4 (u64HexChars h5 (u64HexChars h6 (u64HexChars h7 []))))))))

def parseHexByte (b : UInt8) : Option UInt8 :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b - 0x30)
  else if 0x61 ≤ b && b ≤ 0x66 then some (b - 0x57)
  else if 0x41 ≤ b && b ≤ 0x46 then some (b - 0x37)
  else none

def readHexU32 (bs : ByteArray) (off : Nat) : Option UInt32 := do
  let n0 ← parseHexByte (byteAt bs off)
  let n1 ← parseHexByte (byteAt bs (off + 1))
  let n2 ← parseHexByte (byteAt bs (off + 2))
  let n3 ← parseHexByte (byteAt bs (off + 3))
  let n4 ← parseHexByte (byteAt bs (off + 4))
  let n5 ← parseHexByte (byteAt bs (off + 5))
  let n6 ← parseHexByte (byteAt bs (off + 6))
  let n7 ← parseHexByte (byteAt bs (off + 7))
  pure (
    (n0.toUInt32 <<< 28) ||| (n1.toUInt32 <<< 24) |||
    (n2.toUInt32 <<< 20) ||| (n3.toUInt32 <<< 16) |||
    (n4.toUInt32 <<< 12) ||| (n5.toUInt32 <<< 8) |||
    (n6.toUInt32 <<< 4) ||| n7.toUInt32)

def readHexU64 (bs : ByteArray) (off : Nat) : Option UInt64 := do
  let hi ← readHexU32 bs off
  let lo ← readHexU32 bs (off + 8)
  pure ((hi.toUInt64 <<< 32) ||| lo.toUInt64)

def fromHex (alg : HashAlg) (s : String) : Option Digest :=
  if s.utf8ByteSize != alg.hexLength then none
  else
    let bs := s.toByteArray
    match alg with
    | .sha256 => do
      let h0 ← readHexU32 bs 0
      let h1 ← readHexU32 bs 8
      let h2 ← readHexU32 bs 16
      let h3 ← readHexU32 bs 24
      let h4 ← readHexU32 bs 32
      let h5 ← readHexU32 bs 40
      let h6 ← readHexU32 bs 48
      let h7 ← readHexU32 bs 56
      pure (.sha256 h0 h1 h2 h3 h4 h5 h6 h7)
    | .sha512 => do
      let h0 ← readHexU64 bs 0
      let h1 ← readHexU64 bs 16
      let h2 ← readHexU64 bs 32
      let h3 ← readHexU64 bs 48
      let h4 ← readHexU64 bs 64
      let h5 ← readHexU64 bs 80
      let h6 ← readHexU64 bs 96
      let h7 ← readHexU64 bs 112
      pure (.sha512 h0 h1 h2 h3 h4 h5 h6 h7)

end LeanSwe.Pure.CryptoHash.Impl
