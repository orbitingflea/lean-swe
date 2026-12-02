namespace Fuzz.Common

/-- Deterministic SplitMix64 pseudorandom generator state. -/
structure Rng where
  state : UInt64
  deriving Repr, DecidableEq, Inhabited

def Rng.seed (s : UInt64) : Rng := { state := s }

/-- Advance SplitMix64 and return the mixed 64-bit value. -/
def Rng.nextU64 (r : Rng) : UInt64 × Rng :=
  let s := r.state + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), { state := s })

private def drawWords (r : Rng) : Nat → Nat → Nat × Rng
  | 0, acc => (acc, r)
  | k + 1, acc =>
    let (v, r') := r.nextU64
    drawWords r' k (acc * UInt64.size + v.toNat)
private partial def sampleUniform (r : Rng) (words threshold bound : Nat) : Nat × Rng :=
  let (x, r') := drawWords r words 0
  if x >= threshold then (x % bound, r') else sampleUniform r' words threshold bound

/-- Return a uniform natural number in `[0, bound)`, or `0` when `bound <= 1`. -/
def Rng.nextNat (r : Rng) (bound : Nat) : Nat × Rng :=
  if bound <= 1 then (0, r)
  else
    let words := (bound - 1).log2 / 64 + 1
    sampleUniform r words ((1 <<< (64 * words)) % bound) bound

/-- Return a uniform natural number in inclusive `[lo, hi]`, or `lo` when `hi <= lo`. -/
def Rng.nextRange (r : Rng) (lo hi : Nat) : Nat × Rng :=
  if hi <= lo then (lo, r)
  else
    let (off, r') := r.nextNat (hi - lo + 1)
    (lo + off, r')

/-- Return a uniform boolean from the top output bit. -/
def Rng.nextBool (r : Rng) : Bool × Rng :=
  let (v, r') := r.nextU64
  ((v >>> 63) == 1, r')

/-- Return `len` pseudorandom bytes extracted little-endian from 64-bit words. -/
def Rng.nextBytes (r : Rng) (len : Nat) : ByteArray × Rng := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  let mut cur := r
  while out.size < len do
    let (v, next) := cur.nextU64
    cur := next
    for i in [:min (len - out.size) 8] do
      out := out.push (v >>> (i * 8).toUInt64).toUInt8
  return (out, cur)

/-- Pick a uniform element of `xs`, or `fallback` when `xs` is empty. -/
def Rng.choose {α : Type} (r : Rng) (xs : Array α) (fallback : α) : α × Rng :=
  if xs.isEmpty then (fallback, r)
  else
    let (idx, r') := r.nextNat xs.size
    (xs.getD idx fallback, r')

end Fuzz.Common
