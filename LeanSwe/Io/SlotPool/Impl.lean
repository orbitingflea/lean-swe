import LeanSwe.Io.SlotPool.Types

namespace LeanSwe.Io.SlotPool.Impl

def pathLimit : Nat := 4096
def segLimit : Nat := 255

private def slashByte : UInt8 := 0x2f
private def dotByte : UInt8 := 0x2e

private def segOk (segLen dotCount : Nat) : Bool :=
  segLen > 0 && segLen <= segLimit && !(dotCount == segLen && (segLen == 1 || segLen == 2))

private def validateSegs (p : ByteArray) (i segLen dotCount : Nat) : Bool :=
  if h : i < p.size then
    let b := p.data[i]
    if b == 0 then
      false
    else if b == slashByte then
      if segOk segLen dotCount then validateSegs p (i + 1) 0 0 else false
    else
      let nextDots := if b == dotByte && dotCount == segLen then dotCount + 1 else dotCount
      validateSegs p (i + 1) (segLen + 1) nextDots
  else
    segOk segLen dotCount
termination_by p.size - i

def validateAbsPath (p : ByteArray) : Bool :=
  let d := p.data
  if h0 : 0 < d.size then
    if d.size >= pathLimit then
      false
    else if d[0] != slashByte then
      false
    else if d.size == 1 then
      true
    else if d[d.size - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) == slashByte then
      false
    else
      validateSegs p 1 0 0
  else
    false

def validPoolConfig (cfg : PoolConfig) : Bool :=
  validateAbsPath cfg.poolDir &&
    cfg.totalSlots >= 1 &&
    cfg.totalSlots < UInt64.size &&
    cfg.pollIntervalMs >= 1

def policyTag : WaitPolicy → UInt8
  | .noWait => 0
  | .waitUpTo _ => 1
  | .waitForever => 2

def toU64 (n : Nat) : UInt64 :=
  UInt64.ofNat (min n (UInt64.size - 1))

def policyTimeoutU64 : WaitPolicy → UInt64
  | .waitUpTo ms => toU64 ms
  | _ => 0

end LeanSwe.Io.SlotPool.Impl
