namespace LeanSwe.Io.TempDir.Impl

def pathLimit : Nat := 4096
def segLimit : Nat := 255
def nonceBytes : Nat := 16
def nonceHexLen : Nat := 32
def maxPrefixLen : Nat := 223
def maxCreateAttempts : Nat := 16
def tmpDirKey : ByteArray := "TMPDIR".toUTF8
def defaultTmpDir : ByteArray := "/tmp".toUTF8

private def slashByte : UInt8 := 0x2f
private def dotByte : UInt8 := 0x2e
private def rootPath : ByteArray := ⟨#[slashByte]⟩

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

def validateMutAbsPath (p : ByteArray) : Bool :=
  p.size > 1 && validateAbsPath p

def validateDirPrefix (dirPrefix : ByteArray) : Bool :=
  dirPrefix.size <= maxPrefixLen && !dirPrefix.data.contains 0 && !dirPrefix.data.contains slashByte

def joinedPathOk (root dirPrefix : ByteArray) : Bool :=
  let baseLen := if root == rootPath then 0 else root.size
  baseLen + 1 + dirPrefix.size + nonceHexLen < pathLimit

def resolveRoot (root? tmpDir? : Option ByteArray) : ByteArray :=
  match root? with
  | some r => r
  | none =>
    match tmpDir? with
    | some v => if v.isEmpty then defaultTmpDir else v
    | none => defaultTmpDir

def joinPath (dir name : ByteArray) : ByteArray :=
  if dir == rootPath then dir ++ name else dir.push slashByte ++ name

def maxTreeDepth (pathSize : Nat) : Nat :=
  (pathLimit - 1 - pathSize) / 2 + 1

private def hexDigit (n : UInt8) : UInt8 :=
  if n < 10 then 0x30 + n else 0x61 + (n - 10)

def encodeHex (bytes : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (bytes.size * 2)
  for b in bytes.data do
    out := out.push (hexDigit (b >>> 4))
    out := out.push (hexDigit (b &&& 0x0f))
  return out

end LeanSwe.Io.TempDir.Impl
