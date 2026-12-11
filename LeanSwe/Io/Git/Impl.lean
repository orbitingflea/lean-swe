import LeanSwe.Io.Git.Types
import LeanSwe.Io.Process.Types

namespace LeanSwe.Io.Git.Impl

open LeanSwe.Io.Git
open LeanSwe.Io.Process

private def stderrPipeSlack : Nat := 4096

private def gitProgram : ByteArray := "/usr/bin/git".toUTF8

private def rootCwd : ByteArray := "/".toUTF8

private def gitPrefix : ByteArray := "GIT_".toUTF8

private def lcPrefix : ByteArray := "LC_".toUTF8

private def langKey : ByteArray := "LANG".toUTF8

private def baseGitEnv : Array (ByteArray × ByteArray) :=
  #[
    ("LC_ALL".toUTF8, "C".toUTF8),
    ("GIT_TERMINAL_PROMPT".toUTF8, "0".toUTF8),
    ("GIT_CONFIG_NOSYSTEM".toUTF8, "1".toUTF8),
    ("GIT_CONFIG_GLOBAL".toUTF8, "/dev/null".toUTF8),
    ("GIT_ATTR_NOSYSTEM".toUTF8, "1".toUTF8),
    ("GIT_NO_LAZY_FETCH".toUTF8, "1".toUTF8),
    ("GIT_PAGER".toUTF8, "cat".toUTF8),
    ("GIT_LITERAL_PATHSPECS".toUTF8, "1".toUTF8),
    ("GIT_CONFIG_COUNT".toUTF8, "7".toUTF8),
    ("GIT_CONFIG_KEY_0".toUTF8, "safe.bareRepository".toUTF8),
    ("GIT_CONFIG_VALUE_0".toUTF8, "all".toUTF8),
    ("GIT_CONFIG_KEY_1".toUTF8, "core.quotePath".toUTF8),
    ("GIT_CONFIG_VALUE_1".toUTF8, "false".toUTF8),
    ("GIT_CONFIG_KEY_2".toUTF8, "core.hooksPath".toUTF8),
    ("GIT_CONFIG_VALUE_2".toUTF8, "/dev/null".toUTF8),
    ("GIT_CONFIG_KEY_3".toUTF8, "core.excludesFile".toUTF8),
    ("GIT_CONFIG_VALUE_3".toUTF8, "/dev/null".toUTF8),
    ("GIT_CONFIG_KEY_4".toUTF8, "core.attributesFile".toUTF8),
    ("GIT_CONFIG_VALUE_4".toUTF8, "/dev/null".toUTF8),
    ("GIT_CONFIG_KEY_5".toUTF8, "core.fsmonitor".toUTF8),
    ("GIT_CONFIG_VALUE_5".toUTF8, "false".toUTF8),
    ("GIT_CONFIG_KEY_6".toUTF8, "commit.gpgsign".toUTF8),
    ("GIT_CONFIG_VALUE_6".toUTF8, "false".toUTF8)
  ]

private def startsWithBytes (bs pfx : ByteArray) : Bool :=
  if pfx.size > bs.size then
    false
  else
    let rec go : Nat → Bool
      | 0 => true
      | rem + 1 =>
        if h1 : rem < bs.size then
          if h2 : rem < pfx.size then
            bs[rem] == pfx[rem] && go rem
          else
            false
        else
          false
    go pfx.size

private def endsWithBytesAt (bs sfx : ByteArray) (start stop : Nat) : Bool :=
  if stop < start || stop - start < sfx.size then
    false
  else
    let base := stop - sfx.size
    let rec go : Nat → Bool
      | 0 => true
      | rem + 1 =>
        let idx := base + rem
        if h1 : idx < bs.size then
          if h2 : rem < sfx.size then
            bs[idx] == sfx[rem] && go rem
          else
            false
        else
          false
    go sfx.size

private def allBytes (bs : ByteArray) (p : UInt8 → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | rem + 1 => if h : rem < bs.size then p bs[rem] && go rem else false
  go bs.size

private def anyByte (bs : ByteArray) (p : UInt8 → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | rem + 1 => if h : rem < bs.size then p bs[rem] || go rem else false
  go bs.size

private def containsByte (bs : ByteArray) (target : UInt8) : Bool :=
  anyByte bs (· == target)

private def isDotOrDotDot (bs : ByteArray) (start stop : Nat) : Bool :=
  let len := stop - start
  if len == 1 then
    bs[start]? == some 0x2E
  else if len == 2 then
    bs[start]? == some 0x2E && bs[start + 1]? == some 0x2E
  else
    false

private def validSegments (bs : ByteArray) (initStart : Nat) (maxSeg? : Option Nat) : Bool :=
  let checkSeg (start stop : Nat) : Bool :=
    let len := stop - start
    len > 0 && maxSeg?.all (len ≤ ·) && !isDotOrDotDot bs start stop
  let rec go : Nat → Nat → Nat → Bool
    | 0, _, segStart => checkSeg segStart bs.size
    | rem + 1, idx, segStart =>
      if h : idx < bs.size then
        let b := bs[idx]
        if b == 0 then
          false
        else if b == 0x2F then
          checkSeg segStart idx && go rem (idx + 1) (idx + 1)
        else
          go rem (idx + 1) segStart
      else
        checkSeg segStart bs.size
  go (bs.size - initStart) initStart initStart

def validAbsPath (p : ByteArray) : Bool :=
  if h : 1 ≤ p.size then
    p.size < 4096 && p[0] == 0x2F && (p.size == 1 || validSegments p 1 (some 255))
  else
    false

def validRelPath (p : ByteArray) : Bool :=
  !p.isEmpty && validSegments p 0 none

private def isLowerHex (b : UInt8) : Bool :=
  (0x30 ≤ b && b ≤ 0x39) || (0x61 ≤ b && b ≤ 0x66)

def validCommitId (c : CommitId) : Bool :=
  let bs := c.hex.toUTF8
  (bs.size == 40 || bs.size == 64) && allBytes bs isLowerHex

private def isForbiddenRefByte (b : UInt8) : Bool :=
  b ≤ 0x20 || b == 0x7F || b == 0x7E || b == 0x5E || b == 0x3A ||
    b == 0x3F || b == 0x2A || b == 0x5B || b == 0x5C

private def lockSuffix : ByteArray := ".lock".toUTF8

def validRefName (r : RefName) : Bool :=
  let bs := r.raw.toUTF8
  if h : 0 < bs.size then
    if bs[0] == 0x2D || bs[0] == 0x2F || bs[bs.size - 1]? == some 0x2F ||
        bs[bs.size - 1]? == some 0x2E || r.raw == "HEAD" || r.raw == "@" then
      false
    else
      let checkComp (start stop : Nat) : Bool :=
        stop > start && bs[start]? != some 0x2E && !endsWithBytesAt bs lockSuffix start stop
      let rec go : Nat → Nat → Nat → UInt8 → Bool
        | 0, _, compStart, _ => checkComp compStart bs.size
        | rem + 1, idx, compStart, prev =>
          if h2 : idx < bs.size then
            let b := bs[idx]
            if isForbiddenRefByte b then
              false
            else if idx > 0 && ((prev == 0x2E && b == 0x2E) || (prev == 0x40 && b == 0x7B) ||
                (prev == 0x2F && b == 0x2F)) then
              false
            else if b == 0x2F then
              checkComp compStart idx && go rem (idx + 1) (idx + 1) b
            else
              go rem (idx + 1) compStart b
          else
            checkComp compStart bs.size
      go bs.size 0 0 0
  else
    false

def validRev (rev : String) : Bool :=
  let bs := rev.toUTF8
  if h : 0 < bs.size then
    if bs[0] == 0x2D || bs[0] == 0x5E then
      false
    else
      let rec go : Nat → Nat → UInt8 → Bool
        | 0, _, _ => true
        | rem + 1, idx, prev =>
          if h2 : idx < bs.size then
            let b := bs[idx]
            if b < 0x21 || b > 0x7E || b == 0x3A || (idx > 0 && prev == 0x2E && b == 0x2E) then
              false
            else
              go rem (idx + 1) b
          else
            true
      go bs.size 0 0
  else
    false

private def isIdentCrudByte (b : UInt8) : Bool :=
  b ≤ 0x20 || b == 0x22 || b == 0x27 || b == 0x2C || b == 0x3A ||
    b == 0x3B || b == 0x3C || b == 0x3E || b == 0x5C

private def isForbiddenIdentChar (c : Char) : Bool :=
  let n := c.val
  n == 0 || n == 0x0A || n == 0x3C || n == 0x3E ||
    (0xFDD0 ≤ n && n ≤ 0xFDEF) || (n &&& 0xFFFE) == 0xFFFE

private def validIdent (s : String) : Bool :=
  let bs := s.toUTF8
  if h : 0 < bs.size then
    !isIdentCrudByte bs[0] && !isIdentCrudByte bs[bs.size - 1] &&
      s.all (!isForbiddenIdentChar ·)
  else
    false

def validCommitOptions (c : CommitOptions) : Bool :=
  let msg := c.message.toUTF8
  !msg.isEmpty && !containsByte msg 0 &&
    validIdent c.authorName && validIdent c.authorEmail &&
    c.committerName?.all validIdent && c.committerEmail?.all validIdent

def validSwitchTarget : SwitchTarget → Bool
  | .branch name => validRefName name
  | .create name startPoint? _ => validRefName name && startPoint?.all validRev
  | .detach rev => validRev rev

def validWorktreeAddOptions (o : WorktreeAddOptions) : Bool :=
  validAbsPath o.path &&
    !(o.detach && o.newBranch?.isSome) &&
    (o.target?.isSome || o.newBranch?.isSome || o.detach) &&
    o.target?.all validRev &&
    o.newBranch?.all validRefName

def validGitOptions (opts : GitOptions) : Bool :=
  opts.maxOutputBytes != some 0

def buildGitEnv (inherited extra : Array (ByteArray × ByteArray)) :
    Array (ByteArray × ByteArray) :=
  let kept := inherited.filter fun (k, _) =>
    !startsWithBytes k gitPrefix && !startsWithBytes k lcPrefix && k != langKey
  kept ++ baseGitEnv ++ extra

def commitEnv (c : CommitOptions) : Array (ByteArray × ByteArray) :=
  #[
    ("GIT_AUTHOR_NAME".toUTF8, c.authorName.toUTF8),
    ("GIT_AUTHOR_EMAIL".toUTF8, c.authorEmail.toUTF8),
    ("GIT_COMMITTER_NAME".toUTF8, (c.committerName?.getD c.authorName).toUTF8),
    ("GIT_COMMITTER_EMAIL".toUTF8, (c.committerEmail?.getD c.authorEmail).toUTF8)
  ]

private def clampUInt64 (n : Nat) : UInt64 :=
  UInt64.ofNat (min n (UInt64.size - 1))

def clampTimeoutMs (ms : Nat) : UInt64 :=
  clampUInt64 ms

private def pipeCap : Option Nat → Option UInt64
  | none => none
  | some cap => some (clampUInt64 (cap + stderrPipeSlack))

def mkGitSpec (args : Array ByteArray) (env : Array (ByteArray × ByteArray))
    (stdin : ByteArray) (maxOutputBytes timeoutMs : Option Nat) : RunSpec :=
  {
    program := gitProgram
    args
    cwd := some rootCwd
    env := some env
    stdin
    maxOutputBytes := pipeCap maxOutputBytes
    timeoutMs := timeoutMs.map clampTimeoutMs
  }

/-- Prepend `-C <repoPath>` so missing directories report through Git rather than colliding with executable lookup. -/
def repoArgs (repoPath : ByteArray) (subArgs : Array ByteArray) : Array ByteArray :=
  #["-C".toUTF8, repoPath] ++ subArgs

def initArgs (path : ByteArray) (bare : Bool) (initialBranch? : Option RefName) :
    Array ByteArray :=
  let a0 := #["init".toUTF8]
  let a1 := if bare then a0.push "--bare".toUTF8 else a0
  let a2 := match initialBranch? with
    | some br => a1.push "-b".toUTF8 |>.push br.raw.toUTF8
    | none => a1
  a2.push "--".toUTF8 |>.push path

def diffArgs (revA : String) (revB? : Option String) (paths : Array ByteArray) :
    Array ByteArray :=
  let a0 := (#["diff", "--name-status", "-z", "--no-renames", "--no-ext-diff", "--no-textconv",
    "--no-relative", revA]).map String.toUTF8
  let a1 := match revB? with
    | some revB => a0.push revB.toUTF8
    | none => a0
  (a1.push "--".toUTF8) ++ paths

def addArgs (paths : Array ByteArray) (all : Bool) : Array ByteArray :=
  let a0 := #["add".toUTF8]
  let a1 := if all then a0.push "-A".toUTF8 else a0
  if paths.isEmpty then a1 else (a1.push "--".toUTF8) ++ paths

def commitArgs (allowEmpty : Bool) : Array ByteArray :=
  let a0 := (#["commit", "-q", "-F", "-", "--cleanup=verbatim"]).map String.toUTF8
  if allowEmpty then a0.push "--allow-empty".toUTF8 else a0

def createBranchArgs (branch : RefName) (startPoint? : Option String) (force : Bool) :
    Array ByteArray :=
  let a0 := #["branch".toUTF8]
  let a1 := if force then a0.push "-f".toUTF8 else a0
  let a2 := a1.push "--".toUTF8 |>.push branch.raw.toUTF8
  match startPoint? with
  | some sp => a2.push sp.toUTF8
  | none => a2

def deleteBranchArgs (branch : RefName) (force : Bool) : Array ByteArray :=
  (#["branch", if force then "-D" else "-d", "--", branch.raw]).map String.toUTF8

def switchArgs (target : SwitchTarget) (force : Bool) : Array ByteArray :=
  let a0 := (#["switch", "--no-guess"]).map String.toUTF8
  let a1 := if force then a0.push "--force".toUTF8 else a0
  match target with
  | .branch name => a1.push "--".toUTF8 |>.push name.raw.toUTF8
  | .create name startPoint? reset =>
    let a2 := a1.push (if reset then "-C" else "-c").toUTF8 |>.push name.raw.toUTF8
    match startPoint? with
    | some sp => a2.push "--".toUTF8 |>.push sp.toUTF8
    | none => a2
  | .detach rev => a1.push "--detach".toUTF8 |>.push "--".toUTF8 |>.push rev.toUTF8

def resetArgs (mode : ResetMode) (cid : CommitId) : Array ByteArray :=
  let flag := match mode with
    | .soft => "--soft"
    | .mixed => "--mixed"
    | .hard => "--hard"
  (#["reset", flag, cid.hex, "--"]).map String.toUTF8

def worktreeAddArgs (wtOpts : WorktreeAddOptions) : Array ByteArray :=
  let a0 := (#["worktree", "add", "--no-guess-remote"]).map String.toUTF8
  let a1 := if wtOpts.force then a0.push "--force".toUTF8 else a0
  let a2 := if wtOpts.detach then a1.push "--detach".toUTF8 else a1
  let a3 := match wtOpts.newBranch? with
    | some br => a2.push "-b".toUTF8 |>.push br.raw.toUTF8
    | none => a2
  let a4 := a3.push "--".toUTF8 |>.push wtOpts.path
  match wtOpts.target? with
  | some target => a4.push target.toUTF8
  | none => a4

def worktreeRemoveArgs (wtPath : ByteArray) (force : Bool) : Array ByteArray :=
  let a0 := (#["worktree", "remove"]).map String.toUTF8
  let a1 := if force then a0.push "--force".toUTF8 else a0
  a1.push "--".toUTF8 |>.push wtPath

def stripTrailingLf (bs : ByteArray) : ByteArray :=
  if bs.size > 0 && bs[bs.size - 1]? == some 0x0A then
    bs.extract 0 (bs.size - 1)
  else
    bs

def parseAbsPathLine (bs : ByteArray) : Option ByteArray :=
  let trimmed := stripTrailingLf bs
  let normalized :=
    if trimmed.size > 1 && trimmed[trimmed.size - 1]? == some 0x2F then
      trimmed.extract 0 (trimmed.size - 1)
    else
      trimmed
  if validAbsPath normalized then some normalized else none

private def parseCommitIdBytes (bs : ByteArray) : Option CommitId := do
  let s ← String.fromUTF8? bs
  let cid : CommitId := { hex := s }
  if validCommitId cid then some cid else none

def parseCommitIdLine (bs : ByteArray) : Option CommitId :=
  parseCommitIdBytes (stripTrailingLf bs)

private def headsPrefix : ByteArray := "refs/heads/".toUTF8

private def dropPrefixBytes (bs pfx : ByteArray) : Option ByteArray :=
  if startsWithBytes bs pfx then
    some (bs.extract pfx.size bs.size)
  else
    none

private def parseHeadsRefBytes (bs : ByteArray) : Option RefName := do
  let restBytes ← dropPrefixBytes bs headsPrefix
  let rest ← String.fromUTF8? restBytes
  let ref : RefName := { raw := rest }
  if validRefName ref then some ref else none

def parseHeadsRefLine (bs : ByteArray) : Option RefName :=
  parseHeadsRefBytes (stripTrailingLf bs)

private def splitNulTerminated (bs : ByteArray) : Option (Array ByteArray) :=
  if bs.isEmpty then
    some #[]
  else if bs[bs.size - 1]? != some 0 then
    none
  else
    let rec go : Nat → Nat → Nat → Array ByteArray → Array ByteArray
      | 0, _, _, acc => acc
      | rem + 1, idx, start, acc =>
        if h : idx < bs.size then
          if bs[idx] == 0 then
            go rem (idx + 1) (idx + 1) (acc.push (bs.extract start idx))
          else
            go rem (idx + 1) start acc
        else
          acc
    some (go bs.size 0 0 #[])

private def parseStatusByte : UInt8 → Option (Option StatusKind)
  | 0x20 => some none
  | 0x4D => some (some .modified)
  | 0x41 => some (some .added)
  | 0x44 => some (some .deleted)
  | 0x54 => some (some .typeChanged)
  | _ => none

private def isUnmergedPair (x y : UInt8) : Bool :=
  (x == 0x44 && y == 0x44) || (x == 0x41 && y == 0x55) || (x == 0x55 && y == 0x44) ||
    (x == 0x55 && y == 0x41) || (x == 0x44 && y == 0x55) || (x == 0x41 && y == 0x41) ||
    (x == 0x55 && y == 0x55)

private def parseStatusPair (x y : UInt8) : Option (Option StatusKind × Option StatusKind) :=
  if x == 0x3F && y == 0x3F then
    some (none, some .untracked)
  else if isUnmergedPair x y then
    some (some .unmerged, some .unmerged)
  else do
    let ix ← parseStatusByte x
    let wt ← parseStatusByte y
    if ix.isNone && wt.isNone then none else some (ix, wt)

def parsePorcelainStatusZ (bs : ByteArray) : Option (Array StatusEntry) := do
  let fields ← splitNulTerminated bs
  fields.mapM fun rec => do
    if h : 4 ≤ rec.size then
      let sep : UInt8 := rec[2]
      if sep != 0x20 then
        none
      else
        let (indexStatus, worktreeStatus) ← parseStatusPair rec[0] rec[1]
        some { indexStatus, worktreeStatus, path := rec.extract 3 rec.size }
    else
      none

private def parseDiffCode (tok : ByteArray) : Option DiffKind :=
  if h : tok.size = 1 then
    match tok[0] with
    | 0x41 => some .added
    | 0x4D => some .modified
    | 0x44 => some .deleted
    | 0x54 => some .typeChanged
    | 0x55 => some .unmerged
    | _ => none
  else
    none

def parseDiffNameStatusZ (bs : ByteArray) : Option (Array DiffEntry) := do
  let fields ← splitNulTerminated bs
  if fields.size % 2 != 0 then
    none
  else
    let pairs := fields.size / 2
    let rec go : Nat → Nat → Array DiffEntry → Option (Array DiffEntry)
      | 0, _, acc => some acc
      | rem + 1, idx, acc => do
        let codeTok ← fields[idx]?
        let path ← fields[idx + 1]?
        if path.isEmpty then none
        let kind ← parseDiffCode codeTok
        go rem (idx + 2) (acc.push { kind, path })
    go pairs 0 (Array.emptyWithCapacity pairs)

private def isZeroOid (bs : ByteArray) : Bool :=
  (bs.size == 40 || bs.size == 64) && allBytes bs (· == 0x30)

private def isLowerAsciiPrefix (bs : ByteArray) : Bool :=
  match bs[0]? with
  | some b => 0x61 ≤ b && b ≤ 0x7A
  | none => false

private def applyWorktreeField (cur? : Option WorktreeInfo) (acc : Array WorktreeInfo)
    (field : ByteArray) : Option (Option WorktreeInfo × Array WorktreeInfo) :=
  if field.isEmpty then
    cur?.map fun wt => (none, acc.push wt)
  else if let some path := dropPrefixBytes field "worktree ".toUTF8 then
    if cur?.isSome || !validAbsPath path then
      none
    else
      some (some {
        path
        head? := none
        branch? := none
        isBare := false
        isDetached := false
        isLocked := false
        lockReason := none
        isPrunable := false
        pruneReason := none
      }, acc)
  else do
    let wt ← cur?
    if let some oidBytes := dropPrefixBytes field "HEAD ".toUTF8 then
      if isZeroOid oidBytes then
        some (some { wt with head? := none }, acc)
      else
        let cid ← parseCommitIdBytes oidBytes
        some (some { wt with head? := some cid }, acc)
    else if let some refBytes := dropPrefixBytes field "branch ".toUTF8 then
      let ref ← parseHeadsRefBytes refBytes
      some (some { wt with branch? := some ref }, acc)
    else if field == "bare".toUTF8 then
      some (some { wt with isBare := true }, acc)
    else if field == "detached".toUTF8 then
      some (some { wt with isDetached := true }, acc)
    else if field == "locked".toUTF8 then
      some (some { wt with isLocked := true, lockReason := none }, acc)
    else if let some reason := dropPrefixBytes field "locked ".toUTF8 then
      some (some { wt with isLocked := true, lockReason := some reason }, acc)
    else if field == "prunable".toUTF8 then
      some (some { wt with isPrunable := true, pruneReason := none }, acc)
    else if let some reason := dropPrefixBytes field "prunable ".toUTF8 then
      some (some { wt with isPrunable := true, pruneReason := some reason }, acc)
    else if isLowerAsciiPrefix field then
      some (some wt, acc)
    else
      none

def parseWorktreeListPorcelainZ (bs : ByteArray) : Option (Array WorktreeInfo) := do
  let fields ← splitNulTerminated bs
  let (cur?, out) ← fields.foldlM (init := (none, #[])) fun (cur?, acc) field =>
    applyWorktreeField cur? acc field
  if cur?.isNone then some out else none

private def toAsciiLower (b : UInt8) : UInt8 :=
  if 0x41 ≤ b && b ≤ 0x5A then b + 0x20 else b

private def matchesAtAsciiLower (haystack needle : ByteArray) (start : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | rem + 1 =>
      let idx := start + rem
      if h1 : idx < haystack.size then
        if h2 : rem < needle.size then
          toAsciiLower haystack[idx] == needle[rem] && go rem
        else
          false
      else
        false
  go needle.size

private def findFirstAsciiLower? (haystack needle : ByteArray) : Option Nat :=
  if needle.isEmpty then
    some 0
  else if needle.size > haystack.size then
    none
  else
    let rec go : Nat → Nat → Option Nat
      | 0, _ => none
      | rem + 1, idx =>
        if matchesAtAsciiLower haystack needle idx then some idx else go rem (idx + 1)
    go (haystack.size - needle.size + 1) 0

private def containsAsciiLower (haystack needle : ByteArray) : Bool :=
  (findFirstAsciiLower? haystack needle).isSome

private def findLastAsciiLowerFrom? (haystack needle : ByteArray) (minStart : Nat) : Option Nat :=
  if needle.isEmpty then
    some haystack.size
  else if minStart + needle.size > haystack.size then
    none
  else
    let rec go : Nat → Option Nat
      | 0 => if matchesAtAsciiLower haystack needle minStart then some minStart else none
      | rem + 1 =>
        let idx := minStart + rem + 1
        if matchesAtAsciiLower haystack needle idx then some idx else go rem
    go (haystack.size - needle.size - minStart)

private def startsWithAsciiLowerAt (haystack needle : ByteArray) (start : Nat) : Bool :=
  start + needle.size ≤ haystack.size && matchesAtAsciiLower haystack needle start

private def startsWithAsciiLower (haystack needle : ByteArray) : Bool :=
  startsWithAsciiLowerAt haystack needle 0

private def endsWithAsciiLower (haystack needle : ByteArray) : Bool :=
  needle.size ≤ haystack.size && matchesAtAsciiLower haystack needle (haystack.size - needle.size)

private def equalsAsciiLower (a b : ByteArray) : Bool :=
  a.size == b.size && startsWithAsciiLower a b

private def lineEnd (bs : ByteArray) (start : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, idx => idx
    | rem + 1, idx =>
      if h : idx < bs.size then
        if bs[idx] == 0x0A then idx else go rem (idx + 1)
      else
        idx
  go (bs.size - start) start

private def trimCr (bs : ByteArray) (start stop : Nat) : ByteArray :=
  let stop' := if stop > start && bs[stop - 1]? == some 0x0D then stop - 1 else stop
  bs.extract start stop'

private def firstLine (bs : ByteArray) : ByteArray :=
  trimCr bs 0 (lineEnd bs 0)

private def stripTrailingAsciiWs (bs : ByteArray) : ByteArray :=
  let rec go : Nat → Nat
    | 0 => 0
    | n + 1 =>
      match bs[n]? with
      | some 0x0A | some 0x0D | some 0x20 | some 0x09 => go n
      | _ => n + 1
  bs.extract 0 (go bs.size)

private def stripTrailingDot (bs : ByteArray) : ByteArray :=
  if bs.size > 0 && bs[bs.size - 1]? == some 0x2E then
    bs.extract 0 (bs.size - 1)
  else
    bs

private def stripDiagPrefix? (bs : ByteArray) : Option ByteArray :=
  if startsWithAsciiLower bs "fatal: ".toUTF8 || startsWithAsciiLower bs "error: ".toUTF8 then
    some (bs.extract 7 bs.size)
  else
    none

private def cannotChangePrefix : ByteArray := "cannot change to '".toUTF8

private def cannotChangeSep : ByteArray := "': ".toUTF8

private def colonSpaceSep : ByteArray := ": ".toUTF8

private def stripLeadingDiag (bs : ByteArray) : ByteArray :=
  (stripDiagPrefix? bs).getD bs

private def startsWithCannotChange (stderr : ByteArray) : Bool :=
  startsWithAsciiLower (stripLeadingDiag stderr) cannotChangePrefix

private def cannotChangeReason? (stderr : ByteArray) : Option ByteArray := do
  let body := stripLeadingDiag stderr
  if !startsWithAsciiLower body cannotChangePrefix then
    none
  let sepIdx ← findLastAsciiLowerFrom? body cannotChangeSep cannotChangePrefix.size
  some (stripTrailingAsciiWs (body.extract (sepIdx + cannotChangeSep.size) body.size))

private def noSpaceColonOrNl (bs : ByteArray) : Bool :=
  !bs.isEmpty && allBytes bs fun b => b != 0x20 && b != 0x3A && b != 0x0A && b != 0x0D

private def hasRefBetween (line pfx sfx : ByteArray) : Bool :=
  pfx.size + sfx.size < line.size &&
    startsWithAsciiLower line pfx &&
    endsWithAsciiLower line sfx &&
    noSpaceColonOrNl (line.extract pfx.size (line.size - sfx.size))

private def hasTrailingRef (line pfx : ByteArray) : Bool :=
  startsWithAsciiLower line pfx && noSpaceColonOrNl (line.extract pfx.size line.size)

private def isReflogDateWarning (line : ByteArray) : Bool :=
  let pfx := "warning: log for '".toUTF8
  let sep := "' only goes back to ".toUTF8
  startsWithAsciiLower line pfx &&
    match findFirstAsciiLower? line sep with
    | some idx =>
      idx > pfx.size && noSpaceColonOrNl (line.extract pfx.size idx) &&
        idx + sep.size < line.size
    | none => false

private def stripLeadingAsciiSpaces (bs : ByteArray) : ByteArray :=
  let rec go : Nat → Nat → ByteArray
    | 0, _ => ByteArray.empty
    | rem + 1, idx =>
      match bs[idx]? with
      | some 0x20 | some 0x09 => go rem (idx + 1)
      | _ => bs.extract idx bs.size
  go bs.size 0

private def skipUnmergedUpstreamWarning (bs line : ByteArray) (next : Nat) : Option Nat :=
  if !hasRefBetween line "warning: not deleting branch '".toUTF8
      "' that is not yet merged to".toUTF8 || next ≥ bs.size then
    none
  else
    let nl2 := lineEnd bs next
    let line2 := stripTrailingDot (stripLeadingAsciiSpaces (trimCr bs next nl2))
    if hasRefBetween line2 "'".toUTF8 "', even though it is merged to head".toUTF8 then
      some (if nl2 < bs.size then nl2 + 1 else bs.size)
    else
      none

private def isAmbiguousRefWarning (line : ByteArray) : Bool :=
  hasRefBetween (stripTrailingDot line) "warning: refname '".toUTF8 "' is ambiguous".toUTF8

private def skipObjectNameWarning (bs : ByteArray) (start : Nat) : Nat :=
  let first := trimCr bs start (lineEnd bs start)
  if !startsWithAsciiLower first "git normally never creates a ref that ends with ".toUTF8 then
    start
  else
    let rec go : Nat → Nat → Nat
      | 0, _ => start
      | rem + 1, pos =>
        if pos ≥ bs.size then
          start
        else
          let nl := lineEnd bs pos
          let next := if nl < bs.size then nl + 1 else bs.size
          let line := trimCr bs pos nl
          if endsWithAsciiLower line "advice.objectnamewarning false\"".toUTF8 then
            next
          else
            go rem next
    go (bs.size - start) start

private def isSingleLinePrelude (line : ByteArray) : Bool :=
  line.isEmpty ||
    startsWithAsciiLower line "no possible source branch, inferring '--orphan'".toUTF8 ||
    startsWithAsciiLower line "preparing worktree ".toUTF8 ||
    equalsAsciiLower (stripTrailingDot line)
      "warning: head points to an invalid (or orphaned) reference".toUTF8 ||
    isReflogDateWarning line ||
    hasTrailingRef line "warning: ignoring broken ref ".toUTF8 ||
    hasTrailingRef line "warning: ignoring dangling symref ".toUTF8 ||
    hasTrailingRef line "warning: ignoring broken symbolic ref ".toUTF8 ||
    startsWithAsciiLower line "hint: ".toUTF8 ||
    equalsAsciiLower line "hint:".toUTF8

private def dropPreludeLines (bs : ByteArray) : ByteArray :=
  let rec go : Nat → Nat → ByteArray
    | 0, pos => bs.extract pos bs.size
    | rem + 1, pos =>
      if pos ≥ bs.size then
        ByteArray.empty
      else
        let nl := lineEnd bs pos
        let next := if nl < bs.size then nl + 1 else bs.size
        let line := trimCr bs pos nl
        if isSingleLinePrelude line then
          go rem next
        else if isAmbiguousRefWarning line then
          go rem (skipObjectNameWarning bs next)
        else if let some after := skipUnmergedUpstreamWarning bs line next then
          go rem after
        else
          bs.extract pos bs.size
  go bs.size 0

def isOnlyPrelude (bs : ByteArray) : Bool :=
  (dropPreludeLines bs).isEmpty

private def leadingDiagBody? (stderr : ByteArray) : Option ByteArray :=
  stripDiagPrefix? (stripTrailingAsciiWs (dropPreludeLines stderr))

private def afterLastSep? (bs sep : ByteArray) (minStart : Nat) : Option ByteArray := do
  let idx ← findLastAsciiLowerFrom? bs sep minStart
  some (bs.extract (idx + sep.size) bs.size)

private def startsWithAny (bs : ByteArray) (prefixes : Array ByteArray) : Bool :=
  prefixes.any (startsWithAsciiLower bs ·)

private def endsWithAny (bs : ByteArray) (suffixes : Array ByteArray) : Bool :=
  suffixes.any (endsWithAsciiLower bs ·)

private def hasQuotedRefThen (msg sep : ByteArray) : Bool :=
  if !startsWithAsciiLower msg "'".toUTF8 || msg[1]? == some 0x2F then
    false
  else match findFirstAsciiLower? msg sep with
    | none => false
    | some idx => idx > 1 && noSpaceColonOrNl (msg.extract 1 idx) && endsWithAsciiLower msg "'".toUTF8

private def hasQuotedOidAfter (msg sep : ByteArray) : Bool :=
  match findLastAsciiLowerFrom? msg sep 6 with
  | none => false
  | some idx =>
    let tail := msg.extract (idx + sep.size) msg.size
    tail.size ≥ 2 && endsWithAsciiLower tail "'".toUTF8 &&
      noSpaceColonOrNl (tail.extract 0 (tail.size - 1))

private def isRefExistsCollision (line : ByteArray) : Bool :=
  let refsPfx := "refs/".toUTF8
  let sep := "' exists; cannot create '".toUTF8
  startsWithAsciiLower line "'".toUTF8 && endsWithAsciiLower line "'".toUTF8 &&
    match findFirstAsciiLower? line sep with
    | some idx =>
      let r1 := line.extract 1 idx
      let r2 := line.extract (idx + sep.size) (line.size - 1)
      idx > 1 && idx + sep.size + 1 < line.size &&
        startsWithAsciiLower r1 refsPfx && startsWithAsciiLower r2 refsPfx &&
        r1.size > refsPfx.size && r2.size > refsPfx.size &&
        noSpaceColonOrNl r1 && noSpaceColonOrNl r2
    | none => false

private def stripQuotedRefPrefix (line pfx : ByteArray) : Option ByteArray :=
  if startsWithAsciiLower line pfx then
    match findFirstAsciiLower? line cannotChangeSep with
    | some idx =>
      if idx > pfx.size && noSpaceColonOrNl (line.extract pfx.size idx) then
        some (line.extract (idx + cannotChangeSep.size) line.size)
      else
        none
    | none => none
  else
    some line

private def isRefPrefixCollision (line : ByteArray) : Bool :=
  let body :=
    (stripQuotedRefPrefix line "update_ref failed for ref '".toUTF8).bind
      (stripQuotedRefPrefix · "cannot lock ref '".toUTF8)
  body.any isRefExistsCollision

private def notRepoPrefixes : Array ByteArray :=
  #[
    "not a git repository",
    "this operation must be run in a work tree",
    "must be run in a work tree"
  ].map String.toUTF8

private def notRepoSuffixes : Array ByteArray :=
  #[
    "not allowed in a bare repository",
    "cannot be used in a bare repository"
  ].map String.toUTF8

private def nothingToCommitPrefixes : Array ByteArray :=
  #[
    "nothing to commit",
    "nothing added to commit",
    "no changes added to commit"
  ].map String.toUTF8

private def conflictPrefixes : Array ByteArray :=
  #[
    "merge conflict",
    "conflict (",
    "unresolved conflict",
    "you have unmerged paths",
    "committing is not possible because you have unmerged files",
    "exiting because of an unresolved conflict",
    "you need to resolve your current index first"
  ].map String.toUTF8

private def dirtyWorktreePrefixes : Array ByteArray :=
  #[
    "your local changes to the following files would be overwritten by ",
    "your local changes to the following files would be removed by ",
    "the following untracked working tree files would be overwritten by ",
    "the following untracked working tree files would be removed by ",
    "updating the following directories would lose untracked files in them",
    "cannot switch branch while ",
    "working trees containing submodules cannot be moved or removed unless forced"
  ].map String.toUTF8

private def notFoundPrefixes : Array ByteArray :=
  #[
    "not a valid object name",
    "not a valid commit name",
    "not a valid branch point:",
    "not a valid ref",
    "cannot switch branch to a non-commit",
    "unable to read tree",
    "a branch is expected, got ",
    "invalid reference:",
    "invalid object name",
    "unknown revision",
    "needed a single revision",
    "bad revision '",
    "bad object ",
    "could not parse object '",
    "no such ref",
    "no commit on branch "
  ].map String.toUTF8

private def isPathspecNotFound (msg : ByteArray) : Bool :=
  let noDot := stripTrailingDot msg
  startsWithAsciiLower msg "pathspec '".toUTF8 &&
    endsWithAny noDot (#["' did not match any files", "' did not match any file(s) known to git",
      "' did not match any"].map String.toUTF8)

private def isMissingTreePathBody (msg : ByteArray) : Bool :=
  startsWithAsciiLower msg "path '".toUTF8 &&
    (hasQuotedOidAfter msg "' does not exist in '".toUTF8 ||
      hasQuotedOidAfter msg "' exists on disk, but not in '".toUTF8)

private def isLeadingDirExists (msg : ByteArray) : Bool :=
  let checkQuoted (pfx : ByteArray) : Bool :=
    startsWithAsciiLower msg pfx &&
      match afterLastSep? msg cannotChangeSep pfx.size with
      | some reason =>
        equalsAsciiLower reason "file exists".toUTF8 ||
          equalsAsciiLower reason "not a directory".toUTF8
      | none => false
  (startsWithAsciiLower msg "cannot mkdir ".toUTF8 &&
    match afterLastSep? msg colonSpaceSep 13 with
    | some reason => equalsAsciiLower reason "file exists".toUTF8
    | none => false) ||
    checkQuoted "could not create leading directories of '".toUTF8 ||
    checkQuoted "could not create work tree dir '".toUTF8

private def isMissingTreeDiag (msg : ByteArray) : Bool :=
  startsWithAsciiLower msg "git cat-file: could not get object info".toUTF8 ||
    startsWithAsciiLower msg "not a valid object name".toUTF8 ||
    isMissingTreePathBody msg

private def classifyDiag (msg : ByteArray) : Option GitError :=
  let singleLine := !containsByte msg 0x0A
  let noDot := stripTrailingDot msg
  let line0 := firstLine msg
  let line0NoDot := stripTrailingDot line0
  if startsWithAny msg notRepoPrefixes || (singleLine && endsWithAny noDot notRepoSuffixes) then
    some .notARepo
  else if isPathspecNotFound msg then
    some .notFound
  else if startsWithAsciiLower msg "'".toUTF8 &&
      endsWithAsciiLower noDot "' is not a working tree".toUTF8 then
    some .notFound
  else if startsWithAsciiLower msg "'".toUTF8 &&
      endsWithAsciiLower noDot "' is a main working tree".toUTF8 then
    some .branchInUse
  else if startsWithAsciiLower msg "'".toUTF8 &&
      endsWithAny noDot (#["' contains modified or untracked files, use --force to delete it",
        "' contains modified or untracked files"].map String.toUTF8) then
    some .dirtyWorktree
  else if isLeadingDirExists msg || isRefPrefixCollision line0NoDot ||
      hasRefBetween line0NoDot "a branch named '".toUTF8 "' already exists".toUTF8 ||
      (startsWithAsciiLower msg "'".toUTF8 &&
        endsWithAsciiLower noDot "' already exists".toUTF8) then
    some .alreadyExists
  else if startsWithAsciiLower msg "cannot remove a locked working tree".toUTF8 ||
      (startsWithAsciiLower msg "cannot force update the branch '".toUTF8 &&
        containsAsciiLower msg "' used by worktree at '".toUTF8) ||
      startsWithAsciiLower msg "cannot delete branch '".toUTF8 ||
      startsWithAsciiLower msg "cannot delete the branch '".toUTF8 ||
      hasQuotedRefThen msg "' is already used by worktree at '".toUTF8 ||
      hasQuotedRefThen msg "' is already checked out at '".toUTF8 then
    some .branchInUse
  else if startsWithAny msg nothingToCommitPrefixes then
    some .nothingToCommit
  else if startsWithAny msg conflictPrefixes || (singleLine && endsWithAsciiLower msg ": needs merge".toUTF8) then
    some .conflict
  else if startsWithAny msg dirtyWorktreePrefixes ||
      hasRefBetween line0NoDot "the branch '".toUTF8 "' is not fully merged".toUTF8 ||
      (startsWithAsciiLower msg "entry '".toUTF8 &&
        endsWithAsciiLower noDot "' not uptodate. cannot merge".toUTF8) then
    some .dirtyWorktree
  else if startsWithAny msg notFoundPrefixes || isMissingTreeDiag msg ||
      hasRefBetween line0NoDot "short object id ".toUTF8 " is ambiguous".toUTF8 ||
      (startsWithAsciiLower line0 "object ".toUTF8 &&
        endsWithAsciiLower line0NoDot ", not a commit".toUTF8) ||
      (match findFirstAsciiLower? line0 colonSpaceSep with
        | some idx =>
          noSpaceColonOrNl (line0.extract 0 idx) &&
            startsWithAsciiLower (line0.extract (idx + colonSpaceSep.size) line0.size)
              "expected commit type, but the object dereferences to".toUTF8
        | none => false) ||
      (startsWithAsciiLower msg "ambiguous argument '".toUTF8 &&
        containsAsciiLower msg ": unknown revision or path not in the working tree".toUTF8) ||
      hasRefBetween line0NoDot "ambiguous object name: '".toUTF8 "'".toUTF8 ||
      hasRefBetween line0NoDot "your current branch '".toUTF8 "' does not have any commits yet".toUTF8 ||
      hasRefBetween line0NoDot "branch '".toUTF8 "' not found".toUTF8 then
    some .notFound
  else
    none

private def splitLines (bs : ByteArray) : Array ByteArray :=
  let rec go : Nat → Nat → Nat → Array ByteArray → Array ByteArray
    | 0, _, start, acc =>
      if start < bs.size then acc.push (bs.extract start bs.size) else acc
    | rem + 1, idx, start, acc =>
      if h : idx < bs.size then
        if bs[idx] == 0x0A then
          let stop := if idx > start && bs[idx - 1]? == some 0x0D then idx - 1 else idx
          go rem (idx + 1) (idx + 1) (acc.push (bs.extract start stop))
        else
          go rem (idx + 1) start acc
      else if start < bs.size then
        acc.push (bs.extract start bs.size)
      else
        acc
  go bs.size 0 0 #[]

private def strictRefPrefix (a b : ByteArray) : Bool :=
  a.size < b.size && startsWithBytes b a && b[a.size]? == some 0x2F

def hasBranchPrefixCollision (forEachRefOut : ByteArray) (branch : RefName)
    (includeExact : Bool := false) : Bool :=
  let want := headsPrefix ++ branch.raw.toUTF8
  (splitLines forEachRefOut).any fun line =>
    startsWithBytes line headsPrefix &&
      ((includeExact && line == want) || strictRefPrefix line want || strictRefPrefix want line)

private def classifyStdout (stdout : ByteArray) : Option GitError :=
  let lines := (splitLines stdout).filter fun ln =>
    match (ln[0]? : Option UInt8) with
    | some 0x09 | some 0x20 | none => false
    | some _ => true
  if lines.any (startsWithAny · (#["conflict (", "merge conflict"].map String.toUTF8)) then
    some .conflict
  else if lines.any (startsWithAny · nothingToCommitPrefixes) then
    some .nothingToCommit
  else
    none

def isNotRepoOrMissing (res : RunResult) : Bool :=
  match res.status with
  | .exited _ =>
    if startsWithCannotChange res.stderr then
      match cannotChangeReason? res.stderr with
      | some reason =>
        startsWithAsciiLower reason "no such file or directory".toUTF8 ||
          startsWithAsciiLower reason "not a directory".toUTF8
      | none => false
    else
      (leadingDiagBody? res.stderr).any (startsWithAsciiLower · "not a git repository".toUTF8)
  | .signaled _ => false

def isMissingTreePath (res : RunResult) : Bool :=
  match res.status with
  | .exited _ =>
    !startsWithCannotChange res.stderr &&
      (leadingDiagBody? res.stderr).any isMissingTreeDiag
  | .signaled _ => false

def isMissingHeadRef (res : RunResult) : Bool :=
  match res.status with
  | .exited _ =>
    !startsWithCannotChange res.stderr &&
      (leadingDiagBody? res.stderr).any (equalsAsciiLower · "'head' - not a valid ref".toUTF8)
  | .signaled _ => false

def mapProcessError : ProcessError → GitError
  | .notFound | .permissionDenied | .notDir | .notExecutable | .symlinkLoop => .toolNotFound
  | .outputTooLarge => .outputTooLarge
  | .timedOut => .timedOut
  | .invalidInput => .commandFailed

def classifyGitFailure (res : RunResult) : GitError :=
  match res.status with
  | .signaled _ => .commandFailed
  | .exited _ =>
    if startsWithCannotChange res.stderr then
      match cannotChangeReason? res.stderr with
      | some reason =>
        if startsWithAsciiLower reason "not a directory".toUTF8 then
          .notARepo
        else if startsWithAsciiLower reason "no such file or directory".toUTF8 then
          .notFound
        else
          .commandFailed
      | none => .commandFailed
    else
      match (leadingDiagBody? res.stderr).bind classifyDiag with
      | some err => err
      | none => (classifyStdout res.stdout).getD .commandFailed

def stdoutWithinCap (maxOutputBytes : Option Nat) (res : RunResult) : Bool :=
  maxOutputBytes.all (res.stdout.size ≤ ·)

end LeanSwe.Io.Git.Impl
