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

private def isIdentContentByte (b : UInt8) : Bool :=
  0x21 ≤ b && b ≤ 0x7E &&
    b != 0x22 && b != 0x27 && b != 0x2C && b != 0x3A &&
    b != 0x3B && b != 0x3C && b != 0x3E && b != 0x5C

private def validIdent (s : String) : Bool :=
  let bs := s.toUTF8
  !bs.isEmpty && !containsByte bs 0 && anyByte bs isIdentContentByte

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

private def cannotChangePrefix : ByteArray := "cannot change to '".toUTF8

private def cannotChangeSep : ByteArray := "': ".toUTF8

private def cannotChangeReason? (stderr : ByteArray) : Option ByteArray := do
  let start ← findFirstAsciiLower? stderr cannotChangePrefix
  let sepIdx ← findLastAsciiLowerFrom? stderr cannotChangeSep (start + cannotChangePrefix.size)
  some (stderr.extract (sepIdx + cannotChangeSep.size) stderr.size)

private def hasAnyMarker (haystack : ByteArray) (markers : Array ByteArray) : Bool :=
  markers.any (containsAsciiLower haystack ·)

private def notRepoMarkers : Array ByteArray :=
  #[
    "not a git repository",
    "must be run in a work tree",
    "not allowed in a bare repository"
  ].map String.toUTF8

private def priorityNotFoundMarkers : Array ByteArray :=
  #["did not match any", "is not a working tree"].map String.toUTF8

private def alreadyExistsMarkers : Array ByteArray :=
  #["already exists", "file exists"].map String.toUTF8

private def branchInUseMarkers : Array ByteArray :=
  #[
    "is already used by worktree",
    "is already checked out at",
    "used by worktree at",
    "cannot delete the branch",
    "cannot remove a locked working tree",
    "is a main working tree"
  ].map String.toUTF8

private def nothingToCommitMarkers : Array ByteArray :=
  #["nothing to commit", "nothing added to commit", "no changes added to commit"].map String.toUTF8

private def conflictMarkers : Array ByteArray :=
  #[
    "merge conflict",
    "conflict (",
    "unresolved conflict",
    "needs merge",
    "you have unmerged paths",
    "unmerged files",
    "because of unmerged",
    "you need to resolve your current index first"
  ].map String.toUTF8

private def dirtyWorktreeMarkers : Array ByteArray :=
  #[
    "not fully merged",
    "would be overwritten by",
    "would be removed by",
    "contains modified or untracked files",
    "your local changes to the following files",
    "please commit your changes or stash them",
    "cannot switch branch while",
    "working trees containing submodules cannot be moved or removed unless forced"
  ].map String.toUTF8

private def notFoundMarkers : Array ByteArray :=
  #[
    "not a valid object name",
    "not a valid commit name",
    "not a valid ref",
    "not a commit",
    "a branch is expected, got",
    "invalid reference:",
    "invalid object name",
    "unknown revision",
    "ambiguous argument",
    "does not exist in",
    "needed a single revision",
    "bad revision",
    "bad object",
    "exists on disk, but not in",
    "no such ref",
    "no commit on branch",
    "does not have any commits yet"
  ].map String.toUTF8

private def missingTreeMarkers : Array ByteArray :=
  #["does not exist in", "exists on disk, but not in", "not a valid object name"].map String.toUTF8

def isNotRepoOrMissing (res : RunResult) : Bool :=
  match res.status with
  | .exited _ =>
    let err := res.stderr
    if containsAsciiLower err cannotChangePrefix then
      match cannotChangeReason? err with
      | some reason =>
        containsAsciiLower reason "no such file or directory".toUTF8 ||
          containsAsciiLower reason "not a directory".toUTF8
      | none => false
    else
      containsAsciiLower err "not a git repository".toUTF8
  | .signaled _ => false

def isMissingTreePath (res : RunResult) : Bool :=
  match res.status with
  | .exited _ =>
    !containsAsciiLower res.stderr cannotChangePrefix &&
      hasAnyMarker res.stderr missingTreeMarkers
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
    let err := res.stderr
    let out := res.stdout
    if containsAsciiLower err cannotChangePrefix then
      match cannotChangeReason? err with
      | some reason =>
        if containsAsciiLower reason "not a directory".toUTF8 then
          .notARepo
        else if containsAsciiLower reason "no such file or directory".toUTF8 then
          .notFound
        else
          .commandFailed
      | none => .commandFailed
    else if hasAnyMarker err notRepoMarkers then
      .notARepo
    else if res.status == .exited 1 && err.isEmpty && hasAnyMarker out nothingToCommitMarkers then
      .nothingToCommit
    else if hasAnyMarker err priorityNotFoundMarkers then
      .notFound
    else if hasAnyMarker err alreadyExistsMarkers then
      .alreadyExists
    else if hasAnyMarker err branchInUseMarkers then
      .branchInUse
    else if hasAnyMarker err nothingToCommitMarkers then
      .nothingToCommit
    else if hasAnyMarker err conflictMarkers || hasAnyMarker out conflictMarkers then
      .conflict
    else if hasAnyMarker err dirtyWorktreeMarkers then
      .dirtyWorktree
    else if hasAnyMarker err notFoundMarkers ||
        (containsAsciiLower err "branch '".toUTF8 && containsAsciiLower err "not found".toUTF8) then
      .notFound
    else if hasAnyMarker out nothingToCommitMarkers then
      .nothingToCommit
    else
      .commandFailed

def stdoutWithinCap (maxOutputBytes : Option Nat) (res : RunResult) : Bool :=
  maxOutputBytes.all (res.stdout.size ≤ ·)

end LeanSwe.Io.Git.Impl
