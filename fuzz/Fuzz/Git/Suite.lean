import Fuzz.Common.Rng
import Fuzz.Common.Suite
import LeanSwe.Io.Fs.Interface
import LeanSwe.Io.Git.Interface
import LeanSwe.Io.Process.Interface
import LeanSwe.Io.TempDir.Interface
import LeanSweProofs.Io.Git.Model

namespace Fuzz.Git

open Fuzz.Common
open LeanSwe.Io.Git
open LeanSweProofs.Io.Git.Model

private abbrev StdOp := Op String String
private abbrev StdOut := Outcome String String

private instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

private def fail {α : Type} (msg : String) : IO α :=
  throw (IO.userError s!"GIT_FUZZ_FAIL: {msg}")

private def check (cond : Bool) (msg : String) : IO Unit :=
  if cond then pure () else fail msg

private def joinBytes (base rel : ByteArray) : ByteArray :=
  if base == "/".toUTF8 then "/".toUTF8 ++ rel else base ++ "/".toUTF8 ++ rel

private def joinStr (base : ByteArray) (rel : String) : ByteArray :=
  joinBytes base rel.toUTF8

private def toPathStr (p : ByteArray) : IO String :=
  match String.fromUTF8? p with
  | some s => pure s
  | none => fail "non-UTF8 test path"

private def ensureParentDir (filePath : ByteArray) : IO Unit := do
  let s ← toPathStr filePath
  if let some parent := (System.FilePath.mk s).parent then
    IO.FS.createDirAll parent

private def writeBytes (path data : ByteArray) : IO Unit := do
  ensureParentDir path
  match ← LeanSwe.Io.Fs.writeFile path data with
  | .ok () => pure ()
  | .error e => fail s!"writeFile failed: {repr e}"

private def unlinkFile (path : ByteArray) : IO Unit := do
  match ← LeanSwe.Io.Fs.unlink path with
  | .ok () => pure ()
  | .error e => fail s!"unlink failed: {repr e}"

private def makeDir (path : ByteArray) : IO Unit := do
  IO.FS.createDirAll (← toPathStr path)

private def plumbingEnv (extra : Array (ByteArray × ByteArray) := #[]) :
    Array (ByteArray × ByteArray) :=
  #[
    ("PATH".toUTF8, "/usr/bin:/bin".toUTF8),
    ("LC_ALL".toUTF8, "C".toUTF8),
    ("GIT_TERMINAL_PROMPT".toUTF8, "0".toUTF8),
    ("GIT_CONFIG_NOSYSTEM".toUTF8, "1".toUTF8),
    ("GIT_CONFIG_GLOBAL".toUTF8, "/dev/null".toUTF8),
    ("GIT_ATTR_NOSYSTEM".toUTF8, "1".toUTF8),
    ("GIT_NO_LAZY_FETCH".toUTF8, "1".toUTF8),
    ("GIT_CONFIG_COUNT".toUTF8, "4".toUTF8),
    ("GIT_CONFIG_KEY_0".toUTF8, "safe.bareRepository".toUTF8),
    ("GIT_CONFIG_VALUE_0".toUTF8, "all".toUTF8),
    ("GIT_CONFIG_KEY_1".toUTF8, "core.quotePath".toUTF8),
    ("GIT_CONFIG_VALUE_1".toUTF8, "false".toUTF8),
    ("GIT_CONFIG_KEY_2".toUTF8, "core.hooksPath".toUTF8),
    ("GIT_CONFIG_VALUE_2".toUTF8, "/dev/null".toUTF8),
    ("GIT_CONFIG_KEY_3".toUTF8, "commit.gpgsign".toUTF8),
    ("GIT_CONFIG_VALUE_3".toUTF8, "false".toUTF8)
  ] ++ extra

private def runPlumbing (args : Array ByteArray)
    (extraEnv : Array (ByteArray × ByteArray) := #[]) : IO ByteArray := do
  let spec : LeanSwe.Io.Process.RunSpec := {
    program := "/usr/bin/git".toUTF8
    args
    cwd := some "/".toUTF8
    env := some (plumbingEnv extraEnv)
    timeoutMs := some 30000
  }
  match ← LeanSwe.Io.Process.run spec with
  | .error e => fail s!"plumbing git process error: {repr e}"
  | .ok res =>
    match res.status with
    | .exited 0 => pure res.stdout
    | other =>
      let err := String.fromUTF8? res.stderr |>.getD "<binary>"
      let out := String.fromUTF8? res.stdout |>.getD "<binary>"
      fail s!"plumbing git failed ({repr other}): {err} {out}"

private def runRawGit (repoPath : ByteArray) (args : Array String)
    (extraEnv : Array (ByteArray × ByteArray) := #[]) : IO ByteArray :=
  runPlumbing (#["-C".toUTF8, repoPath] ++ args.map String.toUTF8) extraEnv

private def trimLf (bs : ByteArray) : ByteArray :=
  if bs.size > 0 && bs[bs.size - 1]? == some 0x0A then
    bs.extract 0 (bs.size - 1)
  else
    bs

private def dropPfx? (bs pfx : ByteArray) : Option ByteArray :=
  if pfx.size ≤ bs.size && bs.extract 0 pfx.size == pfx then
    some (bs.extract pfx.size bs.size)
  else
    none

private def findByteFrom? (bs : ByteArray) (target : UInt8) (start : Nat) : Option Nat :=
  let rec go (idx : Nat) : Option Nat :=
    if h : idx < bs.size then
      if bs[idx] == target then some idx else go (idx + 1)
    else
      none
  termination_by bs.size - idx
  go start

private def findLastByteBelow? (bs : ByteArray) (target : UInt8) (stop : Nat) : Option Nat :=
  let rec go : Nat → Option Nat
    | 0 => none
    | n + 1 => if bs[n]? == some target then some n else go n
  go (min stop bs.size)

private def splitByte (bs : ByteArray) (sep : UInt8) : Array ByteArray :=
  let rec go (idx start : Nat) (acc : Array ByteArray) : Array ByteArray :=
    if h : idx < bs.size then
      if bs[idx] == sep then go (idx + 1) (idx + 1) (acc.push (bs.extract start idx))
      else go (idx + 1) start acc
    else if start < bs.size then
      acc.push (bs.extract start bs.size)
    else
      acc
  termination_by bs.size - idx
  go 0 0 #[]

private def splitNulStrict (bs : ByteArray) : IO (Array ByteArray) := do
  if bs.isEmpty then return #[]
  check (bs[bs.size - 1]? == some 0) "expected NUL-terminated plumbing output"
  let rec go (idx start : Nat) (acc : Array ByteArray) : Array ByteArray :=
    if h : idx < bs.size then
      if bs[idx] == 0 then go (idx + 1) (idx + 1) (acc.push (bs.extract start idx))
      else go (idx + 1) start acc
    else
      acc
  termination_by bs.size - idx
  pure (go 0 0 #[])

private def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n.toNat)
  else Char.ofNat ('a'.toNat + (n.toNat - 10))

private def bytesToHex (bs : ByteArray) (start len : Nat) : String :=
  let rec go : Nat → Nat → Array Char → String
    | 0, _, acc => String.ofList acc.toList
    | rem + 1, i, acc =>
      let b : UInt8 := (bs[start + i]?.getD 0)
      go rem (i + 1) ((acc.push (hexDigit (b >>> 4))).push (hexDigit (b &&& 0x0F)))
  go len 0 (Array.emptyWithCapacity (len * 2))

private def listDir (p : ByteArray) : IO (Array IO.FS.DirEntry) := do
  System.FilePath.readDir (System.FilePath.mk (← toPathStr p))

private def parseAsciiNat (s : String) : IO Nat :=
  match s.toNat? with
  | some n => pure n
  | none => fail s!"invalid integer in plumbing output: {s}"

private def decodeUtf8 (ctx : String) (bs : ByteArray) : IO String :=
  match String.fromUTF8? bs with
  | some s => pure s
  | none => fail s!"invalid UTF-8 in {ctx}"

private structure RawCommit where
  treeHex : String
  parents : List CommitId
  message : String
  authorName : String
  authorEmail : String
  committerName : String
  committerEmail : String

private def parseIdentLine (ctx : String) (rest : ByteArray) : IO (String × String) := do
  let some gt := findLastByteBelow? rest 0x3E rest.size
    | fail s!"missing '>' in {ctx}"
  let some lt := findLastByteBelow? rest 0x3C gt
    | fail s!"missing '<' in {ctx}"
  let nameEnd := if lt > 0 && rest[lt - 1]? == some 0x20 then lt - 1 else lt
  let name ← decodeUtf8 ctx (rest.extract 0 nameEnd)
  let email ← decodeUtf8 ctx (rest.extract (lt + 1) gt)
  pure (name, email)

private def parseRawCommit (payload : ByteArray) : IO RawCommit := do
  let mut idx := 0
  let mut treeHex := ""
  let mut parents : Array CommitId := #[]
  let mut authorName := ""
  let mut authorEmail := ""
  let mut committerName := ""
  let mut committerEmail := ""
  let mut msgStart := payload.size
  while idx < payload.size do
    let nl := (findByteFrom? payload 0x0A idx).getD payload.size
    let line := payload.extract idx nl
    if line.isEmpty then
      msgStart := min (nl + 1) payload.size
      idx := payload.size
    else
      if let some t := dropPfx? line "tree ".toUTF8 then
        treeHex ← decodeUtf8 "commit tree" t
      else if let some p := dropPfx? line "parent ".toUTF8 then
        parents := parents.push { hex := ← decodeUtf8 "commit parent" p }
      else if let some a := dropPfx? line "author ".toUTF8 then
        let (n, e) ← parseIdentLine "commit author" a
        authorName := n
        authorEmail := e
      else if let some c := dropPfx? line "committer ".toUTF8 then
        let (n, e) ← parseIdentLine "commit committer" c
        committerName := n
        committerEmail := e
      idx := nl + 1
  let message ← decodeUtf8 "commit message" (payload.extract msgStart payload.size)
  pure { treeHex, parents := parents.toList, message, authorName, authorEmail, committerName, committerEmail }

private partial def flattenTree (hashLen : Nat) (trees blobs : Std.HashMap String ByteArray)
    (pfx : ByteArray) (treeHex : String) (acc : FileMap) : IO FileMap := do
  -- Git may omit the canonical empty tree object (SHA-1 / SHA-256 of "tree 0\0") from the ODB.
  if treeHex == "4b825dc642cb6eb9a060e54bf8d69288fbee4904" ||
      treeHex == "6ef19b41225c5369f1c104d45d8d85efa9b057b53b14b4b9b939dd74decc5321" then
    return acc
  let some raw := trees.get? treeHex
    | fail s!"missing tree object {treeHex}"
  let mut idx := 0
  let mut out := acc
  while idx < raw.size do
    let some sp := findByteFrom? raw 0x20 idx
      | fail "malformed tree mode"
    let mode ← decodeUtf8 "tree mode" (raw.extract idx sp)
    let some nul := findByteFrom? raw 0 (sp + 1)
      | fail "malformed tree name"
    let name := raw.extract (sp + 1) nul
    let oidStart := nul + 1
    check (oidStart + hashLen ≤ raw.size) "truncated tree oid"
    let oidHex := bytesToHex raw oidStart hashLen
    let rel := if pfx.isEmpty then name else pfx ++ "/".toUTF8 ++ name
    if mode == "40000" then
      out ← flattenTree hashLen trees blobs rel oidHex out
    else if mode == "100644" || mode == "100755" then
      let some data := blobs.get? oidHex
        | fail s!"missing blob object {oidHex}"
      out := out.insert rel data
    idx := oidStart + hashLen
  pure out

private def readObjects (cd : ByteArray) :
    IO (Std.HashMap String ByteArray × Std.HashMap CommitId CommitNode) := do
  let raw ← runPlumbing #[
    "--git-dir=".toUTF8 ++ cd,
    "cat-file".toUTF8,
    "--batch-all-objects".toUTF8,
    "--batch=%(objectname) %(objecttype) %(objectsize)".toUTF8
  ]
  let mut blobs : Std.HashMap String ByteArray := {}
  let mut trees : Std.HashMap String ByteArray := {}
  let mut rawCommits : Array (String × RawCommit) := #[]
  let mut hashLen := 20
  let mut idx := 0
  while idx < raw.size do
    let some nl := findByteFrom? raw 0x0A idx
      | fail "unterminated cat-file batch header"
    let hdr ← decodeUtf8 "cat-file header" (raw.extract idx nl)
    let parts := hdr.splitOn " "
    match parts with
    | [oidHex, kind, sizeStr] =>
      hashLen := oidHex.utf8ByteSize / 2
      let sz ← parseAsciiNat sizeStr
      let bodyStart := nl + 1
      let bodyEnd := bodyStart + sz
      check (bodyEnd ≤ raw.size) "truncated cat-file object body"
      let body := raw.extract bodyStart bodyEnd
      if kind == "blob" then
        blobs := blobs.insert oidHex body
      else if kind == "tree" then
        trees := trees.insert oidHex body
      else if kind == "commit" then
        rawCommits := rawCommits.push (oidHex, ← parseRawCommit body)
      idx := bodyEnd + 1
    | _ => fail s!"unexpected cat-file header: {hdr}"
  let mut commits : Std.HashMap CommitId CommitNode := {}
  for (oidHex, rc) in rawCommits do
    let tree ← flattenTree hashLen trees blobs ByteArray.empty rc.treeHex {}
    commits := commits.insert { hex := oidHex } {
      parents := rc.parents
      tree
      message := rc.message
      authorName := rc.authorName
      authorEmail := rc.authorEmail
      committerName := rc.committerName
      committerEmail := rc.committerEmail
    }
  pure (blobs, commits)

private def readBranches (cd : ByteArray) : IO (Std.HashMap RefName CommitId) := do
  let raw ← runPlumbing #[
    "--git-dir=".toUTF8 ++ cd,
    "for-each-ref".toUTF8,
    "--format=%(refname)%09%(objectname)".toUTF8,
    "refs/heads".toUTF8
  ]
  let mut branches : Std.HashMap RefName CommitId := {}
  for line in splitByte raw 0x0A do
    if !line.isEmpty then
      let some tab := findByteFrom? line 0x09 0
        | fail "malformed for-each-ref line"
      let refBytes := line.extract 0 tab
      let oidBytes := line.extract (tab + 1) line.size
      let some short := dropPfx? refBytes "refs/heads/".toUTF8
        | fail "unexpected ref prefix"
      branches := branches.insert
        { raw := ← decodeUtf8 "branch ref" short }
        { hex := ← decodeUtf8 "branch oid" oidBytes }
  pure branches

private structure DiskWorktreeMeta where
  path : ByteArray
  isBare : Bool := false
  isLocked : Bool := false
  lockReason : Option ByteArray := none
  isPrunable : Bool := false
  pruneReason : Option ByteArray := none

private def readWorktreeMetas (cd : ByteArray) : IO (Array DiskWorktreeMeta) := do
  let raw ← runPlumbing #["--git-dir=".toUTF8 ++ cd, "worktree".toUTF8, "list".toUTF8, "--porcelain".toUTF8, "-z".toUTF8]
  let fields ← splitNulStrict raw
  let mut out : Array DiskWorktreeMeta := #[]
  let mut cur? : Option DiskWorktreeMeta := none
  for field in fields do
    if field.isEmpty then
      if let some wt := cur? then
        out := out.push wt
        cur? := none
    else if let some p := dropPfx? field "worktree ".toUTF8 then
      cur? := some { path := p }
    else if let some wt := cur? then
      if field == "bare".toUTF8 then
        cur? := some { wt with isBare := true }
      else if field == "locked".toUTF8 then
        cur? := some { wt with isLocked := true, lockReason := none }
      else if let some reason := dropPfx? field "locked ".toUTF8 then
        cur? := some { wt with isLocked := true, lockReason := some reason }
      else if field == "prunable".toUTF8 then
        cur? := some { wt with isPrunable := true, pruneReason := none }
      else if let some reason := dropPfx? field "prunable ".toUTF8 then
        cur? := some { wt with isPrunable := true, pruneReason := some reason }
  pure out

private def resolveWorktreeGitDir (cd : ByteArray) (wtMeta : DiskWorktreeMeta) : IO ByteArray := do
  if wtMeta.isBare then
    return cd
  let dotGit := joinStr wtMeta.path ".git"
  match ← LeanSwe.Io.Fs.lstat dotGit with
  | .ok (.dir ..) => return dotGit
  | .ok (.file ..) =>
    match ← LeanSwe.Io.Fs.readFile dotGit with
    | .ok content =>
      let line := trimLf content
      let some target := dropPfx? line "gitdir: ".toUTF8
        | fail "malformed .git gitdir file"
      return target
    | .error e => fail s!"failed reading .git file: {repr e}"
  | _ =>
    let wtAdmin := joinStr cd "worktrees"
    let want := dotGit
    let entries ← listDir wtAdmin
    for entry in entries do
      let candidate := entry.path.toString.toUTF8
      let gdFile := joinStr candidate "gitdir"
      if let .ok content := ← LeanSwe.Io.Fs.readFile gdFile then
        if trimLf content == want then
          return candidate
    fail s!"could not locate gitdir for worktree {String.fromUTF8? wtMeta.path |>.getD "<bin>"}"

private def readHeadFromDisk (wtGitDir : ByteArray) (branches : Std.HashMap RefName CommitId) :
    IO HeadState := do
  match ← LeanSwe.Io.Fs.readFile (joinStr wtGitDir "HEAD") with
  | .error e => fail s!"failed reading HEAD: {repr e}"
  | .ok raw =>
    let line := trimLf raw
    if let some refBytes := dropPfx? line "ref: refs/heads/".toUTF8 then
      let br : RefName := { raw := ← decodeUtf8 "HEAD branch" refBytes }
      pure (.attached br (branches.get? br))
    else
      pure (.detached { hex := ← decodeUtf8 "HEAD oid" line })

private def readIndexFromDisk (wtGitDir : ByteArray) (blobs : Std.HashMap String ByteArray) :
    IO FileMap := do
  let idxPath := joinStr wtGitDir "index"
  match ← LeanSwe.Io.Fs.lstat idxPath with
  | .error .notFound => return {}
  | _ =>
    let raw ← runPlumbing
      #["--git-dir=".toUTF8 ++ wtGitDir, "ls-files".toUTF8, "--stage".toUTF8, "-z".toUTF8]
      #[("GIT_INDEX_FILE".toUTF8, idxPath)]
    let fields ← splitNulStrict raw
    let mut index : FileMap := {}
    for field in fields do
      let some tab := findByteFrom? field 0x09 0
        | fail "malformed ls-files --stage entry"
      let hdr ← decodeUtf8 "ls-files header" (field.extract 0 tab)
      let rel := field.extract (tab + 1) field.size
      match hdr.splitOn " " with
      | [_, oidHex, _] =>
        if let some data := blobs.get? oidHex then
          index := index.insert rel data
        else
          fail s!"missing staged blob {oidHex}"
      | _ => fail s!"unexpected ls-files header: {hdr}"
    pure index

private partial def walkWorktree (base pfx : ByteArray) (isRoot : Bool)
    (files : FileMap) (emptyDirs : Std.HashSet ByteArray) :
    IO (FileMap × Std.HashSet ByteArray) := do
  let dir := if pfx.isEmpty then base else joinBytes base pfx
  let entries ← listDir dir
  let mut fl := files
  let mut ed := emptyDirs
  let mut visible := 0
  for entry in entries do
    let name := entry.fileName.toUTF8
    if isRoot && name == ".git".toUTF8 then
      continue
    visible := visible + 1
    let rel := if pfx.isEmpty then name else pfx ++ "/".toUTF8 ++ name
    let full := joinBytes base rel
    match ← LeanSwe.Io.Fs.lstat full with
    | .ok (.file ..) =>
      match ← LeanSwe.Io.Fs.readFile full with
      | .ok data => fl := fl.insert rel data
      | .error e => fail s!"failed reading worktree file: {repr e}"
    | .ok (.dir ..) =>
      let (fl', ed') ← walkWorktree base rel false fl ed
      fl := fl'
      ed := ed'
    | _ => pure ()
  if !isRoot && visible == 0 then
    ed := ed.insert pfx
  pure (fl, ed)

private def isGitCommonDirOnDisk (cd : ByteArray) : IO Bool := do
  match ← LeanSwe.Io.Fs.lstat (joinStr cd "HEAD"), ← LeanSwe.Io.Fs.lstat (joinStr cd "objects") with
  | .ok (.file ..), .ok (.dir ..) => pure true
  | _, _ => pure false

private def readRepoFromDisk (cd : ByteArray) : IO RepoState := do
  let (blobs, commits) ← readObjects cd
  let branches ← readBranches cd
  let metas ← readWorktreeMetas cd
  let some mainMeta := metas[0]?
    | fail "worktree list returned empty list"
  let mut worktrees : Std.HashMap ByteArray WorktreeState := {}
  for wtMeta in metas do
    let wtGitDir ← resolveWorktreeGitDir cd wtMeta
    let head ← readHeadFromDisk wtGitDir branches
    if wtMeta.isBare then
      worktrees := worktrees.insert wtMeta.path {
        head
        isBare := true
        isLocked := wtMeta.isLocked
        lockReason := wtMeta.lockReason
        isPrunable := wtMeta.isPrunable
        pruneReason := wtMeta.pruneReason
      }
    else
      let index ← readIndexFromDisk wtGitDir blobs
      let (files, emptyDirs) ←
        if wtMeta.isPrunable then pure ({}, {})
        else walkWorktree wtMeta.path ByteArray.empty true {} {}
      worktrees := worktrees.insert wtMeta.path {
        head
        isBare := false
        isLocked := wtMeta.isLocked
        lockReason := wtMeta.lockReason
        isPrunable := wtMeta.isPrunable
        pruneReason := wtMeta.pruneReason
        index
        files
        emptyDirs
      }
  pure { mainPath := mainMeta.path, commits, branches, worktrees }

private def snapshotWorld (cdCandidates otherCandidates : Array ByteArray) : IO WorldState := do
  let mut repos : Std.HashMap ByteArray RepoState := {}
  let mut wtPaths : Std.HashSet ByteArray := {}
  for cd in cdCandidates do
    if !repos.contains cd && (← isGitCommonDirOnDisk cd) then
      let r ← readRepoFromDisk cd
      repos := repos.insert cd r
      for (p, _) in r.worktrees do
        wtPaths := wtPaths.insert p
  let mut otherPaths : Std.HashMap ByteArray PathKind := {}
  for p in otherCandidates do
    if !repos.contains p && !wtPaths.contains p then
      match ← LeanSwe.Io.Fs.lstat p with
      | .ok (.file ..) => otherPaths := otherPaths.insert p .file
      | .ok (.dir ..) =>
        let entries ← listDir p
        otherPaths := otherPaths.insert p (if entries.isEmpty then .emptyDir else .nonEmptyDir)
      | _ => pure ()
  pure { repos, otherPaths }

private partial def snapshotRawTree (base pfx : ByteArray) :
    IO (Array (String × Option ByteArray)) := do
  let dir := if pfx.isEmpty then base else joinBytes base pfx
  let entries := (← listDir dir).qsort (·.fileName < ·.fileName)
  let mut out : Array (String × Option ByteArray) := #[]
  for entry in entries do
    let name := entry.fileName.toUTF8
    let rel := if pfx.isEmpty then name else pfx ++ "/".toUTF8 ++ name
    let relStr ← decodeUtf8 "raw tree path" rel
    let full := joinBytes base rel
    match ← LeanSwe.Io.Fs.lstat full with
    | .ok (.file ..) =>
      match ← LeanSwe.Io.Fs.readFile full with
      | .ok data => out := out.push (relStr, some data)
      | .error e => fail s!"raw snapshot readFile failed: {repr e}"
    | .ok (.dir ..) =>
      out := out.push (relStr, none)
      out := out ++ (← snapshotRawTree base rel)
    | _ => pure ()
  pure out

private def rawTreeEq (a b : Array (String × Option ByteArray)) : Bool :=
  a.size == b.size && Id.run do
    let mut ok := true
    for h : i in [:a.size] do
      let (pa, va) := a[i]
      match b[i]? with
      | some (pb, vb) => if pa != pb || va != vb then ok := false
      | none => ok := false
    ok

private def mkIdent (msg : String) (allowEmpty : Bool := false) : CommitOptions :=
  { message := msg, authorName := "Alice", authorEmail := "alice@example.org", allowEmpty }

private def checkStep (label : String) (w w' : WorldState) (op : StdOp) (out : StdOut)
    (env : Env := {}) : IO Unit :=
  check (step env w w' op out) s!"model rejected {label}"

private def expectOk {α : Type} (label : String) : Except GitError α → IO α
  | .ok v => pure v
  | .error e => fail s!"{label}: expected ok, got {repr e}"

private def expectErr {α : Type} (label : String) (want : GitError) : Except GitError α → IO Unit
  | .ok _ => fail s!"{label}: expected error {repr want}, got ok"
  | .error got => check (got == want) s!"{label}: expected error {repr want}, got {repr got}"

private def stepObserved {α : Type} (label : String) (cds others : Array ByteArray)
    (w : WorldState) (action : IO (Except GitError α)) (op : StdOp)
    (wrap : Except GitError α → StdOut) (env : Env := {}) : IO (Except GitError α × WorldState) := do
  let res ← action
  let w' ← snapshotWorld cds others
  checkStep label w w' op (wrap res) env
  pure (res, w')

private def defaultCd (path : ByteArray) (bare : Bool) : ByteArray :=
  if bare then path else joinStr path ".git"

private def pathExistsOnDisk (p : ByteArray) : IO Bool := do
  match ← LeanSwe.Io.Fs.lstat p with
  | .ok _ => pure true
  | .error _ => pure false

private def isDirOnDisk (p : ByteArray) : IO Bool := do
  match ← LeanSwe.Io.Fs.lstat p with
  | .ok (.dir ..) => pure true
  | _ => pure false

/-- Subprocess entrypoint executed under poisoned environment variables to verify public `LeanSwe.Io.Git` isolation. -/
def probeMain (args : List String) : IO UInt32 := do
  try
    match args with
    | [nonRepoStr, workRepoStr, commitOutStr] =>
      let nonRepo := nonRepoStr.toUTF8
      let workRepo := workRepoStr.toUTF8
      check ((← isRepo nonRepo) == .ok false) "probe isRepo ignores poisoned GIT_DIR"
      check ((← isRepo workRepo) == .ok true) "probe isRepo recognizes target repo"
      check ((← repoRoot workRepo) == .ok workRepo) "probe repoRoot ignores poisoned GIT_WORK_TREE"
      let st ← expectOk "probe status" (← status workRepo)
      check (st.contains { indexStatus := none, worktreeStatus := some .untracked, path := "sample.ign".toUTF8 })
        "probe status ignores XDG/global/env ignore files"
      expectOk "probe add" (← add workRepo #["sample.ign".toUTF8] false)
      let cOpts : CommitOptions := {
        message := "probe commit"
        authorName := "RealAlice"
        authorEmail := "real@example.org"
      }
      let cid ← expectOk "probe commit" (← commit workRepo cOpts)
      expectErr "probe localized add missing" .notFound
        (← add workRepo #["missing-under-locale".toUTF8] false)
      check ((← status workRepo) == .ok #[]) "probe status clean after commit"
      IO.FS.writeFile commitOutStr cid.hex
      pure 0
    | _ =>
      IO.eprintln "usage: leanswe-git-probe <non-repo> <work-repo> <commit-out>"
      pure 2
  catch e =>
    IO.eprintln e.toString
    pure 1

private def checkEnvSanitizationSubprocess (root : ByteArray) (mainBr : RefName) : IO Unit := do
  let probePath := ((← IO.appDir) / "leanswe-git-probe").toString.toUTF8
  let decoy := joinStr root "env-decoy"
  let work := joinStr root "env-work"
  let outside := joinStr root "env-outside"
  let xdg := joinStr root "env-xdg"
  let hooks := joinStr root "env-hooks"
  let ignoreFile := joinStr xdg "git/ignore"
  let commitOut := joinStr root "env-commit.txt"
  makeDir outside
  writeBytes ignoreFile "*.ign\n".toUTF8
  let hookFile := joinStr hooks "pre-commit"
  writeBytes hookFile "#!/bin/sh\nexit 1\n".toUTF8
  discard <| LeanSwe.Io.Fs.chmod hookFile 0o755
  let ignoreStr ← toPathStr ignoreFile
  let hooksStr ← toPathStr hooks
  writeBytes (joinStr xdg ".gitconfig")
    s!"[core]\n\texcludesFile = {ignoreStr}\n\thooksPath = {hooksStr}\n[commit]\n\tgpgsign = true\n".toUTF8
  expectOk "init env decoy" (← init decoy false (some mainBr))
  expectOk "init env work" (← init work false (some mainBr))
  writeBytes (joinStr work "sample.ign") "keep".toUTF8
  let decoySnap ← snapshotRawTree decoy ByteArray.empty
  let workCd := defaultCd work false
  let w0 ← snapshotWorld #[workCd] #[outside]
  let poisonedEnv : Array (ByteArray × ByteArray) := #[
    ("PATH".toUTF8, "/usr/bin:/bin".toUTF8),
    ("HOME".toUTF8, xdg),
    ("XDG_CONFIG_HOME".toUTF8, xdg),
    ("GIT_DIR".toUTF8, defaultCd decoy false),
    ("GIT_WORK_TREE".toUTF8, decoy),
    ("GIT_INDEX_FILE".toUTF8, joinStr decoy ".git/index"),
    ("GIT_CONFIG_PARAMETERS".toUTF8,
      s!"'core.excludesFile={ignoreStr}' 'commit.gpgsign=true' 'core.hooksPath={hooksStr}'".toUTF8),
    ("GIT_CONFIG_COUNT".toUTF8, "3".toUTF8),
    ("GIT_CONFIG_KEY_0".toUTF8, "core.excludesFile".toUTF8),
    ("GIT_CONFIG_VALUE_0".toUTF8, ignoreFile),
    ("GIT_CONFIG_KEY_1".toUTF8, "commit.gpgsign".toUTF8),
    ("GIT_CONFIG_VALUE_1".toUTF8, "true".toUTF8),
    ("GIT_CONFIG_KEY_2".toUTF8, "core.hooksPath".toUTF8),
    ("GIT_CONFIG_VALUE_2".toUTF8, hooks),
    ("GIT_AUTHOR_NAME".toUTF8, "SpoofAuthor".toUTF8),
    ("GIT_AUTHOR_EMAIL".toUTF8, "spoof@invalid".toUTF8),
    ("GIT_COMMITTER_NAME".toUTF8, "SpoofCommitter".toUTF8),
    ("GIT_COMMITTER_EMAIL".toUTF8, "spoof@invalid".toUTF8),
    ("LC_ALL".toUTF8, "fr_FR.UTF-8".toUTF8),
    ("LC_MESSAGES".toUTF8, "de_DE.UTF-8".toUTF8),
    ("LANG".toUTF8, "es_ES.UTF-8".toUTF8)
  ]
  let spec : LeanSwe.Io.Process.RunSpec := {
    program := probePath
    args := #[outside, work, commitOut]
    cwd := some "/".toUTF8
    env := some poisonedEnv
    timeoutMs := some 30000
  }
  match ← LeanSwe.Io.Process.run spec with
  | .error e => fail s!"env probe failed to launch: {repr e}"
  | .ok res =>
    let err := String.fromUTF8? res.stderr |>.getD "<binary>"
    check (res.status == .exited 0) s!"env probe failed ({repr res.status}): {err}"
  let decoySnapAfter ← snapshotRawTree decoy ByteArray.empty
  check (rawTreeEq decoySnap decoySnapAfter) "poisoned env probe left decoy repo untouched"
  let cidHex := (← IO.FS.readFile (← toPathStr commitOut)).trimAscii.toString
  let cid : CommitId := { hex := cidHex }
  let w1 ← snapshotWorld #[workCd] #[outside]
  let some repoState := w1.repos.get? workCd
    | fail "env work repo missing after probe"
  let some node := repoState.commits.get? cid
    | fail "env probe commit missing from object database"
  check (node.message == "probe commit" && node.authorName == "RealAlice" &&
      node.authorEmail == "real@example.org" && node.committerName == "RealAlice" &&
      node.committerEmail == "real@example.org")
    "env probe recorded caller message and independent committer fallback"
  check (w0.repos.get? workCd |>.isSome) "env work repo existed initially"

private def checkInvalidInputs (repo : ByteArray) (w : WorldState) : IO Unit := do
  let noTool : Env := { toolAvailable := false }
  let longPath := "/".toUTF8 ++ ByteArray.mk (Array.replicate 4096 0x61)
  let nulPath := "/tmp/a".toUTF8.push 0 ++ "b".toUTF8
  for p in #[ByteArray.empty, "rel/path".toUTF8, "/tmp/trail/".toUTF8, "/tmp//dup".toUTF8,
      "/tmp/./dot".toUTF8, "/tmp/../up".toUTF8, nulPath, longPath] do
    let resIso ← isRepo p
    expectErr "bad path isRepo" .invalidInput resIso
    checkStep "bad path isRepo" w w (.isRepo p {}) (.bool resIso) noTool
    let resInit ← init p
    expectErr "bad path init" .invalidInput resInit
    checkStep "bad path init" w w (.init p false none {}) (.unit resInit) noTool
  for s in #["", "-lead", "HEAD", "@", "a..b", "a@{b}", "a.lock", "a.lock/b", "a/.b",
      "a/", "/a", "a//b", "a b", "a~1", "a^1", "a:b", "a?b", "a*b", "a[b",
      "a\\b", "a.", "a\nb", "a\x00b", "a\x7fb"] do
    let ref : RefName := { raw := s }
    let res ← createBranch repo ref
    expectErr s!"bad ref {s}" .invalidInput res
    checkStep "bad ref" w w (.createBranch repo ref none false {}) (.unit res) noTool
  for rev in #["", "-opt", "^HEAD", "HEAD:file", "a..b", "a b", "café", "a\x00b", "a\nb"] do
    let res ← revParseCommit repo rev
    expectErr s!"bad rev {rev}" .invalidInput res
    checkStep "bad rev" w w (.revParseCommit repo rev {}) (.commit res) noTool
  let zero40 : CommitId := { hex := String.ofList (List.replicate 40 '0') }
  for h in #["", "1234", String.ofList (List.replicate 40 'A'),
      String.ofList (List.replicate 40 'g'), String.ofList (List.replicate 41 'a')] do
    let bad : CommitId := { hex := h }
    let res ← isAncestor repo bad zero40
    expectErr "bad commitId" .invalidInput res
    checkStep "bad commitId" w w (.isAncestor repo bad zero40 {}) (.bool res) noTool
  for rp in #[ByteArray.empty, "/abs".toUTF8, "trail/".toUTF8, "a//b".toUTF8,
      ".".toUTF8, "..".toUTF8, "a/../b".toUTF8, "a/./b".toUTF8, "a".toUTF8.push 0] do
    let res ← showFile? repo "HEAD" rp
    expectErr "bad relPath" .invalidInput res
    checkStep "bad relPath" w w (.showFile? repo "HEAD" rp {}) (.optBytes res) noTool
  expectErr "empty add without all" .invalidInput (← add repo #[] false)
  expectErr "add all with paths" .invalidInput (← add repo #["a.txt".toUTF8] true)
  for idStr in #["", "   ", ",", ":", ";", "<", ">", "\"", "\\", "'", "a\x00b"] do
    let co1 : CommitOptions := { message := "ok", authorName := idStr, authorEmail := "a@b" }
    expectErr "bad authorName" .invalidInput (← commit repo co1)
    let co2 : CommitOptions := { message := "ok", authorName := "a", authorEmail := idStr }
    expectErr "bad authorEmail" .invalidInput (← commit repo co2)
    let co3 : CommitOptions := {
      message := "ok", authorName := "a", authorEmail := "a@b", committerName? := some idStr
    }
    expectErr "bad committerName" .invalidInput (← commit repo co3)
  expectErr "empty commit message" .invalidInput (← commit repo (mkIdent ""))
  expectErr "nul commit message" .invalidInput (← commit repo (mkIdent "hi\x00there"))
  let wtPath := joinStr repo "wt-bad"
  expectErr "wt detach+newBranch" .invalidInput
    (← worktreeAdd repo { path := wtPath, newBranch? := some ⟨"b"⟩, detach := true })
  expectErr "wt all-none" .invalidInput (← worktreeAdd repo { path := wtPath })
  expectErr "maxOutputBytes=0" .invalidInput (← isRepo repo { maxOutputBytes := some 0 })
  expectErr "invalid path precedes timeoutMs=0" .invalidInput
    (← isRepo "rel".toUTF8 { timeoutMs := some 0 })

private def runDirectedDag (root : ByteArray) (mainBr : RefName) : IO Unit := do
  let dagRepo := joinStr root "dag-repo"
  let dagCd := defaultCd dagRepo false
  expectOk "init dagRepo" (← init dagRepo false (some mainBr))
  let idEnv : Array (ByteArray × ByteArray) := #[
    ("GIT_AUTHOR_NAME".toUTF8, "Alice".toUTF8),
    ("GIT_AUTHOR_EMAIL".toUTF8, "alice@example.org".toUTF8),
    ("GIT_COMMITTER_NAME".toUTF8, "Alice".toUTF8),
    ("GIT_COMMITTER_EMAIL".toUTF8, "alice@example.org".toUTF8)
  ]
  let mkDagCommit (msg file content : String) : IO CommitId := do
    writeBytes (joinStr dagRepo file) content.toUTF8
    expectOk s!"dag add {msg}" (← add dagRepo #[file.toUTF8] false)
    expectOk s!"dag commit {msg}" (← commit dagRepo (mkIdent msg))
  let baseCid ← mkDagCommit "base" "base.txt" "0"
  let leftCid ← mkDagCommit "left" "left.txt" "L"
  expectOk "dag branch right" (← switch dagRepo (.create ⟨"right"⟩ (some baseCid.hex) false))
  let rightCid ← mkDagCommit "right" "right.txt" "R"
  discard <| runRawGit dagRepo #["merge", "--no-ff", "-m", "mLeftParent", leftCid.hex] idEnv
  let mRight ← expectOk "dag rev mRight" (← revParseCommit dagRepo "HEAD")
  expectOk "dag switch main" (← switch dagRepo (.branch mainBr))
  discard <| runRawGit dagRepo #["merge", "--no-ff", "-m", "mRightParent", rightCid.hex] idEnv
  let mLeft ← expectOk "dag rev mLeft" (← revParseCommit dagRepo "HEAD")
  let w ← snapshotWorld #[dagCd] #[]
  let (mbCross, _) ← stepObserved "criss-cross mergeBase" #[dagCd] #[] w
    (mergeBase? dagRepo mLeft mRight) (.mergeBase? dagRepo mLeft mRight {}) Outcome.optCommit
  check mbCross.isOk s!"criss-cross mergeBase failed: {repr mbCross}"
  discard <| runRawGit dagRepo #["switch", "--orphan", "island"]
  let islandCid ← expectOk "island commit" (← commit dagRepo (mkIdent "island" true))
  check ((← mergeBase? dagRepo baseCid islandCid) == .ok none) "disjoint mergeBase is none"
  check ((← isAncestor dagRepo baseCid islandCid) == .ok false) "disjoint isAncestor is false"

private def runDirectedEdgeCases (root : ByteArray) (mainBr : RefName) : IO Unit := do
  -- File/directory conflict transitions and switch tree parity when cur != tgt.
  let dfRepo := joinStr root "df-repo"
  let dfCd := defaultCd dfRepo false
  let cds := #[dfCd]
  expectOk "init df" (← init dfRepo false (some mainBr))
  writeBytes (joinStr dfRepo "a/b") "ab".toUTF8
  expectOk "df add dir" (← add dfRepo #[] true)
  let dirCid ← expectOk "df commit dir" (← commit dfRepo (mkIdent "dir"))
  discard <| runRawGit dfRepo #["switch", "--orphan", "filebr"]
  writeBytes (joinStr dfRepo "a") "fa".toUTF8
  expectOk "df add file" (← add dfRepo #[] true)
  let fileCid ← expectOk "df commit file" (← commit dfRepo (mkIdent "file"))
  discard <| runRawGit dfRepo #["switch", "--orphan", "emptybr"]
  let emptyCid ← expectOk "df commit empty" (← commit dfRepo (mkIdent "empty" true))
  expectOk "df to dir" (← switch dfRepo (.detach dirCid.hex))
  writeBytes (joinStr dfRepo "a/untracked") "u".toUTF8
  let wDf1 ← snapshotWorld cds #[]
  let (resDf1, _) ← stepObserved "switch dir+untracked -> file" cds #[] wDf1
    (switch dfRepo (.detach fileCid.hex) false)
    (.switch dfRepo (.detach fileCid.hex) false {}) Outcome.unit
  expectErr "switch dir+untracked -> file" .dirtyWorktree resDf1
  let (resHr1, _) ← stepObserved "reset hard dir+untracked -> file" cds #[] wDf1
    (reset dfRepo .hard fileCid.hex) (.reset dfRepo .hard fileCid.hex {}) Outcome.unit
  expectOk "reset hard dir+untracked -> file" resHr1
  expectOk "df to empty" (← switch dfRepo (.detach emptyCid.hex))
  writeBytes (joinStr dfRepo "a") "ufile".toUTF8
  let wDf2 ← snapshotWorld cds #[]
  let (resDf2, _) ← stepObserved "switch empty+untracked -> dir" cds #[] wDf2
    (switch dfRepo (.detach dirCid.hex) false)
    (.switch dfRepo (.detach dirCid.hex) false {}) Outcome.unit
  expectErr "switch empty+untracked -> dir" .dirtyWorktree resDf2
  let (resHr2, _) ← stepObserved "reset hard empty+untracked -> dir" cds #[] wDf2
    (reset dfRepo .hard dirCid.hex) (.reset dfRepo .hard dirCid.hex {}) Outcome.unit
  expectOk "reset hard empty+untracked -> dir" resHr2
  -- Index matches target while worktree differs (modified or deleted), and index matches current while worktree is deleted.
  let swRepo := joinStr root "sw-parity"
  let swCd := defaultCd swRepo false
  expectOk "init sw" (← init swRepo false (some mainBr))
  writeBytes (joinStr swRepo "p") "1".toUTF8
  expectOk "sw add 1" (← add swRepo #[] true)
  let swOne ← expectOk "sw c1" (← commit swRepo (mkIdent "one"))
  writeBytes (joinStr swRepo "p") "2".toUTF8
  expectOk "sw add 2" (← add swRepo #[] true)
  let swTwo ← expectOk "sw c2" (← commit swRepo (mkIdent "two"))
  for (lbl, wtVal?) in #[("staged tgt, wt modified", some "3".toUTF8), ("staged tgt, wt deleted", none)] do
    expectOk s!"reset {lbl}" (← reset swRepo .hard swOne.hex)
    writeBytes (joinStr swRepo "p") "2".toUTF8
    expectOk s!"stage {lbl}" (← add swRepo #["p".toUTF8] false)
    match wtVal? with
    | some v => writeBytes (joinStr swRepo "p") v
    | none => unlinkFile (joinStr swRepo "p")
    let wPre ← snapshotWorld #[swCd] #[]
    let (res, _) ← stepObserved lbl #[swCd] #[] wPre
      (switch swRepo (.detach swTwo.hex) false)
      (.switch swRepo (.detach swTwo.hex) false {}) Outcome.unit
    expectOk lbl res
  expectOk "reset staged cur wt deleted" (← reset swRepo .hard swOne.hex)
  unlinkFile (joinStr swRepo "p")
  let wDel ← snapshotWorld #[swCd] #[]
  let (resDel, _) ← stepObserved "staged cur, wt deleted" #[swCd] #[] wDel
    (switch swRepo (.detach swTwo.hex) false)
    (.switch swRepo (.detach swTwo.hex) false {}) Outcome.unit
  expectOk "staged cur, wt deleted" resDel
  -- Spoofed paths in stderr and missing-ODB gitlink blob lookup.
  let spoofFileOne := joinStr root "did not match any"
  let spoofFileTwo := joinStr root "foo 'bar' did not match any"
  writeBytes spoofFileOne "x".toUTF8
  writeBytes spoofFileTwo "x".toUTF8
  expectErr "init spoof file one" .alreadyExists (← init spoofFileOne)
  expectErr "init spoof file two" .alreadyExists (← init spoofFileTwo)
  expectErr "add spoof cannot change" .notFound
    (← add swRepo #["cannot change to 'x': not a directory".toUTF8] false)
  expectErr "worktreeRemove spoof cannot change" .notFound
    (← worktreeRemove swRepo (joinStr root "cannot change to 'x': not a directory") false)
  expectErr "add spoof not a repo" .notFound
    (← add swRepo #["not a git repository".toUTF8] false)
  check ((← showFile? swRepo swOne.hex "cannot change to 'x'".toUTF8) == .ok none)
    "showFile? spoof cannot change returns none"
  let spRepo := joinStr root "spoof-dirty"
  expectOk "init spoof-dirty" (← init spRepo false (some mainBr))
  writeBytes (joinStr spRepo "already exists.txt") "1".toUTF8
  expectOk "add spoof-dirty 1" (← add spRepo #[] true)
  let spOne ← expectOk "commit spoof-dirty 1" (← commit spRepo (mkIdent "s1"))
  writeBytes (joinStr spRepo "already exists.txt") "2".toUTF8
  expectOk "add spoof-dirty 2" (← add spRepo #[] true)
  discard <| expectOk "commit spoof-dirty 2" (← commit spRepo (mkIdent "s2"))
  writeBytes (joinStr spRepo "already exists.txt") "dirty".toUTF8
  expectErr "switch dirty file named already exists.txt" .dirtyWorktree
    (← switch spRepo (.detach spOne.hex) false)
  let glRepo := joinStr root "gitlink-repo"
  expectOk "init gitlink" (← init glRepo false (some mainBr))
  let missingOid := String.ofList (List.replicate 40 '1')
  discard <| runRawGit glRepo #["update-index", "--add", "--cacheinfo", s!"160000,{missingOid},submod"]
  let glCid ← expectOk "commit gitlink" (← commit glRepo (mkIdent "gitlink"))
  check ((← showFile? glRepo glCid.hex "submod".toUTF8) == .ok none)
    "showFile? on gitlink absent from object store returns none"
  -- Non-commit tree and blob OIDs map to .notFound.
  let treeHex := (← decodeUtf8 "tree oid" (trimLf (← runRawGit swRepo #["rev-parse", s!"{swOne.hex}^" ++ "{tree}"])) )
  let blobHex := (← decodeUtf8 "blob oid" (trimLf (← runRawGit swRepo #["rev-parse", s!"{swOne.hex}:p"])) )
  expectErr "revParseCommit tree" .notFound (← revParseCommit swRepo treeHex)
  expectErr "revParseCommit blob" .notFound (← revParseCommit swRepo blobHex)
  expectErr "switch detach tree" .notFound (← switch swRepo (.detach treeHex))
  expectErr "switch detach blob" .notFound (← switch swRepo (.detach blobHex))
  expectErr "diffNameStatus tree" .notFound (← diffNameStatus swRepo treeHex)
  -- Unborn orphan behavior, reset on non-bare commonDir, worktreeAdd edge cases, empty dir and .git add.
  let unbEmpty := joinStr root "unborn-empty"
  let unbEmptyCd := defaultCd unbEmpty false
  expectOk "init unborn empty" (← init unbEmpty false (some mainBr))
  let unbWt := joinStr root "unborn-empty-wt"
  let unbWtOpts : WorktreeAddOptions := { path := unbWt, newBranch? := some ⟨"side"⟩ }
  let wUe ← snapshotWorld #[unbEmptyCd] #[unbWt]
  let (resUe, _) ← stepObserved "worktreeAdd -b on empty unborn repo" #[unbEmptyCd] #[unbWt] wUe
    (worktreeAdd unbEmpty unbWtOpts) (.worktreeAdd unbEmpty unbWtOpts {}) Outcome.unit
  expectOk "worktreeAdd -b on empty unborn repo" resUe
  expectOk "unborn setup switch main" (← switch swRepo (.branch mainBr))
  discard <| runRawGit swRepo #["switch", "--orphan", "unborn-branch"]
  let wOrph ← snapshotWorld #[swCd] #[]
  let badOrphWt : WorktreeAddOptions := { path := joinStr root "orph-wt", newBranch? := some ⟨"newunb"⟩ }
  let (resOrph, _) ← stepObserved "worktreeAdd -b on orphan with existing branches" #[swCd] #[] wOrph
    (worktreeAdd swRepo badOrphWt) (.worktreeAdd swRepo badOrphWt {}) Outcome.unit
  expectErr "worktreeAdd -b on orphan with existing branches" .notFound resOrph
  let (resUnbReset, _) ← stepObserved "unborn switch -C existing branch" #[swCd] #[] wOrph
    (switch swRepo (.create mainBr none true) false)
    (.switch swRepo (.create mainBr none true) false {}) Outcome.unit
  expectOk "unborn switch -C existing branch" resUnbReset
  expectOk "restore swRepo after unborn switch -C" (← reset swRepo .hard swTwo.hex)
  let wAfterRestore ← snapshotWorld #[swCd] #[]
  let (resDualSw, _) ← stepObserved "switch -c existing with missing startPoint" #[swCd] #[] wAfterRestore
    (switch swRepo (.create mainBr (some "no-such-ref") false) false)
    (.switch swRepo (.create mainBr (some "no-such-ref") false) false {}) Outcome.unit
  expectErr "switch -c existing with missing startPoint" .notFound resDualSw
  let dotGitWt := joinStr root "dotgit-wt"
  let wSw ← snapshotWorld #[swCd] #[dotGitWt, spoofFileOne]
  let dotGitOpts : WorktreeAddOptions := { path := dotGitWt, detach := true }
  let (resDgWt, wSw) ← stepObserved "worktreeAdd from .git commonDir" #[swCd] #[dotGitWt, spoofFileOne] wSw
    (worktreeAdd swCd dotGitOpts) (.worktreeAdd swCd dotGitOpts {}) Outcome.unit
  expectOk "worktreeAdd from .git commonDir" resDgWt
  let badFileAnc : WorktreeAddOptions := { path := joinStr spoofFileOne "sub", detach := true }
  let (resAnc, wSw) ← stepObserved "worktreeAdd under plain file" #[swCd] #[dotGitWt, spoofFileOne] wSw
    (worktreeAdd swRepo badFileAnc) (.worktreeAdd swRepo badFileAnc {}) Outcome.unit
  expectErr "worktreeAdd under plain file" .alreadyExists resAnc
  let badWtFile : WorktreeAddOptions := { path := joinStr swRepo "p", detach := true }
  let (resWtf, _) ← stepObserved "worktreeAdd on worktree file" #[swCd] #[dotGitWt, spoofFileOne] wSw
    (worktreeAdd swRepo badWtFile) (.worktreeAdd swRepo badWtFile {}) Outcome.unit
  expectErr "worktreeAdd on worktree file" .alreadyExists resWtf
  -- Prunable linked worktree removed without force.
  writeBytes (joinStr dotGitWt "staged.txt") "s".toUTF8
  expectOk "stage in soon-pruned wt" (← add dotGitWt #["staged.txt".toUTF8] false)
  discard <| LeanSwe.Io.TempDir.removeTree dotGitWt
  let wPrune ← snapshotWorld #[swCd] #[]
  let (resPrune, _) ← stepObserved "worktreeRemove prunable unforced" #[swCd] #[] wPrune
    (worktreeRemove swRepo dotGitWt false) (.worktreeRemove swRepo dotGitWt false {}) Outcome.unit
  expectOk "worktreeRemove prunable unforced" resPrune
  -- Non-bare commonDir reset semantics: soft and mixed succeed, hard fails with .notARepo.
  let wRst ← snapshotWorld #[swCd] #[]
  let (resDgSoft, wRst) ← stepObserved ".git reset soft" #[swCd] #[] wRst
    (reset swCd .soft swOne.hex) (.reset swCd .soft swOne.hex {}) Outcome.unit
  expectOk ".git reset soft" resDgSoft
  let (resDgMix, wRst) ← stepObserved ".git reset mixed" #[swCd] #[] wRst
    (reset swCd .mixed swTwo.hex) (.reset swCd .mixed swTwo.hex {}) Outcome.unit
  expectOk ".git reset mixed" resDgMix
  let (resDgHard, _) ← stepObserved ".git reset hard" #[swCd] #[] wRst
    (reset swCd .hard swOne.hex) (.reset swCd .hard swOne.hex {}) Outcome.unit
  expectErr ".git reset hard" .notARepo resDgHard
  -- Empty directory and .git path handling in add, plus discovery under missing/file/.git/objects.
  makeDir (joinStr swRepo "empty-sub")
  let linkCheck := joinStr root "link-check"
  expectOk "add link-check wt" (← worktreeAdd swRepo { path := linkCheck, detach := true })
  let wAdd ← snapshotWorld #[swCd] #[spoofFileOne]
  for (lbl, dir, pathArg, wantOk) in #[
      ("add empty dir", swRepo, "empty-sub".toUTF8, true),
      ("add .git", swRepo, ".git".toUTF8, true),
      ("add .git/HEAD main", swRepo, ".git/HEAD".toUTF8, true),
      ("add .git/HEAD linked", linkCheck, ".git/HEAD".toUTF8, false)] do
    let (res, _) ← stepObserved lbl #[swCd] #[spoofFileOne] wAdd
      (add dir #[pathArg] false) (.add dir #[pathArg] false {}) Outcome.unit
    if wantOk then expectOk lbl res else expectErr lbl .notFound res
  for (lbl, p, wantRepo, wantErr?) in #[
      ("discover missing subdir", joinStr swRepo "absent-dir", false, some GitError.notFound),
      ("discover wt file child", joinStr swRepo "p/child", false, some .notARepo),
      ("discover plain file child", joinStr spoofFileOne "child", false, some .notARepo),
      ("discover .git/objects", joinStr swCd "objects", true, some .notARepo)] do
    let (resIs, _) ← stepObserved s!"{lbl} isRepo" #[swCd] #[spoofFileOne] wAdd
      (isRepo p) (.isRepo p {}) Outcome.bool
    check (resIs == .ok wantRepo) s!"{lbl}: got {repr resIs}"
    if let some we := wantErr? then
      let (resRr, _) ← stepObserved s!"{lbl} repoRoot" #[swCd] #[spoofFileOne] wAdd
        (repoRoot p) (.repoRoot p {}) Outcome.bytes
      expectErr s!"{lbl} repoRoot" we resRr
  -- Init edge cases: file ancestor, worktree file, linked worktree re-init, non-empty directory, and .git bare conversion.
  expectErr "init under plain file" .alreadyExists (← init (joinStr spoofFileOne "sub"))
  expectErr "init on wt file" .alreadyExists (← init (joinStr swRepo "p"))
  let (resReinitLink, _) ← stepObserved "reinit linked worktree" #[swCd] #[spoofFileOne] wAdd
    (init linkCheck false none) (.init linkCheck false none {}) Outcome.unit
  expectOk "reinit linked worktree" resReinitLink
  let neInit := joinStr root "init-nonempty"
  let neCd := defaultCd neInit false
  writeBytes (joinStr neInit "preexisting.txt") "hello".toUTF8
  let wNe ← snapshotWorld #[neCd] #[neInit]
  let (resNe, _) ← stepObserved "init non-empty dir" #[neCd] #[neInit] wNe
    (init neInit false (some mainBr)) (.init neInit false (some mainBr) {}) Outcome.unit
  expectOk "init non-empty dir" resNe
  let convRepo := joinStr root "conv-bare"
  let convCd := defaultCd convRepo false
  expectOk "init convRepo" (← init convRepo false (some mainBr))
  let wConv ← snapshotWorld #[convCd] #[]
  let (resConv, _) ← stepObserved "init --bare on non-bare .git" #[convCd] #[] wConv
    (init convCd true none) (.init convCd true none {}) Outcome.unit
  expectOk "init --bare on non-bare .git" resConv
  -- Direct bare-repo branch force-update, unforced worktreeAdd, and HEAD branch deletion.
  let bareOps := joinStr root "bare-ops"
  discard <| runRawGit root #["clone", "--bare", ← toPathStr swRepo, ← toPathStr bareOps]
  let bareWt := joinStr root "bare-ops-wt"
  let bareCds := #[bareOps]
  let wBare ← snapshotWorld bareCds #[bareWt]
  let bareObj := joinStr bareOps "objects"
  let (resBareObj, _) ← stepObserved "bare/objects isRepo" bareCds #[bareWt] wBare
    (isRepo bareObj) (.isRepo bareObj {}) Outcome.bool
  check (resBareObj == .ok true) "bare/objects is a repo"
  let bareWtOpts : WorktreeAddOptions := { path := bareWt, target? := some mainBr.raw }
  let (resBwt, wBare) ← stepObserved "bare worktreeAdd HEAD branch unforced" bareCds #[bareWt] wBare
    (worktreeAdd bareOps bareWtOpts) (.worktreeAdd bareOps bareWtOpts {}) Outcome.unit
  expectOk "bare worktreeAdd HEAD branch unforced" resBwt
  let (_, wBare) ← stepObserved "remove bare worktree" bareCds #[bareWt] wBare
    (worktreeRemove bareOps bareWt true) (.worktreeRemove bareOps bareWt true {}) Outcome.unit
  let (resBforce, wBare) ← stepObserved "bare createBranch -f HEAD" bareCds #[] wBare
    (createBranch bareOps mainBr (some swOne.hex) true)
    (.createBranch bareOps mainBr (some swOne.hex) true {}) Outcome.unit
  expectOk "bare createBranch -f HEAD" resBforce
  let (resBdel, wBare) ← stepObserved "bare deleteBranch HEAD" bareCds #[] wBare
    (deleteBranch bareOps mainBr false) (.deleteBranch bareOps mainBr false {}) Outcome.unit
  expectOk "bare deleteBranch HEAD" resBdel
  check ((← headState bareOps) == .ok (.attached mainBr none)) "bare HEAD becomes unborn after deletion"
  check (wBare.repos.get? bareOps |>.isSome) "bare repo remains tracked"
  -- Model checks: CommitNode metadata mismatch rejected and withWorktree ok-body + cleanup throw arm.
  let some swState := wSw.repos.get? swCd | fail "swState missing"
  let some origNode := swState.commits.get? swOne | fail "swOne missing"
  let badNode := { origNode with message := "tampered" }
  let badWorld := { wSw with repos := wSw.repos.insert swCd { swState with commits := swState.commits.insert swOne badNode } }
  check (!step {} wSw badWorld ((.revParseCommit swRepo "HEAD" {}) : StdOp) ((.commit (.ok swTwo)) : StdOut))
    "worldEq distinguishes CommitNode metadata"

private def findAmbiguousPrefix4 (repo : ByteArray) : IO String := do
  let mut stream := ""
  for i in [0:1024] do
    stream := stream ++
      s!"commit refs/heads/main\nmark :{i + 1}\ncommitter A <a@b> {1700000000 + i} +0000\ndata 5\nm{i + 1000}\n"
    if i > 0 then
      stream := stream ++ s!"from :{i}\n"
  let spec : LeanSwe.Io.Process.RunSpec := {
    program := "/usr/bin/git".toUTF8
    args := #["-C".toUTF8, repo, "fast-import".toUTF8, "--quiet".toUTF8]
    cwd := some "/".toUTF8
    env := some plumbingEnv
    stdin := stream.toUTF8
    timeoutMs := some 30000
  }
  match ← LeanSwe.Io.Process.run spec with
  | .ok res =>
    if res.status != .exited 0 then
      fail "fast-import failed for ambiguous prefix regression"
  | .error e => fail s!"fast-import process error: {repr e}"
  let out ← runRawGit repo #["rev-list", "HEAD"]
  let mut seen : Std.HashMap String Unit := {}
  for rawLine in (String.fromUTF8? out |>.getD "").splitOn "\n" do
    let pfx := String.ofList (rawLine.toList.take 4)
    if pfx.length == 4 then
      if seen.contains pfx then
        return pfx
      seen := seen.insert pfx ()
  fail "failed to produce ambiguous 4-char commit prefix"

private def runDirectedUnbornCollisions (root : ByteArray) (mainBr : RefName) : IO Unit := do
  let packUnb := joinStr root "pack-unborn"
  let packUnbCd := defaultCd packUnb false
  let packUnbSide := joinStr root "pack-unborn-side"
  expectOk "init packUnb" (← init packUnb false (some ⟨"pp"⟩))
  expectOk "worktreeAdd packUnbSide"
    (← worktreeAdd packUnb { path := packUnbSide, newBranch? := some ⟨"pp/good"⟩ })
  writeBytes (joinStr packUnbSide "side.txt") "side\n".toUTF8
  expectOk "add packUnbSide" (← add packUnbSide #["side.txt".toUTF8])
  let packUnbCid ← expectOk "commit packUnbSide" (← commit packUnbSide (mkIdent "pack side"))
  writeBytes (joinStr packUnb "staged.txt") "staged\n".toUTF8
  writeBytes (joinStr packUnb "untracked.txt") "keep\n".toUTF8
  let wPackUnbEmpty ← snapshotWorld #[packUnbCd] #[]
  let (resPackEmpty, _) ← stepObserved "loose commit unborn pp empty" #[packUnbCd] #[] wPackUnbEmpty
    (commit packUnb (mkIdent "pack unborn empty"))
    (.commit packUnb (mkIdent "pack unborn empty") {}) Outcome.commit
  expectErr "loose commit unborn pp empty" .nothingToCommit resPackEmpty
  expectOk "add packUnb staged" (← add packUnb #["staged.txt".toUTF8])
  let wPackUnbLoose ← snapshotWorld #[packUnbCd] #[]
  for mode in #[ResetMode.soft, .mixed, .hard] do
    let (resRst, _) ← stepObserved s!"loose reset unborn pp {repr mode}" #[packUnbCd] #[] wPackUnbLoose
      (reset packUnb mode packUnbCid.hex)
      (.reset packUnb mode packUnbCid.hex {}) Outcome.unit
    expectErr s!"loose reset unborn pp {repr mode}" .alreadyExists resRst
  let (resLooseCommit, _) ← stepObserved "loose commit unborn pp staged" #[packUnbCd] #[] wPackUnbLoose
    (commit packUnb (mkIdent "pack unborn staged"))
    (.commit packUnb (mkIdent "pack unborn staged") {}) Outcome.commit
  expectErr "loose commit unborn pp staged" .alreadyExists resLooseCommit
  discard <| runRawGit packUnb #["pack-refs", "--all", "--prune"]
  let wPackUnb ← snapshotWorld #[packUnbCd] #[]
  let (resPackCommit, _) ← stepObserved "packed commit unborn pp" #[packUnbCd] #[] wPackUnb
    (commit packUnb (mkIdent "pack unborn" true))
    (.commit packUnb (mkIdent "pack unborn" true) {}) Outcome.commit
  expectErr "packed commit unborn pp" .alreadyExists resPackCommit
  for mode in #[ResetMode.soft, .mixed, .hard] do
    let (resRst, _) ← stepObserved s!"packed reset unborn pp {repr mode}" #[packUnbCd] #[] wPackUnb
      (reset packUnb mode packUnbCid.hex)
      (.reset packUnb mode packUnbCid.hex {}) Outcome.unit
    expectErr s!"packed reset unborn pp {repr mode}" .alreadyExists resRst
  for (mode, expected) in #[(ResetMode.soft, GitError.alreadyExists), (.mixed, .alreadyExists), (.hard, .notARepo)] do
    let (resDgRst, _) ← stepObserved s!"dotgit reset unborn pp {repr mode}" #[packUnbCd] #[] wPackUnb
      (reset packUnbCd mode packUnbCid.hex)
      (.reset packUnbCd mode packUnbCid.hex {}) Outcome.unit
    expectErr s!"dotgit reset unborn pp {repr mode}" expected resDgRst
  let packChild := joinStr root "pack-unborn-child"
  let packChildCd := defaultCd packChild false
  let packChildSide := joinStr root "pack-unborn-child-side"
  expectOk "init packChild" (← init packChild false (some ⟨"main/sub"⟩))
  expectOk "worktreeAdd packChildSide"
    (← worktreeAdd packChild { path := packChildSide, newBranch? := some mainBr })
  let packChildCid ← expectOk "commit packChildSide" (← commit packChildSide (mkIdent "child side" true))
  writeBytes (joinStr packChild "keep.txt") "keep\n".toUTF8
  expectOk "add packChild keep" (← add packChild #["keep.txt".toUTF8])
  let wChildLoose ← snapshotWorld #[packChildCd] #[]
  let (resChildLoose, _) ← stepObserved "loose reset unborn main/sub hard" #[packChildCd] #[] wChildLoose
    (reset packChild .hard packChildCid.hex)
    (.reset packChild .hard packChildCid.hex {}) Outcome.unit
  expectErr "loose reset unborn main/sub hard" .alreadyExists resChildLoose
  discard <| runRawGit packChild #["pack-refs", "--all", "--prune"]
  let wChildPacked ← snapshotWorld #[packChildCd] #[]
  let (resChildPacked, _) ← stepObserved "packed reset unborn main/sub hard" #[packChildCd] #[] wChildPacked
    (reset packChild .hard packChildCid.hex)
    (.reset packChild .hard packChildCid.hex {}) Outcome.unit
  expectErr "packed reset unborn main/sub hard" .alreadyExists resChildPacked
  let (resChildCommit, _) ← stepObserved "packed commit unborn main/sub" #[packChildCd] #[] wChildPacked
    (commit packChild (mkIdent "child unborn"))
    (.commit packChild (mkIdent "child unborn") {}) Outcome.commit
  expectErr "packed commit unborn main/sub" .alreadyExists resChildCommit
  let packBare := joinStr root "pack-unborn-bare"
  let packBareWt := joinStr root "pack-unborn-bare-wt"
  expectOk "init packBare" (← init packBare true (some ⟨"pp"⟩))
  expectOk "worktreeAdd packBareWt"
    (← worktreeAdd packBare { path := packBareWt, newBranch? := some ⟨"pp/good"⟩ })
  let packBareCid ← expectOk "commit packBareWt" (← commit packBareWt (mkIdent "bare side" true))
  let wBareUnb ← snapshotWorld #[packBare] #[]
  for (mode, expected) in #[(ResetMode.soft, GitError.alreadyExists), (.mixed, .notARepo), (.hard, .notARepo)] do
    let (resBareRst, _) ← stepObserved s!"bare reset unborn pp {repr mode}" #[packBare] #[] wBareUnb
      (reset packBare mode packBareCid.hex)
      (.reset packBare mode packBareCid.hex {}) Outcome.unit
    expectErr s!"bare reset unborn pp {repr mode}" expected resBareRst
  let (resBareCommit, _) ← stepObserved "bare commit unborn pp" #[packBare] #[] wBareUnb
    (commit packBare (mkIdent "bare unborn" true))
    (.commit packBare (mkIdent "bare unborn" true) {}) Outcome.commit
  expectErr "bare commit unborn pp" .notARepo resBareCommit

private def toUpperAsciiHex (s : String) : String :=
  s.map fun c => if 'a' ≤ c && c ≤ 'f' then Char.ofNat (c.toNat - 0x20) else c

private def runDirectedBlockedWorktreeNewBranch (root : ByteArray) (mainBr : RefName) : IO Unit := do
  let repo := joinStr root "wt-blk-repo"
  let repoCd := defaultCd repo false
  let otherNonBare := joinStr root "wt-blk-nonbare"
  let otherBare := joinStr root "wt-blk-bare"
  let blkFile := joinStr root "wt-blk-file"
  let blkUnderFile := joinStr blkFile "sub"
  let blkNonEmpty := joinStr root "wt-blk-nonempty"
  let blkEmpty := joinStr root "wt-blk-empty"
  let blkLive := joinStr root "wt-blk-live"
  let blkMissing := joinStr root "wt-blk-missing"
  expectOk "init blocked worktree repo" (← init repo false (some mainBr))
  discard <| expectOk "commit blocked worktree base" (← commit repo (mkIdent "base" true))
  expectOk "init sibling non-bare repo" (← init otherNonBare false (some mainBr))
  expectOk "init sibling bare repo" (← init otherBare true (some mainBr))
  writeBytes blkFile "x".toUTF8
  makeDir blkNonEmpty
  writeBytes (joinStr blkNonEmpty "keep") "x".toUTF8
  makeDir blkEmpty
  expectOk "add live blocker worktree" (← worktreeAdd repo { path := blkLive, detach := true })
  expectOk "add missing blocker worktree" (← worktreeAdd repo { path := blkMissing, detach := true })
  IO.FS.removeDirAll (← toPathStr blkMissing)
  let cds := #[repoCd, defaultCd otherNonBare false, otherBare]
  let others := #[blkFile, blkNonEmpty, blkEmpty]
  let w ← snapshotWorld cds others
  for (lbl, path, br) in #[
      ("regular file", blkFile, "blk-br-file"),
      ("path under regular file", blkUnderFile, "blk-br-under"),
      ("non-empty dir", blkNonEmpty, "blk-br-nonempty"),
      ("live worktree", blkLive, "blk-br-live"),
      ("non-bare repo", otherNonBare, "blk-br-nonbare"),
      ("bare repo", otherBare, "blk-br-bare"),
      ("missing registered worktree", blkMissing, "blk-br-missing")] do
    let wtOpts : WorktreeAddOptions := { path, newBranch? := some ⟨br⟩ }
    let (res, _) ← stepObserved s!"worktreeAdd -b blocked by {lbl}" cds others w
      (worktreeAdd repo wtOpts) (.worktreeAdd repo wtOpts {}) Outcome.unit
    expectErr s!"worktreeAdd -b blocked by {lbl}" .alreadyExists res
  let existingOnEmpty : WorktreeAddOptions := { path := blkEmpty, newBranch? := some mainBr }
  let (resExistEmpty, _) ← stepObserved "worktreeAdd -b existing branch preserves empty dir"
    cds others w (worktreeAdd repo existingOnEmpty)
    (.worktreeAdd repo existingOnEmpty {}) Outcome.unit
  expectErr "worktreeAdd -b existing branch preserves empty dir" .alreadyExists resExistEmpty
  check (← isDirOnDisk blkEmpty) "empty target directory remains on existing-branch rejection"
  let unbMain := joinStr root "wt-blk-unb-main"
  let unbCd := defaultCd unbMain false
  let unbSide := joinStr root "wt-blk-unb-side"
  let unbFree := joinStr root "wt-blk-unb-free"
  expectOk "init blocked unborn peer repo" (← init unbMain false (some mainBr))
  expectOk "add side worktree on unborn peer repo"
    (← worktreeAdd unbMain { path := unbSide, newBranch? := some ⟨"side"⟩ })
  let sideCid ← expectOk "commit side worktree" (← commit unbSide (mkIdent "side" true))
  let wUnb ← snapshotWorld #[unbCd] #[blkFile, unbFree]
  let blockedForce : WorktreeAddOptions := { path := blkFile, newBranch? := some mainBr, force := true }
  let (resForceBlk, _) ← stepObserved "worktreeAdd --force -b unborn peer blocked by file"
    #[unbCd] #[blkFile, unbFree] wUnb
    (worktreeAdd unbSide blockedForce) (.worktreeAdd unbSide blockedForce {}) Outcome.unit
  expectErr "worktreeAdd --force -b unborn peer blocked by file" .alreadyExists resForceBlk
  check ((← headState unbMain) == .ok (.attached mainBr none))
    "peer HEAD stays unborn when forced worktreeAdd -b hits blocked path"
  let freeForce : WorktreeAddOptions := { path := unbFree, newBranch? := some mainBr, force := true }
  let (resForceOk, _) ← stepObserved "worktreeAdd --force -b unborn peer on free path"
    #[unbCd] #[blkFile, unbFree] wUnb
    (worktreeAdd unbSide freeForce) (.worktreeAdd unbSide freeForce {}) Outcome.unit
  expectOk "worktreeAdd --force -b unborn peer on free path" resForceOk
  check ((← headState unbMain) == .ok (.attached mainBr (some sideCid)))
    "peer HEAD materializes when forced worktreeAdd -b succeeds"

private def runDirectedUncappedUnitMutations (root : ByteArray) (mainBr : RefName) : IO Unit := do
  let tight : GitOptions := { maxOutputBytes := some 4 }
  let repo := joinStr root "tight-unit-repo"
  let repoCd := defaultCd repo false
  let wtPath := joinStr root "tight-unit-wt"
  let scopedPath := joinStr root "tight-unit-scoped"
  let br : RefName := ⟨"tight-br"⟩
  let tracked := "note.txt".toUTF8
  let cds := #[repoCd]
  let others := #[repo, wtPath, scopedPath]
  let w0 ← snapshotWorld cds others
  let (resInit, _) ← stepObserved "tight cap init" cds others w0
    (init repo false (some mainBr) tight) (.init repo false (some mainBr) tight) Outcome.unit
  expectOk "tight cap init" resInit
  writeBytes (joinBytes repo tracked) "v1".toUTF8
  let w2 ← snapshotWorld cds others
  let (resAddAll, w3) ← stepObserved "tight cap add all" cds others w2
    (add repo #[] true tight) (.add repo #[] true tight) Outcome.unit
  expectOk "tight cap add all" resAddAll
  let (resCommit, w4) ← stepObserved "tight cap unit commit" cds others w3
    (commit repo (mkIdent "base") tight) (.commit repo (mkIdent "base") tight) Outcome.commit
  let baseCid ← expectOk "tight cap unit commit" resCommit
  let (resCb, _) ← stepObserved "tight cap createBranch" cds others w4
    (createBranch repo br none false tight)
    (.createBranch repo br none false tight) Outcome.unit
  expectOk "tight cap createBranch" resCb
  writeBytes (joinBytes repo tracked) "v2".toUTF8
  let w6 ← snapshotWorld cds others
  let (resSwCarry, w7) ← stepObserved "tight cap switch carry-over" cds others w6
    (switch repo (.branch br) false tight) (.switch repo (.branch br) false tight) Outcome.unit
  expectOk "tight cap switch carry-over" resSwCarry
  let (resSwDet, w8) ← stepObserved "tight cap switch detach" cds others w7
    (switch repo (.detach baseCid.hex) true tight)
    (.switch repo (.detach baseCid.hex) true tight) Outcome.unit
  expectOk "tight cap switch detach" resSwDet
  let (resSwMain, w9) ← stepObserved "tight cap switch main" cds others w8
    (switch repo (.branch mainBr) false tight)
    (.switch repo (.branch mainBr) false tight) Outcome.unit
  expectOk "tight cap switch main" resSwMain
  let (resDel, w10) ← stepObserved "tight cap deleteBranch" cds others w9
    (deleteBranch repo br false tight) (.deleteBranch repo br false tight) Outcome.unit
  expectOk "tight cap deleteBranch" resDel
  let wtOpts : WorktreeAddOptions := { path := wtPath, detach := true }
  let (resWtAdd, w11) ← stepObserved "tight cap worktreeAdd" cds others w10
    (worktreeAdd repo wtOpts tight) (.worktreeAdd repo wtOpts tight) Outcome.unit
  expectOk "tight cap worktreeAdd" resWtAdd
  let (resWtRm, w12) ← stepObserved "tight cap worktreeRemove" cds others w11
    (worktreeRemove repo wtPath true tight) (.worktreeRemove repo wtPath true tight) Outcome.unit
  expectOk "tight cap worktreeRemove" resWtRm
  let scopedOpts : WorktreeAddOptions := { path := scopedPath, detach := true }
  let preRef ← IO.mkRef (none : Option WorldState)
  let resScoped ← withWorktree repo scopedOpts tight fun p => do
    preRef.set (some (← snapshotWorld cds others))
    check (← isDirOnDisk p) "tight cap withWorktree creates directory"
    pure "ok"
  check (resScoped == .ok "ok") s!"tight cap withWorktree: got {repr resScoped}"
  check (!(← pathExistsOnDisk scopedPath)) "tight cap withWorktree removes directory"
  let pre? ← preRef.get
  let w13 ← snapshotWorld cds others
  let trace : WithWorktreeTrace String String := {
    calls := if pre?.isSome then 1 else 0
    path? := if pre?.isSome then some scopedPath else none
    pre?
    post := pre?.getD w12
    result? := if pre?.isSome then some (.ok "ok") else none
  }
  checkStep "tight cap withWorktree" w12 w13
    (.withWorktree repo scopedOpts tight {} trace) (.withWorktree (.ok "ok"))
  let capEnv : Env := { outputLimitHit := true }
  let emptyTrace : WithWorktreeTrace String String := {
    calls := 0, path? := none, pre? := none, post := w12, result? := none
  }
  for (lbl, wPre, op) in #[
      ("init fresh", w0, (Op.init repo false (some mainBr) tight : Op String String)),
      ("init freshOnNonBare", w12, .init repo true none tight),
      ("add", w2, .add repo #[] true tight),
      ("createBranch", w4, .createBranch repo br none false tight),
      ("deleteBranch", w9, .deleteBranch repo br false tight),
      ("switch", w6, .switch repo (.branch br) false tight),
      ("reset", w4, .reset repo .soft baseCid.hex tight),
      ("worktreeAdd", w10, .worktreeAdd repo wtOpts tight),
      ("worktreeRemove", w11, .worktreeRemove repo wtPath true tight)] do
    check (!step capEnv wPre wPre op (.unit (.error .outputTooLarge)))
      s!"model rejects outputTooLarge for {lbl}"
  check (!step capEnv w12 w12 (.withWorktree repo scopedOpts tight capEnv emptyTrace)
      (.withWorktree (.err .outputTooLarge)))
    "model rejects outputTooLarge for withWorktree add"
  check (!step {} w12 w12 (.withWorktree repo scopedOpts tight capEnv trace)
      (.withWorktree (.err .outputTooLarge)))
    "model rejects outputTooLarge for withWorktree cleanup"
  check (step capEnv w3 w3 (Op.commit repo (mkIdent "base") tight : Op String String)
      (.commit (.error .outputTooLarge)))
    "model still allows outputTooLarge for commit"

private def runDirectedRevPrecedence (root : ByteArray) (mainBr : RefName) : IO Unit := do
  let repo := joinStr root "rev-prec-repo"
  let repoCd := defaultCd repo false
  let bare := joinStr root "rev-prec-bare"
  let wtHex := joinStr root "rev-prec-wt-hex"
  let wtRhm := joinStr root "rev-prec-wt-rhm"
  let wtMiss := joinStr root "rev-prec-wt-miss"
  expectOk "init rev-prec repo" (← init repo false (some mainBr))
  expectOk "init rev-prec bare" (← init bare true (some mainBr))
  let h1 ← expectOk "commit rev-prec h1" (← commit repo (mkIdent "h1" true))
  let h2 ← expectOk "commit rev-prec h2" (← commit repo (mkIdent "h2" true))
  let fake40 := "0123456789abcdef0123456789abcdef01234567"
  let fake64 := "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
  let upFull := toUpperAsciiHex h1.hex
  let pfxLen := if (h1.hex.take 8).toString == (h2.hex.take 8).toString then 12 else 8
  let shortLower := (h1.hex.take pfxLen).toString
  let shortUpper := toUpperAsciiHex shortLower
  for (brName, target) in #[
      (h1.hex, h2.hex),
      ("refs/heads/main", h1.hex),
      ("heads/main", h1.hex),
      ("refs/heads/only", h1.hex),
      ("heads/only2", h1.hex),
      (fake40, h2.hex),
      (fake64, h2.hex)] do
    discard <| runRawGit repo #["update-ref", s!"refs/heads/{brName}", target]
  let cds := #[repoCd, bare]
  let others := #[wtHex, wtRhm, wtMiss]
  let mut w ← snapshotWorld cds others
  for (lbl, rev, want) in #[
      ("full lower hex beats branch", h1.hex, Except.ok h1),
      ("full upper hex beats branch", upFull, .ok h1),
      ("upper short hex resolves", shortUpper, .ok h1),
      ("missing full 40-hex beats branch", fake40, .error .notFound),
      ("64-hex branch resolves in SHA-1 repo", fake64, .ok h2),
      ("refs/heads/ beats literal branch", "refs/heads/main", .ok h2),
      ("refs/heads/ falls back to literal branch", "refs/heads/only", .ok h1),
      ("heads/ beats literal branch", "heads/main", .ok h2),
      ("heads/ falls back to literal branch", "heads/only2", .ok h1)] do
    let (res, w') ← stepObserved s!"revParseCommit {lbl}" cds others w
      (revParseCommit repo rev) (.revParseCommit repo rev {}) Outcome.commit
    check (res == want) s!"revParseCommit {lbl}: got {repr res}, want {repr want}"
    w := w'
  for (lbl, brName, rev, wantHead) in #[
      ("full lower hex", "cb-hex", h1.hex, h1),
      ("full upper hex", "cb-up", upFull, h1),
      ("refs/heads/main", "cb-rhm", "refs/heads/main", h2),
      ("heads/main", "cb-hm", "heads/main", h2)] do
    let br : RefName := ⟨brName⟩
    let (res, w') ← stepObserved s!"createBranch {lbl}" cds others w
      (createBranch repo br (some rev)) (.createBranch repo br (some rev) false {}) Outcome.unit
    expectOk s!"createBranch {lbl}" res
    check ((← revParseCommit repo s!"refs/heads/{brName}") == .ok wantHead)
      s!"createBranch {lbl} target commit"
    w := w'
  let (resCbMiss, w') ← stepObserved "createBranch missing full 40-hex" cds others w
    (createBranch repo ⟨"cb-miss"⟩ (some fake40))
    (.createBranch repo ⟨"cb-miss"⟩ (some fake40) false {}) Outcome.unit
  expectErr "createBranch missing full 40-hex" .notFound resCbMiss
  w := w'
  for (lbl, target, wantHs) in #[
      ("create full hex", SwitchTarget.create ⟨"sw-hex"⟩ (some h1.hex) false, HeadState.attached ⟨"sw-hex"⟩ (some h1)),
      ("create refs/heads/main", .create ⟨"sw-rhm"⟩ (some "refs/heads/main") false, .attached ⟨"sw-rhm"⟩ (some h2)),
      ("create heads/main", .create ⟨"sw-hm"⟩ (some "heads/main") false, .attached ⟨"sw-hm"⟩ (some h2)),
      ("detach full hex", .detach h1.hex, .detached h1),
      ("detach refs/heads/main", .detach "refs/heads/main", .detached h2),
      ("detach heads/main", .detach "heads/main", .detached h2)] do
    let (res, wNext) ← stepObserved s!"switch {lbl}" cds others w
      (switch repo target) (.switch repo target false {}) Outcome.unit
    expectOk s!"switch {lbl}" res
    check ((← headState repo) == .ok wantHs) s!"switch {lbl} headState"
    w := wNext
  let (resBareDet, wNext) ← stepObserved "switch detach bare stays notARepo" cds others w
    (switch bare (.detach "no-such-rev")) (.switch bare (.detach "no-such-rev") false {}) Outcome.unit
  expectErr "switch detach bare stays notARepo" .notARepo resBareDet
  w := wNext
  for (lbl, wtPath, brName, rev, wantCid) in #[
      ("full hex", wtHex, "wt-hex", h1.hex, h1),
      ("refs/heads/main", wtRhm, "wt-rhm", "refs/heads/main", h2)] do
    let wtOpts : WorktreeAddOptions := { path := wtPath, newBranch? := some ⟨brName⟩, target? := some rev }
    let (res, wStep) ← stepObserved s!"worktreeAdd -b {lbl}" cds others w
      (worktreeAdd repo wtOpts) (.worktreeAdd repo wtOpts {}) Outcome.unit
    expectOk s!"worktreeAdd -b {lbl}" res
    check ((← headState wtPath) == .ok (.attached ⟨brName⟩ (some wantCid)))
      s!"worktreeAdd -b {lbl} headState"
    w := wStep
  let wtMissOpts : WorktreeAddOptions := { path := wtMiss, detach := true, target? := some fake40 }
  let (resWtMiss, _) ← stepObserved "worktreeAdd detach missing full 40-hex" cds others w
    (worktreeAdd repo wtMissOpts) (.worktreeAdd repo wtMissOpts {}) Outcome.unit
  expectErr "worktreeAdd detach missing full 40-hex" .notFound resWtMiss
  let cShort1 : CommitId := ⟨"abcdef1200000000000000000000000000000001"⟩
  let cShort2 : CommitId := ⟨"1234567800000000000000000000000000000002"⟩
  let rWithShort : RepoState := {
    mainPath := "/rshort".toUTF8
    commits := ({} : Std.HashMap CommitId CommitNode)
      |>.insert cShort1 {}
      |>.insert cShort2 {}
    branches := ({} : Std.HashMap RefName CommitId).insert ⟨"abcdef12"⟩ cShort2
    worktrees := ({} : Std.HashMap ByteArray WorktreeState).insert "/rshort".toUTF8 { head := .detached cShort2 }
  }
  check (resolveRev rWithShort none "abcdef12" == some cShort2)
    "short lowercase hex branch beats commit prefix"
  check (resolveRev rWithShort none "ABCDEF12" == some cShort1)
    "unmatched uppercase short hex prefix resolves commit"
  let c256 : CommitId := ⟨"abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789"⟩
  let r256 : RepoState := {
    mainPath := "/r256".toUTF8
    commits := ({} : Std.HashMap CommitId CommitNode).insert c256 {}
    branches := ({} : Std.HashMap RefName CommitId)
      |>.insert ⟨fake40⟩ c256
      |>.insert ⟨fake64⟩ c256
    worktrees := ({} : Std.HashMap ByteArray WorktreeState).insert "/r256".toUTF8 { head := .detached c256 }
  }
  check (resolveRev r256 none fake40 == some c256) "40-hex branch resolves in SHA-256 model repo"
  check (resolveRev r256 none fake64 == none) "missing 64-hex shadows branch in SHA-256 model repo"

private def runDirectedAmbiguousHeadDefaults (root : ByteArray) (mainBr : RefName) : IO Unit := do
  let repo := joinStr root "amb-head-repo"
  let repoCd := defaultCd repo false
  let bare := joinStr root "amb-head-bare"
  let bareUnb := joinStr root "amb-head-bare-unb"
  let unborn := joinStr root "amb-head-unborn"
  let nonRepo := joinStr root "amb-head-nonrepo"
  let orphWt := joinStr root "amb-head-orph"
  let wtExp := joinStr root "amb-head-wt-exp"
  let wtDef := joinStr root "amb-head-wt-def"
  let wtTag := joinStr root "amb-head-wt-tag"
  let filePath := joinStr repo "f.txt"
  makeDir nonRepo
  expectOk "init amb-head repo" (← init repo false (some mainBr))
  expectOk "init amb-head bare-unb" (← init bareUnb true (some mainBr))
  expectOk "init amb-head unborn" (← init unborn false (some mainBr))
  writeBytes filePath "v1".toUTF8
  expectOk "stage amb-head v1" (← add repo #[] true)
  let h1 ← expectOk "commit amb-head h1" (← commit repo (mkIdent "h1"))
  writeBytes filePath "v2".toUTF8
  expectOk "stage amb-head v2" (← add repo #[] true)
  let h2 ← expectOk "commit amb-head h2" (← commit repo (mkIdent "h2"))
  for (brName, target) in #[
      ("refs/heads/main", h1.hex),
      ("heads/main", h1.hex),
      ("tagged", h1.hex)] do
    discard <| runRawGit repo #["update-ref", s!"refs/heads/{brName}", target]
  for (lbl, sym, cbName, swName) in #[
      ("refs/heads/main", "refs/heads/refs/heads/main", "cb-rhm", "sw-rhm"),
      ("heads/main", "refs/heads/heads/main", "cb-hm", "sw-hm")] do
    discard <| runRawGit repo #["symbolic-ref", "HEAD", sym]
    let w ← snapshotWorld #[repoCd] #[]
    let cb : RefName := ⟨cbName⟩
    let (resCb, w1) ← stepObserved s!"createBranch default HEAD on {lbl}" #[repoCd] #[] w
      (createBranch repo cb none) (.createBranch repo cb none false {}) Outcome.unit
    expectOk s!"createBranch default HEAD on {lbl}" resCb
    check ((← revParseCommit repo s!"refs/heads/{cbName}") == .ok h1)
      s!"createBranch default HEAD on {lbl} points to h1"
    let sw : RefName := ⟨swName⟩
    let (resSw, _) ← stepObserved s!"switch -c default HEAD on {lbl}" #[repoCd] #[] w1
      (switch repo (.create sw none false)) (.switch repo (.create sw none false) false {}) Outcome.unit
    expectOk s!"switch -c default HEAD on {lbl}" resSw
    check ((← headState repo) == .ok (.attached sw (some h1)))
      s!"switch -c default HEAD on {lbl} headState"
  discard <| runRawGit repo #["symbolic-ref", "HEAD", "refs/heads/refs/heads/main"]
  discard <| runRawGit repo #["reset", "--hard", h1.hex]
  writeBytes filePath "dirty".toUTF8
  expectOk "switch --force -c default HEAD preserves dirty file"
    (← switch repo (.create ⟨"sw-dirty-keep"⟩ none false) true)
  check ((← IO.FS.readBinFile (← toPathStr filePath)) == "dirty".toUTF8)
    "dirty file preserved on switch --force -c without startPoint"
  check ((← headState repo) == .ok (.attached ⟨"sw-dirty-keep"⟩ (some h1)))
    "switch --force -c without startPoint attaches at h1"
  discard <| runRawGit repo #["reset", "--hard", h1.hex]
  discard <| runPlumbing #["clone".toUTF8, "-q".toUTF8, "--bare".toUTF8, repo, bare]
  discard <| runRawGit bare #["update-ref", "refs/heads/refs/heads/main", h1.hex]
  discard <| runRawGit bare #["symbolic-ref", "HEAD", "refs/heads/refs/heads/main"]
  expectOk "bare createBranch default HEAD on refs/heads/main"
    (← createBranch bare ⟨"bare-cb-rhm"⟩ none)
  check ((← revParseCommit bare "refs/heads/bare-cb-rhm") == .ok h1)
    "bare createBranch default HEAD points to h1"
  expectErr "bare unborn createBranch default HEAD" .notFound (← createBranch bareUnb ⟨"x"⟩ none)
  expectErr "unborn createBranch default HEAD" .notFound (← createBranch unborn ⟨"x"⟩ none)
  expectErr "non-repo createBranch default HEAD" .notARepo (← createBranch nonRepo ⟨"x"⟩ none)
  expectErr "bare switch -c default HEAD" .notARepo (← switch bare (.create ⟨"x"⟩ none false))
  discard <| runRawGit repo #["tag", "tagged", h2.hex]
  discard <| runRawGit repo #["symbolic-ref", "HEAD", "refs/heads/tagged"]
  expectOk "createBranch default HEAD on tag-shadowed branch"
    (← createBranch repo ⟨"cb-tagged"⟩ none)
  check ((← revParseCommit repo "refs/heads/cb-tagged") == .ok h1)
    "createBranch default HEAD on tag-shadowed branch points to h1"
  expectOk "switch -c default HEAD on tag-shadowed branch"
    (← switch repo (.create ⟨"sw-tagged"⟩ none false))
  check ((← headState repo) == .ok (.attached ⟨"sw-tagged"⟩ (some h1)))
    "switch -c default HEAD on tag-shadowed branch headState"
  discard <| runRawGit repo #["worktree", "add", "-q", "--orphan", "-b", "orph",
    ← toPathStr orphWt]
  discard <| runRawGit repo #["update-ref", "refs/heads/HEAD", h2.hex]
  discard <| runRawGit repo #["symbolic-ref", "HEAD", "refs/heads/tagged"]
  expectOk "switch -c attached born HEAD with refs/heads/HEAD"
    (← switch repo (.create ⟨"sw-att-head"⟩ none false))
  check ((← headState repo) == .ok (.attached ⟨"sw-att-head"⟩ (some h1)))
    "switch -c attached born HEAD ignores refs/heads/HEAD"
  discard <| runRawGit repo #["update-ref", "--no-deref", "HEAD", h1.hex]
  expectOk "createBranch detached HEAD with refs/heads/HEAD"
    (← createBranch repo ⟨"cb-det-head"⟩ none)
  check ((← revParseCommit repo "refs/heads/cb-det-head") == .ok h1)
    "createBranch detached HEAD ignores refs/heads/HEAD"
  expectOk "switch -c detached HEAD with refs/heads/HEAD"
    (← switch repo (.create ⟨"sw-det-head"⟩ none false))
  check ((← headState repo) == .ok (.attached ⟨"sw-det-head"⟩ (some h1)))
    "switch -c detached HEAD ignores refs/heads/HEAD"
  expectErr "unborn orphan createBranch with refs/heads/HEAD" .notFound
    (← createBranch orphWt ⟨"orph-cb"⟩ none)
  expectOk "unborn orphan switch -c with refs/heads/HEAD"
    (← switch orphWt (.create ⟨"orph-sw"⟩ none false))
  check ((← runRawGit orphWt #["symbolic-ref", "HEAD"]) == "refs/heads/orph-sw\n".toUTF8)
    "unborn orphan switch -c moves symbolic HEAD"
  check ((← runRawGit repo #["for-each-ref", "--format=%(refname)", "refs/heads/orph-sw"]).isEmpty)
    "unborn orphan switch -c stays unborn despite refs/heads/HEAD"
  expectOk "worktreeAdd -b explicit target with refs/heads/HEAD"
    (← worktreeAdd repo { path := wtExp, newBranch? := some ⟨"wt-head-exp"⟩, target? := some h1.hex })
  check ((← headState wtExp) == .ok (.attached ⟨"wt-head-exp"⟩ (some h1)))
    "worktreeAdd -b explicit target headState with refs/heads/HEAD"
  expectOk "worktreeAdd -b default HEAD with refs/heads/HEAD"
    (← worktreeAdd repo { path := wtDef, newBranch? := some ⟨"wt-head-def"⟩ })
  check ((← headState wtDef) == .ok (.attached ⟨"wt-head-def"⟩ (some h1)))
    "worktreeAdd -b default HEAD headState with refs/heads/HEAD"
  discard <| runRawGit repo #["update-ref", "-d", "refs/heads/HEAD"]
  discard <| runRawGit repo #["update-ref", "refs/tags/HEAD", h2.hex]
  expectOk "worktreeAdd -b explicit target with refs/tags/HEAD"
    (← worktreeAdd repo { path := wtTag, newBranch? := some ⟨"wt-head-tag"⟩, target? := some h1.hex })
  check ((← headState wtTag) == .ok (.attached ⟨"wt-head-tag"⟩ (some h1)))
    "worktreeAdd -b explicit target headState with refs/tags/HEAD"

private def identCrudBytes : Array UInt8 :=
  (Array.range 32).map (fun n => UInt8.ofNat (n + 1)) ++
    #[0x22, 0x27, 0x2C, 0x3A, 0x3B, 0x3C, 0x3E, 0x5C]

private def runDirectedIdentValidation (root : ByteArray) (mainBr : RefName) : IO Unit := do
  let repo := joinStr root "ident-validation"
  let cd := defaultCd repo false
  expectOk "init ident repo" (← init repo false (some mainBr))
  let mut w ← snapshotWorld #[cd] #[]
  let mkSlotOpts (slot : Nat) (idStr : String) : String × CommitOptions :=
    match slot with
    | 0 => ("authorName", { message := "ok", authorName := idStr, authorEmail := "a@b", allowEmpty := true })
    | 1 => ("authorEmail", { message := "ok", authorName := "a", authorEmail := idStr, allowEmpty := true })
    | 2 => ("committerName", { message := "ok", authorName := "a", authorEmail := "a@b", committerName? := some idStr, allowEmpty := true })
    | _ => ("committerEmail", { message := "ok", authorName := "a", authorEmail := "a@b", committerEmail? := some idStr, allowEmpty := true })
  for sample in #[" Alice ", ",Alice,", "Alice\nBob", "A<B>"] do
    for slot in [:4] do
      let (label, co) := mkSlotOpts slot sample
      let (res, _) ← stepObserved s!"ident sample reject {label} {repr sample}" #[cd] #[] w
        (commit repo co) (.commit repo co {}) Outcome.commit
      expectErr s!"ident sample reject {label} {repr sample}" .invalidInput res
  let mut rejected : Array String := #[""]
  for b in identCrudBytes do
    let ch := String.ofList [Char.ofNat b.toNat]
    rejected := rejected.push ch |>.push (ch ++ "A") |>.push ("A" ++ ch)
  for b in (#[0x00, 0x0A, 0x3C, 0x3E] : Array UInt8) do
    let ch := String.ofList [Char.ofNat b.toNat]
    rejected := rejected.push ("A" ++ ch ++ "B")
  let nonchars := (Array.range 32).map (· + 0xFDD0) ++
    (Array.range 17).flatMap (fun p => #[(p <<< 16) ||| 0xFFFE, (p <<< 16) ||| 0xFFFF])
  for cp in nonchars do
    let ch := String.ofList [Char.ofNat cp]
    rejected := rejected.push ch |>.push ("é" ++ ch) |>.push ("A" ++ ch ++ "B")
  for bad in rejected do
    for slot in [:4] do
      let (label, co) := mkSlotOpts slot bad
      let res ← commit repo co
      expectErr s!"ident byte reject {label} {repr bad}" .invalidInput res
      checkStep s!"ident byte reject {label} {repr bad}" w w (.commit repo co {}) (.commit res)
  let wAfterReject ← snapshotWorld #[cd] #[]
  let (_, sampleCo) := mkSlotOpts 0 " Alice "
  checkStep "ident rejections leave repo unchanged" w wAfterReject
    (.commit repo sampleCo {}) (.commit (.error .invalidInput))
  let mut allInteriorChars : List Char := []
  let mut accepted : Array String := #[
    "Alice Smith", "O'Brien", "Doe, Jane", "Dr. A. B.", "a.b@example.org",
    ".", ".lead", "trail.", "A:B;C\"D\\E'F,G.H", "A  B",
    "\x7f", "\x7fA", "A\x7f", "A\x7fB", "A\tB", "A\rB", "A\x01B", "A\x1fB",
    "é", "José García", "田中太郎", "🚀",
    String.ofList [Char.ofNat 0xFDCF],
    String.ofList [Char.ofNat 0xFDF0],
    String.ofList [Char.ofNat 0xFFFD],
    String.ofList [Char.ofNat 0x1FFFD],
    String.ofList [Char.ofNat 0x10FFFD]
  ]
  for n in [:127] do
    let b := UInt8.ofNat (n + 1)
    let c := Char.ofNat b.toNat
    if !identCrudBytes.contains b then
      accepted := accepted.push (String.ofList [c])
    if b != 0x0A && b != 0x3C && b != 0x3E then
      allInteriorChars := allInteriorChars ++ [c]
  accepted := accepted.push ("A" ++ String.ofList allInteriorChars ++ "B")
  for h : i in [:accepted.size] do
    let s := accepted[i]
    let co : CommitOptions := {
      message := s!"ident-{i}"
      authorName := s
      authorEmail := s
      committerName? := some s
      committerEmail? := some s
      allowEmpty := true
    }
    let (res, w') ← stepObserved s!"ident accept {repr s}" #[cd] #[] w
      (commit repo co) (.commit repo co {}) Outcome.commit
    discard <| expectOk s!"ident accept {repr s}" res
    w := w'
  let fallbackCo : CommitOptions := {
    message := "ident-fallback"
    authorName := "Dr. José O'Brien, Jr."
    authorEmail := "jose.obrien@example.org"
    allowEmpty := true
  }
  let (resFb, _) ← stepObserved "ident accept fallback" #[cd] #[] w
    (commit repo fallbackCo) (.commit repo fallbackCo {}) Outcome.commit
  discard <| expectOk "ident accept fallback" resFb

private def runDirectedRuntimeGuardRegressions (root : ByteArray) (mainBr : RefName) : IO Unit := do
  runDirectedBlockedWorktreeNewBranch root mainBr
  runDirectedUncappedUnitMutations root mainBr
  runDirectedRevPrecedence root mainBr
  runDirectedAmbiguousHeadDefaults root mainBr
  runDirectedIdentValidation root mainBr

private def runDirectedRegressions (root : ByteArray) (mainBr : RefName) : IO Unit := do
  let unbPeer := joinStr root "unborn-peer"
  let unbPeerCd := defaultCd unbPeer false
  let unbSide := joinStr root "unborn-peer-side"
  let unbClash := joinStr root "unborn-peer-clash"
  expectOk "init unborn peer" (← init unbPeer false (some mainBr))
  expectOk "add unborn peer side" (← worktreeAdd unbPeer { path := unbSide, newBranch? := some ⟨"side"⟩ })
  let sideCid ← expectOk "commit unborn peer side" (← commit unbSide (mkIdent "side-init" true))
  let clashOpts : WorktreeAddOptions := { path := unbClash, newBranch? := some mainBr }
  let wClash ← snapshotWorld #[unbPeerCd] #[unbClash]
  let (resClash, wClashAfter) ← stepObserved "worktreeAdd -b targeting peer unborn branch"
    #[unbPeerCd] #[unbClash] wClash
    (worktreeAdd unbSide clashOpts) (.worktreeAdd unbSide clashOpts {}) Outcome.unit
  expectErr "worktreeAdd -b targeting peer unborn branch" .branchInUse resClash
  let peerHead? := ((wClashAfter.repos.get? unbPeerCd).bind (·.worktrees.get? unbPeer)).map (·.head)
  check (peerHead? == some (.attached mainBr none)) "peer HEAD remains unborn after rejected worktreeAdd"
  let pruneRepo := joinStr root "prune-indexed-dir"
  let pruneCd := defaultCd pruneRepo false
  expectOk "init prune repo" (← init pruneRepo false (some mainBr))
  writeBytes (joinStr pruneRepo "sub/gamma.txt") "g".toUTF8
  expectOk "prune repo add" (← add pruneRepo #[] true)
  discard <| expectOk "prune repo commit" (← commit pruneRepo (mkIdent "with-sub"))
  discard <| runRawGit pruneRepo #["switch", "--orphan", "prune-empty"]
  let pruneEmptyCid ← expectOk "prune repo empty commit" (← commit pruneRepo (mkIdent "empty" true))
  expectOk "prune repo switch back" (← switch pruneRepo (.branch mainBr))
  unlinkFile (joinStr pruneRepo "sub/gamma.txt")
  let wPruneDir ← snapshotWorld #[pruneCd] #[]
  let (resPruneDir, _) ← stepObserved "switch prunes empty dir vacated from index" #[pruneCd] #[] wPruneDir
    (switch pruneRepo (.detach pruneEmptyCid.hex) false)
    (.switch pruneRepo (.detach pruneEmptyCid.hex) false {}) Outcome.unit
  expectOk "switch prunes empty dir vacated from index" resPruneDir
  check (!(← pathExistsOnDisk (joinStr pruneRepo "sub"))) "switch pruned vacated parent directory"
  expectOk "prune repo switch back for hard reset" (← switch pruneRepo (.branch mainBr))
  unlinkFile (joinStr pruneRepo "sub/gamma.txt")
  let wPruneReset ← snapshotWorld #[pruneCd] #[]
  let (resPruneReset, _) ← stepObserved "reset hard prunes empty dir vacated from index" #[pruneCd] #[] wPruneReset
    (reset pruneRepo .hard pruneEmptyCid.hex)
    (.reset pruneRepo .hard pruneEmptyCid.hex {}) Outcome.unit
  expectOk "reset hard prunes empty dir vacated from index" resPruneReset
  check (!(← pathExistsOnDisk (joinStr pruneRepo "sub"))) "reset hard pruned vacated parent directory"
  expectErr "add spoof newline fatal" .notFound
    (← add unbSide #["x\nfatal: not a git repository".toUTF8] false)
  expectErr "add spoof quote newline fatal" .notFound
    (← add unbSide #["x'\nfatal: not a git repository".toUTF8] false)
  check ((← showFile? unbSide sideCid.hex "x\nfatal: not a git repository".toUTF8) == .ok none)
    "showFile? spoof newline fatal returns none"
  check ((← showFile? unbSide sideCid.hex "x'\nfatal: not a git repository".toUTF8) == .ok none)
    "showFile? spoof quote newline fatal returns none"
  let nlFile := joinStr root "file\nfatal: not a git repository"
  writeBytes nlFile "x".toUTF8
  expectErr "worktreeAdd spoof newline fatal" .alreadyExists
    (← worktreeAdd unbSide { path := nlFile, detach := true })
  expectErr "worktreeRemove spoof newline fatal" .notFound
    (← worktreeRemove unbSide (joinStr root "wt\nfatal: not a git repository") false)
  let nlDirtyWt := joinStr root "dirtywt\nfatal: not a git repository"
  let nlDirtyBr : RefName := ⟨"nl-dirty"⟩
  expectOk "add dirty newline worktree"
    (← worktreeAdd unbSide { path := nlDirtyWt, newBranch? := some nlDirtyBr })
  writeBytes (joinStr nlDirtyWt "untracked.txt") "u".toUTF8
  let wNlDirty ← snapshotWorld #[unbPeerCd] #[]
  let (resNlDirtyRm, _) ← stepObserved "worktreeRemove dirty newline worktree"
    #[unbPeerCd] #[] wNlDirty
    (worktreeRemove unbSide nlDirtyWt false)
    (.worktreeRemove unbSide nlDirtyWt false {}) Outcome.unit
  expectErr "worktreeRemove dirty newline worktree" .dirtyWorktree resNlDirtyRm
  let nlDupPath := joinStr root "dup-nl-dirty"
  let nlDupOpts : WorktreeAddOptions := { path := nlDupPath, target? := some nlDirtyBr.raw }
  let wNlDup ← snapshotWorld #[unbPeerCd] #[nlDupPath]
  let (resNlDup, _) ← stepObserved "worktreeAdd branch checked out at newline path"
    #[unbPeerCd] #[nlDupPath] wNlDup
    (worktreeAdd unbSide nlDupOpts)
    (.worktreeAdd unbSide nlDupOpts {}) Outcome.unit
  expectErr "worktreeAdd branch checked out at newline path" .branchInUse resNlDup
  expectErr "switch branch checked out at newline path" .branchInUse
    (← switch unbSide (.branch nlDirtyBr))
  let nlHintWt := joinStr root "hintwt\nhint: note\nfatal: not a git repository"
  expectOk "add hint-newline dirty worktree"
    (← worktreeAdd unbSide { path := nlHintWt, newBranch? := some ⟨"nl-hint"⟩ })
  writeBytes (joinStr nlHintWt "u.txt") "u".toUTF8
  expectErr "worktreeRemove dirty worktree with embedded hint and fatal" .dirtyWorktree
    (← worktreeRemove unbSide nlHintWt false)
  let nlMain := joinStr root "mainwt\nfatal: not a git repository"
  let nlMainCd := defaultCd nlMain false
  expectOk "init newline main repo" (← init nlMain false (some mainBr))
  discard <| expectOk "commit newline main repo" (← commit nlMain (mkIdent "nl-main" true))
  let wNlMain ← snapshotWorld #[nlMainCd] #[]
  let (resNlMainRm, _) ← stepObserved "worktreeRemove newline main working tree"
    #[nlMainCd] #[] wNlMain
    (worktreeRemove nlMain nlMain false)
    (.worktreeRemove nlMain nlMain false {}) Outcome.unit
  expectErr "worktreeRemove newline main working tree" .branchInUse resNlMainRm
  let ambBr : RefName := ⟨"nl-amb"⟩
  let ambWt := joinStr root "ambwt\nfatal: not a git repository"
  expectOk "add ambiguous branch newline worktree"
    (← worktreeAdd unbSide { path := ambWt, newBranch? := some ambBr })
  discard <| runRawGit unbSide #["tag", ambBr.raw]
  expectErr "worktreeAdd ambiguous branch checked out at newline path" .branchInUse
    (← worktreeAdd unbSide { path := joinStr root "dup-nl-amb", target? := some ambBr.raw })
  expectErr "switch ambiguous branch checked out at newline path" .branchInUse
    (← switch unbSide (.branch ambBr))
  expectErr "worktreeAdd ambiguous target on existing newline file" .alreadyExists
    (← worktreeAdd unbSide { path := nlFile, target? := some ambBr.raw, detach := true })
  let hexBr : RefName := ⟨sideCid.hex⟩
  let hexWt := joinStr root "hexwt\nfatal: not a git repository"
  expectOk "add oid-named branch newline worktree"
    (← worktreeAdd unbSide { path := hexWt, newBranch? := some hexBr })
  expectErr "switch oid-named branch checked out at newline path" .branchInUse
    (← switch unbSide (.branch hexBr))
  expectErr "worktreeAdd oid-named branch checked out at newline path" .branchInUse
    (← worktreeAdd unbSide { path := joinStr root "dup-nl-hex", target? := some hexBr.raw })
  check ((← showFile? unbSide sideCid.hex "x'\nfatal: not a git repository".toUTF8) == .ok none)
    "showFile? missing quote newline path with ambiguous oid branch returns none"
  let badGitDir := joinStr root "badgf'\nfatal: not a git repository"
  writeBytes (joinStr badGitDir ".git") "invalid".toUTF8
  expectErr "init bad gitfile newline path stays commandFailed" .commandFailed
    (← init badGitDir false (some mainBr))
  let badDerefDir := joinStr root "badderef\nx: expected commit type, but the object dereferences to y"
  writeBytes (joinStr badDerefDir ".git") "invalid".toUTF8
  expectErr "init bad gitfile deref spoof stays commandFailed" .commandFailed
    (← init badDerefDir false (some mainBr))
  let prunSpoofWt := joinStr root "prun' already exists\nfatal: x"
  expectOk "add worktree for missing-registered spoof"
    (← worktreeAdd unbSide { path := prunSpoofWt, detach := true })
  IO.FS.removeDirAll (← toPathStr prunSpoofWt)
  expectErr "worktreeAdd missing registered spoof stays commandFailed" .commandFailed
    (← worktreeAdd unbSide { path := prunSpoofWt, detach := true })
  expectErr "worktreeAdd detached on unborn repo with newline path" .notFound
    (← worktreeAdd unbPeer { path := joinStr root "unbwt\nfatal: not a git repository", detach := true })
  let ambOidRepo := joinStr root "amb-oid-repo"
  let ambOidCd := defaultCd ambOidRepo false
  let ambWtDet := joinStr root "amb-wt-det"
  let ambWtBare := joinStr root "amb-wt-bare"
  let ambWtNew := joinStr root "amb-wt-new"
  let ambOthers := #[ambWtDet, ambWtBare, ambWtNew]
  expectOk "init amb-oid repo" (← init ambOidRepo false (some mainBr))
  let ambPfx ← findAmbiguousPrefix4 ambOidRepo
  let mut wAmb ← snapshotWorld #[ambOidCd] ambOthers
  let (rAmbCb, wAmb1) ← stepObserved "createBranch ambiguous 4-hex prefix"
    #[ambOidCd] ambOthers wAmb
    (createBranch ambOidRepo ⟨"amb-cb"⟩ (some ambPfx))
    (.createBranch ambOidRepo ⟨"amb-cb"⟩ (some ambPfx) false {}) Outcome.unit
  expectErr "createBranch ambiguous 4-hex prefix" .notFound rAmbCb
  wAmb := wAmb1
  let (rAmbDet, wAmb2) ← stepObserved "switch detach ambiguous 4-hex prefix"
    #[ambOidCd] ambOthers wAmb
    (switch ambOidRepo (.detach ambPfx))
    (.switch ambOidRepo (.detach ambPfx) false {}) Outcome.unit
  expectErr "switch detach ambiguous 4-hex prefix" .notFound rAmbDet
  wAmb := wAmb2
  let (rAmbSw, wAmb3) ← stepObserved "switch create ambiguous 4-hex prefix"
    #[ambOidCd] ambOthers wAmb
    (switch ambOidRepo (.create ⟨"amb-sw"⟩ (some ambPfx) false))
    (.switch ambOidRepo (.create ⟨"amb-sw"⟩ (some ambPfx) false) false {}) Outcome.unit
  expectErr "switch create ambiguous 4-hex prefix" .notFound rAmbSw
  wAmb := wAmb3
  let ambDetOpts : WorktreeAddOptions := { path := ambWtDet, target? := some ambPfx, detach := true }
  let (rAmbWtDet, wAmb4) ← stepObserved "worktreeAdd detach ambiguous 4-hex prefix"
    #[ambOidCd] ambOthers wAmb
    (worktreeAdd ambOidRepo ambDetOpts)
    (.worktreeAdd ambOidRepo ambDetOpts {}) Outcome.unit
  expectErr "worktreeAdd detach ambiguous 4-hex prefix" .notFound rAmbWtDet
  wAmb := wAmb4
  let ambBareOpts : WorktreeAddOptions := { path := ambWtBare, target? := some ambPfx }
  let (rAmbWtBare, wAmb5) ← stepObserved "worktreeAdd bare target ambiguous 4-hex prefix"
    #[ambOidCd] ambOthers wAmb
    (worktreeAdd ambOidRepo ambBareOpts)
    (.worktreeAdd ambOidRepo ambBareOpts {}) Outcome.unit
  expectErr "worktreeAdd bare target ambiguous 4-hex prefix" .notFound rAmbWtBare
  wAmb := wAmb5
  let ambNewOpts : WorktreeAddOptions := { path := ambWtNew, target? := some ambPfx, newBranch? := some ⟨"amb-wt"⟩ }
  let (rAmbWtNew, _) ← stepObserved "worktreeAdd new branch ambiguous 4-hex prefix"
    #[ambOidCd] ambOthers wAmb
    (worktreeAdd ambOidRepo ambNewOpts)
    (.worktreeAdd ambOidRepo ambNewOpts {}) Outcome.unit
  expectErr "worktreeAdd new branch ambiguous 4-hex prefix" .notFound rAmbWtNew
  let upRepo := joinStr root "prelude-reg"
  expectOk "init prelude repo" (← init upRepo false (some mainBr))
  writeBytes (joinStr upRepo "tracked.txt") "v1".toUTF8
  expectOk "stage tracked v1" (← add upRepo #["tracked.txt".toUTF8] false)
  let upCid ← expectOk "commit tracked v1" (← commit upRepo (mkIdent "v1" false))
  expectOk "create upstream branch" (← createBranch upRepo ⟨"up"⟩)
  expectOk "switch create feat branch" (← switch upRepo (.create ⟨"feat"⟩ none false))
  writeBytes (joinStr upRepo "tracked.txt") "v2".toUTF8
  expectOk "stage tracked v2" (← add upRepo #["tracked.txt".toUTF8] false)
  discard <| expectOk "commit tracked v2" (← commit upRepo (mkIdent "v2" false))
  expectOk "switch back to main" (← switch upRepo (.branch mainBr))
  discard <| runRawGit upRepo #["merge", "--ff-only", "feat"]
  discard <| runRawGit upRepo #["branch", "--set-upstream-to=up", "feat"]
  expectErr "deleteBranch merged to HEAD but not upstream" .dirtyWorktree
    (← deleteBranch upRepo ⟨"feat"⟩ false)
  discard <| runRawGit upRepo #["update-ref", "refs/remotes/origin/rem-only", upCid.hex]
  expectErr "deleteBranch remote-tracking hint stays notFound" .notFound
    (← deleteBranch upRepo ⟨"origin/rem-only"⟩ false)
  expectErr "switch create existing with reflog date warning" .alreadyExists
    (← switch upRepo (.create mainBr (some "main@{1999-01-01}") false))
  expectErr "createBranch ref collision with reflog date warning" .alreadyExists
    (← createBranch upRepo ⟨"main/sub"⟩ (some "main@{1999-01-01}"))
  expectErr "worktreeAdd existing branch with reflog date warning" .alreadyExists
    (← worktreeAdd upRepo { path := joinStr root "rf-wt-br", newBranch? := some mainBr, target? := some "main@{1999-01-01}" })
  expectErr "worktreeAdd existing newline file with reflog date warning" .alreadyExists
    (← worktreeAdd upRepo { path := nlFile, target? := some "main@{1999-01-01}", detach := true })
  expectOk "add peer worktree for reflog regression"
    (← worktreeAdd upRepo { path := joinStr root "rf-peer", newBranch? := some ⟨"rf-peer"⟩ })
  expectErr "switch reset peer branch with reflog date warning" .branchInUse
    (← switch upRepo (.create ⟨"rf-peer"⟩ (some "main@{1999-01-01}") true) true)
  writeBytes (joinStr upRepo "tracked.txt") "dirty".toUTF8
  expectErr "switch detach dirty with reflog date warning" .dirtyWorktree
    (← switch upRepo (.detach "main@{1999-01-01}"))
  discard <| runRawGit upRepo #["tag", "brk-tag", upCid.hex]
  writeBytes (joinStr upRepo ".git/refs/heads/brk-tag") "invalid".toUTF8
  expectErr "switch create existing with broken ref warning" .alreadyExists
    (← switch upRepo (.create mainBr (some "brk-tag") false))
  writeBytes (joinStr upRepo ".git/refs/heads/dang-ref") "ref: refs/heads/no-such-branch\n".toUTF8
  expectErr "switch dangling symref warning" .notFound
    (← switch upRepo (.branch ⟨"dang-ref"⟩))
  expectOk "prune repo switch back for collision check" (← switch pruneRepo (.branch mainBr))
  let wSwCol ← snapshotWorld #[pruneCd] #[]
  let (resSwCol, _) ← stepObserved "switch --force -C ref-prefix collision leaves worktree clean"
    #[pruneCd] #[] wSwCol
    (switch pruneRepo (.create ⟨"main/sub"⟩ (some pruneEmptyCid.hex) true) true)
    (.switch pruneRepo (.create ⟨"main/sub"⟩ (some pruneEmptyCid.hex) true) true {}) Outcome.unit
  expectErr "switch --force -C ref-prefix collision leaves worktree clean" .alreadyExists resSwCol
  let packRepo := joinStr root "pack-repo"
  let packCd := defaultCd packRepo false
  expectOk "init packRepo" (← init packRepo false (some mainBr))
  let packCid ← expectOk "commit packRepo" (← commit packRepo (mkIdent "pack base" true))
  expectOk "createBranch pack pp/good" (← createBranch packRepo ⟨"pp/good"⟩)
  expectOk "createBranch pack pp'q/good" (← createBranch packRepo ⟨"pp'q/good"⟩)
  discard <| runRawGit packRepo #["pack-refs", "--all", "--prune"]
  let wPack ← snapshotWorld #[packCd] #[]
  for colBr in #[({ raw := "pp" } : RefName), { raw := "pp'q" }, { raw := "main/sub" }] do
    for force in #[false, true] do
      let (resCb, _) ← stepObserved s!"packed createBranch {colBr.raw} force={force}" #[packCd] #[] wPack
        (createBranch packRepo colBr none force)
        (.createBranch packRepo colBr none force {}) Outcome.unit
      expectErr s!"packed createBranch {colBr.raw} force={force}" .alreadyExists resCb
      let (resSw, _) ← stepObserved s!"packed switch create {colBr.raw} reset={force}" #[packCd] #[] wPack
        (switch packRepo (.create colBr none force))
        (.switch packRepo (.create colBr none force) false {}) Outcome.unit
      expectErr s!"packed switch create {colBr.raw} reset={force}" .alreadyExists resSw
    let wtOpts : WorktreeAddOptions := {
      path := joinStr root s!"pack-wt-{colBr.raw.replace "/" "-"}"
      newBranch? := some colBr
    }
    let (resWt, _) ← stepObserved s!"packed worktreeAdd {colBr.raw}" #[packCd] #[] wPack
      (worktreeAdd packRepo wtOpts) (.worktreeAdd packRepo wtOpts {}) Outcome.unit
    expectErr s!"packed worktreeAdd {colBr.raw}" .alreadyExists resWt
  runDirectedUnbornCollisions root mainBr
  writeBytes (joinStr packRepo ".git/refs/heads/baz/bad\nfatal: not a git repository")
    (packCid.hex ++ "\n").toUTF8
  expectErr "packed createBranch newline collision stays commandFailed" .commandFailed
    (← createBranch packRepo ⟨"baz"⟩)
  expectErr "packed worktreeAdd newline collision stays commandFailed" .commandFailed
    (← worktreeAdd packRepo { path := joinStr root "pack-wt-baz", newBranch? := some ⟨"baz"⟩ })
  runDirectedRuntimeGuardRegressions root mainBr


private def runDirectedTail (root repo mainCd nonEmptyDir binRel : ByteArray) (mainBr : RefName)
    (c1 c2 : CommitId) (cds others : Array ByteArray) (w0 : WorldState) : IO Unit := do
  let mut w := w0
  let withWtPath := joinStr root "scoped-wt"
  let scopedOpts : WorktreeAddOptions := { path := withWtPath, detach := true, target? := some c2.hex }
  let callsRef ← IO.mkRef 0
  let badScoped : WorktreeAddOptions := { path := nonEmptyDir, detach := true }
  let resFailScoped ← withWorktree repo badScoped {} fun _ => do
    callsRef.modify (· + 1)
    pure "never"
  expectErr "withWorktree failed add" .alreadyExists resFailScoped
  let wAfterFail ← snapshotWorld cds others
  let failTrace : WithWorktreeTrace String String := {
    calls := ← callsRef.get, path? := none, pre? := none, post := w, result? := none
  }
  checkStep "withWorktree failed add" w wAfterFail (.withWorktree repo badScoped {} {} failTrace)
    (.withWorktree (.err .alreadyExists))
  let preRef ← IO.mkRef (none : Option WorldState)
  let postRef ← IO.mkRef w
  let resOkScoped ← withWorktree repo scopedOpts {} fun p => do
    callsRef.modify (· + 1)
    check (p == withWtPath) "withWorktree passes exact path"
    check (← isDirOnDisk p) "withWorktree creates worktree directory before callback"
    preRef.set (some (← snapshotWorld cds others))
    writeBytes (joinStr p "scratch.txt") "tmp".toUTF8
    postRef.set (← snapshotWorld cds others)
    pure "done"
  check (resOkScoped == .ok "done") "withWorktree ok value"
  check (!(← pathExistsOnDisk withWtPath)) "withWorktree removes worktree directory after ok return"
  let wAfterOk ← snapshotWorld cds others
  let okTrace : WithWorktreeTrace String String := {
    calls := ← callsRef.get
    path? := some withWtPath
    pre? := ← preRef.get
    post := ← postRef.get
    result? := some (.ok "done")
  }
  checkStep "withWorktree ok" w wAfterOk (.withWorktree repo scopedOpts {} {} okTrace)
    (.withWorktree (.ok "done"))
  check (step {} w wAfterOk (.withWorktree repo scopedOpts {} { hostFailure := true } okTrace)
      (.withWorktree (.threw "cleanup-io")))
    "withWorktree accepts ok callback with cleanup throw when hostFailure is true"
  check (!step {} w wAfterOk (.withWorktree repo scopedOpts {} {} okTrace)
      (.withWorktree (.threw "cleanup-io")))
    "withWorktree rejects ok callback with cleanup throw when hostFailure is false"
  callsRef.set 0
  preRef.set none
  let caughtMsg ←
    try
      let _ : Except GitError String ← withWorktree repo scopedOpts {} fun p => do
        callsRef.modify (· + 1)
        check (← isDirOnDisk p) "withWorktree creates directory before throwing callback"
        let snap ← snapshotWorld cds others
        preRef.set (some snap)
        postRef.set snap
        throw (IO.userError s!"boom:{← toPathStr p}")
      fail "withWorktree must rethrow"
    catch e => pure e.toString
  check (caughtMsg == s!"boom:{← toPathStr withWtPath}") "withWorktree preserves IO.Error"
  check (!(← pathExistsOnDisk withWtPath)) "withWorktree removes directory after throwing callback"
  let wAfterThrow ← snapshotWorld cds others
  let throwTrace : WithWorktreeTrace String String := {
    calls := ← callsRef.get
    path? := some withWtPath
    pre? := ← preRef.get
    post := ← postRef.get
    result? := some (.error caughtMsg)
  }
  checkStep "withWorktree throw" w wAfterThrow (.withWorktree repo scopedOpts {} {} throwTrace)
    (.withWorktree (.threw caughtMsg))
  -- Callback both locks the worktree (forcing cleanup failure) and throws an IO.Error.
  callsRef.set 0
  preRef.set none
  let caughtLocked ←
    try
      let _ : Except GitError String ← withWorktree repo scopedOpts {} fun p => do
        callsRef.modify (· + 1)
        preRef.set (some (← snapshotWorld cds others))
        discard <| runRawGit repo #["worktree", "lock", ← toPathStr p]
        postRef.set (← snapshotWorld cds others)
        throw (IO.userError "boom-locked")
      fail "withWorktree must rethrow even when cleanup fails"
    catch e => pure e.toString
  check (caughtLocked == "boom-locked") "withWorktree preserves callback IO.Error over locked cleanup failure"
  check (← isDirOnDisk withWtPath) "locked worktree remains on disk after failed cleanup"
  let wAfterThrowLocked ← snapshotWorld cds others
  let throwLockedTrace : WithWorktreeTrace String String := {
    calls := ← callsRef.get
    path? := some withWtPath
    pre? := ← preRef.get
    post := ← postRef.get
    result? := some (.error caughtLocked)
  }
  checkStep "withWorktree throw + locked cleanup" w wAfterThrowLocked
    (.withWorktree repo scopedOpts {} {} throwLockedTrace) (.withWorktree (.threw caughtLocked))
  discard <| runRawGit repo #["worktree", "unlock", ← toPathStr withWtPath]
  expectOk "cleanup unlocked scoped wt after throw" (← worktreeRemove repo withWtPath true)
  w ← snapshotWorld cds others
  callsRef.set 0
  let resLockedCleanup ← withWorktree repo scopedOpts {} fun p => do
    callsRef.modify (· + 1)
    preRef.set (some (← snapshotWorld cds others))
    discard <| runRawGit repo #["worktree", "lock", ← toPathStr p]
    postRef.set (← snapshotWorld cds others)
    pure "clean-body"
  expectErr "withWorktree locked cleanup" .branchInUse resLockedCleanup
  let wStillLocked ← snapshotWorld cds others
  let lockTrace : WithWorktreeTrace String String := {
    calls := ← callsRef.get
    path? := some withWtPath
    pre? := ← preRef.get
    post := ← postRef.get
    result? := some (.ok "clean-body")
  }
  checkStep "withWorktree locked cleanup" w wStillLocked
    (.withWorktree repo scopedOpts {} {} lockTrace) (.withWorktree (.err .branchInUse))
  discard <| runRawGit repo #["worktree", "unlock", ← toPathStr withWtPath]
  expectOk "cleanup unlocked scoped wt" (← worktreeRemove repo withWtPath true)
  w ← snapshotWorld cds others
  let (resTimeout, _) ← stepObserved "timeoutMs=0 default env" cds others w
    (revParseCommit repo "HEAD" { timeoutMs := some 0 })
    (.revParseCommit repo "HEAD" { timeoutMs := some 0 }) Outcome.commit
  expectErr "timeoutMs=0" .timedOut resTimeout
  check (!step {} w w ((.revParseCommit repo "HEAD" { timeoutMs := some 0 }) : StdOp)
      ((.commit (.ok c2)) : StdOut))
    "model requires timedOut for timeoutMs=0"
  expectErr "add missing already exists" .notFound (← add repo #["already exists".toUTF8] false)
  expectErr "worktreeRemove missing already exists" .notFound
    (← worktreeRemove repo (joinStr root "already exists") false)
  expectErr "switch branch commit id" .notFound (← switch repo (.branch ⟨c1.hex⟩))
  expectErr "diffNameStatus HEAD^!" .notFound (← diffNameStatus repo "HEAD^!")
  let spoofFile := joinStr repo "already exists.txt"
  writeBytes spoofFile "untracked".toUTF8
  let wSpoof ← snapshotWorld cds others
  let (resSpoofCommit, _) ← stepObserved "clean commit with already exists.txt" cds others wSpoof
    (commit repo (mkIdent "clean with spoof file"))
    (.commit repo (mkIdent "clean with spoof file") {}) Outcome.commit
  expectErr "clean commit with already exists.txt" .nothingToCommit resSpoofCommit
  unlinkFile spoofFile
  let cidFile := joinStr repo c1.hex
  writeBytes cidFile "ambiguous".toUTF8
  expectOk "reset mixed with file named cid" (← reset repo .mixed c1.hex)
  check ((← headState repo) == .ok (.attached mainBr (some c1))) "reset mixed moved HEAD past matching file"
  unlinkFile cidFile
  expectOk "reset hard restore after cid filename" (← reset repo .hard c2.hex)
  let subDir := joinStr repo "sub/nested"
  makeDir subDir
  let subTargetRel := "sub-root-target.txt".toUTF8
  writeBytes (joinBytes repo subTargetRel) "s1".toUTF8
  let wSub1 ← snapshotWorld cds others
  let (resSubAdd, wSub2) ← stepObserved "add from subdir" cds others wSub1
    (add subDir #[subTargetRel] false) (.add subDir #[subTargetRel] false {}) Outcome.unit
  expectOk "add from subdir with root-relative path" resSubAdd
  let (resDiffSubWt, _) ← stepObserved "diff worktree from subdir" cds others wSub2
    (diffNameStatus subDir c1.hex none #[subTargetRel])
    (.diffNameStatus subDir c1.hex none #[subTargetRel] {}) Outcome.diff
  check (resDiffSubWt == .ok #[{ kind := .added, path := subTargetRel }])
    "diff worktree from subdir uses root-relative path"
  check ((← diffNameStatus subDir c1.hex (some c2.hex) #["lit*.txt".toUTF8]) ==
    .ok #[{ kind := .modified, path := "lit*.txt".toUTF8 }])
    "diff two revs from subdir uses root-relative path"
  expectOk "reset hard cleanup subdir check" (← reset repo .hard c2.hex)
  let tight : GitOptions := { maxOutputBytes := some 4 }
  w ← snapshotWorld cds others
  let (resCapRoot, _) ← stepObserved "tight cap repoRoot" cds others w
    (repoRoot repo tight) (.repoRoot repo tight) Outcome.bytes { outputLimitHit := true }
  expectErr "tight cap repoRoot" .outputTooLarge resCapRoot
  expectErr "tight cap commonDir" .outputTooLarge (← commonDir repo tight)
  expectErr "tight cap revParse" .outputTooLarge (← revParseCommit repo "HEAD" tight)
  expectErr "tight cap showFile? large blob" .outputTooLarge (← showFile? repo c1.hex binRel tight)
  check ((← showFile? repo c1.hex "a.txt".toUTF8 tight) == .ok (some "a1".toUTF8))
    "tight cap showFile? allows blob within cap despite 5-byte type probe"
  check ((← showFile? repo c1.hex "absent.txt".toUTF8 tight) == .ok none)
    "tight cap showFile? allows missing path"
  let tightRel := "tight.txt".toUTF8
  writeBytes (joinBytes repo tightRel) "ok".toUTF8
  let wTight ← snapshotWorld cds others
  let (resTightAdd, wTight) ← stepObserved "tight cap add explicit" cds others wTight
    (add repo #[tightRel] false tight) (.add repo #[tightRel] false tight) Outcome.unit
  expectOk "tight cap add explicit" resTightAdd
  let (resTightCommit, wTight) ← stepObserved "tight cap commit" cds others wTight
    (commit repo (mkIdent "tight commit") tight) (.commit repo (mkIdent "tight commit") tight) Outcome.commit
  discard <| expectOk "tight cap commit" resTightCommit
  let (resTightMix, wTight) ← stepObserved "tight cap reset mixed" cds others wTight
    (reset repo .mixed c2.hex tight) (.reset repo .mixed c2.hex tight) Outcome.unit
  expectOk "tight cap reset mixed" resTightMix
  let (resTightHard, _) ← stepObserved "tight cap reset hard" cds others wTight
    (reset repo .hard c2.hex tight) (.reset repo .hard c2.hex tight) Outcome.unit
  expectOk "tight cap reset hard" resTightHard
  unlinkFile (joinBytes repo tightRel)
  check (mainCd == defaultCd repo false) "main commonDir unchanged"
  let bareClone := joinStr root "bare-clone"
  discard <| runRawGit root #["clone", "--bare", ← toPathStr repo, ← toPathStr bareClone]
  check ((← diffNameStatus bareClone c1.hex (some c2.hex)).isOk) "bare diff revA revB ok"
  check ((← diffNameStatus bareClone c1.hex (some c2.hex) #["lit*.txt".toUTF8]) ==
    .ok #[{ kind := .modified, path := "lit*.txt".toUTF8 }]) "bare diff revA revB with paths ok"
  expectErr "bare diff worktree" .notARepo (← diffNameStatus bareClone c1.hex none)
  expectErr "bare status" .notARepo (← status bareClone)
  expectErr "bare reset mixed" .notARepo (← reset bareClone .mixed c1.hex)
  expectErr "bare reset hard" .notARepo (← reset bareClone .hard c1.hex)
  expectOk "bare reset soft" (← reset bareClone .soft c1.hex)
  runDirectedDag root mainBr
  runDirectedEdgeCases root mainBr
  runDirectedRegressions root mainBr

private def runDirectedBranches (root repo mainCd emptyDir nonEmptyDir regFile litA spaceRel
    binRel : ByteArray) (mainBr : RefName) (c1 c2 : CommitId) (cds others : Array ByteArray)
    (w0 : WorldState) : IO Unit := do
  let mut w := w0
  let featBr : RefName := ⟨"feat/topic"⟩
  let (resCb, wNext) ← stepObserved "createBranch feat" cds others w
    (createBranch repo featBr (some c1.hex) false)
    (.createBranch repo featBr (some c1.hex) false {}) Outcome.unit
  expectOk "createBranch feat" resCb
  w := wNext
  -- Hierarchical branch ref-prefix collisions (both descendant and ancestor).
  for colBr in #[({ raw := "main/sub" } : RefName), { raw := "feat" }] do
    let (resColCb, _) ← stepObserved s!"createBranch collision {colBr.raw}" cds others w
      (createBranch repo colBr none false)
      (.createBranch repo colBr none false {}) Outcome.unit
    expectErr s!"createBranch collision {colBr.raw}" .alreadyExists resColCb
    let (resColSw, _) ← stepObserved s!"switch create collision {colBr.raw}" cds others w
      (switch repo (.create colBr none false))
      (.switch repo (.create colBr none false) false {}) Outcome.unit
    expectErr s!"switch create collision {colBr.raw}" .alreadyExists resColSw
    let colWtOpts : WorktreeAddOptions := { path := joinStr root s!"wt-col-{colBr.raw.replace "/" "-"}", newBranch? := some colBr }
    let (resColWt, _) ← stepObserved s!"worktreeAdd collision {colBr.raw}" cds others w
      (worktreeAdd repo colWtOpts) (.worktreeAdd repo colWtOpts {}) Outcome.unit
    expectErr s!"worktreeAdd collision {colBr.raw}" .alreadyExists resColWt
  expectErr "createBranch dup" .alreadyExists (← createBranch repo featBr (some c2.hex) false)
  let (resDupMiss, _) ← stepObserved "createBranch dup missing startPoint" cds others w
    (createBranch repo featBr (some "no-such-start") false)
    (.createBranch repo featBr (some "no-such-start") false {}) Outcome.unit
  expectErr "createBranch dup missing startPoint" .notFound resDupMiss
  expectErr "createBranch force checked-out" .branchInUse (← createBranch repo mainBr (some c1.hex) true)
  let (resCbForce, wNext) ← stepObserved "createBranch force" cds others w
    (createBranch repo featBr (some c2.hex) true)
    (.createBranch repo featBr (some c2.hex) true {}) Outcome.unit
  expectOk "createBranch force" resCbForce
  w := wNext
  expectErr "deleteBranch checked-out" .branchInUse (← deleteBranch repo mainBr true)
  expectErr "deleteBranch missing" .notFound (← deleteBranch repo ⟨"absent"⟩ false)
  let (resSwFeat, wNext) ← stepObserved "switch feat" cds others w
    (switch repo (.branch featBr)) (.switch repo (.branch featBr) false {}) Outcome.unit
  expectOk "switch feat" resSwFeat
  w := wNext
  writeBytes (joinBytes repo litA) "feat-val".toUTF8
  w ← snapshotWorld cds others
  let (_, wNext) ← stepObserved "add feat" cds others w
    (add repo #[litA] false) (.add repo #[litA] false {}) Outcome.unit
  w := wNext
  let (resFeatCid, wNext) ← stepObserved "commit feat" cds others w
    (commit repo (mkIdent "feat")) (.commit repo (mkIdent "feat") {}) Outcome.commit
  let cFeat ← expectOk "commit feat" resFeatCid
  w := wNext
  writeBytes (joinBytes repo litA) "dirty-val".toUTF8
  w ← snapshotWorld cds others
  let (swDirty, _) ← stepObserved "switch dirty tracked" cds others w
    (switch repo (.branch mainBr) false) (.switch repo (.branch mainBr) false {}) Outcome.unit
  expectErr "switch dirty tracked" .dirtyWorktree swDirty
  let (resSwForce, wNext) ← stepObserved "switch force main" cds others w
    (switch repo (.branch mainBr) true) (.switch repo (.branch mainBr) true {}) Outcome.unit
  expectOk "switch force main" resSwForce
  w := wNext
  expectErr "deleteBranch unmerged" .dirtyWorktree (← deleteBranch repo featBr false)
  check ((← isAncestor repo c1 cFeat) == .ok true) "isAncestor c1 cFeat"
  check ((← isAncestor repo cFeat c1) == .ok false) "isAncestor cFeat c1"
  check ((← isAncestor repo c1 c1) == .ok true) "isAncestor reflexive"
  let deadCid : CommitId := { hex := String.ofList (List.replicate 36 '0') ++ "dead" }
  expectErr "isAncestor missing" .notFound (← isAncestor repo deadCid c1)
  expectErr "mergeBase missing" .notFound (← mergeBase? repo deadCid c1)
  check ((← mergeBase? repo c2 cFeat) == .ok (some c2)) "mergeBase c2 cFeat"
  let wtPath := joinStr root "linked-wt"
  let wtOpts : WorktreeAddOptions := { path := wtPath, target? := some featBr.raw }
  let (resWtAdd, wNext) ← stepObserved "worktreeAdd feat" cds others w
    (worktreeAdd repo wtOpts) (.worktreeAdd repo wtOpts {}) Outcome.unit
  expectOk "worktreeAdd feat" resWtAdd
  w := wNext
  check ((← commonDir wtPath) == .ok mainCd) "linked worktree commonDir"
  check ((← repoRoot wtPath) == .ok wtPath) "linked worktree repoRoot"
  expectErr "switch branch in use" .branchInUse (← switch repo (.branch featBr))
  let (resInUseMiss, _) ← stepObserved "switch -C in-use with missing startPoint" cds others w
    (switch repo (.create featBr (some "no-such-ref") true) false)
    (.switch repo (.create featBr (some "no-such-ref") true) false {}) Outcome.unit
  expectErr "switch -C in-use with missing startPoint" .notFound resInUseMiss
  let (resWtDupMiss, _) ← stepObserved "worktreeAdd -b dup with missing target" cds others w
    (worktreeAdd repo { path := joinStr root "wt-dup-miss", newBranch? := some featBr, target? := some "no-such-ref" })
    (.worktreeAdd repo { path := joinStr root "wt-dup-miss", newBranch? := some featBr, target? := some "no-such-ref" } {})
    Outcome.unit
  expectErr "worktreeAdd -b dup with missing target" .notFound resWtDupMiss
  expectErr "worktreeAdd branch in use" .branchInUse
    (← worktreeAdd repo { path := joinStr root "wt-dup", target? := some featBr.raw })
  expectErr "worktreeAdd dup branch" .alreadyExists
    (← worktreeAdd repo { path := joinStr root "wt-dup", newBranch? := some featBr })
  expectErr "worktreeAdd nonempty" .alreadyExists
    (← worktreeAdd repo { path := nonEmptyDir, detach := true })
  expectErr "worktreeAdd file" .alreadyExists
    (← worktreeAdd repo { path := regFile, detach := true })
  let wtEmptyOpts : WorktreeAddOptions := { path := emptyDir, detach := true, target? := some c1.hex }
  let (resWtEmpty, wNext) ← stepObserved "worktreeAdd empty dir" cds others w
    (worktreeAdd repo wtEmptyOpts) (.worktreeAdd repo wtEmptyOpts {}) Outcome.unit
  expectOk "worktreeAdd empty dir" resWtEmpty
  w := wNext
  let (resWtEmptyRm, _) ← stepObserved "worktreeRemove empty dir" cds others w
    (worktreeRemove repo emptyDir false) (.worktreeRemove repo emptyDir false {}) Outcome.unit
  expectOk "worktreeRemove empty dir" resWtEmptyRm
  writeBytes (joinStr wtPath "dirty.txt") "u".toUTF8
  expectErr "worktreeRemove dirty" .dirtyWorktree (← worktreeRemove repo wtPath false)
  discard <| runRawGit repo #["worktree", "lock", "--reason", "hold", ← toPathStr wtPath]
  w ← snapshotWorld cds others
  discard <| stepObserved "listWorktrees locked" cds others w
    (listWorktrees repo) (.listWorktrees repo {}) Outcome.worktrees
  expectErr "worktreeRemove locked single force" .branchInUse (← worktreeRemove repo wtPath true)
  expectErr "worktreeRemove main" .branchInUse (← worktreeRemove repo repo true)
  expectErr "worktreeRemove missing" .notFound (← worktreeRemove repo (joinStr root "no-wt") false)
  discard <| runRawGit repo #["worktree", "unlock", ← toPathStr wtPath]
  w ← snapshotWorld cds others
  let (resWtRmForce, wNext) ← stepObserved "worktreeRemove force" cds others w
    (worktreeRemove repo wtPath true) (.worktreeRemove repo wtPath true {}) Outcome.unit
  expectOk "worktreeRemove force" resWtRmForce
  w := wNext
  let (resDelForce, wNext) ← stepObserved "deleteBranch force unmerged" cds others w
    (deleteBranch repo featBr true) (.deleteBranch repo featBr true {}) Outcome.unit
  expectOk "deleteBranch force unmerged" resDelForce
  w := wNext
  let resetBr : RefName := ⟨"reset-br"⟩
  let (swUntracked, _) ← stepObserved "switch create untracked clobber" cds others w
    (switch repo (.create resetBr (some c1.hex) false) false)
    (.switch repo (.create resetBr (some c1.hex) false) false {}) Outcome.unit
  expectErr "switch create untracked clobber" .dirtyWorktree swUntracked
  unlinkFile (joinBytes repo spaceRel)
  w ← snapshotWorld cds others
  let (resSwCreate, wNext) ← stepObserved "switch create" cds others w
    (switch repo (.create resetBr (some c1.hex) false))
    (.switch repo (.create resetBr (some c1.hex) false) false {}) Outcome.unit
  expectOk "switch create" resSwCreate
  w := wNext
  expectErr "switch create dup" .alreadyExists (← switch repo (.create resetBr (some c2.hex) false))
  let (resSwReset, wNext) ← stepObserved "switch create reset" cds others w
    (switch repo (.create resetBr (some c2.hex) true))
    (.switch repo (.create resetBr (some c2.hex) true) false {}) Outcome.unit
  expectOk "switch create reset" resSwReset
  w := wNext
  let (resSwDet, wNext) ← stepObserved "switch detach" cds others w
    (switch repo (.detach c1.hex)) (.switch repo (.detach c1.hex) false {}) Outcome.unit
  expectOk "switch detach" resSwDet
  w := wNext
  check ((← headState repo) == .ok (.detached c1)) "detached headState"
  let (resSwMain, wNext) ← stepObserved "switch main" cds others w
    (switch repo (.branch mainBr)) (.switch repo (.branch mainBr) false {}) Outcome.unit
  expectOk "switch main" resSwMain
  w := wNext
  let (resDelMerged, wNext) ← stepObserved "deleteBranch merged" cds others w
    (deleteBranch repo resetBr false) (.deleteBranch repo resetBr false {}) Outcome.unit
  expectOk "deleteBranch merged" resDelMerged
  w := wNext
  runDirectedTail root repo mainCd nonEmptyDir binRel mainBr c1 c2 cds others w

private def runDirected (root : ByteArray) : IO Unit := do
  let mainBr : RefName := ⟨"main"⟩
  checkEnvSanitizationSubprocess root mainBr
  let repo := joinStr root "main-repo"
  let bare := joinStr root "bare-repo"
  let defRepo := joinStr root "default-branch-repo"
  let mainCd := defaultCd repo false
  let defCd := defaultCd defRepo false
  let emptyDir := joinStr root "empty-dir"
  let nonEmptyDir := joinStr root "nonempty-dir"
  let regFile := joinStr root "plain.txt"
  let missing := joinStr root "does-not-exist"
  let cds := #[mainCd, bare, defCd]
  let others := #[emptyDir, nonEmptyDir, regFile, missing]
  makeDir emptyDir
  makeDir nonEmptyDir
  writeBytes (joinStr nonEmptyDir "keep") "x".toUTF8
  writeBytes regFile "hello".toUTF8
  let mut w ← snapshotWorld cds others
  let (resInitFile, w1) ← stepObserved "init on file" cds others w
    (init regFile) (.init regFile false none {}) Outcome.unit
  expectErr "init on file" .alreadyExists resInitFile
  w := w1
  let (resInitMain, w2) ← stepObserved "init main" cds others w
    (init repo false (some mainBr)) (.init repo false (some mainBr) {}) Outcome.unit
  expectOk "init main" resInitMain
  w := w2
  let (resReinitMain, w3) ← stepObserved "reinit main" cds others w
    (init repo false (some mainBr)) (.init repo false (some mainBr) {}) Outcome.unit
  expectOk "reinit main" resReinitMain
  w := w3
  let (resInitBare, w4) ← stepObserved "init bare" cds others w
    (init bare true (some mainBr)) (.init bare true (some mainBr) {}) Outcome.unit
  expectOk "init bare" resInitBare
  w := w4
  let (resInitDef, w5) ← stepObserved "init default branch" cds others w
    (init defRepo false none) (.init defRepo false none {}) Outcome.unit
  expectOk "init default branch" resInitDef
  w := w5
  let defHead ← expectOk "default branch headState" (← headState defRepo)
  check (defHead matches .attached _ none) s!"expected unborn attached default branch, got {repr defHead}"
  checkInvalidInputs repo w
  let hookPath := joinStr repo ".git/hooks/pre-commit"
  writeBytes hookPath "#!/bin/sh\nexit 1\n".toUTF8
  discard <| LeanSwe.Io.Fs.chmod hookPath 0o755
  let sub := joinStr repo "sub/nested"
  makeDir sub
  w ← snapshotWorld cds others
  for (lbl, p, want) in #[
      ("isRepo root", repo, true), ("isRepo sub", sub, true), ("isRepo bare", bare, true),
      ("isRepo .git", mainCd, true), ("isRepo empty", emptyDir, false),
      ("isRepo file", regFile, false), ("isRepo missing", missing, false)] do
    let (res, _) ← stepObserved lbl cds others w (isRepo p) (.isRepo p {}) Outcome.bool
    check (res == .ok want) s!"{lbl}: got {repr res}"
  let (rrRoot, _) ← stepObserved "repoRoot root" cds others w (repoRoot repo) (.repoRoot repo {}) Outcome.bytes
  check (rrRoot == .ok repo) "repoRoot root"
  let (rrSub, _) ← stepObserved "repoRoot sub" cds others w (repoRoot sub) (.repoRoot sub {}) Outcome.bytes
  check (rrSub == .ok repo) "repoRoot sub"
  for (lbl, p, want) in #[
      ("repoRoot bare", bare, GitError.notARepo), ("repoRoot .git", mainCd, .notARepo),
      ("repoRoot empty", emptyDir, .notARepo), ("repoRoot file", regFile, .notARepo),
      ("repoRoot missing", missing, .notFound)] do
    let (res, _) ← stepObserved lbl cds others w (repoRoot p) (.repoRoot p {}) Outcome.bytes
    expectErr lbl want res
  check ((← commonDir sub) == .ok mainCd) "commonDir sub"
  check ((← commonDir bare) == .ok bare) "commonDir bare"
  let (hsUnborn, _) ← stepObserved "unborn headState" cds others w (headState repo) (.headState repo {}) Outcome.head
  check (hsUnborn == .ok (.attached mainBr none)) "unborn headState"
  let (rpUnborn, _) ← stepObserved "unborn revParse" cds others w
    (revParseCommit repo "HEAD") (.revParseCommit repo "HEAD" {}) Outcome.commit
  expectErr "unborn revParse" .notFound rpUnborn
  let (nothingUnborn, _) ← stepObserved "unborn nothingToCommit" cds others w
    (commit repo (mkIdent "empty")) (.commit repo (mkIdent "empty") {}) Outcome.commit
  expectErr "unborn nothingToCommit" .nothingToCommit nothingUnborn
  let tmpUnbornBr : RefName := ⟨"boot"⟩
  let (resSwUnb, wu) ← stepObserved "switch create unborn" cds others w
    (switch repo (.create tmpUnbornBr none false))
    (.switch repo (.create tmpUnbornBr none false) false {}) Outcome.unit
  expectOk "switch create unborn" resSwUnb
  w := wu
  let (resSwBack, wb) ← stepObserved "switch back main unborn" cds others w
    (switch repo (.create mainBr none false))
    (.switch repo (.create mainBr none false) false {}) Outcome.unit
  expectOk "switch back main unborn" resSwBack
  w := wb
  let spaceRel := "dir name/with space.txt".toUTF8
  let binRel := "dir name/bin.dat".toUTF8
  let binData := ByteArray.mk #[0, 1, 2, 255, 10, 0]
  let litStar := "lit*.txt".toUTF8
  let litOther := "lit_other.txt".toUTF8
  let litBrack := "[a].txt".toUTF8
  let litA := "a.txt".toUTF8
  writeBytes (joinBytes repo spaceRel) "v1".toUTF8
  writeBytes (joinBytes repo binRel) binData
  writeBytes (joinBytes repo litStar) "s1".toUTF8
  writeBytes (joinBytes repo litOther) "o1".toUTF8
  writeBytes (joinBytes repo litBrack) "b1".toUTF8
  writeBytes (joinBytes repo litA) "a1".toUTF8
  w ← snapshotWorld cds others
  discard <| stepObserved "status untracked" cds others w (status repo) (.status repo {}) Outcome.status
  let (resAddMiss, _) ← stepObserved "add missing" cds others w
    (add repo #["nope.txt".toUTF8] false) (.add repo #["nope.txt".toUTF8] false {}) Outcome.unit
  expectErr "add missing" .notFound resAddMiss
  let (resAddExp, wa) ← stepObserved "add explicit" cds others w
    (add repo #[spaceRel, binRel] false) (.add repo #[spaceRel, binRel] false {}) Outcome.unit
  expectOk "add explicit" resAddExp
  w := wa
  discard <| stepObserved "status staged+untracked" cds others w (status repo) (.status repo {}) Outcome.status
  let (resAddAll, wall) ← stepObserved "add all" cds others w
    (add repo #[] true) (.add repo #[] true {}) Outcome.unit
  expectOk "add all" resAddAll
  w := wall
  let cOpts1 : CommitOptions := {
    message := "#verbatim headline  \n\nbody"
    authorName := "Alice"
    authorEmail := "alice@example.org"
    committerName? := some "Bob"
    committerEmail? := none
  }
  let (resC1, wc1) ← stepObserved "commit c1" cds others w
    (commit repo cOpts1) (.commit repo cOpts1 {}) Outcome.commit
  let c1 ← expectOk "commit c1" resC1
  w := wc1
  let (nothingClean, _) ← stepObserved "clean nothingToCommit" cds others w
    (commit repo (mkIdent "nope")) (.commit repo (mkIdent "nope") {}) Outcome.commit
  expectErr "clean nothingToCommit" .nothingToCommit nothingClean
  let (resEmpty, wce) ← stepObserved "allowEmpty commit" cds others w
    (commit repo (mkIdent "empty ok" true)) (.commit repo (mkIdent "empty ok" true) {}) Outcome.commit
  let cEmpty ← expectOk "allowEmpty commit" resEmpty
  w := wce
  check ((← revParseCommit repo "HEAD~1") == .ok c1) "revParse HEAD~1"
  check ((← revParseCommit repo "@^") == .ok c1) "revParse @^"
  check ((← revParseCommit repo "refs/heads/main") == .ok cEmpty) "revParse refs/heads/main"
  check ((← revParseCommit repo (c1.hex.take 8).toString) == .ok c1) "revParse short prefix"
  check ((← showFile? repo c1.hex binRel) == .ok (some binData)) "showFile? binary blob"
  let (sfDir, _) ← stepObserved "showFile? tree dir" cds others w
    (showFile? repo c1.hex "dir name".toUTF8) (.showFile? repo c1.hex "dir name".toUTF8 {}) Outcome.optBytes
  check (sfDir == .ok none) "showFile? tree dir is none"
  check ((← showFile? repo c1.hex "absent.txt".toUTF8) == .ok none) "showFile? missing blob is none"
  expectErr "showFile? bad rev" .notFound (← showFile? repo "no-such-ref" binRel)
  writeBytes (joinBytes repo litStar) "s2".toUTF8
  writeBytes (joinBytes repo litOther) "o2".toUTF8
  writeBytes (joinBytes repo litBrack) "b2".toUTF8
  writeBytes (joinBytes repo litA) "a2".toUTF8
  w ← snapshotWorld cds others
  let (resDiffLit, _) ← stepObserved "diff literal pathspec" cds others w
    (diffNameStatus repo c1.hex none #[litStar, litBrack])
    (.diffNameStatus repo c1.hex none #[litStar, litBrack] {}) Outcome.diff
  let diffLit ← expectOk "diff literal pathspec" resDiffLit
  check (diffLit.size == 2 && diffLit.contains { kind := .modified, path := litStar } &&
    diffLit.contains { kind := .modified, path := litBrack }) "literal pathspecs do not glob"
  expectOk "add literal changes" (← add repo #[] true)
  unlinkFile (joinBytes repo spaceRel)
  writeBytes (joinBytes repo "moved space.txt".toUTF8) "v1".toUTF8
  expectOk "add move" (← add repo #[] true)
  w ← snapshotWorld cds others
  let (resNoRen, _) ← stepObserved "status no renames" cds others w (status repo) (.status repo {}) Outcome.status
  let stNoRen ← expectOk "status no renames" resNoRen
  check (stNoRen.contains { indexStatus := some .deleted, worktreeStatus := none, path := spaceRel } &&
    stNoRen.contains { indexStatus := some .added, worktreeStatus := none, path := "moved space.txt".toUTF8 })
    "status disables rename pairing"
  let (resC2, wc2) ← stepObserved "commit c2" cds others w
    (commit repo (mkIdent "c2")) (.commit repo (mkIdent "c2") {}) Outcome.commit
  let c2 ← expectOk "commit c2" resC2
  w := wc2
  discard <| stepObserved "diff c1 c2" cds others w
    (diffNameStatus repo c1.hex (some c2.hex))
    (.diffNameStatus repo c1.hex (some c2.hex) #[] {}) Outcome.diff
  let (resRh1, wNext) ← stepObserved "reset hard c1" cds others w
    (reset repo .hard c1.hex) (.reset repo .hard c1.hex {}) Outcome.unit
  expectOk "reset hard c1" resRh1
  w := wNext
  let (resRm2, wNext) ← stepObserved "reset mixed c2" cds others w
    (reset repo .mixed c2.hex) (.reset repo .mixed c2.hex {}) Outcome.unit
  expectOk "reset mixed c2" resRm2
  w := wNext
  discard <| stepObserved "status after mixed reset" cds others w (status repo) (.status repo {}) Outcome.status
  let (resRs1, wNext) ← stepObserved "reset soft c1" cds others w
    (reset repo .soft c1.hex) (.reset repo .soft c1.hex {}) Outcome.unit
  expectOk "reset soft c1" resRs1
  w := wNext
  discard <| stepObserved "status after soft reset" cds others w (status repo) (.status repo {}) Outcome.status
  let (resRh2, wNext) ← stepObserved "reset hard c2 restore" cds others w
    (reset repo .hard c2.hex) (.reset repo .hard c2.hex {}) Outcome.unit
  expectOk "reset hard c2 restore" resRh2
  w := wNext
  expectErr "reset missing rev" .notFound (← reset repo .hard "missing-rev")
  runDirectedBranches root repo mainCd emptyDir nonEmptyDir regFile litA spaceRel binRel mainBr
    c1 c2 cds others w

private def filePool : Array ByteArray :=
  #["alpha.txt", "beta name.txt", "sub/gamma.txt", "lit*.dat", "[k].dat"].map String.toUTF8

private def branchPool : Array RefName :=
  #["main", "main/sub", "dev", "rel", "rel/v1", "topic"].map fun s => { raw := s }

private def payloadPool : Array ByteArray :=
  #[ByteArray.empty, "one".toUTF8, "two\nlines".toUTF8, ByteArray.mk #[0, 42, 255]]

private def pickStartPoint? (rng : Rng) (knownCommits : Array CommitId) (mainBr : RefName) :
    Option String × Rng :=
  let (kind, nextRng) := rng.nextNat 4
  match kind with
  | 0 => (none, nextRng)
  | 1 =>
    if knownCommits.isEmpty then (none, nextRng)
    else
      let (c, outRng) := nextRng.choose knownCommits ⟨""⟩
      (some c.hex, outRng)
  | 2 =>
    let (br, outRng) := nextRng.choose branchPool mainBr
    (some br.raw, outRng)
  | _ => (some "no-such-start", nextRng)

private def runRandomLoop (root : ByteArray) (seed : UInt64) (steps : Nat) : IO Unit := do
  let repo := joinStr root "fuzz-repo"
  let sentinel := joinStr root "sentinel-repo"
  let probeFile := joinStr root "fuzz-plain.txt"
  let extraRepoA := joinStr root "fuzz-extra-a"
  let extraRepoB := joinStr root "fuzz-extra-bare"
  let mainBr : RefName := ⟨"main"⟩
  writeBytes probeFile "plain".toUTF8
  expectOk "fuzz init repo" (← init repo false (some mainBr))
  expectOk "fuzz init sentinel" (← init sentinel false (some mainBr))
  let cd := defaultCd repo false
  let sentinelSnap0 ← snapshotRawTree sentinel ByteArray.empty
  let mut cds : Array ByteArray := #[cd]
  let others : Array ByteArray := #[probeFile, extraRepoA, extraRepoB]
  let mut w ← snapshotWorld cds others
  let mut rng := Rng.seed seed
  let mut knownCommits : Array CommitId := #[]
  let mut linkedWts : Array ByteArray := #[]
  let mut nextWtId : Nat := 0
  for stepIdx in [:steps] do
    let (choice, nextRng) := rng.nextNat 21
    rng := nextRng
    let wtsAll := #[repo] ++ linkedWts
    let (activeWt, wtRng) := rng.choose wtsAll repo
    rng := wtRng
    match choice with
    | 0 =>
      let (rel, aRng) := rng.choose filePool "alpha.txt".toUTF8
      let (data, bRng) := aRng.choose payloadPool "one".toUTF8
      rng := bRng
      writeBytes (joinBytes activeWt rel) data
      w ← snapshotWorld cds others
    | 1 =>
      let (rel, aRng) := rng.choose filePool "alpha.txt".toUTF8
      rng := aRng
      let hasFile := match (w.repos.get? cd).bind (·.worktrees.get? activeWt) with
        | some wt => wt.files.contains rel
        | none => false
      if hasFile then
        unlinkFile (joinBytes activeWt rel)
        w ← snapshotWorld cds others
    | 2 =>
      let (useAll, aRng) := rng.nextBool
      let (rel, bRng) := aRng.choose filePool "alpha.txt".toUTF8
      rng := bRng
      let paths := if useAll then #[] else #[rel]
      let (_, w') ← stepObserved s!"rand[{stepIdx}] add" cds others w
        (add activeWt paths useAll) (.add activeWt paths useAll {}) Outcome.unit
      w := w'
    | 3 =>
      let (allowEmpty, aRng) := rng.nextBool
      let (altName, bRng) := aRng.nextBool
      let (altEmail, cRng) := bRng.nextBool
      rng := cRng
      let cOpts : CommitOptions := {
        message := s!"step-{stepIdx}"
        authorName := "Alice"
        authorEmail := "alice@example.org"
        committerName? := if altName then some "Bob" else none
        committerEmail? := if altEmail then some "bob@example.org" else none
        allowEmpty
      }
      let (res, w') ← stepObserved s!"rand[{stepIdx}] commit" cds others w
        (commit activeWt cOpts) (.commit activeWt cOpts {}) Outcome.commit
      if let .ok cid := res then
        knownCommits := knownCommits.push cid
      w := w'
    | 4 =>
      let (_, w') ← stepObserved s!"rand[{stepIdx}] status" cds others w
        (status activeWt) (.status activeWt {}) Outcome.status
      w := w'
    | 5 =>
      let (_, w') ← stepObserved s!"rand[{stepIdx}] headState" cds others w
        (headState activeWt) (.headState activeWt {}) Outcome.head
      w := w'
    | 6 =>
      let (br, aRng) := rng.choose branchPool mainBr
      let (force, bRng) := aRng.nextBool
      let (sp?, cRng) := pickStartPoint? bRng knownCommits mainBr
      rng := cRng
      let (_, w') ← stepObserved s!"rand[{stepIdx}] createBranch" cds others w
        (createBranch activeWt br sp? force)
        (.createBranch activeWt br sp? force {}) Outcome.unit
      w := w'
    | 7 =>
      let (br, aRng) := rng.choose branchPool mainBr
      let (force, bRng) := aRng.nextBool
      rng := bRng
      let (_, w') ← stepObserved s!"rand[{stepIdx}] deleteBranch" cds others w
        (deleteBranch activeWt br force)
        (.deleteBranch activeWt br force {}) Outcome.unit
      w := w'
    | 8 =>
      let (modePick, aRng) := rng.nextNat 3
      let (br, bRng) := aRng.choose branchPool mainBr
      let (force, cRng) := bRng.nextBool
      let (rst, dRng) := cRng.nextBool
      let (target, eRng) := match modePick with
        | 0 => (SwitchTarget.branch br, dRng)
        | 1 =>
          let (sp?, spRng) := pickStartPoint? dRng knownCommits mainBr
          (SwitchTarget.create br sp? rst, spRng)
        | _ =>
          if knownCommits.isEmpty then (SwitchTarget.detach "HEAD", dRng)
          else
            let (c, cPickRng) := dRng.choose knownCommits ⟨""⟩
            (SwitchTarget.detach c.hex, cPickRng)
      rng := eRng
      let (_, w') ← stepObserved s!"rand[{stepIdx}] switch" cds others w
        (switch activeWt target force) (.switch activeWt target force {}) Outcome.unit
      w := w'
    | 9 =>
      let (modePick, aRng) := rng.nextNat 3
      let mode := match modePick with | 0 => ResetMode.soft | 1 => .mixed | _ => .hard
      let (rev, bRng) :=
        if knownCommits.isEmpty then ("HEAD", aRng)
        else
          let (c, cPickRng) := aRng.choose knownCommits ⟨""⟩
          (c.hex, cPickRng)
      rng := bRng
      let (_, w') ← stepObserved s!"rand[{stepIdx}] reset" cds others w
        (reset activeWt mode rev) (.reset activeWt mode rev {}) Outcome.unit
      w := w'
    | 10 =>
      let (rel, aRng) := rng.choose filePool "alpha.txt".toUTF8
      let (rev, bRng) :=
        if knownCommits.isEmpty then ("HEAD", aRng)
        else
          let (c, cPickRng) := aRng.choose knownCommits ⟨""⟩
          (c.hex, cPickRng)
      rng := bRng
      let (_, w') ← stepObserved s!"rand[{stepIdx}] showFile?" cds others w
        (showFile? activeWt rev rel) (.showFile? activeWt rev rel {}) Outcome.optBytes
      w := w'
    | 11 =>
      let (twoRev, aRng) := rng.nextBool
      let (useFilter, bRng) := aRng.nextBool
      let (rel, cRng) := bRng.choose filePool "alpha.txt".toUTF8
      let (revA, dRng) :=
        if knownCommits.isEmpty then ("HEAD", cRng)
        else let (c, pRng) := cRng.choose knownCommits ⟨""⟩; (c.hex, pRng)
      let (revB?, eRng) :=
        if twoRev && !knownCommits.isEmpty then
          let (c, pRng) := dRng.choose knownCommits ⟨""⟩
          (some c.hex, pRng)
        else (none, dRng)
      rng := eRng
      let paths := if useFilter then #[rel] else #[]
      let (_, w') ← stepObserved s!"rand[{stepIdx}] diff" cds others w
        (diffNameStatus activeWt revA revB? paths)
        (.diffNameStatus activeWt revA revB? paths {}) Outcome.diff
      w := w'
    | 12 =>
      if !knownCommits.isEmpty then
        let (a, aRng) := rng.choose knownCommits ⟨""⟩
        let (b, bRng) := aRng.choose knownCommits ⟨""⟩
        rng := bRng
        let (_, w1) ← stepObserved s!"rand[{stepIdx}] isAncestor" cds others w
          (isAncestor activeWt a b) (.isAncestor activeWt a b {}) Outcome.bool
        let (_, w2) ← stepObserved s!"rand[{stepIdx}] mergeBase?" cds others w1
          (mergeBase? activeWt a b) (.mergeBase? activeWt a b {}) Outcome.optCommit
        w := w2
    | 13 =>
      let (_, w') ← stepObserved s!"rand[{stepIdx}] listWorktrees" cds others w
        (listWorktrees activeWt) (.listWorktrees activeWt {}) Outcome.worktrees
      w := w'
    | 14 =>
      if linkedWts.size < 2 then
        let wtPath := joinStr root s!"rand-wt-{nextWtId}"
        nextWtId := nextWtId + 1
        let (variant, aRng) := rng.nextNat 4
        let (br, bRng) := aRng.choose branchPool mainBr
        let (force, cRng) := bRng.nextBool
        let (wtOpts, dRng) : WorktreeAddOptions × Rng := match variant with
          | 0 =>
            let (sp?, spRng) := pickStartPoint? cRng knownCommits mainBr
            ({ path := wtPath, detach := true, target? := sp?, force }, spRng)
          | 1 => ({ path := wtPath, target? := some br.raw, force }, cRng)
          | 2 =>
            let (sp?, spRng) := pickStartPoint? cRng knownCommits mainBr
            let (useFresh, fRng) := spRng.nextBool
            let newBr : RefName := if useFresh then ⟨s!"wt-br-{nextWtId}"⟩ else br
            ({ path := wtPath, newBranch? := some newBr, target? := sp?, force }, fRng)
          | _ =>
            if knownCommits.isEmpty then ({ path := wtPath, detach := true }, cRng)
            else
              let (c, cPickRng) := cRng.choose knownCommits ⟨""⟩
              ({ path := wtPath, target? := some c.hex }, cPickRng)
        rng := dRng
        let (res, w') ← stepObserved s!"rand[{stepIdx}] worktreeAdd" cds others w
          (worktreeAdd activeWt wtOpts) (.worktreeAdd activeWt wtOpts {}) Outcome.unit
        if res.isOk then
          linkedWts := linkedWts.push wtPath
        w := w'
    | 15 =>
      if !linkedWts.isEmpty then
        let (wtPath, aRng) := rng.choose linkedWts repo
        let (force, bRng) := aRng.nextBool
        rng := bRng
        let (res, w') ← stepObserved s!"rand[{stepIdx}] worktreeRemove" cds others w
          (worktreeRemove repo wtPath force)
          (.worktreeRemove repo wtPath force {}) Outcome.unit
        if res.isOk then
          linkedWts := linkedWts.filter (· != wtPath)
        w := w'
    | 16 =>
      let (br, aRng) := rng.choose branchPool mainBr
      rng := aRng
      let (_, w') ← stepObserved s!"rand[{stepIdx}] revParseCommit" cds others w
        (revParseCommit activeWt br.raw) (.revParseCommit activeWt br.raw {}) Outcome.commit
      w := w'
    | 17 =>
      let (pick, aRng) := rng.nextNat 3
      rng := aRng
      let (targetPath, bare) := match pick with
        | 0 => (extraRepoA, false)
        | 1 => (extraRepoB, true)
        | _ => (probeFile, false)
      let candCd := defaultCd targetPath bare
      if targetPath != probeFile && !cds.contains candCd then
        cds := cds.push candCd
      let (_, w') ← stepObserved s!"rand[{stepIdx}] init" cds others w
        (init targetPath bare (some mainBr))
        (.init targetPath bare (some mainBr) {}) Outcome.unit
      w := w'
    | 18 =>
      let (pick, aRng) := rng.nextNat 4
      rng := aRng
      let target := match pick with
        | 0 => activeWt
        | 1 => cd
        | 2 => joinStr activeWt "missing-sub"
        | _ => probeFile
      let (_, w') ← stepObserved s!"rand[{stepIdx}] isRepo" cds others w
        (isRepo target) (.isRepo target {}) Outcome.bool
      w := w'
    | 19 =>
      let wtPath := joinStr root s!"rand-scoped-{nextWtId}"
      nextWtId := nextWtId + 1
      let (sp?, aRng) := pickStartPoint? rng knownCommits mainBr
      let (writeScratch, bRng) := aRng.nextBool
      rng := bRng
      let wtOpts : WorktreeAddOptions := { path := wtPath, detach := true, target? := sp? }
      let callsRef ← IO.mkRef 0
      let preRef ← IO.mkRef (none : Option WorldState)
      let postRef ← IO.mkRef w
      let res ← withWorktree activeWt wtOpts {} fun p => do
        callsRef.modify (· + 1)
        check (← isDirOnDisk p) s!"rand[{stepIdx}] withWorktree created dir"
        preRef.set (some (← snapshotWorld cds others))
        if writeScratch then
          writeBytes (joinStr p "scoped.tmp") "x".toUTF8
        postRef.set (← snapshotWorld cds others)
        pure "ok"
      let calls ← callsRef.get
      let trace : WithWorktreeTrace String String := {
        calls
        path? := if calls == 1 then some wtPath else none
        pre? := ← preRef.get
        post := ← postRef.get
        result? := if calls == 1 then some (.ok "ok") else none
      }
      let out : StdOut := match res with
        | .ok v => .withWorktree (.ok v)
        | .error e => .withWorktree (.err e)
      if res.isOk then
        check (!(← pathExistsOnDisk wtPath)) s!"rand[{stepIdx}] withWorktree cleaned dir"
      let w' ← snapshotWorld cds others
      checkStep s!"rand[{stepIdx}] withWorktree" w w'
        (.withWorktree activeWt wtOpts {} {} trace) out
      w := w'
    | _ =>
      let (_, w1) ← stepObserved s!"rand[{stepIdx}] repoRoot" cds others w
        (repoRoot activeWt) (.repoRoot activeWt {}) Outcome.bytes
      let (_, w2) ← stepObserved s!"rand[{stepIdx}] commonDir" cds others w1
        (commonDir activeWt) (.commonDir activeWt {}) Outcome.bytes
      w := w2
    let sentinelSnap ← snapshotRawTree sentinel ByteArray.empty
    check (rawTreeEq sentinelSnap0 sentinelSnap) s!"rand[{stepIdx}] sentinel repo mutated on disk"

/-- Differential fuzz suite covering all 21 `LeanSwe.Io.Git` entrypoints against `LeanSweProofs.Io.Git.Model`. -/
def suite : FuzzSuite := {
  name := "git"
  run := fun seed steps => do
    let root ← match ← LeanSwe.Io.TempDir.createTempDir none "leanswe-git-".toUTF8 with
      | .ok dir => pure dir
      | .error e => fail s!"createTempDir failed: {repr e}"
    try
      runDirected root
      runRandomLoop root seed steps
    finally
      try discard (LeanSwe.Io.TempDir.removeTree root) catch _ => pure ()
}

end Fuzz.Git
