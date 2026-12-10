import Fuzz.Common.Rng
import Fuzz.Common.Suite
import LeanSwe.Io.Fs.Interface
import LeanSwe.Io.Git.Impl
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
  let s ← toPathStr path
  IO.FS.createDirAll s

private def runRawGit (repoPath : ByteArray) (args : Array String)
    (extraEnv : Array (ByteArray × ByteArray) := #[]) : IO ByteArray := do
  let base := Impl.buildGitEnv #[] extraEnv
  let full := #["-C".toUTF8, repoPath] ++ args.map String.toUTF8
  let spec : LeanSwe.Io.Process.RunSpec := {
    program := "/usr/bin/git".toUTF8
    args := full
    cwd := some "/".toUTF8
    env := some base
    timeoutMs := some 30000
  }
  match ← LeanSwe.Io.Process.run spec with
  | .error e => fail s!"raw git {args} process error: {repr e}"
  | .ok res =>
    match res.status with
    | .exited 0 => pure res.stdout
    | other =>
      let err := String.fromUTF8? res.stderr |>.getD "<binary>"
      let out := String.fromUTF8? res.stdout |>.getD "<binary>"
      fail s!"raw git {args} failed ({repr other}): {err} {out}"

private def mkIdent (msg : String) (allowEmpty : Bool := false) : CommitOptions :=
  { message := msg, authorName := "Alice", authorEmail := "alice@example.org", allowEmpty }

private def checkStep (label : String) (w w' : WorldState) (op : StdOp) (out : StdOut)
    (env : Env := {}) : IO Unit := do
  check (step env w w' op out) s!"model rejected {label}"

private def expectOk {α : Type} (label : String) : Except GitError α → IO α
  | .ok v => pure v
  | .error e => fail s!"{label}: expected ok, got {repr e}"

private def expectErr {α : Type} (label : String) (want : GitError) : Except GitError α → IO Unit
  | .ok _ => fail s!"{label}: expected error {repr want}, got ok"
  | .error got => check (got == want) s!"{label}: expected error {repr want}, got {repr got}"

private def updateRepo (w : WorldState) (cd : ByteArray) (f : RepoState → RepoState) :
    WorldState :=
  match w.repos.get? cd with
  | some r => { w with repos := w.repos.insert cd (f r) }
  | none => w

private def updateWt (w : WorldState) (cd wtPath : ByteArray)
    (f : WorktreeState → WorktreeState) : WorldState :=
  updateRepo w cd fun r =>
    match r.worktrees.get? wtPath with
    | some wt => { r with worktrees := r.worktrees.insert wtPath (f wt) }
    | none => r

private def defaultCd (path : ByteArray) (bare : Bool) : ByteArray :=
  if bare then path else joinStr path ".git"

private def modelWithInit (w : WorldState) (path : ByteArray) (bare : Bool) (br : RefName) :
    WorldState :=
  let cd := defaultCd path bare
  if w.repos.contains cd then w
  else
    let wt : WorktreeState := { head := .attached br none, isBare := bare }
    let r : RepoState := { mainPath := path, worktrees := ({} : Std.HashMap _ _).insert path wt }
    { repos := w.repos.insert cd r, otherPaths := w.otherPaths.erase path }

private def modelWithCommit (w : WorldState) (cd wtPath : ByteArray) (cid : CommitId) :
    WorldState :=
  updateRepo w cd fun r =>
    match r.worktrees.get? wtPath with
    | none => r
    | some wt =>
      let parents := match wt.head with
        | .attached _ (some p) => [p]
        | .attached _ none => []
        | .detached p => [p]
      let commits := r.commits.insert cid { parents, tree := wt.index }
      match wt.head with
      | .attached br _ =>
        let branches := r.branches.insert br cid
        let worktrees := r.worktrees.fold (init := r.worktrees) fun acc p cur =>
          match cur.head with
          | .attached b _ =>
            if b == br then acc.insert p { cur with head := .attached br (some cid) } else acc
          | .detached _ => acc
        { r with commits, branches, worktrees }
      | .detached _ =>
        { r with commits, worktrees := r.worktrees.insert wtPath { wt with head := .detached cid } }

private def modelWithAdd (w : WorldState) (cd wtPath : ByteArray) (paths : Array ByteArray) :
    WorldState :=
  let matchesFilter (p : ByteArray) : Bool :=
    paths.isEmpty || paths.any fun f =>
      f == p || (f.size < p.size && p.extract 0 f.size == f && p[f.size]? == some 0x2F)
  updateWt w cd wtPath fun wt =>
    let keys := wt.index.fold (init := ({} : Std.HashSet ByteArray)) (fun s k _ => s.insert k)
    let keys := wt.files.fold (init := keys) fun s k _ => s.insert k
    let newIndex := keys.fold (init := ({} : FileMap)) fun acc k =>
      let v? := if matchesFilter k then wt.files.get? k else wt.index.get? k
      match v? with
      | some v => acc.insert k v
      | none => acc
    { wt with index := newIndex }

private def treeOfCid (r : RepoState) (cid : CommitId) : FileMap :=
  (r.commits.get? cid).map CommitNode.tree |>.getD {}

private def modelTreeOf (r : RepoState) (wt : WorktreeState) : FileMap :=
  let cid? := match wt.head with
    | .attached _ c? => c?
    | .detached c => some c
  cid?.map (treeOfCid r) |>.getD {}

private def setBranchHeads (r : RepoState) (br : RefName) (cid : CommitId) : RepoState :=
  let worktrees := r.worktrees.fold (init := r.worktrees) fun acc p cur =>
    match cur.head with
    | .attached b _ =>
      if b == br then acc.insert p { cur with head := .attached br (some cid) } else acc
    | .detached _ => acc
  { r with branches := r.branches.insert br cid, worktrees }

private def modelWithSwitch (w : WorldState) (cd wtPath : ByteArray) (target : SwitchTarget)
    (force : Bool) : WorldState :=
  updateRepo w cd fun r =>
    match r.worktrees.get? wtPath with
    | none => r
    | some wt =>
      let curTree := modelTreeOf r wt
      let (r1, newHead, tgtTree) : RepoState × HeadState × FileMap :=
        match target with
        | .branch br =>
          match r.branches.get? br with
          | some cid => (r, HeadState.attached br (some cid), treeOfCid r cid)
          | none => (r, wt.head, curTree)
        | .create br startPoint? _ =>
          let sp? := match startPoint? with
            | some sp => resolveRev r (some wt) sp
            | none => match wt.head with | .attached _ c? => c? | .detached c => some c
          match sp? with
          | some cid => (setBranchHeads r br cid, HeadState.attached br (some cid), treeOfCid r cid)
          | none => (r, HeadState.attached br none, {})
        | .detach rev =>
          match resolveRev r (some wt) rev with
          | some cid => (r, HeadState.detached cid, treeOfCid r cid)
          | none => (r, wt.head, curTree)
      let keys := [curTree, tgtTree, wt.index, wt.files].foldl
        (init := ({} : Std.HashSet ByteArray)) fun s (m : FileMap) => m.fold (init := s) fun acc k _ => acc.insert k
      let resetWt := force && !(target matches .create _ none _)
      let (newIndex, newFiles) :=
        if resetWt then
          let fl := keys.fold (init := ({} : FileMap)) fun (acc : FileMap) p =>
            match tgtTree.get? p with
            | some v => acc.insert p v
            | none =>
              if wt.index.contains p then acc
              else match wt.files.get? p with | some v => acc.insert p v | none => acc
          (tgtTree, fl)
        else
          keys.fold (init := (({} : FileMap), ({} : FileMap))) fun (ix, fl) p =>
            if curTree.get? p == tgtTree.get? p then
              let ix' := match wt.index.get? p with | some v => ix.insert p v | none => ix
              let fl' := match wt.files.get? p with | some v => fl.insert p v | none => fl
              (ix', fl')
            else match tgtTree.get? p with
              | some v => (ix.insert p v, fl.insert p v)
              | none => (ix, fl)
      { r1 with
        worktrees := r1.worktrees.insert wtPath { wt with head := newHead, index := newIndex, files := newFiles } }

private def modelWithReset (w : WorldState) (cd wtPath : ByteArray) (mode : ResetMode)
    (rev : String) : WorldState :=
  updateRepo w cd fun r =>
    match r.worktrees.get? wtPath with
    | none => r
    | some wt =>
      match resolveRev r (some wt) rev with
      | none => r
      | some cid =>
        let tgtTree := treeOfCid r cid
        let (branches, worktrees) : Std.HashMap RefName CommitId × Std.HashMap ByteArray WorktreeState :=
          match wt.head with
          | .attached br _ =>
            let wts := r.worktrees.fold (init := r.worktrees) fun acc p (cur : WorktreeState) =>
              match cur.head with
              | .attached b _ =>
                if b == br then acc.insert p { cur with head := .attached br (some cid) } else acc
              | .detached _ => acc
            (r.branches.insert br cid, wts)
          | .detached _ =>
            (r.branches, r.worktrees.insert wtPath { wt with head := .detached cid })
        let wt1 := worktrees.getD wtPath wt
        let wt2 := match mode with
          | .soft => wt1
          | .mixed => { wt1 with index := tgtTree }
          | .hard =>
            let keys := [tgtTree, wt1.index, wt1.files].foldl
              (init := ({} : Std.HashSet ByteArray)) fun s (m : FileMap) => m.fold (init := s) fun acc k _ => acc.insert k
            let fl := keys.fold (init := ({} : FileMap)) fun (acc : FileMap) p =>
              match tgtTree.get? p with
              | some v => acc.insert p v
              | none =>
                if wt1.index.contains p then acc
                else match wt1.files.get? p with | some v => acc.insert p v | none => acc
            { wt1 with index := tgtTree, files := fl }
        { r with branches, worktrees := worktrees.insert wtPath wt2 }

private def modelWithWorktreeAdd (w : WorldState) (cd srcWtPath : ByteArray)
    (wtOpts : WorktreeAddOptions) : WorldState :=
  let w' := updateRepo w cd fun r =>
    let src? := r.worktrees.get? srcWtPath
    if wtOpts.detach then
      match resolveRev r src? (wtOpts.target?.getD "HEAD") with
      | none => r
      | some cid =>
        let t := (r.commits.get? cid).map (·.tree) |>.getD {}
        { r with worktrees := r.worktrees.insert wtOpts.path { head := .detached cid, index := t, files := t } }
    else if let some br := wtOpts.newBranch? then
      let cid? := match wtOpts.target? with
        | some sp => resolveRev r src? sp
        | none => src?.bind fun s => match s.head with | .attached _ c? => c? | .detached c => some c
      match cid? with
      | some cid =>
        let t := (r.commits.get? cid).map (·.tree) |>.getD {}
        let r1 := setBranchHeads r br cid
        { r1 with
          worktrees := r1.worktrees.insert wtOpts.path { head := .attached br (some cid), index := t, files := t } }
      | none =>
        { r with worktrees := r.worktrees.insert wtOpts.path { head := .attached br none } }
    else match wtOpts.target? with
      | none => r
      | some sp =>
        let br : RefName := { raw := sp }
        match r.branches.get? br with
        | some cid =>
          let t := (r.commits.get? cid).map (·.tree) |>.getD {}
          { r with worktrees := r.worktrees.insert wtOpts.path { head := .attached br (some cid), index := t, files := t } }
        | none =>
          match resolveRev r src? sp with
          | none => r
          | some cid =>
            let t := (r.commits.get? cid).map (·.tree) |>.getD {}
            { r with worktrees := r.worktrees.insert wtOpts.path { head := .detached cid, index := t, files := t } }
  { w' with otherPaths := w'.otherPaths.erase wtOpts.path }

private def checkEnvSanitization : IO Unit := do
  let poisoned : Array (ByteArray × ByteArray) := #[
    ("GIT_DIR".toUTF8, "/bad/dir".toUTF8),
    ("GIT_WORK_TREE".toUTF8, "/bad/wt".toUTF8),
    ("GIT_INDEX_FILE".toUTF8, "/bad/idx".toUTF8),
    ("GIT_AUTHOR_NAME".toUTF8, "Spoof".toUTF8),
    ("GIT_CONFIG_COUNT".toUTF8, "99".toUTF8),
    ("LC_ALL".toUTF8, "fr_FR.UTF-8".toUTF8),
    ("LC_MESSAGES".toUTF8, "de_DE.UTF-8".toUTF8),
    ("LANG".toUTF8, "es_ES.UTF-8".toUTF8),
    ("KEEP_ME".toUTF8, "ok".toUTF8)
  ]
  let cleaned := Impl.buildGitEnv poisoned #[]
  check (cleaned.contains ("KEEP_ME".toUTF8, "ok".toUTF8)) "buildGitEnv keeps benign var"
  check (!cleaned.any fun (k, _) => k == "GIT_DIR".toUTF8 || k == "GIT_WORK_TREE".toUTF8 ||
    k == "GIT_INDEX_FILE".toUTF8 || k == "GIT_AUTHOR_NAME".toUTF8 ||
    k == "LC_MESSAGES".toUTF8 || k == "LANG".toUTF8) "buildGitEnv strips inherited GIT_*/LC_*/LANG"
  check (cleaned.contains ("LC_ALL".toUTF8, "C".toUTF8)) "buildGitEnv sets LC_ALL=C"
  check (cleaned.contains ("GIT_TERMINAL_PROMPT".toUTF8, "0".toUTF8)) "buildGitEnv disables prompts"
  check (cleaned.contains ("GIT_ATTR_NOSYSTEM".toUTF8, "1".toUTF8)) "buildGitEnv disables system gitattributes"
  check (cleaned.contains ("GIT_NO_LAZY_FETCH".toUTF8, "1".toUTF8)) "buildGitEnv disables lazy fetch"
  check (cleaned.contains ("GIT_PAGER".toUTF8, "cat".toUTF8)) "buildGitEnv sets pager to cat"
  check (cleaned.contains ("GIT_LITERAL_PATHSPECS".toUTF8, "1".toUTF8)) "buildGitEnv sets literal pathspecs"
  check (cleaned.contains ("GIT_CONFIG_COUNT".toUTF8, "7".toUTF8)) "buildGitEnv sets GIT_CONFIG_COUNT=7"
  check (cleaned.contains ("GIT_CONFIG_VALUE_2".toUTF8, "/dev/null".toUTF8)) "buildGitEnv disables hooks"
  check (cleaned.contains ("GIT_CONFIG_KEY_3".toUTF8, "core.excludesFile".toUTF8)) "buildGitEnv clears excludesFile"
  check (cleaned.contains ("GIT_CONFIG_KEY_4".toUTF8, "core.attributesFile".toUTF8)) "buildGitEnv clears attributesFile"
  check (cleaned.contains ("GIT_CONFIG_KEY_5".toUTF8, "core.fsmonitor".toUTF8)) "buildGitEnv disables fsmonitor"
  check (cleaned.contains ("GIT_CONFIG_KEY_6".toUTF8, "commit.gpgsign".toUTF8)) "buildGitEnv disables gpgsign"
  let denyRes : LeanSwe.Io.Process.RunResult := {
    status := .exited 128
    stdout := ByteArray.empty
    stderr := "fatal: cannot change to '/tmp/no such file or directory': Permission denied\n".toUTF8
  }
  check (!Impl.isNotRepoOrMissing denyRes) "cannot change to permission denied is not missing"
  check (Impl.classifyGitFailure denyRes == .commandFailed) "cannot change to permission denied maps to commandFailed"
  let treeDenyRes : LeanSwe.Io.Process.RunResult := {
    status := .exited 128
    stdout := ByteArray.empty
    stderr := "fatal: cannot change to '/tmp/does not exist in x': Permission denied\n".toUTF8
  }
  check (!Impl.isMissingTreePath treeDenyRes) "cannot change to does not spoof missing tree path"

private def checkInvalidInputs (repo : ByteArray) (w : WorldState) : IO Unit := do
  let noTool : Env := { toolAvailable := false }
  let longPath := ("/".toUTF8) ++ ByteArray.mk (Array.replicate 4096 0x61)
  let nulPath := "/tmp/a".toUTF8.push 0 ++ "b".toUTF8
  let badPaths : Array ByteArray := #[
    ByteArray.empty,
    "rel/path".toUTF8,
    "/tmp/trail/".toUTF8,
    "/tmp//dup".toUTF8,
    "/tmp/./dot".toUTF8,
    "/tmp/../up".toUTF8,
    nulPath,
    longPath
  ]
  for p in badPaths do
    let r ← isRepo p
    expectErr "bad path isRepo" .invalidInput r
    checkStep "bad path isRepo" w w (.isRepo p {}) (.bool r) noTool
    let ri ← init p
    expectErr "bad path init" .invalidInput ri
    checkStep "bad path init" w w (.init p false none {}) (.unit ri) noTool
  let badRefs : Array String := #[
    "", "-lead", "HEAD", "@", "a..b", "a@{b}", "a.lock", "a.lock/b", "a/.b",
    "a/", "/a", "a//b", "a b", "a~1", "a^1", "a:b", "a?b", "a*b", "a[b",
    "a\\b", "a.", "a\nb", "a\x00b", "a\x7fb"
  ]
  for s in badRefs do
    let ref : RefName := { raw := s }
    let r ← createBranch repo ref
    expectErr s!"bad ref {s}" .invalidInput r
    checkStep "bad ref" w w (.createBranch repo ref none false {}) (.unit r) noTool
  let badRevs : Array String := #["", "-opt", "^HEAD", "HEAD:file", "a..b", "a b", "café", "a\x00b", "a\nb"]
  for rev in badRevs do
    let r ← revParseCommit repo rev
    expectErr s!"bad rev {rev}" .invalidInput r
    checkStep "bad rev" w w (.revParseCommit repo rev {}) (.commit r) noTool
  let badCommitIds : Array String := #[
    "",
    "1234",
    String.ofList (List.replicate 40 'A'),
    String.ofList (List.replicate 40 'g'),
    String.ofList (List.replicate 41 'a')
  ]
  let zero40 : CommitId := { hex := String.ofList (List.replicate 40 '0') }
  for h in badCommitIds do
    let bad : CommitId := { hex := h }
    let r ← isAncestor repo bad zero40
    expectErr "bad commitId" .invalidInput r
    checkStep "bad commitId" w w (.isAncestor repo bad zero40 {}) (.bool r) noTool
  let badRelPaths : Array ByteArray := #[
    ByteArray.empty, "/abs".toUTF8, "trail/".toUTF8, "a//b".toUTF8,
    ".".toUTF8, "..".toUTF8, "a/../b".toUTF8, "a/./b".toUTF8, "a".toUTF8.push 0
  ]
  for rp in badRelPaths do
    let r ← showFile? repo "HEAD" rp
    expectErr "bad relPath" .invalidInput r
    checkStep "bad relPath" w w (.showFile? repo "HEAD" rp {}) (.optBytes r) noTool
  let rEmptyAdd ← add repo #[] false
  expectErr "empty add without all" .invalidInput rEmptyAdd
  checkStep "empty add" w w (.add repo #[] false {}) (.unit rEmptyAdd) noTool
  let rAllWithPaths ← add repo #["a.txt".toUTF8] true
  expectErr "add all with paths" .invalidInput rAllWithPaths
  checkStep "add all with paths" w w (.add repo #["a.txt".toUTF8] true {}) (.unit rAllWithPaths) noTool
  let badIdents : Array String := #["", "   ", ",", ":", ";", "<", ">", "\"", "\\", "'", "a\x00b"]
  for idStr in badIdents do
    let cOpts : CommitOptions := { message := "ok", authorName := idStr, authorEmail := "a@b" }
    let r ← commit repo cOpts
    expectErr s!"bad authorName {idStr}" .invalidInput r
    checkStep "bad authorName" w w (.commit repo cOpts {}) (.commit r) noTool
    let cOpts2 : CommitOptions := { message := "ok", authorName := "a", authorEmail := idStr }
    let r2 ← commit repo cOpts2
    expectErr s!"bad authorEmail {idStr}" .invalidInput r2
    let cOpts3 : CommitOptions := {
      message := "ok", authorName := "a", authorEmail := "a@b", committerName? := some idStr
    }
    let r3 ← commit repo cOpts3
    expectErr s!"bad committerName {idStr}" .invalidInput r3
  let rEmptyMsg ← commit repo (mkIdent "")
  expectErr "empty commit message" .invalidInput rEmptyMsg
  let rNulMsg ← commit repo (mkIdent "hi\x00there")
  expectErr "nul commit message" .invalidInput rNulMsg
  let wtPath := joinStr repo "wt-bad"
  let badWt1 : WorktreeAddOptions := { path := wtPath, newBranch? := some ⟨"b"⟩, detach := true }
  expectErr "wt detach+newBranch" .invalidInput (← worktreeAdd repo badWt1)
  let badWt2 : WorktreeAddOptions := { path := wtPath }
  expectErr "wt all-none" .invalidInput (← worktreeAdd repo badWt2)
  let zeroCap : GitOptions := { maxOutputBytes := some 0 }
  expectErr "maxOutputBytes=0" .invalidInput (← isRepo repo zeroCap)
  let zeroTime : GitOptions := { timeoutMs := some 0 }
  expectErr "invalid path precedes timeoutMs=0" .invalidInput (← isRepo "rel".toUTF8 zeroTime)

private def runDirectedDag (root : ByteArray) (mainBr : RefName) : IO Unit := do
  let dagRepo := joinStr root "dag-repo"
  expectOk "init dagRepo" (← init dagRepo false (some mainBr))
  let idEnv := Impl.commitEnv (mkIdent "m")
  let mkDagCommit (msg file content : String) : IO CommitId := do
    writeBytes (joinStr dagRepo file) content.toUTF8
    expectOk s!"dag add {msg}" (← add dagRepo #[file.toUTF8] false)
    expectOk s!"dag commit {msg}" (← commit dagRepo (mkIdent msg))
  let baseCid ← mkDagCommit "base" "base.txt" "0"
  let leftCid ← mkDagCommit "left" "left.txt" "L"
  expectOk "dag branch right" (← switch dagRepo (.create ⟨"right"⟩ (some baseCid.hex) false))
  let rightCid ← mkDagCommit "right" "right.txt" "R"
  let _ ← runRawGit dagRepo #["merge", "--no-ff", "-m", "mR", leftCid.hex] idEnv
  let mRight ← expectOk "dag rev mRight" (← revParseCommit dagRepo "HEAD")
  expectOk "dag switch main" (← switch dagRepo (.branch mainBr))
  let _ ← runRawGit dagRepo #["merge", "--no-ff", "-m", "mL", rightCid.hex] idEnv
  let mLeft ← expectOk "dag rev mLeft" (← revParseCommit dagRepo "HEAD")
  let mbCross ← expectOk "criss-cross mergeBase" (← mergeBase? dagRepo mLeft mRight)
  let dagState : RepoState := {
    mainPath := dagRepo
    commits := ({} : Std.HashMap CommitId CommitNode)
      |>.insert baseCid { parents := [] }
      |>.insert leftCid { parents := [baseCid] }
      |>.insert rightCid { parents := [baseCid] }
      |>.insert mLeft { parents := [leftCid, rightCid] }
      |>.insert mRight { parents := [rightCid, leftCid] }
    branches := ({} : Std.HashMap RefName CommitId)
      |>.insert mainBr mLeft
      |>.insert ⟨"right"⟩ mRight
    worktrees := ({} : Std.HashMap ByteArray WorktreeState)
      |>.insert dagRepo { head := .attached mainBr (some mLeft) }
  }
  check (validMergeBase dagState mLeft mRight mbCross)
    s!"criss-cross mergeBase rejected: {repr mbCross}"
  let _ ← runRawGit dagRepo #["checkout", "--orphan", "island"]
  let _ ← runRawGit dagRepo #["rm", "-rf", "."]
  let islandCid ← expectOk "island commit" (← commit dagRepo (mkIdent "island" true))
  check ((← mergeBase? dagRepo baseCid islandCid) == .ok none) "disjoint mergeBase is none"
  check ((← isAncestor dagRepo baseCid islandCid) == .ok false) "disjoint isAncestor is false"

private def runDirectedTail (root repo mainCd nonEmptyDir binRel : ByteArray) (mainBr : RefName)
    (c1 c2 : CommitId) (w : WorldState) : IO Unit := do
  let withWtPath := joinStr root "scoped-wt"
  let scopedOpts : WorktreeAddOptions := { path := withWtPath, detach := true, target? := some c2.hex }
  let callsRef ← IO.mkRef 0
  let badScoped : WorktreeAddOptions := { path := nonEmptyDir, detach := true }
  let rFailScoped ← withWorktree repo badScoped {} fun _ => do
    callsRef.modify (· + 1)
    pure "never"
  expectErr "withWorktree failed add" .alreadyExists rFailScoped
  let failTrace : WithWorktreeTrace String String := {
    calls := ← callsRef.get, path? := none, pre? := none, post := w, result? := none
  }
  checkStep "withWorktree failed add" w w (.withWorktree repo badScoped {} {} failTrace)
    (.withWorktree (.err .alreadyExists))
  let preRef ← IO.mkRef (none : Option WorldState)
  let postRef ← IO.mkRef w
  let rOkScoped ← withWorktree repo scopedOpts {} fun p => do
    callsRef.modify (· + 1)
    check (p == withWtPath) "withWorktree passes exact path"
    let wPre := modelWithWorktreeAdd w mainCd repo scopedOpts
    preRef.set (some wPre)
    writeBytes (joinStr p "scratch.txt") "tmp".toUTF8
    postRef.set (updateWt wPre mainCd withWtPath fun wt => {
      wt with files := wt.files.insert "scratch.txt".toUTF8 "tmp".toUTF8
    })
    pure "done"
  check (rOkScoped == .ok "done") "withWorktree ok value"
  let okTrace : WithWorktreeTrace String String := {
    calls := ← callsRef.get
    path? := some withWtPath
    pre? := ← preRef.get
    post := ← postRef.get
    result? := some (.ok "done")
  }
  checkStep "withWorktree ok" w w (.withWorktree repo scopedOpts {} {} okTrace)
    (.withWorktree (.ok "done"))
  callsRef.set 0
  preRef.set none
  let caughtMsg ←
    try
      let _ : Except GitError String ← withWorktree repo scopedOpts {} fun p => do
        callsRef.modify (· + 1)
        let wPre := modelWithWorktreeAdd w mainCd repo scopedOpts
        preRef.set (some wPre)
        postRef.set wPre
        throw (IO.userError s!"boom:{(← toPathStr p)}")
      fail "withWorktree must rethrow"
    catch e => pure e.toString
  check (caughtMsg == s!"boom:{(← toPathStr withWtPath)}") "withWorktree preserves IO.Error"
  let throwTrace : WithWorktreeTrace String String := {
    calls := ← callsRef.get
    path? := some withWtPath
    pre? := ← preRef.get
    post := ← postRef.get
    result? := some (.error caughtMsg)
  }
  checkStep "withWorktree throw" w w (.withWorktree repo scopedOpts {} {} throwTrace)
    (.withWorktree (.threw caughtMsg))
  callsRef.set 0
  let rLockedCleanup ← withWorktree repo scopedOpts {} fun p => do
    callsRef.modify (· + 1)
    let wPre := modelWithWorktreeAdd w mainCd repo scopedOpts
    preRef.set (some wPre)
    let _ ← runRawGit repo #["worktree", "lock", (← toPathStr p)]
    postRef.set (updateWt wPre mainCd withWtPath fun wt => { wt with isLocked := true })
    pure "clean-body"
  expectErr "withWorktree locked cleanup" .branchInUse rLockedCleanup
  let wStillLocked ← postRef.get
  let lockTrace : WithWorktreeTrace String String := {
    calls := ← callsRef.get
    path? := some withWtPath
    pre? := ← preRef.get
    post := wStillLocked
    result? := some (.ok "clean-body")
  }
  checkStep "withWorktree locked cleanup" w wStillLocked
    (.withWorktree repo scopedOpts {} {} lockTrace) (.withWorktree (.err .branchInUse))
  let _ ← runRawGit repo #["worktree", "unlock", (← toPathStr withWtPath)]
  expectOk "cleanup unlocked scoped wt" (← worktreeRemove repo withWtPath true)
  let rTimeout ← revParseCommit repo "HEAD" { timeoutMs := some 0 }
  expectErr "timeoutMs=0" .timedOut rTimeout
  checkStep "timeoutMs=0 default env" w w (.revParseCommit repo "HEAD" { timeoutMs := some 0 })
    (.commit rTimeout)
  check (!step {} w w ((.revParseCommit repo "HEAD" { timeoutMs := some 0 }) : StdOp)
      ((.commit (.ok c2)) : StdOut))
    "model requires timedOut for timeoutMs=0"
  let xdgDir := joinStr root "xdg"
  let xdgRepo := joinStr root "xdg-repo"
  writeBytes (joinStr xdgDir "git/ignore") "*.ign\n".toUTF8
  expectOk "init xdgRepo" (← init xdgRepo false (some mainBr))
  writeBytes (joinStr xdgRepo "sample.ign") "keep".toUTF8
  let xdgEnv := Impl.buildGitEnv #[("XDG_CONFIG_HOME".toUTF8, xdgDir)] #[]
  let xdgSpec := Impl.mkGitSpec
    (Impl.repoArgs xdgRepo (#["status", "--porcelain=v1", "-z", "--no-renames", "-uall"].map String.toUTF8))
    xdgEnv ByteArray.empty none (some 30000)
  match ← LeanSwe.Io.Process.run xdgSpec with
  | .error e => fail s!"xdg ignore probe error: {repr e}"
  | .ok xdgRes =>
    let entries := Impl.parsePorcelainStatusZ xdgRes.stdout |>.getD #[]
    check (entries.contains { indexStatus := none, worktreeStatus := some .untracked, path := "sample.ign".toUTF8 })
      "XDG_CONFIG_HOME/git/ignore is isolated"
  expectErr "add missing already exists" .notFound (← add repo #["already exists".toUTF8] false)
  expectErr "worktreeRemove missing already exists" .notFound
    (← worktreeRemove repo (joinStr root "already exists") false)
  expectErr "switch branch commit id" .notFound (← switch repo (.branch ⟨c1.hex⟩))
  expectErr "diffNameStatus HEAD^!" .notFound (← diffNameStatus repo "HEAD^!")
  let spoofFile := joinStr repo "already exists.txt"
  writeBytes spoofFile "untracked".toUTF8
  let wSpoof := updateWt w mainCd repo fun wt => {
    wt with files := wt.files.insert "already exists.txt".toUTF8 "untracked".toUTF8
  }
  let rSpoofCommit ← commit repo (mkIdent "clean with spoof file")
  expectErr "clean commit with already exists.txt" .nothingToCommit rSpoofCommit
  checkStep "clean commit with already exists.txt" wSpoof wSpoof
    (.commit repo (mkIdent "clean with spoof file") {}) (.commit rSpoofCommit)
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
  let wSub1 := updateWt w mainCd repo fun wt => {
    wt with files := wt.files.insert subTargetRel "s1".toUTF8
  }
  expectOk "add from subdir with root-relative path" (← add subDir #[subTargetRel] false)
  let wSub2 := modelWithAdd wSub1 mainCd repo #[subTargetRel]
  checkStep "add from subdir" wSub1 wSub2 (.add subDir #[subTargetRel] false {}) (.unit (.ok ()))
  let diffSubWt ← expectOk "diff worktree from subdir" (← diffNameStatus subDir c1.hex none #[subTargetRel])
  check (diffSubWt == #[{ kind := .added, path := subTargetRel }])
    "diff worktree from subdir uses root-relative path"
  checkStep "diff worktree from subdir" wSub2 wSub2
    (.diffNameStatus subDir c1.hex none #[subTargetRel] {}) (.diff (.ok diffSubWt))
  let diffSubTwo ← expectOk "diff two revs from subdir"
    (← diffNameStatus subDir c1.hex (some c2.hex) #["lit*.txt".toUTF8])
  check (diffSubTwo == #[{ kind := .modified, path := "lit*.txt".toUTF8 }])
    "diff two revs from subdir uses root-relative path"
  expectOk "reset hard cleanup subdir check" (← reset repo .hard c2.hex)
  let tight : GitOptions := { maxOutputBytes := some 4 }
  let rCapRoot ← repoRoot repo tight
  expectErr "tight cap repoRoot" .outputTooLarge rCapRoot
  checkStep "tight cap repoRoot" w w (.repoRoot repo tight) (.bytes rCapRoot) { outputLimitHit := true }
  expectErr "tight cap revParse" .outputTooLarge (← revParseCommit repo "HEAD" tight)
  expectErr "tight cap showFile?" .outputTooLarge (← showFile? repo c1.hex binRel tight)
  let bareClone := joinStr root "bare-clone"
  let _ ← runRawGit root #["clone", "--bare", (← toPathStr repo), (← toPathStr bareClone)]
  check ((← diffNameStatus bareClone c1.hex (some c2.hex)).isOk) "bare diff revA revB ok"
  check ((← diffNameStatus bareClone c1.hex (some c2.hex) #["lit*.txt".toUTF8]) ==
    .ok #[{ kind := .modified, path := "lit*.txt".toUTF8 }]) "bare diff revA revB with paths ok"
  expectErr "bare diff worktree" .notARepo (← diffNameStatus bareClone c1.hex none)
  expectErr "bare status" .notARepo (← status bareClone)
  expectErr "bare reset mixed" .notARepo (← reset bareClone .mixed c1.hex)
  expectErr "bare reset hard" .notARepo (← reset bareClone .hard c1.hex)
  expectOk "bare reset soft" (← reset bareClone .soft c1.hex)
  runDirectedDag root mainBr

private def runDirected (root : ByteArray) : IO Unit := do
  checkEnvSanitization
  let repo := joinStr root "main-repo"
  let bare := joinStr root "bare-repo"
  let defRepo := joinStr root "default-branch-repo"
  let emptyDir := joinStr root "empty-dir"
  let nonEmptyDir := joinStr root "nonempty-dir"
  let regFile := joinStr root "plain.txt"
  let missing := joinStr root "does-not-exist"
  makeDir emptyDir
  makeDir nonEmptyDir
  writeBytes (joinStr nonEmptyDir "keep") "x".toUTF8
  writeBytes regFile "hello".toUTF8
  let mut w : WorldState := {
    otherPaths := ({} : Std.HashMap ByteArray PathKind)
      |>.insert emptyDir .emptyDir
      |>.insert nonEmptyDir .nonEmptyDir
      |>.insert regFile .file
  }
  let rInitFile ← init regFile
  expectErr "init on file" .alreadyExists rInitFile
  checkStep "init on file" w w (.init regFile false none {}) (.unit rInitFile)
  let mainBr : RefName := ⟨"main"⟩
  expectOk "init main" (← init repo false (some mainBr))
  let w1 := modelWithInit w repo false mainBr
  checkStep "init main" w w1 (.init repo false (some mainBr) {}) (.unit (.ok ()))
  w := w1
  expectOk "reinit main" (← init repo false (some mainBr))
  checkStep "reinit main" w w (.init repo false (some mainBr) {}) (.unit (.ok ()))
  expectOk "init bare" (← init bare true (some mainBr))
  let w2 := modelWithInit w bare true mainBr
  checkStep "init bare" w w2 (.init bare true (some mainBr) {}) (.unit (.ok ()))
  w := w2
  expectOk "init default branch" (← init defRepo false none)
  let defHead ← expectOk "default branch headState" (← headState defRepo)
  let defBr ← match defHead with
    | .attached br none => pure br
    | other => fail s!"expected unborn attached default branch, got {repr other}"
  let w3 := modelWithInit w defRepo false defBr
  checkStep "init default branch" w w3 (.init defRepo false none {}) (.unit (.ok ()))
  w := w3
  checkInvalidInputs repo w
  let hookPath := joinStr repo ".git/hooks/pre-commit"
  writeBytes hookPath "#!/bin/sh\nexit 1\n".toUTF8
  let _ ← LeanSwe.Io.Fs.chmod hookPath 0o755
  let sub := joinStr repo "sub/nested"
  makeDir sub
  for (lbl, p, want) in #[
      ("isRepo root", repo, true), ("isRepo sub", sub, true), ("isRepo bare", bare, true),
      ("isRepo .git", joinStr repo ".git", true), ("isRepo empty", emptyDir, false),
      ("isRepo file", regFile, false), ("isRepo missing", missing, false)] do
    let r ← isRepo p
    check (r == .ok want) s!"{lbl}: got {repr r}"
    checkStep lbl w w (.isRepo p {}) (.bool r)
  let rrRoot ← repoRoot repo
  check (rrRoot == .ok repo) "repoRoot root"
  checkStep "repoRoot root" w w (.repoRoot repo {}) (.bytes rrRoot)
  let rrSub ← repoRoot sub
  check (rrSub == .ok repo) "repoRoot sub"
  checkStep "repoRoot sub" w w (.repoRoot sub {}) (.bytes rrSub)
  for (lbl, p, want) in #[
      ("repoRoot bare", bare, GitError.notARepo),
      ("repoRoot .git", joinStr repo ".git", .notARepo),
      ("repoRoot empty", emptyDir, .notARepo),
      ("repoRoot file", regFile, .notARepo),
      ("repoRoot missing", missing, .notFound)] do
    let r ← repoRoot p
    expectErr lbl want r
    checkStep lbl w w (.repoRoot p {}) (.bytes r)
  let mainCd := defaultCd repo false
  check ((← commonDir sub) == .ok mainCd) "commonDir sub"
  check ((← commonDir bare) == .ok bare) "commonDir bare"
  let hsUnborn ← headState repo
  check (hsUnborn == .ok (.attached mainBr none)) "unborn headState"
  checkStep "unborn headState" w w (.headState repo {}) (.head hsUnborn)
  let rpUnborn ← revParseCommit repo "HEAD"
  expectErr "unborn revParse" .notFound rpUnborn
  checkStep "unborn revParse" w w (.revParseCommit repo "HEAD" {}) (.commit rpUnborn)
  let nothingUnborn ← commit repo (mkIdent "empty")
  expectErr "unborn nothingToCommit" .nothingToCommit nothingUnborn
  checkStep "unborn nothingToCommit" w w (.commit repo (mkIdent "empty") {}) (.commit nothingUnborn)
  let tmpUnbornBr : RefName := ⟨"boot"⟩
  expectOk "switch create unborn" (← switch repo (.create tmpUnbornBr none false))
  let wu := modelWithSwitch w mainCd repo (.create tmpUnbornBr none false) false
  checkStep "switch create unborn" w wu (.switch repo (.create tmpUnbornBr none false) false {}) (.unit (.ok ()))
  w := wu
  expectOk "switch back main unborn" (← switch repo (.create mainBr none false))
  w := modelWithSwitch w mainCd repo (.create mainBr none false) false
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
  w := updateWt w mainCd repo fun wt => {
    wt with
    files := wt.files
      |>.insert spaceRel "v1".toUTF8
      |>.insert binRel binData
      |>.insert litStar "s1".toUTF8
      |>.insert litOther "o1".toUTF8
      |>.insert litBrack "b1".toUTF8
      |>.insert litA "a1".toUTF8
  }
  let stUntracked ← status repo
  checkStep "status untracked" w w (.status repo {}) (.status stUntracked)
  expectErr "add missing" .notFound (← add repo #["nope.txt".toUTF8] false)
  expectOk "add explicit" (← add repo #[spaceRel, binRel] false)
  let wa := modelWithAdd w mainCd repo #[spaceRel, binRel]
  checkStep "add explicit" w wa (.add repo #[spaceRel, binRel] false {}) (.unit (.ok ()))
  w := wa
  let stStaged ← status repo
  checkStep "status staged+untracked" w w (.status repo {}) (.status stStaged)
  expectOk "add all" (← add repo #[] true)
  w := modelWithAdd w mainCd repo #[]
  let cOpts1 : CommitOptions := {
    message := "#verbatim headline  \n\nbody"
    authorName := "Alice"
    authorEmail := "alice@example.org"
    committerName? := some "Bob"
    committerEmail? := some "bob@example.org"
  }
  let c1 ← expectOk "commit c1" (← commit repo cOpts1)
  let wc1 := modelWithCommit w mainCd repo c1
  checkStep "commit c1" w wc1 (.commit repo cOpts1 {}) (.commit (.ok c1))
  w := wc1
  let fmtOut ← runRawGit repo #["log", "-1", "--format=%an|%ae|%cn|%ce|%B"]
  check (fmtOut == "Alice|alice@example.org|Bob|bob@example.org|#verbatim headline  \n\nbody\n".toUTF8)
    "commit ident and verbatim message preserved"
  let nothingClean ← commit repo (mkIdent "nope")
  expectErr "clean nothingToCommit" .nothingToCommit nothingClean
  checkStep "clean nothingToCommit" w w (.commit repo (mkIdent "nope") {}) (.commit nothingClean)
  let cEmpty ← expectOk "allowEmpty commit" (← commit repo (mkIdent "empty ok" true))
  let wce := modelWithCommit w mainCd repo cEmpty
  checkStep "allowEmpty commit" w wce (.commit repo (mkIdent "empty ok" true) {}) (.commit (.ok cEmpty))
  w := wce
  check ((← revParseCommit repo "HEAD~1") == .ok c1) "revParse HEAD~1"
  check ((← revParseCommit repo "@^") == .ok c1) "revParse @^"
  check ((← revParseCommit repo "refs/heads/main") == .ok cEmpty) "revParse refs/heads/main"
  check ((← revParseCommit repo (c1.hex.take 8).toString) == .ok c1) "revParse short prefix"
  check ((← showFile? repo c1.hex binRel) == .ok (some binData)) "showFile? binary blob"
  let sfDir ← showFile? repo c1.hex "dir name".toUTF8
  check (sfDir == .ok none) "showFile? tree dir is none"
  checkStep "showFile? tree dir" w w (.showFile? repo c1.hex "dir name".toUTF8 {}) (.optBytes sfDir)
  let sfMiss ← showFile? repo c1.hex "absent.txt".toUTF8
  check (sfMiss == .ok none) "showFile? missing blob is none"
  expectErr "showFile? bad rev" .notFound (← showFile? repo "no-such-ref" binRel)
  writeBytes (joinBytes repo litStar) "s2".toUTF8
  writeBytes (joinBytes repo litOther) "o2".toUTF8
  writeBytes (joinBytes repo litBrack) "b2".toUTF8
  writeBytes (joinBytes repo litA) "a2".toUTF8
  w := updateWt w mainCd repo fun wt => {
    wt with
    files := wt.files
      |>.insert litStar "s2".toUTF8
      |>.insert litOther "o2".toUTF8
      |>.insert litBrack "b2".toUTF8
      |>.insert litA "a2".toUTF8
  }
  let diffLit ← expectOk "diff literal pathspec" (← diffNameStatus repo c1.hex none #[litStar, litBrack])
  check (diffLit.size == 2 && diffLit.contains { kind := .modified, path := litStar } &&
    diffLit.contains { kind := .modified, path := litBrack }) "literal pathspecs do not glob"
  checkStep "diff literal pathspec" w w (.diffNameStatus repo c1.hex none #[litStar, litBrack] {}) (.diff (.ok diffLit))
  expectOk "add literal changes" (← add repo #[] true)
  w := modelWithAdd w mainCd repo #[]
  unlinkFile (joinBytes repo spaceRel)
  writeBytes (joinBytes repo "moved space.txt".toUTF8) "v1".toUTF8
  w := updateWt w mainCd repo fun wt => {
    wt with files := (wt.files.erase spaceRel).insert "moved space.txt".toUTF8 "v1".toUTF8
  }
  expectOk "add move" (← add repo #[] true)
  w := modelWithAdd w mainCd repo #[]
  let stNoRen ← expectOk "status no renames" (← status repo)
  check (stNoRen.contains { indexStatus := some .deleted, worktreeStatus := none, path := spaceRel } &&
    stNoRen.contains { indexStatus := some .added, worktreeStatus := none, path := "moved space.txt".toUTF8 })
    "status disables rename pairing"
  checkStep "status no renames" w w (.status repo {}) (.status (.ok stNoRen))
  let c2 ← expectOk "commit c2" (← commit repo (mkIdent "c2"))
  w := modelWithCommit w mainCd repo c2
  let diff12 ← diffNameStatus repo c1.hex (some c2.hex)
  checkStep "diff c1 c2" w w (.diffNameStatus repo c1.hex (some c2.hex) #[] {}) (.diff diff12)
  expectOk "reset hard c1" (← reset repo .hard c1.hex)
  w := modelWithReset w mainCd repo .hard c1.hex
  expectOk "reset mixed c2" (← reset repo .mixed c2.hex)
  w := modelWithReset w mainCd repo .mixed c2.hex
  let stAfterMixed ← status repo
  checkStep "status after mixed reset" w w (.status repo {}) (.status stAfterMixed)
  expectOk "reset soft c1" (← reset repo .soft c1.hex)
  w := modelWithReset w mainCd repo .soft c1.hex
  let stAfterSoft ← status repo
  checkStep "status after soft reset" w w (.status repo {}) (.status stAfterSoft)
  expectOk "reset hard c2 restore" (← reset repo .hard c2.hex)
  w := modelWithReset w mainCd repo .hard c2.hex
  expectErr "reset missing rev" .notFound (← reset repo .hard "missing-rev")
  let featBr : RefName := ⟨"feat/topic"⟩
  expectOk "createBranch feat" (← createBranch repo featBr (some c1.hex) false)
  w := updateRepo w mainCd fun r => { r with branches := r.branches.insert featBr c1 }
  expectErr "createBranch dup" .alreadyExists (← createBranch repo featBr (some c2.hex) false)
  let rDupMissing ← createBranch repo featBr (some "no-such-start") false
  expectErr "createBranch dup missing startPoint" .alreadyExists rDupMissing
  checkStep "createBranch dup missing startPoint" w w
    (.createBranch repo featBr (some "no-such-start") false {}) (.unit rDupMissing)
  expectErr "createBranch force checked-out" .branchInUse (← createBranch repo mainBr (some c1.hex) true)
  expectOk "createBranch force" (← createBranch repo featBr (some c2.hex) true)
  w := updateRepo w mainCd fun r => { r with branches := r.branches.insert featBr c2 }
  expectErr "deleteBranch checked-out" .branchInUse (← deleteBranch repo mainBr true)
  expectErr "deleteBranch missing" .notFound (← deleteBranch repo ⟨"absent"⟩ false)
  expectOk "switch feat" (← switch repo (.branch featBr))
  w := modelWithSwitch w mainCd repo (.branch featBr) false
  writeBytes (joinBytes repo litA) "feat-val".toUTF8
  w := updateWt w mainCd repo fun wt => { wt with files := wt.files.insert litA "feat-val".toUTF8 }
  expectOk "add feat" (← add repo #[litA] false)
  w := modelWithAdd w mainCd repo #[litA]
  let cFeat ← expectOk "commit feat" (← commit repo (mkIdent "feat"))
  w := modelWithCommit w mainCd repo cFeat
  writeBytes (joinBytes repo litA) "dirty-val".toUTF8
  w := updateWt w mainCd repo fun wt => { wt with files := wt.files.insert litA "dirty-val".toUTF8 }
  let swDirty ← switch repo (.branch mainBr) false
  expectErr "switch dirty tracked" .dirtyWorktree swDirty
  checkStep "switch dirty tracked" w w (.switch repo (.branch mainBr) false {}) (.unit swDirty)
  expectOk "switch force main" (← switch repo (.branch mainBr) true)
  w := modelWithSwitch w mainCd repo (.branch mainBr) true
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
  expectOk "worktreeAdd feat" (← worktreeAdd repo wtOpts)
  w := modelWithWorktreeAdd w mainCd repo wtOpts
  check ((← commonDir wtPath) == .ok mainCd) "linked worktree commonDir"
  check ((← repoRoot wtPath) == .ok wtPath) "linked worktree repoRoot"
  expectErr "switch branch in use" .branchInUse (← switch repo (.branch featBr))
  expectErr "worktreeAdd branch in use" .branchInUse (← worktreeAdd repo { path := joinStr root "wt-dup", target? := some featBr.raw })
  expectErr "worktreeAdd dup branch" .alreadyExists (← worktreeAdd repo { path := joinStr root "wt-dup", newBranch? := some featBr })
  expectErr "worktreeAdd nonempty" .alreadyExists (← worktreeAdd repo { path := nonEmptyDir, detach := true })
  expectErr "worktreeAdd file" .alreadyExists (← worktreeAdd repo { path := regFile, detach := true })
  let wtEmptyOpts : WorktreeAddOptions := { path := emptyDir, detach := true, target? := some c1.hex }
  expectOk "worktreeAdd empty dir" (← worktreeAdd repo wtEmptyOpts)
  w := modelWithWorktreeAdd w mainCd repo wtEmptyOpts
  expectOk "worktreeRemove empty dir" (← worktreeRemove repo emptyDir false)
  w := updateRepo w mainCd fun r => { r with worktrees := r.worktrees.erase emptyDir }
  writeBytes (joinStr wtPath "dirty.txt") "u".toUTF8
  w := updateWt w mainCd wtPath fun wt => { wt with files := wt.files.insert "dirty.txt".toUTF8 "u".toUTF8 }
  expectErr "worktreeRemove dirty" .dirtyWorktree (← worktreeRemove repo wtPath false)
  let _ ← runRawGit repo #["worktree", "lock", "--reason", "hold", (← toPathStr wtPath)]
  w := updateWt w mainCd wtPath fun wt => { wt with isLocked := true, lockReason := some "hold".toUTF8 }
  let wts ← listWorktrees repo
  checkStep "listWorktrees locked" w w (.listWorktrees repo {}) (.worktrees wts)
  expectErr "worktreeRemove locked single force" .branchInUse (← worktreeRemove repo wtPath true)
  expectErr "worktreeRemove main" .branchInUse (← worktreeRemove repo repo true)
  expectErr "worktreeRemove missing" .notFound (← worktreeRemove repo (joinStr root "no-wt") false)
  let _ ← runRawGit repo #["worktree", "unlock", (← toPathStr wtPath)]
  w := updateWt w mainCd wtPath fun wt => { wt with isLocked := false, lockReason := none }
  expectOk "worktreeRemove force" (← worktreeRemove repo wtPath true)
  w := updateRepo w mainCd fun r => { r with worktrees := r.worktrees.erase wtPath }
  expectOk "deleteBranch force unmerged" (← deleteBranch repo featBr true)
  w := updateRepo w mainCd fun r => { r with branches := r.branches.erase featBr }
  let resetBr : RefName := ⟨"reset-br"⟩
  let swUntracked ← switch repo (.create resetBr (some c1.hex) false)
  expectErr "switch create untracked clobber" .dirtyWorktree swUntracked
  checkStep "switch create untracked clobber" w w (.switch repo (.create resetBr (some c1.hex) false) false {})
    (.unit swUntracked)
  unlinkFile (joinBytes repo spaceRel)
  w := updateWt w mainCd repo fun wt => { wt with files := wt.files.erase spaceRel }
  expectOk "switch create" (← switch repo (.create resetBr (some c1.hex) false))
  w := modelWithSwitch w mainCd repo (.create resetBr (some c1.hex) false) false
  expectErr "switch create dup" .alreadyExists (← switch repo (.create resetBr (some c2.hex) false))
  expectOk "switch create reset" (← switch repo (.create resetBr (some c2.hex) true))
  w := modelWithSwitch w mainCd repo (.create resetBr (some c2.hex) true) false
  expectOk "switch detach" (← switch repo (.detach c1.hex))
  w := modelWithSwitch w mainCd repo (.detach c1.hex) false
  check ((← headState repo) == .ok (.detached c1)) "detached headState"
  expectOk "switch main" (← switch repo (.branch mainBr))
  w := modelWithSwitch w mainCd repo (.branch mainBr) false
  expectOk "deleteBranch merged" (← deleteBranch repo resetBr false)
  w := updateRepo w mainCd fun r => { r with branches := r.branches.erase resetBr }
  runDirectedTail root repo mainCd nonEmptyDir binRel mainBr c1 c2 w

private def filePool : Array ByteArray :=
  #["alpha.txt", "beta name.txt", "sub/gamma.txt", "lit*.dat", "[k].dat"].map String.toUTF8

private def branchPool : Array RefName :=
  #["main", "dev", "rel/v1", "topic"].map fun s => { raw := s }

private def payloadPool : Array ByteArray :=
  #[ByteArray.empty, "one".toUTF8, "two\nlines".toUTF8, ByteArray.mk #[0, 42, 255]]

private def runRandomLoop (root : ByteArray) (seed : UInt64) (steps : Nat) : IO Unit := do
  let repo := joinStr root "fuzz-repo"
  let sentinel := joinStr root "sentinel-repo"
  let mainBr : RefName := ⟨"main"⟩
  expectOk "fuzz init repo" (← init repo false (some mainBr))
  expectOk "fuzz init sentinel" (← init sentinel false (some mainBr))
  let mut w : WorldState := modelWithInit (modelWithInit {} repo false mainBr) sentinel false mainBr
  let cd := defaultCd repo false
  let mut rng := Rng.seed seed
  let mut knownCommits : Array CommitId := #[]
  let mut linkedWts : Array ByteArray := #[]
  let mut nextWtId : Nat := 0
  let mut activeWt : ByteArray := repo
  for stepIdx in [:steps] do
    let (choice, r1) := rng.nextNat 18
    rng := r1
    let wtsAll := #[repo] ++ linkedWts
    let (pickedWt, r2) := rng.choose wtsAll repo
    rng := r2
    activeWt := pickedWt
    match choice with
    | 0 =>
      let (rel, r3) := rng.choose filePool "alpha.txt".toUTF8
      let (data, r4) := r3.choose payloadPool "one".toUTF8
      rng := r4
      writeBytes (joinBytes activeWt rel) data
      w := updateWt w cd activeWt fun wt => { wt with files := wt.files.insert rel data }
    | 1 =>
      let (rel, r3) := rng.choose filePool "alpha.txt".toUTF8
      rng := r3
      let full := joinBytes activeWt rel
      let hasFile := match (w.repos.get? cd).bind (·.worktrees.get? activeWt) with
        | some wt => wt.files.contains rel
        | none => false
      if hasFile then
        unlinkFile full
        w := updateWt w cd activeWt fun wt => { wt with files := wt.files.erase rel }
    | 2 =>
      let (useAll, r3) := rng.nextBool
      let (rel, r4) := r3.choose filePool "alpha.txt".toUTF8
      rng := r4
      let paths := if useAll then #[] else #[rel]
      let res ← add activeWt paths useAll
      let w' := match res with
        | .ok () => modelWithAdd w cd activeWt paths
        | .error _ => w
      checkStep s!"rand[{stepIdx}] add" w w' (.add activeWt paths useAll {}) (.unit res)
      w := w'
    | 3 =>
      let (allowEmpty, r3) := rng.nextBool
      rng := r3
      let cOpts := mkIdent s!"step-{stepIdx}" allowEmpty
      let res ← commit activeWt cOpts
      let w' := match res with
        | .ok cid => modelWithCommit w cd activeWt cid
        | .error _ => w
      checkStep s!"rand[{stepIdx}] commit" w w' (.commit activeWt cOpts {}) (.commit res)
      if let .ok cid := res then
        knownCommits := knownCommits.push cid
      w := w'
    | 4 =>
      let res ← status activeWt
      checkStep s!"rand[{stepIdx}] status" w w (.status activeWt {}) (.status res)
    | 5 =>
      let res ← headState activeWt
      checkStep s!"rand[{stepIdx}] headState" w w (.headState activeWt {}) (.head res)
    | 6 =>
      let (br, r3) := rng.choose branchPool mainBr
      let (force, r4) := r3.nextBool
      let (useSp, r5) := r4.nextBool
      let (sp?, r6) :=
        if useSp && !knownCommits.isEmpty then
          let (c, rx) := r5.choose knownCommits ⟨""⟩
          (some c.hex, rx)
        else
          (none, r5)
      rng := r6
      let res ← createBranch activeWt br sp? force
      let w' := match res with
        | .ok () =>
          updateRepo w cd fun r =>
            match resolveRev r (r.worktrees.get? activeWt) (sp?.getD "HEAD") with
            | some cid => setBranchHeads r br cid
            | none => r
        | .error _ => w
      checkStep s!"rand[{stepIdx}] createBranch" w w' (.createBranch activeWt br sp? force {}) (.unit res)
      w := w'
    | 7 =>
      let (br, r3) := rng.choose branchPool mainBr
      let (force, r4) := r3.nextBool
      rng := r4
      let res ← deleteBranch activeWt br force
      let w' := match res with
        | .ok () => updateRepo w cd fun r => { r with branches := r.branches.erase br }
        | .error _ => w
      checkStep s!"rand[{stepIdx}] deleteBranch" w w' (.deleteBranch activeWt br force {}) (.unit res)
      w := w'
    | 8 =>
      let (modePick, r3) := rng.nextNat 3
      let (br, r4) := r3.choose branchPool mainBr
      let (force, r5) := r4.nextBool
      let (rst, r6) := r5.nextBool
      let (target, r7) := match modePick with
        | 0 => (SwitchTarget.branch br, r6)
        | 1 => (SwitchTarget.create br none rst, r6)
        | _ =>
          if knownCommits.isEmpty then (SwitchTarget.detach "HEAD", r6)
          else
            let (c, rx) := r6.choose knownCommits ⟨""⟩
            (SwitchTarget.detach c.hex, rx)
      rng := r7
      let res ← switch activeWt target force
      let w' := match res with
        | .ok () => modelWithSwitch w cd activeWt target force
        | .error _ => w
      checkStep s!"rand[{stepIdx}] switch" w w' (.switch activeWt target force {}) (.unit res)
      w := w'
    | 9 =>
      let (modePick, r3) := rng.nextNat 3
      let mode := match modePick with | 0 => ResetMode.soft | 1 => .mixed | _ => .hard
      let (rev, r4) :=
        if knownCommits.isEmpty then ("HEAD", r3)
        else
          let (c, rx) := r3.choose knownCommits ⟨""⟩
          (c.hex, rx)
      rng := r4
      let res ← reset activeWt mode rev
      let w' := match res with
        | .ok () => modelWithReset w cd activeWt mode rev
        | .error _ => w
      checkStep s!"rand[{stepIdx}] reset" w w' (.reset activeWt mode rev {}) (.unit res)
      w := w'
    | 10 =>
      let (rel, r3) := rng.choose filePool "alpha.txt".toUTF8
      let (rev, r4) :=
        if knownCommits.isEmpty then ("HEAD", r3)
        else
          let (c, rx) := r3.choose knownCommits ⟨""⟩
          (c.hex, rx)
      rng := r4
      let res ← showFile? activeWt rev rel
      checkStep s!"rand[{stepIdx}] showFile?" w w (.showFile? activeWt rev rel {}) (.optBytes res)
    | 11 =>
      let (twoRev, r3) := rng.nextBool
      let (useFilter, r4) := r3.nextBool
      let (rel, r5) := r4.choose filePool "alpha.txt".toUTF8
      let (revA, r6) :=
        if knownCommits.isEmpty then ("HEAD", r5)
        else let (c, rx) := r5.choose knownCommits ⟨""⟩; (c.hex, rx)
      let (revB?, r7) :=
        if twoRev && !knownCommits.isEmpty then
          let (c, rx) := r6.choose knownCommits ⟨""⟩
          (some c.hex, rx)
        else (none, r6)
      rng := r7
      let paths := if useFilter then #[rel] else #[]
      let res ← diffNameStatus activeWt revA revB? paths
      checkStep s!"rand[{stepIdx}] diff" w w (.diffNameStatus activeWt revA revB? paths {}) (.diff res)
    | 12 =>
      if !knownCommits.isEmpty then
        let (a, r3) := rng.choose knownCommits ⟨""⟩
        let (b, r4) := r3.choose knownCommits ⟨""⟩
        rng := r4
        let rAnc ← isAncestor activeWt a b
        checkStep s!"rand[{stepIdx}] isAncestor" w w (.isAncestor activeWt a b {}) (.bool rAnc)
        let rMb ← mergeBase? activeWt a b
        checkStep s!"rand[{stepIdx}] mergeBase?" w w (.mergeBase? activeWt a b {}) (.optCommit rMb)
    | 13 =>
      let res ← listWorktrees activeWt
      checkStep s!"rand[{stepIdx}] listWorktrees" w w (.listWorktrees activeWt {}) (.worktrees res)
    | 14 =>
      if linkedWts.size < 2 then
        let wtPath := joinStr root s!"rand-wt-{nextWtId}"
        nextWtId := nextWtId + 1
        let (br, r3) := rng.choose branchPool mainBr
        let (detach, r4) := r3.nextBool
        rng := r4
        let wtOpts : WorktreeAddOptions :=
          if detach then { path := wtPath, detach := true }
          else { path := wtPath, target? := some br.raw }
        let res ← worktreeAdd activeWt wtOpts
        let w' := match res with
          | .ok () => modelWithWorktreeAdd w cd activeWt wtOpts
          | .error _ => w
        checkStep s!"rand[{stepIdx}] worktreeAdd" w w' (.worktreeAdd activeWt wtOpts {}) (.unit res)
        if res.isOk then
          linkedWts := linkedWts.push wtPath
        w := w'
    | 15 =>
      if !linkedWts.isEmpty then
        let (wtPath, r3) := rng.choose linkedWts repo
        let (force, r4) := r3.nextBool
        rng := r4
        let res ← worktreeRemove repo wtPath force
        let w' := match res with
          | .ok () => updateRepo w cd fun r => { r with worktrees := r.worktrees.erase wtPath }
          | .error _ => w
        checkStep s!"rand[{stepIdx}] worktreeRemove" w w' (.worktreeRemove repo wtPath force {}) (.unit res)
        if res.isOk then
          linkedWts := linkedWts.filter (· != wtPath)
        w := w'
    | 16 =>
      let (br, r3) := rng.choose branchPool mainBr
      rng := r3
      let res ← revParseCommit activeWt br.raw
      checkStep s!"rand[{stepIdx}] revParseCommit" w w (.revParseCommit activeWt br.raw {}) (.commit res)
    | _ =>
      let rRoot ← repoRoot activeWt
      checkStep s!"rand[{stepIdx}] repoRoot" w w (.repoRoot activeWt {}) (.bytes rRoot)
      let rCd ← commonDir activeWt
      checkStep s!"rand[{stepIdx}] commonDir" w w (.commonDir activeWt {}) (.bytes rCd)
      let rSent ← headState sentinel
      check (rSent == .ok (.attached mainBr none)) s!"rand[{stepIdx}] sentinel unchanged"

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
