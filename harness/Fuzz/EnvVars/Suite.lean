import Fuzz.Common.Rng
import Fuzz.Common.Shrink
import Fuzz.Common.Coverage
import Fuzz.Common.Suite
import LeanSwe.EnvVars.Interface
import LeanSweProofs.EnvVars.Model

namespace Fuzz.EnvVars

open Fuzz.Common
open LeanSwe.EnvVars
open LeanSweProofs.EnvVars
open LeanSweProofs.EnvVars.Model (EnvironState isNulFree splitEntry)

@[extern "leanswe_fuzz_host_snapshot"]
private opaque rawFuzzHostSnapshot : BaseIO Unit

@[extern "leanswe_fuzz_host_restore"]
private opaque rawFuzzHostRestore : BaseIO Unit

@[extern "leanswe_fuzz_setenv_bytes"]
private opaque rawFuzzSetEnvBytes (k : @& ByteArray) (v : @& ByteArray) (ovw : UInt8) : BaseIO UInt32

@[extern "leanswe_fuzz_unsetenv_bytes"]
private opaque rawFuzzUnsetEnvBytes (k : @& ByteArray) : BaseIO UInt32

@[extern "leanswe_fuzz_clearenv"]
private opaque rawFuzzClearEnv : BaseIO Unit

@[extern "leanswe_fuzz_raw_begin"]
private opaque rawFuzzBegin (cap : UInt32) : BaseIO Unit

@[extern "leanswe_fuzz_raw_set"]
private opaque rawFuzzSet (idx : UInt32) (slice : @& ByteArray) : BaseIO UInt32

@[extern "leanswe_fuzz_raw_install"]
private opaque rawFuzzInstall (useNullPtr : UInt8) : BaseIO Unit

@[extern "leanswe_fuzz_raw_end"]
private opaque rawFuzzEnd : BaseIO Unit

/-! ### Shadow-state transitions for test-side glibc `environ(7)` mutations -/

private def einvalCode : UInt32 := 22

private def isValidPosixKeyBytes (k : ByteArray) : Bool :=
  k.size > 0 && !k.data.any fun b => b == 0 || b == 0x3D

private def entryHasKey (entry keyBytes : ByteArray) : Bool :=
  match splitEntry entry with
  | some (k, _) => k == keyBytes
  | none => false

private def shadowSetEnv (s : EnvironState) (k v : ByteArray) (overwrite : Bool) :
    Except UInt32 EnvironState :=
  if !isValidPosixKeyBytes k || !isNulFree v then
    .error einvalCode
  else
    let kv := k ++ ByteArray.mk #[0x3D] ++ v
    match s.entries.findIdx? (entryHasKey · k) with
    | some idx =>
      if overwrite then .ok { entries := s.entries.setIfInBounds idx kv }
      else .ok s
    | none => .ok { entries := s.entries.push kv }

private def shadowUnsetEnv (s : EnvironState) (k : ByteArray) : Except UInt32 EnvironState :=
  if !isValidPosixKeyBytes k then
    .error einvalCode
  else
    .ok { entries := s.entries.filter fun e => !entryHasKey e k }

private def shadowClearEnv : EnvironState := { entries := #[] }

private def shadowRawTable (entries : Array ByteArray) : Option EnvironState :=
  if entries.all isNulFree then some { entries } else none

/-! ### Operations and formatting -/

private def formatBytes (bs : ByteArray) : String :=
  let lim := min bs.size 24
  let hex := (bs.extract 0 lim).data.toList.map fun b =>
    let d (n : Nat) := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.ofList [d (b.toNat / 16), d (b.toNat % 16)]
  let suffix := if bs.size > lim then "..." else ""
  s!"bytes[{bs.size}:0x{String.intercalate "" hex}{suffix}]"

private def formatExcept {ε α : Type} [Repr ε] [Repr α] : Except ε α → String
  | .ok a => s!".ok ({repr a})"
  | .error e => s!".error ({repr e})"

private inductive RawPostOp where
  | setEnv (k v : ByteArray) (overwrite : Bool)
  | unsetEnv (k : ByteArray)
  | clearEnv
  | queryGet (key : String)
  | queryList
  | queryHome
  deriving BEq, Inhabited

private def reprRawPostOp : RawPostOp → String
  | .setEnv k v ovw => s!"setEnv {formatBytes k} {formatBytes v} {ovw}"
  | .unsetEnv k => s!"unsetEnv {formatBytes k}"
  | .clearEnv => "clearEnv"
  | .queryGet key => s!"queryGet {repr key}"
  | .queryList => "queryList"
  | .queryHome => "queryHome"

private inductive EnvFuzzOp where
  | setEnv (k v : ByteArray) (overwrite : Bool)
  | unsetEnv (k : ByteArray)
  | clearEnv
  | queryGet (key : String)
  | queryList
  | queryHome
  | rawTable (entries : Array ByteArray) (useNullPtr : Bool)
      (extraQueries : Array String) (postOps : Array RawPostOp)
  deriving BEq

private def reprEnvFuzzOp : EnvFuzzOp → String
  | .setEnv k v ovw => s!"setEnv {formatBytes k} {formatBytes v} {ovw}"
  | .unsetEnv k => s!"unsetEnv {formatBytes k}"
  | .clearEnv => "clearEnv"
  | .queryGet key => s!"queryGet {repr key}"
  | .queryList => "queryList"
  | .queryHome => "queryHome"
  | .rawTable es useNull qs post =>
    let esRepr := String.intercalate ", " (es.toList.map formatBytes)
    let postRepr := String.intercalate ", " (post.toList.map reprRawPostOp)
    s!"rawTable entries=[{esRepr}] null={useNull} qs={repr qs} post=[{postRepr}]"

private def withRestoredHostEnviron {α : Type} (act : IO α) : IO α := do
  rawFuzzHostSnapshot
  try
    act
  finally
    rawFuzzHostRestore

private def hasDupKeys (pairs : Array (String × String)) : Bool := Id.run do
  let mut seen : Std.HashSet String := {}
  for (k, _) in pairs do
    if seen.contains k then return true
    seen := seen.insert k
  return false

private def errKindTag : EnvVarsErrorKind → String
  | .invalidKey => "invalidKey"
  | .invalidEncoding => "invalidEncoding"
  | .notFound => "notFound"

private def errKindCtor : EnvVarsErrorKind → String
  | .invalidKey => "LeanSwe.EnvVars.EnvVarsErrorKind.invalidKey"
  | .invalidEncoding => "LeanSwe.EnvVars.EnvVarsErrorKind.invalidEncoding"
  | .notFound => "LeanSwe.EnvVars.EnvVarsErrorKind.notFound"

private def optOutcomeClass {ε α : Type} (tag : ε → String) : Except ε (Option α) → String
  | .ok none => "ok_none"
  | .ok (some _) => "ok_some"
  | .error e => "err_" ++ tag e

private def valOutcomeClass {ε α : Type} (tag : ε → String) : Except ε α → String
  | .ok _ => "ok"
  | .error e => "err_" ++ tag e

/-! ### Differential step execution against OS `environ(7)` -/

private def execSetEnv (st : EnvironState) (curIsNull : Bool) (tr : CoverageTracker)
    (k v : ByteArray) (ovw : Bool) : IO (Except String (EnvironState × Bool × CoverageTracker)) := do
  let rc ← rawFuzzSetEnvBytes k v (if ovw then 1 else 0)
  match shadowSetEnv st k v ovw with
  | .error expCode =>
    if rc != expCode then
      return .error s!"SETENV_ERR_MISMATCH:{expCode}:{rc}: k={formatBytes k}"
    let b :=
      if k.isEmpty then "err.EINVAL_empty"
      else if k.data.any (· == 0x3D) then "err.EINVAL_eq"
      else if k.data.any (· == 0) then "err.EINVAL_nul_key"
      else "err.EINVAL_nul_val"
    return .ok (st, curIsNull, tr.record "setenv" b)
  | .ok sNext =>
    if rc != 0 then
      return .error s!"SETENV_UNEXPECTED_ERR:0:{rc}: k={formatBytes k}"
    let existed := st.entries.any (entryHasKey · k)
    let b := if !existed then "ok.insert" else if ovw then "ok.overwrite" else "ok.keep_existing"
    return .ok (sNext, false, tr.record "setenv" b)

private def execUnsetEnv (st : EnvironState) (curIsNull : Bool) (tr : CoverageTracker)
    (k : ByteArray) : IO (Except String (EnvironState × Bool × CoverageTracker)) := do
  let rc ← rawFuzzUnsetEnvBytes k
  match shadowUnsetEnv st k with
  | .error expCode =>
    if rc != expCode then
      return .error s!"UNSETENV_ERR_MISMATCH:{expCode}:{rc}: k={formatBytes k}"
    let b :=
      if k.isEmpty then "err.EINVAL_empty"
      else if k.data.any (· == 0x3D) then "err.EINVAL_eq"
      else "err.EINVAL_nul"
    return .ok (st, curIsNull, tr.record "unsetenv" b)
  | .ok sNext =>
    if rc != 0 then
      return .error s!"UNSETENV_UNEXPECTED_ERR:0:{rc}: k={formatBytes k}"
    let existed := st.entries.any (entryHasKey · k)
    return .ok (sNext, curIsNull, tr.record "unsetenv" (if existed then "ok.present" else "ok.absent"))

private def execQueryGet
    (customGet? : Option (EnvironState → String → IO (Except EnvVarsError (Option String))))
    (st : EnvironState) (tr : CoverageTracker) (key : String) (emitErrHits : Bool) :
    IO (Except String CoverageTracker) := do
  let actual ← match customGet? with
    | some fn => fn st key
    | none => LeanSwe.EnvVars.getEnv key
  if emitErrHits && customGet?.isNone then
    if let .error e := actual then
      logErrHit "LeanSwe.EnvVars.getEnv" (errKindCtor e.kind) "real"
  if (Model.allowedStep st (.getEnv key) (.getEnv actual)).isNone then
    let spec := Model.getEnv st key
    let sCls := optOutcomeClass errKindTag spec
    let aCls := optOutcomeClass (fun e : EnvVarsError => errKindTag e.kind) actual
    return .error s!"GET_MISMATCH:{sCls}:{aCls}: key={repr key} spec={formatExcept spec} actual={formatExcept actual}"
  let b := match actual with
    | .ok (some _) => "ok.some"
    | .ok none => "ok.none"
    | .error e =>
      if e.kind == .invalidKey then
        if key.isEmpty then "err.invalidKey_empty"
        else if key.any (· == '=') then "err.invalidKey_eq"
        else "err.invalidKey_nul"
      else "err.invalidEncoding"
  return .ok (tr.record "getEnv" b)

private def execQueryList (st : EnvironState) (curIsNull : Bool) (tr : CoverageTracker)
    (emitErrHits : Bool) : IO (Except String CoverageTracker) := do
  let mut t := tr
  let actualBytes ← LeanSwe.EnvVars.listEnvironBytes
  if (Model.allowedStep st .listEnvironBytes (.listEnvironBytes actualBytes)).isNone then
    let specBytes := Model.listEnvironBytes st
    return .error s!"LIST_BYTES_MISMATCH:diff:diff: specLen={specBytes.size} actualLen={actualBytes.size}"
  let emptyBucket := if curIsNull then "ok.empty_null_ptr" else "ok.empty_nonnull"
  t := t.record "listEnvironBytes" (if actualBytes.isEmpty then emptyBucket else "ok.entries")
  let actualList ← LeanSwe.EnvVars.listEnv
  if emitErrHits then
    if let .error e := actualList then
      logErrHit "LeanSwe.EnvVars.listEnv" (errKindCtor e.kind) "real"
  if (Model.allowedStep st .listEnv (.listEnv actualList)).isNone then
    let specList := Model.listEnv st
    let sCls := valOutcomeClass errKindTag specList
    let aCls := valOutcomeClass (fun e : EnvVarsError => errKindTag e.kind) actualList
    return .error s!"LIST_MISMATCH:{sCls}:{aCls}: spec={formatExcept specList} actual={formatExcept actualList}"
  match actualList with
  | .ok pairs =>
    t := t.record "listEnv" "ok"
    if st.entries.any fun e => (splitEntry e).isNone then
      t := t.record "listEnv" "ok.skipped_malformed"
    if hasDupKeys pairs then
      t := t.record "listEnv" "ok.duplicate_keys"
  | .error e =>
    t := t.record "listEnv" (if e.key.isNone then "err.invalidEncoding_key" else "err.invalidEncoding_val")
  return .ok t

private def execQueryHome (st : EnvironState) (tr : CoverageTracker) (emitErrHits : Bool) :
    IO (Except String CoverageTracker) := do
  let actual ← LeanSwe.EnvVars.homeDir
  if emitErrHits then
    if let .error e := actual then
      logErrHit "LeanSwe.EnvVars.homeDir" (errKindCtor e.kind) "real"
  if (Model.allowedStep st .homeDir (.homeDir actual)).isNone then
    let spec := Model.homeDir st
    let sCls := valOutcomeClass errKindTag spec
    let aCls := valOutcomeClass (fun e : EnvVarsError => errKindTag e.kind) actual
    return .error s!"HOMEDIR_MISMATCH:{sCls}:{aCls}: spec={formatExcept spec} actual={formatExcept actual}"
  let b := match actual with
    | .ok _ => "ok"
    | .error e =>
      if e.kind == .invalidEncoding then "err.invalidEncoding"
      else if Model.lookupRaw st.entries.toList "HOME".toUTF8 == some ByteArray.empty then "err.notFound_empty"
      else "err.notFound_unset"
  return .ok (tr.record "homeDir" b)

private def execPostOp
    (customGet? : Option (EnvironState → String → IO (Except EnvVarsError (Option String))))
    (st : EnvironState) (curIsNull : Bool) (tr : CoverageTracker)
    (op : RawPostOp) (emitErrHits : Bool) :
    IO (Except String (EnvironState × Bool × CoverageTracker)) := do
  match op with
  | .setEnv k v ovw => execSetEnv st curIsNull tr k v ovw
  | .unsetEnv k => execUnsetEnv st curIsNull tr k
  | .clearEnv =>
    rawFuzzClearEnv
    return .ok (shadowClearEnv, true, tr.record "clearenv" "ok.null")
  | .queryGet key => return (← execQueryGet customGet? st tr key emitErrHits).map (st, curIsNull, ·)
  | .queryList => return (← execQueryList st curIsNull tr emitErrHits).map (st, curIsNull, ·)
  | .queryHome => return (← execQueryHome st tr emitErrHits).map (st, curIsNull, ·)

private def checkRawTableQueries (s : EnvironState) (useNullPtr : Bool)
    (extraQueries : Array String) (tr : CoverageTracker) (emitErrHits : Bool) :
    IO (Except String CoverageTracker) := do
  let mut curTr ← match ← execQueryList s useNullPtr tr emitErrHits with
    | .error e => return .error e
    | .ok t => pure t
  match ← execQueryHome s curTr emitErrHits with
  | .error e => return .error e
  | .ok t => curTr := t
  let mut keys := extraQueries
  for slice in s.entries do
    if let some (kb, _) := splitEntry slice then
      if let some kStr := String.fromUTF8? kb then
        if !keys.contains kStr then
          keys := keys.push kStr
  for qk in keys do
    match ← execQueryGet none s curTr qk emitErrHits with
    | .error e => return .error e
    | .ok t => curTr := t
  return .ok curTr

private def execTrace
    (customGet? : Option (EnvironState → String → IO (Except EnvVarsError (Option String))) := none)
    (trace : Array EnvFuzzOp) (emitErrHits : Bool := false) :
    IO (Except String CoverageTracker) := do
  rawFuzzClearEnv
  let mut st := shadowClearEnv
  let mut curIsNull := true
  let mut tr := CoverageTracker.empty
  for op in trace do
    match op with
    | .setEnv k v ovw =>
      match ← execSetEnv st curIsNull tr k v ovw with
      | .error e => return .error e
      | .ok (s', n', t') => st := s'; curIsNull := n'; tr := t'
    | .unsetEnv k =>
      match ← execUnsetEnv st curIsNull tr k with
      | .error e => return .error e
      | .ok (s', n', t') => st := s'; curIsNull := n'; tr := t'
    | .clearEnv =>
      rawFuzzClearEnv
      st := shadowClearEnv
      curIsNull := true
      tr := tr.record "clearenv" "ok.null"
    | .queryGet key =>
      match ← execQueryGet customGet? st tr key emitErrHits with
      | .error e => return .error e
      | .ok t' => tr := t'
    | .queryList =>
      match ← execQueryList st curIsNull tr emitErrHits with
      | .error e => return .error e
      | .ok t' => tr := t'
    | .queryHome =>
      match ← execQueryHome st tr emitErrHits with
      | .error e => return .error e
      | .ok t' => tr := t'
    | .rawTable entries useNullPtr extraQueries postOps =>
      let effective := if useNullPtr then #[] else entries
      let some sRaw := shadowRawTable effective
        | return .error "RAW_TABLE_CONTAINED_NUL_BYTE"
      rawFuzzBegin effective.size.toUInt32
      let res : Except String CoverageTracker ← try
        for h : i in [0 : effective.size] do
          let setRc ← rawFuzzSet i.toUInt32 effective[i]
          if setRc != 0 then
            throw (IO.userError s!"RAW_FUZZ_SET_FAILED idx={i} rc={setRc}")
        rawFuzzInstall (if useNullPtr then 1 else 0)
        match ← checkRawTableQueries sRaw useNullPtr extraQueries tr emitErrHits with
        | .error e => pure (.error e)
        | .ok tr0 => do
          let mut rawSt := sRaw
          let mut rawIsNull := useNullPtr
          let mut rawTr := tr0
          let mut err? : Option String := none
          for pOp in postOps do
            if err?.isSome then break
            match ← execPostOp customGet? rawSt rawIsNull rawTr pOp emitErrHits with
            | .error e => err? := some e
            | .ok (s', n', t') => rawSt := s'; rawIsNull := n'; rawTr := t'
          pure (match err? with | some e => .error e | none => .ok rawTr)
      finally
        rawFuzzEnd
      match res with
      | .error e => return .error e
      | .ok tr' => tr := tr'
      st := shadowClearEnv
      curIsNull := true
  return .ok tr

/-! ### Trace and element shrinking -/

private def deleteIntervals (n : Nat) : Array (Nat × Nat) := Id.run do
  let mut ivs : Array (Nat × Nat) := #[]
  if n <= 1 then return ivs
  let mut step := n / 2
  while step >= 1 do
    ivs := ivs.push (n - step, n)
    ivs := ivs.push (0, step)
    if step == 1 && n <= 128 then
      for i in [1 : n - 1] do
        ivs := ivs.push (i, i + 1)
    else if step + 1 < n then
      let mid := (n - step) / 2
      if mid > 0 && mid + step < n then
        ivs := ivs.push (mid, mid + step)
    step := step / 2
  return ivs

private def shrinkString (s : String) : List String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  if n == 0 then return []
  let mut out : Array String := #[""]
  if s != "a" && s.utf8ByteSize > 1 then
    out := out.push "a"
  for (st, en) in deleteIntervals n do
    out := out.push (String.ofList ((cs.extract 0 st).toList ++ (cs.extract en n).toList))
  return out.toList.eraseDups.filter (·.utf8ByteSize < s.utf8ByteSize)

private def shrinkBytes (bs : ByteArray) : List ByteArray := Id.run do
  let n := bs.size
  if n == 0 then return []
  let mut out : Array ByteArray := #[ByteArray.empty]
  if let some s := String.fromUTF8? bs then
    for s' in shrinkString s do
      out := out.push s'.toUTF8
  for (st, en) in deleteIntervals n do
    out := out.push (bs.extract 0 st ++ bs.extract en n)
  return out.toList.eraseDups.filter (·.size < n)

private def shrinkRawSlice (sl : ByteArray) : List ByteArray :=
  match splitEntry sl with
  | some (k, v) =>
    let ks := (shrinkBytes k).filter (fun k' => !k'.isEmpty && !k'.data.any (· == 0x3D))
      |>.map fun k' => k' ++ ByteArray.mk #[0x3D] ++ v
    let vs := (shrinkBytes v).map fun v' => k ++ ByteArray.mk #[0x3D] ++ v'
    ks ++ vs ++ [ByteArray.empty, k]
  | none => shrinkBytes sl

private def shrinkArray {α : Type} [Inhabited α] (xs : Array α) (shrinkOne : α → List α) :
    List (Array α) := Id.run do
  if xs.isEmpty then return []
  let mut out : Array (Array α) := #[#[]]
  if xs.size > 1 then
    let half := xs.size / 2
    out := out.push (xs.extract 0 half)
    out := out.push (xs.extract half xs.size)
    for i in [:xs.size] do
      out := out.push (xs.extract 0 i ++ xs.extract (i + 1) xs.size)
  for i in [:xs.size] do
    for x' in shrinkOne xs[i]! do
      out := out.push (xs.set! i x')
  return out.toList

private def shrinkRawPostOp : RawPostOp → List RawPostOp
  | .setEnv k v ovw =>
    (if ovw then [.setEnv k v false] else []) ++
    (shrinkBytes k).map (.setEnv · v ovw) ++
    (shrinkBytes v).map (.setEnv k · ovw)
  | .unsetEnv k => (shrinkBytes k).map .unsetEnv
  | .queryGet k => (shrinkString k).map .queryGet
  | _ => []

private def shrinkOp : EnvFuzzOp → List EnvFuzzOp
  | .setEnv k v ovw =>
    (if ovw then [.setEnv k v false] else []) ++
    (shrinkBytes k).map (.setEnv · v ovw) ++
    (shrinkBytes v).map (.setEnv k · ovw)
  | .unsetEnv k => (shrinkBytes k).map .unsetEnv
  | .queryGet k => (shrinkString k).map .queryGet
  | .rawTable es useNull qs post =>
    let nullCands := if !useNull && es.isEmpty then [.rawTable #[] true qs post] else []
    nullCands ++
    (shrinkArray es shrinkRawSlice).map (.rawTable · useNull qs post) ++
    (shrinkArray qs shrinkString).map (.rawTable es useNull · post) ++
    (shrinkArray post shrinkRawPostOp).map (.rawTable es useNull qs ·)
  | _ => []

private def mismatchKindTag (s : String) : String :=
  let head := (s.splitOn " ").headD s
  let parts := head.splitOn ":"
  if parts.length >= 3 then s!"{parts[0]!}:{parts[1]!}:{parts[2]!}" else head

private def collectKeys (trace : Array EnvFuzzOp) (minBytes : Nat) : List ByteArray := Id.run do
  let mut keys : Array ByteArray := #[]
  let add (k : ByteArray) (arr : Array ByteArray) :=
    if k.size >= minBytes && !arr.contains k then arr.push k else arr
  for op in trace do
    match op with
    | .setEnv k _ _ | .unsetEnv k => keys := add k keys
    | .queryGet k => keys := add k.toUTF8 keys
    | .rawTable es _ qs post =>
      for sl in es do
        if let some (k, _) := splitEntry sl then keys := add k keys
      for q in qs do keys := add q.toUTF8 keys
      for p in post do
        match p with
        | .setEnv k _ _ | .unsetEnv k => keys := add k keys
        | .queryGet k => keys := add k.toUTF8 keys
        | _ => pure ()
    | _ => pure ()
  return keys.toList

private def renameKeyStr (oldS? newS? : Option String) (k : String) : String :=
  match oldS?, newS? with
  | some os, some ns => if k == os then ns else k
  | _, _ => k

private def replaceKeyInOp (oldK newK : ByteArray) (oldS? newS? : Option String) :
    EnvFuzzOp → EnvFuzzOp
  | .setEnv k v ovw => .setEnv (if k == oldK then newK else k) v ovw
  | .unsetEnv k => .unsetEnv (if k == oldK then newK else k)
  | .queryGet k => .queryGet (renameKeyStr oldS? newS? k)
  | .rawTable es useNull qs post =>
    let es' := es.map fun sl =>
      match splitEntry sl with
      | some (k, v) => if k == oldK then newK ++ ByteArray.mk #[0x3D] ++ v else sl
      | none => sl
    let post' := post.map fun
      | .setEnv k v ovw => .setEnv (if k == oldK then newK else k) v ovw
      | .unsetEnv k => .unsetEnv (if k == oldK then newK else k)
      | .queryGet k => .queryGet (renameKeyStr oldS? newS? k)
      | other => other
    .rawTable es' useNull (qs.map (renameKeyStr oldS? newS?)) post'
  | op => op

private def shrinkCoupledKeys (fails : Array EnvFuzzOp → IO Bool) (trace : Array EnvFuzzOp) :
    IO (Array EnvFuzzOp) := do
  let mut cur := trace
  let homeKey := "HOME".toUTF8
  let shortPool := ["A", "B", "C", "D", "E", "F", "G", "H"].map String.toUTF8
  for oldK in collectKeys cur 2 do
    if oldK == homeKey then continue
    let mut active := oldK
    let mut improved := true
    while improved do
      improved := false
      let existing := collectKeys cur 1
      let oldS? := String.fromUTF8? active
      let strCands := match oldS? with
        | some os => shortPool ++ (shrinkString os).map String.toUTF8
        | none => []
      let cands := (strCands ++ shrinkBytes active).eraseDups.filter fun k' =>
        !k'.isEmpty && k'.size < active.size && isValidPosixKeyBytes k' &&
        k' != homeKey && !existing.contains k' &&
        (oldS?.isNone || (String.fromUTF8? k').isSome)
      for newK in cands do
        let cand := cur.map (replaceKeyInOp active newK oldS? (String.fromUTF8? newK))
        if cand != cur && (← fails cand) then
          cur := cand
          active := newK
          improved := true
          break
  return cur

private def shrinkEnvTraceWith (execFn : Array EnvFuzzOp → IO (Except String CoverageTracker))
    (trace : Array EnvFuzzOp) (origMsg : String) : IO (Array EnvFuzzOp × String) := do
  let targetTag := mismatchKindTag origMsg
  let lastErrRef ← IO.mkRef origMsg
  let fails (cand : Array EnvFuzzOp) : IO Bool := do
    match ← execFn cand with
    | .ok _ => return false
    | .error msg =>
      if mismatchKindTag msg == targetTag then
        lastErrRef.set msg
        return true
      return false
  unless ← fails trace do
    return (trace, origMsg)
  let mut cur ← shrinkTrace fails trace
  for _ in [:4] do
    let s1 ← shrinkCoupledKeys fails cur
    let s2 ← shrinkElements shrinkOp fails s1
    let s3 ← shrinkTrace fails s2
    if s3 == cur then break
    cur := s3
  return (cur, ← lastErrRef.get)

private def runTraceAndShrink (trace : Array EnvFuzzOp) : IO CoverageTracker := do
  match ← execTrace none trace true with
  | .ok tr => return tr
  | .error msg =>
    let (shrunk, finalMsg) ← shrinkEnvTraceWith (fun c => execTrace none c false) trace msg
    let labels := shrunk.toList.map reprEnvFuzzOp
    throw (IO.userError s!"ENVVARS_FUZZ_MISMATCH: {finalMsg}; shrunk({shrunk.size})=[{String.intercalate "; " labels}]")

/-! ### Required coverage buckets, deterministic warmup, and random generators -/

private def requiredBuckets : Array CoverageBucket := #[
  bucket "setenv" "ok.insert",
  bucket "setenv" "ok.overwrite",
  bucket "setenv" "ok.keep_existing",
  bucket "setenv" "err.EINVAL_empty",
  bucket "setenv" "err.EINVAL_eq",
  bucket "setenv" "err.EINVAL_nul_key",
  bucket "setenv" "err.EINVAL_nul_val",
  bucket "unsetenv" "ok.present",
  bucket "unsetenv" "ok.absent",
  bucket "unsetenv" "err.EINVAL_empty",
  bucket "unsetenv" "err.EINVAL_eq",
  bucket "unsetenv" "err.EINVAL_nul",
  bucket "clearenv" "ok.null",
  bucket "getEnv" "ok.some",
  bucket "getEnv" "ok.none",
  bucket "getEnv" "err.invalidKey_empty",
  bucket "getEnv" "err.invalidKey_eq",
  bucket "getEnv" "err.invalidKey_nul",
  bucket "getEnv" "err.invalidEncoding",
  bucket "listEnvironBytes" "ok.empty_null_ptr",
  bucket "listEnvironBytes" "ok.empty_nonnull",
  bucket "listEnvironBytes" "ok.entries",
  bucket "listEnv" "ok",
  bucket "listEnv" "ok.skipped_malformed",
  bucket "listEnv" "ok.duplicate_keys",
  bucket "listEnv" "err.invalidEncoding_key",
  bucket "listEnv" "err.invalidEncoding_val",
  bucket "homeDir" "ok",
  bucket "homeDir" "err.notFound_unset",
  bucket "homeDir" "err.notFound_empty",
  bucket "homeDir" "err.invalidEncoding"
]

private def smokeRandomBuckets : Array CoverageBucket := #[
  bucket "setenv" "ok.insert",
  bucket "unsetenv" "ok.absent",
  bucket "getEnv" "ok.none",
  bucket "listEnvironBytes" "ok.entries",
  bucket "listEnv" "ok",
  bucket "homeDir" "err.notFound_unset"
]

private def warmupTrace : Array EnvFuzzOp := #[
  .clearEnv,
  .queryList,
  .queryHome,
  .queryGet "ABSENT",
  .queryGet "",
  .queryGet "A=B",
  .queryGet (String.ofList ['A', Char.ofNat 0, 'B']),
  .setEnv "A".toUTF8 "B=secret".toUTF8 true,
  .queryGet "A",
  .queryGet "A=B",
  .queryGet (String.ofList ['A', Char.ofNat 0, 'B']),
  .setEnv "A".toUTF8 "ignored".toUTF8 false,
  .queryGet "A",
  .setEnv "A".toUTF8 "updated".toUTF8 true,
  .queryGet "A",
  .setEnv "α".toUTF8 "🔑=v".toUTF8 true,
  .queryGet "α",
  .setEnv "".toUTF8 "x".toUTF8 true,
  .setEnv "K=1".toUTF8 "x".toUTF8 true,
  .setEnv (ByteArray.mk #[0x41, 0x00, 0x42]) "x".toUTF8 true,
  .setEnv "K".toUTF8 (ByteArray.mk #[0x41, 0x00, 0x42]) true,
  .setEnv "HOME".toUTF8 ByteArray.empty true,
  .queryHome,
  .setEnv "HOME".toUTF8 "/tmp/lean-home".toUTF8 true,
  .queryHome,
  .setEnv "HOME".toUTF8 (ByteArray.mk #[0xff, 0xfe]) true,
  .queryHome,
  .queryGet "HOME",
  .queryList,
  .unsetEnv "HOME".toUTF8,
  .unsetEnv "ABSENT_KEY".toUTF8,
  .unsetEnv "".toUTF8,
  .unsetEnv "BAD=KEY".toUTF8,
  .unsetEnv (ByteArray.mk #[0x41, 0x00, 0x42]),
  .rawTable #[] true #["HOME", "A=B"] #[],
  .rawTable #[] false #["HOME"] #[],
  .rawTable #[
    ByteArray.empty,
    "NO_EQ".toUTF8,
    "=".toUTF8,
    "=LEADING_EQ".toUTF8,
    ByteArray.mk #[0xff, 0xfe],
    ByteArray.mk #[0x3d, 0xff],
    "DUP=1".toUTF8,
    "DUP=2".toUTF8,
    "A=B=secret".toUTF8
  ] false #["DUP", "A=B", "A", "ABSENT"] #[
    .setEnv "DUP".toUTF8 "overwritten".toUTF8 true,
    .queryGet "DUP",
    .queryList,
    .unsetEnv "DUP".toUTF8,
    .queryGet "DUP",
    .clearEnv,
    .queryList
  ],
  .rawTable #["HOME=".toUTF8, "HOME=/tmp/second".toUTF8] false #["HOME"] #[],
  .rawTable #["HOME=/tmp/first".toUTF8, "HOME=".toUTF8] false #["HOME"] #[],
  .rawTable #["HOME=".toUTF8 ++ ByteArray.mk #[0xff], "HOME=/tmp/second".toUTF8] false #["HOME"] #[],
  .rawTable #["DUP=".toUTF8 ++ ByteArray.mk #[0xff], "DUP=ok".toUTF8] false #["DUP"] #[],
  .rawTable #["DUP=ok".toUTF8, "DUP=".toUTF8 ++ ByteArray.mk #[0xff]] false #["DUP", "OTHER"] #[],
  .rawTable #[ByteArray.mk #[0x80, 0x3d, 0x31]] false #["A"] #[],
  .rawTable #[ByteArray.mk #[0x80, 0x3d, 0xff]] false #["A"] #[],
  .rawTable #["BAD_VAL=".toUTF8 ++ ByteArray.mk #[0xff]] false #["BAD_VAL"] #[]
]

private def largeKey4096 : String :=
  "BIG4096_" ++ String.ofList (List.replicate 4088 'K')

private def adversarialKeyBytes : Array ByteArray := #[
  ByteArray.empty, ByteArray.empty,
  "=".toUTF8, "A=B".toUTF8, "A=B=C".toUTF8,
  ByteArray.mk #[0x41, 0x00, 0x42], ByteArray.mk #[0x41, 0x00, 0x42],
  "A".toUTF8, "HOME".toUTF8, "HOME".toUTF8, "DUP".toUTF8, "EMPTY".toUTF8,
  "α".toUTF8, "🔑".toUTF8,
  ByteArray.mk #[0x80], ByteArray.mk #[0xff],
  ByteArray.mk #[0xc0, 0xaf], ByteArray.mk #[0xed, 0xa0, 0x80], ByteArray.mk #[0xe2, 0x82]
]

private def adversarialValBytes : Array ByteArray := #[
  ByteArray.empty, "=".toUTF8, "B=secret".toUTF8, "a=b=c".toUTF8, "/tmp/home".toUTF8,
  ByteArray.mk #[0x41, 0x00, 0x42], "α=🔑".toUTF8,
  ByteArray.mk #[0xff], ByteArray.mk #[0xff, 0xfe],
  ByteArray.mk #[0x80, 0xfe], ByteArray.mk #[0xed, 0xa0, 0x80]
]

private def adversarialQueries : Array String := #[
  "", "=", "A=B", "A=B=C", String.ofList ['A', Char.ofNat 0, 'B'],
  "A", "HOME", "DUP", "EMPTY", "ABSENT", "α", "🔑"
]

private def collidingKeys : Array String := #[
  "HOME", "HOME", "DUP", "A", "K", "FOO", "BAR", "X", "Y", largeKey4096
]

private def replaceNul (bs : ByteArray) : ByteArray :=
  ByteArray.mk (bs.data.map fun b => if b == 0 then 0x41 else b)

private def sanitizeKeyBytes (bs : ByteArray) : ByteArray :=
  ByteArray.mk (bs.data.map fun b => if b == 0 || b == 0x3D then 0x4B else b)

private def genUtf8Bytes (r : Rng) (targetLen : Nat) : ByteArray × Rng :=
  let (hdr, r1) := r.nextRange 0 25
  let (mode, r2) := r1.nextNat 3
  let letter := String.singleton (Char.ofNat (65 + hdr))
  let pfx :=
    (if mode == 0 then s!"U{letter}_α🔑_"
     else if mode == 1 then s!"V{letter}_β_"
     else s!"W{letter}_").toUTF8
  let fill := UInt8.ofNat (65 + hdr)
  if targetLen <= pfx.size then
    (ByteArray.mk (Array.replicate targetLen fill), r2)
  else
    (pfx ++ ByteArray.mk (Array.replicate (targetLen - pfx.size) fill), r2)

private def genKeyBytes (r : Rng) : ByteArray × Rng :=
  let (pick, r1) := r.nextNat 100
  if pick < 35 then r1.choose adversarialKeyBytes "A".toUTF8
  else if pick < 72 then
    let (k, r2) := r1.choose collidingKeys "DUP"
    (k.toUTF8, r2)
  else if pick < 84 then
    let (len, r2) := r1.nextRange 16 128
    genUtf8Bytes r2 len
  else if pick < 90 then
    let (isUtf8, r2) := r1.nextBool
    if isUtf8 then genUtf8Bytes r2 4096
    else
      let (raw, r3) := r2.nextBytes 4096
      (sanitizeKeyBytes raw, r3)
  else
    let (makeValid, r2) := r1.chance 3 4
    let (bs, r3) := r2.nextBytesRange 1 24
    (if makeValid then sanitizeKeyBytes bs else bs, r3)

private def genValBytes (r : Rng) : ByteArray × Rng :=
  let (pick, r1) := r.nextNat 100
  if pick < 30 then r1.choose adversarialValBytes ByteArray.empty
  else if pick < 50 then (ByteArray.empty, r1)
  else if pick < 60 then
    let (len, r2) := r1.nextRange 4 64
    let (bs, r3) := r2.nextBytes len
    let (pos, r4) := r3.nextNat len
    (bs.set! pos 0, r4)
  else if pick < 82 then
    let (len, r2) := r1.nextRange 1 128
    genUtf8Bytes r2 len
  else
    let (len, r2) := r1.nextRange 129 4096
    let (isUtf8, r3) := r2.chance 3 5
    if isUtf8 then genUtf8Bytes r3 len
    else
      let (bs, r4) := r3.nextBytes len
      (replaceNul bs, r4)

private def genAscii (r : Rng) (lo hi : Nat) : String × Rng := Id.run do
  let (len, r1) := r.nextRange lo hi
  let mut cur := r1
  let mut cs := Array.mkEmpty len
  for _ in [:len] do
    let (ch, nxt) := cur.nextRange 65 90
    cur := nxt
    cs := cs.push (Char.ofNat ch)
  return (String.ofList cs.toList, cur)

private def genQueryString (r : Rng) : String × Rng :=
  let (pick, r1) := r.nextNat 100
  if pick < 55 then r1.choose adversarialQueries "A"
  else if pick < 62 then (largeKey4096, r1)
  else if pick < 82 then
    let tokens := #["α", "λ", "🔑", "HOME", "DUP", "_", "=", "\x00"]
    let (cnt, r2) := r1.nextRange 1 6
    Id.run do
      let mut cur := r2
      let mut s := ""
      for _ in [:cnt] do
        let (tok, nxt) := cur.choose tokens "α"
        cur := nxt
        s := s ++ tok
      return (s, cur)
  else genAscii r1 1 64

private def malformedSlices : Array ByteArray := #[
  ByteArray.empty, "NO_EQ".toUTF8, "=".toUTF8, "=val".toUTF8,
  ByteArray.mk #[0xff, 0xfe], ByteArray.mk #[0x3d, 0xff]
]

private def genRawSlice (r : Rng) (utf8Only : Bool) : ByteArray × Rng :=
  let (kind, r1) := r.nextNat 100
  if kind < 18 then r1.choose malformedSlices "NO_EQ".toUTF8
  else if kind < 34 then
    let (hp, r2) := r1.nextNat 100
    if hp < 40 then ("HOME=".toUTF8, r2)
    else if hp < 75 || utf8Only then ("HOME=/tmp/home".toUTF8, r2)
    else ("HOME=".toUTF8 ++ ByteArray.mk #[0xff, 0xfe], r2)
  else if !utf8Only && kind < 52 then
    let (kb, r2) := genKeyBytes r1
    let (vb, r3) := genValBytes r2
    (replaceNul kb ++ ByteArray.mk #[0x3D] ++ replaceNul vb, r3)
  else
    let (usePool, r2) := r1.chance 3 4
    let (k, r3) := if usePool then r2.choose collidingKeys "DUP" else genAscii r2 1 16
    let (vLen, r4) := r3.nextRange 0 32
    let (vb, r5) := genUtf8Bytes r4 vLen
    (k.toUTF8 ++ ByteArray.mk #[0x3D] ++ vb, r5)

private def genRawPostOp (r : Rng) : RawPostOp × Rng :=
  let (pick, r1) := r.nextNat 100
  if pick < 32 then
    let (k, r2) := genKeyBytes r1
    let (v, r3) := genValBytes r2
    let (ovw, r4) := r3.nextBool
    (.setEnv k v ovw, r4)
  else if pick < 55 then
    let (k, r2) := genKeyBytes r1
    (.unsetEnv k, r2)
  else if pick < 65 then (.clearEnv, r1)
  else if pick < 80 then
    let (q, r2) := genQueryString r1
    (.queryGet q, r2)
  else if pick < 90 then (.queryList, r1)
  else (.queryHome, r1)

private def genEnvOp (r : Rng) : EnvFuzzOp × Rng :=
  let (pick, r1) := r.nextNat 100
  if pick < 28 then
    let (k, r2) := genKeyBytes r1
    let (v, r3) := genValBytes r2
    let (ovw, r4) := r3.nextBool
    (.setEnv k v ovw, r4)
  else if pick < 45 then
    let (k, r2) := genKeyBytes r1
    (.unsetEnv k, r2)
  else if pick < 49 then (.clearEnv, r1)
  else if pick < 66 then
    let (q, r2) := genQueryString r1
    (.queryGet q, r2)
  else if pick < 79 then (.queryList, r1)
  else if pick < 91 then (.queryHome, r1)
  else Id.run do
    let (isEmpty, r2) := r1.chance 3 10
    let (n, r3) := if isEmpty then (0, r2) else r2.nextRange 1 18
    let (useNull, r4) := if n == 0 then r3.nextBool else (false, r3)
    let (utf8Only, r5) := r4.chance 1 2
    let mut cur := r5
    let mut slices := Array.mkEmpty n
    for _ in [:n] do
      let (sl, nxt) := genRawSlice cur utf8Only
      cur := nxt
      slices := slices.push sl
    let (qCount, r6) := cur.nextRange 0 5
    cur := r6
    let mut qs := Array.mkEmpty qCount
    for _ in [:qCount] do
      let (q, nxt) := genQueryString cur
      cur := nxt
      qs := qs.push q
    let (pCount, r7) := cur.nextRange 0 4
    cur := r7
    let mut posts := Array.mkEmpty pCount
    for _ in [:pCount] do
      let (p, nxt) := genRawPostOp cur
      cur := nxt
      posts := posts.push p
    return (.rawTable slices useNull qs posts, cur)

/-! ### Smoke, full fuzz loop, and shrinker self-test -/

private def runExecveSmokeCheck : IO Unit := do
  let out ← IO.Process.output {
    cmd := "/usr/bin/env"
    args := #["-i", "FOO=bar=baz", "EMPTY=", "/bin/sh", "-c", "printf '%s|%s' \"$FOO\" \"$EMPTY\""]
  }
  if out.exitCode != 0 || out.stdout != "bar=baz|" then
    throw (IO.userError s!"ENVVARS_EXECVE_SMOKE_FAILED rc={out.exitCode} out={repr out.stdout} err={repr out.stderr}")
  rawFuzzBegin 2
  let checkRes : Except String Unit ← try
    let r0 ← rawFuzzSet 0 "FOO=bar=baz".toUTF8
    let r1 ← rawFuzzSet 1 "EMPTY=".toUTF8
    if r0 != 0 || r1 != 0 then
      pure (.error s!"rawFuzzSet failed r0={r0} r1={r1}")
    else
      rawFuzzInstall 0
      let rawBytes ← LeanSwe.EnvVars.listEnvironBytes
      let hiLst ← LeanSwe.EnvVars.listEnv
      let hiFoo ← LeanSwe.EnvVars.getEnv "FOO"
      let hiEmpty ← LeanSwe.EnvVars.getEnv "EMPTY"
      if rawBytes != #["FOO=bar=baz".toUTF8, "EMPTY=".toUTF8] then
        pure (.error s!"listEnvironBytes mismatch size={rawBytes.size}")
      else if !(hiFoo matches .ok (some "bar=baz")) || !(hiEmpty matches .ok (some "")) then
        pure (.error s!"getEnv mismatch foo={repr hiFoo} empty={repr hiEmpty}")
      else if !(match hiLst with | .ok ps => ps == #[("FOO", "bar=baz"), ("EMPTY", "")] | .error _ => false) then
        pure (.error s!"listEnv mismatch lst={repr hiLst}")
      else
        pure (.ok ())
  finally
    rawFuzzEnd
  if let .error msg := checkRes then
    throw (IO.userError s!"ENVVARS_EXECVE_SMOKE_FAILED: {msg}")

private def recordBucketsOnly (tr : CoverageTracker) (required : Array CoverageBucket) : IO Unit := do
  let missing := checkCoverage tr required
  recordSuiteBuckets (required.size - missing.size) required.size

private def runEnvVarsLoop (steps : Nat) (seedVal : UInt64) (isSmoke : Bool) : IO Unit := do
  withRestoredHostEnviron do
    if isSmoke then
      runExecveSmokeCheck
    let smokeTr ← runTraceAndShrink warmupTrace
    if isSmoke then
      assertCoverage "envvars-warmup" smokeTr requiredBuckets
    let mut randTr := CoverageTracker.empty
    let mut rng := Rng.seed seedVal
    let mut done := 0
    while done < steps do
      let (epRaw, rEp) := rng.nextRange 32 96
      rng := rEp
      let epLen := min epRaw (steps - done)
      let mut trace := Array.mkEmpty epLen
      for _ in [:epLen] do
        let (op, nxt) := genEnvOp rng
        rng := nxt
        trace := trace.push op
      let epTr ← runTraceAndShrink trace
      randTr := randTr.merge epTr
      done := done + epLen
    if isSmoke then
      assertCoverage "envvars-smoke-random" randTr smokeRandomBuckets
    let reportTr := if isSmoke then smokeTr.merge randTr else randTr
    if isSmoke || steps >= 5000 then
      assertCoverage "envvars" reportTr requiredBuckets
    else
      recordBucketsOnly reportTr requiredBuckets
    IO.println (reportTr.formatReport "envvars")
    IO.println s!"FUZZ_SUMMARY suite=envvars steps={steps} seed={seedVal}"

/-- Verify trace, value, `rawTable`, coupled-key, and pinned-class shrinking on synthetic faults. -/
def runSelfTestShrink (seedVal : UInt64) : IO Unit := do
  runGenericShrinkSelfTest seedVal
  withRestoredHostEnviron do
    let mut rng := Rng.seed (seedVal ^^^ 0x454e565f5348524b)
    let mut trace := Array.mkEmpty 22
    for _ in [:22] do
      let (op, nxt) := genEnvOp rng
      rng := nxt
      trace := trace.push op
    let (idxA, r1) := rng.nextRange 0 10
    let (idxB, _) := r1.nextRange 11 21
    let middle := (trace.extract idxA idxB).filter fun
      | .clearEnv | .rawTable .. => false
      | .unsetEnv k | .setEnv k _ _ => k != "FAULT_K".toUTF8
      | _ => true
    let injected :=
      (trace.extract 0 idxA).push (.setEnv "FAULT_K".toUTF8 (ByteArray.mk (Array.replicate 80 0x41)) true) ++
      middle.push (.queryGet "FAULT_K") ++
      trace.extract idxB trace.size
    let buggyGet (_ : EnvironState) (k : String) : IO (Except EnvVarsError (Option String)) := do
      let actual ← LeanSwe.EnvVars.getEnv k
      match actual with
      | .ok (some s) =>
        if k == "FAULT_K" && s.length >= 17 then return .ok (some "INJECTED_BUG")
        return actual
      | _ => return actual
    let fails (cand : Array EnvFuzzOp) : IO Bool := do
      return (← execTrace (some buggyGet) cand) matches .error _
    let shrunk0 ← match ← verifyShrinker fails injected 2 with
      | .error msg => throw (IO.userError s!"ENVVARS_SHRINK_SELFTEST_FAILED: {msg}")
      | .ok s => pure s
    let shrunk ← shrinkElements shrinkOp fails shrunk0
    let valSize := match shrunk[0]? with
      | some (.setEnv _ v _) => v.size
      | _ => 999
    if valSize != 17 then
      throw (IO.userError s!"ENVVARS_SHRINK_SELFTEST_FAILED: expected shrunk val size 17, got {valSize}")

    let rawTrace : Array EnvFuzzOp := #[
      .rawTable #["PAD0=a".toUTF8, "HIT=payload_long_value".toUTF8, "PAD1=b".toUTF8]
        false #["Q0", "HIT", "Q1"] #[.queryGet "EXTRA"]
    ]
    let rawPred (cand : Array EnvFuzzOp) : IO Bool := do
      match cand.toList with
      | [.rawTable es _ qs _] =>
        let hasHit := es.any fun e => e.size >= 5 && e.extract 0 4 == "HIT=".toUTF8
        if hasHit && qs.contains "HIT" then
          return (← execTrace none cand) matches .ok _
        return false
      | _ => return false
    let rawShrunk ← shrinkElements shrinkOp rawPred rawTrace
    match rawShrunk.toList with
    | [.rawTable es _ qs post] =>
      if es != #["HIT=a".toUTF8] || qs != #["HIT"] || !post.isEmpty then
        throw (IO.userError s!"ENVVARS_RAW_TABLE_SHRINK_FAILED: got es={es.size} qs={qs} post={post.size}")
    | _ =>
      throw (IO.userError s!"ENVVARS_RAW_TABLE_SHRINK_FAILED: unexpected len={rawShrunk.size}")

    let pinnedTrace : Array EnvFuzzOp := #[
      .setEnv "K".toUTF8 "V".toUTF8 true,
      .setEnv "H".toUTF8 ByteArray.empty true,
      .queryHome
    ]
    let pinnedExec (cand : Array EnvFuzzOp) : IO (Except String CoverageTracker) := do
      match ← execTrace none cand with
      | .error m => return .error m
      | .ok tr =>
        if cand.contains .queryHome then
          let hasH := cand.any fun | .setEnv k _ _ => k == "H".toUTF8 | _ => false
          if hasH then return .error "HOMEDIR_MISMATCH:err_notFound:ok: synthetic pinned fault"
          return .error "HOMEDIR_MISMATCH:ok:err_invalidEncoding: decoy slippage"
        return .ok tr
    let (pinnedShrunk, pinnedErr) ← shrinkEnvTraceWith pinnedExec pinnedTrace
      "HOMEDIR_MISMATCH:err_notFound:ok: synthetic pinned fault"
    if mismatchKindTag pinnedErr != "HOMEDIR_MISMATCH:err_notFound:ok" then
      throw (IO.userError s!"ENVVARS_PINNED_SHRINK_FAILED: slipped to {pinnedErr}")
    match pinnedShrunk.toList with
    | [.setEnv k v _, .queryHome] =>
      if k != "H".toUTF8 || !v.isEmpty then
        throw (IO.userError "ENVVARS_PINNED_SHRINK_FAILED: unexpected step arguments")
    | _ =>
      throw (IO.userError s!"ENVVARS_PINNED_SHRINK_FAILED: got size={pinnedShrunk.size}")

    let coupledTrace : Array EnvFuzzOp := #[
      .setEnv largeKey4096.toUTF8 "V".toUTF8 true,
      .queryGet largeKey4096
    ]
    let coupledExec (cand : Array EnvFuzzOp) : IO (Except String CoverageTracker) :=
      execTrace (some fun st k => do
        if !k.isEmpty && st.entries.any (entryHasKey · k.toUTF8) then
          return .ok (some "DECOY_DIFF")
        LeanSwe.EnvVars.getEnv k) cand
    let (coupledShrunk, _) ← shrinkEnvTraceWith coupledExec coupledTrace
      "GET_MISMATCH:ok_some:ok_some: coupled key mismatch"
    let coupledLens := match coupledShrunk.toList with
      | [.setEnv k v _, .queryGet qk] => (k.size, v.size, qk.length)
      | _ => (9999, 9999, 9999)
    if coupledLens != (1, 0, 1) then
      throw (IO.userError s!"ENVVARS_COUPLED_KEY_SHRINK_FAILED: expected (1,0,1), got {coupledLens}")

    IO.println s!"ENVVARS_SHRINK_SELFTEST_OK: original={injected.size} shrunk={shrunk.size} val_size={valSize} coupled={coupledLens}"

/-- Differential fuzzing suite for `LeanSwe.EnvVars` over glibc `setenv`/`unsetenv`/`clearenv`/`environ`. -/
def suite : FuzzSuite := {
  name := "envvars"
  description := "Stateful POSIX setenv/unsetenv/clearenv and raw environ differential fuzzer"
  runSmoke := fun cfg => do
    let actual := max 250 (min cfg.steps 400)
    recordSuiteSteps actual
    runEnvVarsLoop actual cfg.seed true
  runFuzz := fun cfg => do
    recordSuiteSteps cfg.steps
    runEnvVarsLoop cfg.steps cfg.seed false
  selfTestShrink := runSelfTestShrink
}

end Fuzz.EnvVars
