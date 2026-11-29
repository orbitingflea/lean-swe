import LeanSwe.Process.SysBridge

/-!
Error-mapping and chunk-concatenation helper lemmas for `LeanSwe.Process.SysBridge`.
-/

namespace LeanSwe.Process.Proofs

open LeanSwe.LinuxSyscall
open LeanSwe.Process.SysBridge

private theorem nonEmptyMsg_ne_empty (fallback msg : String) (hf : fallback ≠ "") :
    SysBridge.nonEmptyMsg fallback msg ≠ "" := by
  unfold SysBridge.nonEmptyMsg
  split
  · exact hf
  · next h =>
    intro hem
    subst hem
    simp [String.isEmpty] at h

private theorem append_head_ne_empty (pre rest : String) (hp : pre ≠ "") :
    pre ++ rest ≠ "" := by
  simp [String.append_eq_empty_iff, hp]

/-- `SysBridge.mapRawError` always produces a non-empty diagnostic message. -/
theorem mapRawError_message_ne_empty (raw : ProcessRawError) :
    (SysBridge.mapRawError raw).message ≠ "" := by
  cases raw with
  | executableNotFound prog _ _ =>
    exact nonEmptyMsg_ne_empty _ _ (append_head_ne_empty "executable not found: " prog (by decide))
  | permissionDenied _ _ _ => exact nonEmptyMsg_ne_empty _ _ (by decide)
  | invalidArgument _ _ _ => exact nonEmptyMsg_ne_empty _ _ (by decide)
  | timedOut prog _ _ =>
    exact nonEmptyMsg_ne_empty _ _ (by simp [String.append_eq_empty_iff, toString])
  | outputLimitExceeded prog _ _ =>
    exact nonEmptyMsg_ne_empty _ _ (by simp [String.append_eq_empty_iff, toString])
  | signaled prog _ _ =>
    exact nonEmptyMsg_ne_empty _ _ (by simp [String.append_eq_empty_iff, toString])
  | otherError code _ =>
    exact nonEmptyMsg_ne_empty _ _ (append_head_ne_empty "os error " (toString code) (by decide))
  | userError _ => exact nonEmptyMsg_ne_empty _ _ (by decide)

/-- `SysBridge.mapErrno` always yields a non-empty message and never synthesizes `.timedOut`, `.outputLimitExceeded`, or `.terminatedBySignal`. -/
theorem mapErrno_kind_and_msg (prog? : Option String) (ctx : String) (e : Errno) :
    let err := SysBridge.mapErrno prog? ctx e
    err.message ≠ "" ∧
    err.kind ≠ .timedOut ∧
    err.kind ≠ .outputLimitExceeded ∧
    err.kind ≠ .terminatedBySignal := by
  unfold SysBridge.mapErrno
  dsimp only
  split
  · refine ⟨mapRawError_message_ne_empty _, ?_, ?_, ?_⟩ <;> simp [SysBridge.mapRawError]
  · split
    · refine ⟨mapRawError_message_ne_empty _, ?_, ?_, ?_⟩ <;> simp [SysBridge.mapRawError]
    · split
      · refine ⟨mapRawError_message_ne_empty _, ?_, ?_, ?_⟩ <;> simp [SysBridge.mapRawError]
      · refine ⟨mapRawError_message_ne_empty _, ?_, ?_, ?_⟩ <;> simp [SysBridge.mapRawError]

/-- `SysBridge.mapPostForkError` always yields a non-empty message and never synthesizes `.timedOut`, `.outputLimitExceeded`, or `.terminatedBySignal`. -/
theorem mapPostForkError_kind_and_msg (req : ExecRequest) (pfErr : PostFork.PostForkError) :
    let err := SysBridge.mapPostForkError req pfErr
    err.message ≠ "" ∧
    err.kind ≠ .timedOut ∧
    err.kind ≠ .outputLimitExceeded ∧
    err.kind ≠ .terminatedBySignal := by
  unfold SysBridge.mapPostForkError
  cases pfErr.childFailure with
  | some cf => exact mapErrno_kind_and_msg _ _ _
  | none =>
    cases pfErr.kind <;> dsimp only
    · refine ⟨mapRawError_message_ne_empty _, ?_, ?_, ?_⟩ <;> simp [SysBridge.mapRawError]
    all_goals
      cases pfErr.errno with
      | some e => exact mapErrno_kind_and_msg _ _ _
      | none => refine ⟨mapRawError_message_ne_empty _, ?_, ?_, ?_⟩ <;> simp [SysBridge.mapRawError]

private theorem emptyCap_size (n : Nat) : (ByteArray.emptyWithCapacity n).size = 0 := rfl

private theorem foldl_append_size (xs : List ByteArray) (acc : ByteArray) :
    (xs.foldl (· ++ ·) acc).size = acc.size + (xs.map ByteArray.size).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, ByteArray.size_append]
    omega

/-- `concatChunks chunks cap` has exact byte length equal to the sum of chunk sizes. -/
theorem concatChunks_size (chunks : Array ByteArray) (cap : Nat) :
    (LinuxSyscall.concatChunks chunks cap).size = (chunks.toList.map ByteArray.size).sum := by
  unfold LinuxSyscall.concatChunks
  rw [foldl_append_size, emptyCap_size, Nat.zero_add]

end LeanSwe.Process.Proofs
