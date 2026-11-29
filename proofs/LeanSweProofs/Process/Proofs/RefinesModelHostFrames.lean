import LeanSwe.Process.Types
import LeanSweProofs.Process.Model
import LeanSwe.Process.SysBridge
import LeanSweProofs.Process.Proofs.SysBridge

/-!
`StateM` run laws and `Model.isNonOutcomeError` error-classification lemmas for
`LeanSwe.Process.SysBridge` error mappers, used by the `FullObeys` refinement proofs.
-/

namespace LeanSwe.Process.Proofs

open LeanSwe.LinuxSyscall
open LeanSwe.Process

/-- Run law for `StateM` bind. -/
theorem hostStateT_bind_run {σ α β : Type} (x : StateM σ α) (f : α → StateM σ β) (s : σ) :
    (x >>= f).run s = (f (x.run s).1).run (x.run s).2 := by
  dsimp only [StateT.run, Bind.bind, StateT.bind]
  cases x s
  rfl

/-- Run law for `StateM` map. -/
theorem hostStateT_map_run {σ α β : Type} (f : α → β) (x : StateM σ α) (s : σ) :
    (f <$> x).run s = (f (x.run s).1, (x.run s).2) := by
  dsimp only [Functor.map, StateT.map, StateT.run]
  cases x s
  rfl

/-- Run law for `StateM` pure. -/
theorem hostStateT_pure_run {σ α : Type} (a : α) (s : σ) :
    (pure a : StateM σ α).run s = (a, s) := rfl

private theorem mapRawError_nonOutcome_other (raw : ProcessRawError)
    (h1 : ∀ p t d, raw ≠ .timedOut p t d)
    (h2 : ∀ p m d, raw ≠ .outputLimitExceeded p m d)
    (h3 : ∀ p s d, raw ≠ .signaled p s d) :
    Model.isNonOutcomeError (SysBridge.mapRawError raw) := by
  refine ⟨mapRawError_message_ne_empty raw, ?_, ?_, ?_, ?_⟩ <;>
    cases raw with
    | executableNotFound _ _ _ | permissionDenied _ _ _ | invalidArgument _ _ _
    | otherError _ _ | userError _ => simp [SysBridge.mapRawError]
    | timedOut p t d => exact absurd rfl (h1 p t d)
    | outputLimitExceeded p m d => exact absurd rfl (h2 p m d)
    | signaled p s d => exact absurd rfl (h3 p s d)

/-- `SysBridge.mapRawError` on `.userError` satisfies `Model.isNonOutcomeError`. -/
theorem mapRawError_userError_isNonOutcome (msg : String) :
    Model.isNonOutcomeError (SysBridge.mapRawError (.userError msg)) :=
  mapRawError_nonOutcome_other (.userError msg)
    (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)

/-- `SysBridge.mapRawError` on `.invalidArgument` satisfies `Model.isNonOutcomeError`. -/
theorem mapRawError_invalidArg_isNonOutcome (p? : Option String) (c : Errno) (msg : String) :
    Model.isNonOutcomeError (SysBridge.mapRawError (.invalidArgument p? c msg)) :=
  mapRawError_nonOutcome_other (.invalidArgument p? c msg)
    (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)

/-- `SysBridge.mapRawError` on `.permissionDenied` satisfies `Model.isNonOutcomeError`. -/
theorem mapRawError_permDenied_isNonOutcome (p? : Option String) (c : Errno) (msg : String) :
    Model.isNonOutcomeError (SysBridge.mapRawError (.permissionDenied p? c msg)) :=
  mapRawError_nonOutcome_other (.permissionDenied p? c msg)
    (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)

/-- `SysBridge.mapRawError` on `.executableNotFound` satisfies `Model.isNonOutcomeError`. -/
theorem mapRawError_notFound_isNonOutcome (p : String) (c : Errno) (msg : String) :
    Model.isNonOutcomeError (SysBridge.mapRawError (.executableNotFound p c msg)) :=
  mapRawError_nonOutcome_other (.executableNotFound p c msg)
    (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)

/-- `SysBridge.mapErrno` always satisfies `Model.isNonOutcomeError`. -/
theorem mapErrno_isNonOutcome (prog? : Option String) (ctx : String) (e : Errno) :
    Model.isNonOutcomeError (SysBridge.mapErrno prog? ctx e) := by
  have h := mapErrno_kind_and_msg prog? ctx e
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
  unfold SysBridge.mapErrno
  dsimp only
  split
  · simp [SysBridge.mapRawError]
  · split
    · simp [SysBridge.mapRawError]
    · split <;> simp [SysBridge.mapRawError]

/-- `SysBridge.mapPostForkError` always satisfies `Model.isNonOutcomeError`. -/
theorem mapPostForkError_isNonOutcome (req : ExecRequest) (pfErr : PostFork.PostForkError) :
    Model.isNonOutcomeError (SysBridge.mapPostForkError req pfErr) := by
  have h := mapPostForkError_kind_and_msg req pfErr
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
  unfold SysBridge.mapPostForkError
  cases pfErr.childFailure with
  | some _ => exact (mapErrno_isNonOutcome _ _ _).2.2.2.2
  | none =>
    cases pfErr.kind <;> dsimp only
    · simp [SysBridge.mapRawError]
    all_goals
      cases pfErr.errno with
      | some _ => exact (mapErrno_isNonOutcome _ _ _).2.2.2.2
      | none => simp [SysBridge.mapRawError]

/-- `SysBridge.ensureNonEmptyMsg` preserves `Model.isNonOutcomeError`. -/
theorem ensureNonEmpty_host_isNonOutcome (fb : String) (err : ProcessError)
    (hfb : fb ≠ "") (herr : Model.isNonOutcomeError err) :
    Model.isNonOutcomeError (SysBridge.ensureNonEmptyMsg fb err) := by
  obtain ⟨_, h1, h2, h3, h4⟩ := herr
  unfold SysBridge.ensureNonEmptyMsg
  split
  · exact ⟨hfb, h1, h2, h3, h4⟩
  · next h =>
    refine ⟨?_, h1, h2, h3, h4⟩
    intro hem
    rw [hem] at h
    simp [String.isEmpty] at h

end LeanSwe.Process.Proofs
