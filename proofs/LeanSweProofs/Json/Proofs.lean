import Core.Obeys
import LeanSweProofs.Json.Model
import LeanSwe.Json.Interface
import LeanSweProofs.Json.Proofs.ParseComplete
import LeanSweProofs.Json.Proofs.Accessors
import LeanSweProofs.Json.Proofs.FormatCompress
import LeanSweProofs.Json.Proofs.FormatPretty

namespace LeanSwe.Json.Proofs

open Core

private theorem ensureNonEmpty_ne_empty (fallback msg : String) (hf : fallback ≠ "") :
    Internal.ensureNonEmpty fallback msg ≠ "" := by
  unfold Internal.ensureNonEmpty
  by_cases h : msg == ""
  · simp [h, hf]
  · simp only [h]
    intro heq
    subst heq
    exact h (by decide)

private theorem mkObj_empty_eq :
    Lean.Json.mkObj [] = Lean.Json.obj (∅ : Std.TreeMap.Raw String Lean.Json compare) := rfl

/-- `LeanSwe.Json.compress` renders `Lean.Json.null` as `"null"`. -/
theorem json_compress_null :
    LeanSwe.Json.compress Lean.Json.null = "null" := by
  rw [compress_eq_compactOne]; unfold treeDoc; rfl

/-- `LeanSwe.Json.compress` renders `Lean.Json.bool b` as `"true"` or `"false"`. -/
theorem json_compress_bool (b : Bool) :
    LeanSwe.Json.compress (Lean.Json.bool b) = if b then "true" else "false" := by
  rw [compress_eq_compactOne]; cases b <;> (unfold treeDoc; rfl)

/-- `LeanSwe.Json.compress` renders empty array and empty object as `"[]"` and `"{}"`. -/
theorem json_compress_emptyContainers :
    LeanSwe.Json.compress (Lean.Json.arr #[]) = "[]" ∧
      LeanSwe.Json.compress (Lean.Json.mkObj []) = "{}" := by
  constructor
  · rw [compress_eq_compactOne, treeDoc_arr_nil rfl]; rfl
  · rw [mkObj_empty_eq, compress_eq_compactOne, treeDoc_obj_nil rfl]; rfl

/-- Any error returned by `LeanSwe.Json.parse` has `.parseError` kind, non-empty message, and `path = none`. -/
theorem json_parse_error_invariants (raw : String) {e : JsonError}
    (h : LeanSwe.Json.parse raw = .error e) :
    e.kind = .parseError ∧ e.message ≠ "" ∧ e.path = none := by
  dsimp [LeanSwe.Json.parse, Internal.parse] at h
  cases hparse : Internal.parsePure raw with
  | ok _ => simp [hparse] at h
  | error msg =>
    simp [hparse] at h
    cases h
    exact ⟨rfl, ensureNonEmpty_ne_empty "JSON parse error" msg (by decide), rfl⟩

/-- Full public `Interface` refinement of `LeanSwe.Json` against `LeanSwe.Json.Model`. -/
theorem obeys_model :
    Core.ObeysInverseRenderWithin LeanSwe.Json.parse Model.render
      Model.withinResourceLimits Model.WellFormedJson Model.JsonEquiv JsonError.message ∧
    Core.ObeysPure LeanSwe.Json.compress Model.allowedCompress ∧
    Core.ObeysPure2 (@LeanSwe.Json.pretty) Model.allowedPretty ∧
    Core.ObeysPure LeanSwe.Json.getObject Model.allowedGetObject ∧
    Core.ObeysPure LeanSwe.Json.getArray Model.allowedGetArray ∧
    (∀ {α : Type} [Lean.FromJson α], Core.ObeysPure (@LeanSwe.Json.decode α _) (@Model.allowedDecode α _)) ∧
    (∀ {α : Type} [Lean.ToJson α], Core.ObeysPureEq (@LeanSwe.Json.encode α _) (@Model.encodeModel α _)) ∧
    (∀ {α : Type} [Lean.FromJson α], Core.ObeysPure2 (@LeanSwe.Json.getField α _) (@Model.allowedGetField α _)) ∧
    (∀ {α : Type} [Lean.FromJson α], Core.ObeysPure2 (@LeanSwe.Json.getOptField α _) (@Model.allowedGetOptField α _)) ∧
    (∀ {α : Type} [Lean.FromJson α], Core.ObeysPure2 (@LeanSwe.Json.getPath α _) (@Model.allowedGetPath α _)) :=
  ⟨parse_obeys_inverse_render,
   allowedCompress_holds,
   fun j w => allowedPretty_holds j w,
   allowedGetObject_holds,
   allowedGetArray_holds,
   fun j => allowedDecode_holds j,
   fun _ => rfl,
   fun j key => allowedGetField_holds j key,
   fun j key => allowedGetOptField_holds j key,
   fun j keys => allowedGetPath_holds j keys⟩

end LeanSwe.Json.Proofs
