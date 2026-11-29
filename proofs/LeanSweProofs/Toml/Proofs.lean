import Core.Obeys
import LeanSwe.Toml.Types
import LeanSweProofs.Toml.Model
import LeanSwe.Toml.Impl
import LeanSwe.Toml.Interface
import LeanSweProofs.Toml.Proofs.Core
import LeanSweProofs.Toml.Proofs.NumParseContract
import LeanSweProofs.Toml.Proofs.RenderInjective
import LeanSweProofs.Toml.Proofs.ParseWitnessDoc
import LeanSweProofs.Toml.Proofs.FormatBridge
import LeanSwe.NumParse.Types
import LeanSweProofs.NumParse.Model.Obeys

/-!
# Verified TOML 1.0 Implementation Entry Point

Exports `render_injective` (`Core.RenderInjectiveModulo Model.render Model.TomlTableEquiv`),
compositional `obeys_model` (`Core.ObeysInverseRenderFrom` + `Core.ObeysPureFrom` over
`LeanSwe.NumParse.Model.ObeysApi` + canonical `Core.ObeysPure*` / `Core.ObeysPureEq`), and
`obeys_model_nonvacuous` without importing `LeanSweProofs.NumParse.Proofs`.
-/

namespace LeanSwe.Toml.Proofs

open Core
open LeanSwe.Toml
open LeanSwe.Toml.Model
open LeanSwe.Toml.Impl

/-- Standalone injectivity of `Model.render` up to `Model.TomlTableEquiv` (independent of `Impl`). -/
theorem render_injective : Core.RenderInjectiveModulo Model.render Model.TomlTableEquiv :=
  render_injective_model

private theorem obeysInverseRenderFrom_parse :
    Core.ObeysInverseRenderFrom LeanSwe.NumParse.Model.ObeysApi Internal.mkApi TomlApi.parse
      Model.render Model.WellFormedTable Model.TomlTableEquiv TomlError.message := by
  intro num hobeys
  have hnum := validNumApi_of_obeysApi hobeys
  refine Core.ObeysInverseRender.of_injective render_injective
    (fun raw out hp => parseWithNum_ok_has_tape num hnum raw out hp)
    (fun raw e hp => ⟨?_, fun a t hr => ?_⟩)
  · change parseWithNum num raw = .error e at hp
    simpa using (parseWithNum_err_ok num raw hp).1
  · obtain ⟨_, hp_ok⟩ := render_imp_parseWithNum_ok num hnum a t raw hr
    change parseWithNum num raw = .error e at hp
    rw [hp] at hp_ok
    nomatch hp_ok

private theorem obeysPureFrom_format :
    Core.ObeysPureFrom LeanSwe.NumParse.Model.ObeysApi Internal.mkApi TomlApi.format
      Model.allowedFormat :=
  fun num hobeys => formatWithNum_allowedFormat num (validNumApi_of_obeysApi hobeys)

private theorem nonEmptyMsg_ne_empty (msg : String) : nonEmptyMsg msg ≠ "" := by
  unfold nonEmptyMsg
  by_cases h : msg.isEmpty = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    intro he; subst he; exact h rfl

private theorem nonEmptyMsg_not_isEmpty (msg : String) : !(nonEmptyMsg msg).isEmpty = true := by
  simp [nonEmptyMsg_ne_empty]

private theorem allowedGetTable_holds (v : TomlValue) :
    Model.allowedGetTable v (LeanSwe.Toml.getTable v) := by
  cases v <;> simp [Model.allowedGetTable, LeanSwe.Toml.getTable, defaultApi, Internal.mkApi, makeTomlApi, tomlGetTable, mkErr, nonEmptyMsg_ne_empty]

private theorem allowedGetArray_holds (v : TomlValue) :
    Model.allowedGetArray v (LeanSwe.Toml.getArray v) := by
  cases v <;> simp [Model.allowedGetArray, LeanSwe.Toml.getArray, defaultApi, Internal.mkApi, makeTomlApi, tomlGetArray, mkErr, nonEmptyMsg_ne_empty]

private theorem allowedDecode_holds {α : Type} [FromToml α] (v : TomlValue) :
    Model.allowedDecode v (LeanSwe.Toml.decode (α := α) v) := by
  unfold Model.allowedDecode LeanSwe.Toml.decode defaultApi Internal.mkApi makeTomlApi tomlDecode
  dsimp only
  cases FromToml.fromToml (α := α) v <;> simp [nonEmptyMsg_ne_empty]

private theorem allowedGetField_holds {α : Type} [FromToml α] (t : TomlTable) (key : String) :
    Model.allowedGetField t key (LeanSwe.Toml.getField (α := α) t key) := by
  unfold Model.allowedGetField LeanSwe.Toml.getField defaultApi Internal.mkApi makeTomlApi tomlGetField
  dsimp only
  rw [lookupKeyImpl_eq]
  cases lookupKey key t with
  | none => simp [mkErr, nonEmptyMsg_ne_empty]
  | some v =>
    cases hf : FromToml.fromToml (α := α) v
    · simp [hf, Except.isOk, Except.toBool, nonEmptyMsg_ne_empty]
    · simp [hf]

private theorem allowedGetOptField_holds {α : Type} [FromToml α] (t : TomlTable) (key : String) :
    Model.allowedGetOptField t key (LeanSwe.Toml.getOptField (α := α) t key) := by
  unfold Model.allowedGetOptField LeanSwe.Toml.getOptField defaultApi Internal.mkApi makeTomlApi tomlGetOptField
  dsimp only
  rw [lookupKeyImpl_eq]
  cases lookupKey key t with
  | none => trivial
  | some v =>
    cases hf : FromToml.fromToml (α := α) v
    · simp [hf, Except.isOk, Except.toBool, nonEmptyMsg_ne_empty]
    · simp [hf]

private theorem allowedGetPathAux_holds {α : Type} [FromToml α]
    (revPrefix : List String) (t : TomlTable) (keys : List String) :
    Model.allowedGetPathAux revPrefix t keys (tomlGetPathAux (α := α) revPrefix t keys) := by
  induction keys generalizing revPrefix t with
  | nil =>
    unfold Model.allowedGetPathAux tomlGetPathAux
    cases FromToml.fromToml (α := α) (.table t)
    · simp [nonEmptyMsg_ne_empty]
    · simp
  | cons k rest ih =>
    cases rest with
    | nil =>
      unfold Model.allowedGetPathAux tomlGetPathAux joinPath
      rw [lookupKeyImpl_eq]
      cases lookupKey k t with
      | none => simp [mkErr, nonEmptyMsg_ne_empty]
      | some v =>
        cases hf : FromToml.fromToml (α := α) v
        · simp [hf, Except.isOk, Except.toBool, nonEmptyMsg_ne_empty]
        · simp [hf]
    | cons k' tl =>
      unfold Model.allowedGetPathAux tomlGetPathAux joinPath
      rw [lookupKeyImpl_eq]
      cases lookupKey k t with
      | none => exact ⟨_, rfl, rfl, rfl, nonEmptyMsg_not_isEmpty _⟩
      | some v =>
        cases v with
        | table sub => exact ih (k :: revPrefix) sub
        | _ => exact ⟨_, rfl, rfl, rfl, nonEmptyMsg_not_isEmpty _⟩

/-- Non-vacuity witness showing the `ObeysApi` hypothesis in `obeys_model` is satisfiable. -/
theorem obeys_model_nonvacuous : ∃ num : LeanSwe.NumParse.NumParseApi, LeanSwe.NumParse.Model.ObeysApi num :=
  LeanSwe.NumParse.Model.obeysApi_satisfiable

/-- Full compositional `Interface` obedience of `LeanSwe.Toml` against `LeanSwe.Toml.Model`. -/
theorem obeys_model :
    Core.ObeysInverseRenderFrom LeanSwe.NumParse.Model.ObeysApi Internal.mkApi TomlApi.parse
      Model.render Model.WellFormedTable Model.TomlTableEquiv TomlError.message ∧
    Core.ObeysPureFrom LeanSwe.NumParse.Model.ObeysApi Internal.mkApi TomlApi.format
      Model.allowedFormat ∧
    Core.ObeysPure LeanSwe.Toml.getTable Model.allowedGetTable ∧
    Core.ObeysPure LeanSwe.Toml.getArray Model.allowedGetArray ∧
    (∀ {α : Type} [FromToml α], Core.ObeysPure (@LeanSwe.Toml.decode α _) (@Model.allowedDecode α _)) ∧
    (∀ {α : Type} [ToToml α], Core.ObeysPureEq (@LeanSwe.Toml.encode α _) (@Model.encodeModel α _)) ∧
    (∀ {α : Type} [FromToml α], Core.ObeysPure2 (@LeanSwe.Toml.getField α _) (@Model.allowedGetField α _)) ∧
    (∀ {α : Type} [FromToml α], Core.ObeysPure2 (@LeanSwe.Toml.getOptField α _) (@Model.allowedGetOptField α _)) ∧
    (∀ {α : Type} [FromToml α], Core.ObeysPure2 (@LeanSwe.Toml.getPath α _) (@Model.allowedGetPath α _)) :=
  ⟨obeysInverseRenderFrom_parse,
   obeysPureFrom_format,
   allowedGetTable_holds,
   allowedGetArray_holds,
   fun v => allowedDecode_holds v,
   fun _ => rfl,
   fun t key => allowedGetField_holds t key,
   fun t key => allowedGetOptField_holds t key,
   fun t keys => allowedGetPathAux_holds [] t keys⟩

end LeanSwe.Toml.Proofs
