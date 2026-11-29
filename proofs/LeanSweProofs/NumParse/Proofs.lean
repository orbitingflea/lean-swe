import Core.Obeys
import LeanSweProofs.NumParse.Model.Obeys
import LeanSweProofs.NumParse.Proofs.IntProofs
import LeanSweProofs.NumParse.Proofs.FloatParseProofs
import LeanSweProofs.NumParse.Proofs.FloatFormatProofs

namespace LeanSwe.NumParse.Proofs

open Core
open LeanSwe.NumParse
open LeanSwe.NumParse.Model

/-- Full public `Interface` obedience of `LeanSwe.NumParse` against `LeanSwe.NumParse.Model`. -/
theorem obeys_model :
    Core.ObeysPure LeanSwe.NumParse.parseInt Model.allowedParseInt ∧
    Core.ObeysPure LeanSwe.NumParse.parseInt64 Model.allowedParseInt64 ∧
    Core.ObeysPure LeanSwe.NumParse.formatInt Model.allowedFormatInt ∧
    Core.ObeysPure LeanSwe.NumParse.parseFloat Model.allowedParseFloat ∧
    Core.ObeysPure LeanSwe.NumParse.formatFloat Model.allowedFormatFloat :=
  ⟨parseInt_spec,
   parseInt64_spec,
   allowedFormatInt_formatInt,
   parseFloat_spec,
   formatFloat_spec⟩

end LeanSwe.NumParse.Proofs
