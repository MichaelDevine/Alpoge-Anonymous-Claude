import Proofs.NumberField.NumberFieldMvpolyPolyIff2
import Proofs.Matrix.MatrixRingHomAlgHomNeZero
import Proofs.Computability.ComputableListExists
import Proofs.Matrix.MatrixLinearMapAlgHomIff
import Proofs.Submodule.SubmoduleSubgroupComplexEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldIdealLe
import Proofs.Computability.Computable42

namespace AuxNs4304

open SchemeGaloisNs

theorem AuxNs3176.of_computable_lem_36 {β : ℕ → ℕ} (h : AuxNs3176 β) (hβ : Computable β) :
    numberFieldFinrankComputableDef_3 β :=
  of_computable_lem_58 hβ aux_lem_23764 aux_lem_28313 (aux_lem_25095 aux_lem_23764 (h.of_computable_lem_2 hβ))
    (of_computable_lem_61 hβ (h.aux_sym_4143 hβ)) aux_lem_24394 aux_lem_26626 aux_lem_12097

theorem aux_lem_6585 [Primcodable aux_sym_4014] (field : computableDef_38) (search : computableListDef_15)
    (h : AuxNs2565.AuxNs417 ∨ aux_sym_5167.aux_sym_6953.numberFieldMatrixFinrankDef_14) (b : ℕ) : listDef_20 fun _ => b :=
  have ⟨_, _, h, level⟩ := aux_exists_lem_469 h
  aux_lem_33292 field (.const b) (aux_lem_27894 aux_lem_24394)
    ((aux_lem_10568 h level b).of_computable_lem_36 (.const b)) search

theorem aux_lem_15377 (search : computableListDef_15) : auxDef_13059 :=
  ⟨aux_exists_lem_492, fun field => ⟨fun h => aux_lem_6585 field search (.inl h), fun h =>
    aux_lem_33292 field .id (aux_lem_27894 aux_lem_24394) ((aux_lem_3599 h).of_computable_lem_36 .id) search⟩⟩

end AuxNs4304
