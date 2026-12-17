import Proofs.General.AuxLemmas136
import Proofs.IntermediateField.IntermediateFieldComputableFinset
import Proofs.Computability.Computable6
import Proofs.Scheme.SchemeLocalRingRingHomEq

namespace AuxNs4304

open SchemeGaloisNs

theorem AuxNs5676.aux_lem_19266 {K : AuxStruct297} {x : listDef_93} {A B : AuxNs4256 K} (h : AuxNs5676 x A) (k : AuxNs5676 x B) :
    AuxNs6453 A B := by
  obtain ⟨-, -, c, z, h⟩ := h
  obtain ⟨-, -, c', z', k⟩ := k
  exact aux_lem_10412 c c' (fun y => (h y).trans (k y).symm) z z'

theorem aux_lem_5554 : computableListDef_15 := aux_lem_1525 aux_lem_16820

theorem aux_lem_2756 : auxDef_13059 := aux_lem_15377 aux_lem_5554

theorem aux_lem_3726 [Primcodable aux_sym_4014] (field : computableDef_38) (h : aux_sym_5167.aux_sym_6953.numberFieldMatrixFinrankDef_14) (b : ℕ) :
    listDef_20 fun _ => b := aux_lem_6585 field aux_lem_5554 (.inr h) b

end AuxNs4304
