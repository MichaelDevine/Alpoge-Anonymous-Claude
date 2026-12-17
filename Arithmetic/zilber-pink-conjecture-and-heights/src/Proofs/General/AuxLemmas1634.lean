import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Matrix.MatrixDetComplex85

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.aux_sym_3388
open aux_sym_6671 aux_sym_6671.AuxStruct54 K K.P
open aux_sym_10665 (aux_sym_4497 aux_decl_156)

theorem aux_lem_13415 {F : ℕ → ℕ} (g : AuxStruct114 F) : auxDef_11151 (aux_sym_8270 F) := by
  intro D R b h l
  have := aux_sym_1728.aux_sym_6872 AuxNs366.aux_lem_6265 g h.1
  have : aux_sym_4596 (aux_sym_6872 g h.1) D 0 := ⟨h⟩
  have k : (aux_sym_6872 g h.1).aux_sym_326 95 ≤ b := aux_le_lem_3286 g l
  refine ⟨aux_lem_13039 (aux_lem_13881 (aux_sym_6872 g h.1) 95) k, aux_lem_13039 (aux_lem_13881 (aux_sym_6872 g h.1) 95) k, aux_lem_13039 (aux_lem_13881 (aux_sym_6872 g h.1) 95) k,
    aux_lem_13039 (aux_lem_13881 (aux_sym_6872 g h.1) 95) k, aux_lem_13039 (aux_lem_13881 (aux_sym_6872 g h.1) 95) k, aux_lem_13039 (aux_lem_13881 (aux_sym_6872 g h.1) 95) k, aux_lem_13039 (aux_lem_13881 (aux_sym_6872 g h.1) 95) k⟩

end aux_sym_4729.aux_sym_3388
