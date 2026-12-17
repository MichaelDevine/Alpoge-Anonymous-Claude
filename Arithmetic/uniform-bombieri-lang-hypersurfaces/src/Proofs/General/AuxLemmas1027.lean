import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldRingHomAlgHomMem3

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs2425.W
open AuxNs2186.W

theorem aux_sym_1979 (aux_sym_2807 : AuxNs2186.W.auxDef_8501) : AuxNs2186.W.auxDef_1839 := by
  unfold AuxNs2186.W.auxDef_1839 AuxNs2186.W.aux_sym_9497
  refine ⟨fun s => aux_sym_2532 6 (5 * s + 1) s, fun s => ?_, fun s n => ?_⟩
  · have hb : aux_sym_5701 7 1 s (5 * s + 1) := aux_sym_5701.aux_sym_273 (by have := aux_le_lem_440 (k := 7) (j := 0) (x := s); nlinarith [Nat.mul_le_mul this this, Nat.le_mul_self s]) (by norm_num)
    exact (aux_sym_5701.aux_decl_214 (k := 6) le_rfl (aux_sym_5701.aux_decl_256 (a := s)) hb).mono (by norm_num)
  · by_cases e : n ≤ s
    · exact aux_lem_21135 (aux_lem_13892 aux_sym_2807 n s) (aux_le_lem_2605 le_rfl (by omega) le_rfl)
    · exact aux_lem_3470 (by omega)

end AuxNs2186.AuxNs2425.W
