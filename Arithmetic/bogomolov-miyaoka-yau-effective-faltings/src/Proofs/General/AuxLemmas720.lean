import Proofs.Computability.Computable30
import Proofs.General.Sum7

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 AuxNs47

theorem aux_lem_3977 : auxDef_5129 := by
  intro A hA
  have h₀ : aux_sym_8606 A := hA.1
  have aux_sym_7115 : numberFieldSumDef_3 A^[99 ^ 0] := (hA.2.2.1 _ fun _ => le_rfl).1.2.2.1
  have ke : AuxNs5983 A^[99 ^ 1] numberFieldMvpolyCardDef_3 :=
    h₀.aux_lem_28837 0 fun _ h => aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_lem_7616.kernel _ _ h aux_sym_7115
  have aux_sym_5656 : AuxNs5983 A^[99 ^ 2] numberFieldMvpolyFinsetDef_2 :=
    h₀.aux_lem_28837 1 fun _ h => aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_lem_7616.relative _ _ h (ke.at h₀ 1)
  exact aux_sym_5656.next h₀

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
