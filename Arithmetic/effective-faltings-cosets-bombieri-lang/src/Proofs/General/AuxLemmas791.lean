import Proofs.Computability.Computable30
import Proofs.General.Sum7

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

theorem aux_lem_3715 : auxDef_6109 := by
  intro A hA G' hG'
  have aux_sym_8186 : AuxNs32.AuxNs263 A := (hA.2.2.1 A fun _ => le_rfl).1.1
  refine aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_lem_7616.minpoly A G' ⟨hA.1, fun b => ?_⟩ aux_sym_8186
  have h := hA.1.aux_sym_1554 (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG' b)

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
