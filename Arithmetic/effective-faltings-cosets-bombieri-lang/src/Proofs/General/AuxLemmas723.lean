import Proofs.Computability.Computable30
import Proofs.General.Sum7

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

theorem aux_lem_28186 : auxDef_12163 := by
  intro A hA G hG
  obtain ⟨hA₀, -, hloc, -⟩ := hA
  have hI := (hloc A fun _ => le_rfl).1
  refine aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_lem_7616.transfer A G ⟨hA₀, fun b => ?_⟩ hI.1 hI.2.2.2.2.2.2.1
  have h := hA₀.aux_sym_1554 (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG b)

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
