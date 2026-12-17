module
public import Proofs.Computability.Computable30
import Proofs.Derivation.DerivationMvpolyPoly40
import Proofs.General.AuxLeLemmas21

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

theorem aux_lem_17762 : auxDef_9076 := by
  intro A hA G' hG'
  have h_step_52168 : aux_sym_8606 A := hA.1
  have hlift : Lift A G' := ⟨h_step_52168, fun b => by
    have h := h_step_52168.aux_sym_1554 (i := 1) (by norm_num) b
    rw [pow_one] at h
    exact h.trans (hG' b)⟩
  exact AuxNs228.aux_lem_19657 A G' hlift (hA.2.2.1 A fun _ => le_rfl).1.1

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
