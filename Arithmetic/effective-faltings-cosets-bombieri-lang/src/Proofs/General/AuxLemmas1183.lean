module
public import Proofs.General.AuxLemmas1160

@[expose] public section

namespace aux_sym_5167.AuxNs288.AuxNs2543

theorem aux_lem_17879 : auxDef_7145 := by
  intro h M _ _ _ O K₀ D hq hD z hz
  obtain ⟨Ξ, h_step_53136, hb⟩ := h M O hq K₀ z hz
  exact (O.valuation_le_one_iff _).1
    (hb False D fun g hg => ⟨(O.valuation_le_one_iff _).2 (hD g (h_step_53136 g hg)), False.elim⟩).1

end aux_sym_5167.AuxNs288.AuxNs2543
