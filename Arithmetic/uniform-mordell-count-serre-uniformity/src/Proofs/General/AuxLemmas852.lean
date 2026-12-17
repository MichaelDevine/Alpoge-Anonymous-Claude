import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

theorem aux_lem_26593 : auxDef_2023 := by
  intro h_step_41075 h_step_53000 F K _ _ _ _ hK
  obtain ⟨t, ht, -⟩ := hK.1
  have aux_sym_9449 : t ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  obtain ⟨G⟩ := h_step_41075 F K t aux_sym_9449
  obtain ⟨C, -, -, hC, -⟩ := h_step_53000 F K t G hK ht
  exact ⟨C, hC⟩

end aux_sym_5167.AuxNs2369
