import Proofs.General.AuxLemmas296

namespace aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs1485
open aux_sym_5167.E aux_sym_5167.E.aux_sym_96

theorem aux_sym_1739 : AuxNs1485 := by
  intro A d n S σ _ _ Z w y e p m f aux_sym_6520 hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP h_step_55255 E hE)

theorem aux_lem_4272 : auxDef_6901 := fun _ _ => aux_sym_1739

end aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs1485
