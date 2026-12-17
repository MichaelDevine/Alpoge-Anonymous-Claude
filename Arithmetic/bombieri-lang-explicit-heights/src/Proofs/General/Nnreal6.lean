import Proofs.General.AuxLemmas296

open scoped NNReal

namespace aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs1402
open aux_sym_4249 aux_sym_5167.E aux_sym_5167.E.aux_sym_96

theorem aux_sym_10050 : auxDef_14129 := by
  intro A d y R g hF hI
  exact ⟨hF.aux_sym_192 g, aux_sym_4249.AuxNs1028.AuxNs2793.aux_lem_1490 hI g, d.aux_eq_lem_5493 g hF⟩

theorem aux_sym_5445 : nnrealDef_90 := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.aux_sym_2338 (k : ℝ≥0) 0 y
  rw [aux_sym_4249.aux_sym_6440.aux_eq_lem_6083] at h
  rw [h, NNReal.coe_natCast]

theorem aux_lem_25074 : auxDef_14134 := fun _ _ => aux_sym_10050

theorem aux_lem_22525 : auxDef_5606 := fun _ _ => aux_sym_5445

end aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs1402
