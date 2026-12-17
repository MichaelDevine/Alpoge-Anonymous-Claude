module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Module

theorem aux_lem_3048 : AuxNs1310 := by
  intro G G' aux_sym_5952 g F E _ _ _ _ V hV
  obtain ⟨inst, hm, c, hc, aux_sym_5417⟩ := AuxNs1310.aux_le_lem_9312 (F := F) V hV
  obtain ⟨hg, h_step_43070, hT⟩ := AuxNs1310.aux_sym_2227 aux_sym_5952 (n := finrank ℚ F) hm hc
  refine ⟨inst, hm.trans hg, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ F] at aux_sym_5417
  have hDF : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  calc _ ≤ _ := aux_sym_5417
    _ ≤ G' (g + finrank ℚ F) + G' (g + finrank ℚ F) * Real.log |(discr F : ℝ)| :=
        add_le_add (by exact_mod_cast hT) (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_43070) hDF)
    _ = _ := by ring

end AuxNs3019.AuxNs3294
