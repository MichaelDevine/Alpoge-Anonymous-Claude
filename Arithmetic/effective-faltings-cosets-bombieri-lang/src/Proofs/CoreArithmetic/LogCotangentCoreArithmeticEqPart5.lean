module
public import Proofs.ArtinGalois.CombinatoricsGraphNs182FinrankSumLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module

theorem core_arithmetic_eq_lem_2240 : CombinatoricsGraphNs182 := by
  intro G G' matrix_eq_zero_lem_168 g F E _ _ _ _ V hV
  obtain ⟨inst, hm, c, hc, diff_on_diff_exists_lem_8⟩ := CombinatoricsGraphNs182.finrank_sum_le_of_prime_spectrum_ideal_lem_2 (F := F) V hV
  obtain ⟨hg, h_le_hyp_11988, hT⟩ := CombinatoricsGraphNs182.abelian_heights_le_lem_248 matrix_eq_zero_lem_168 (n := finrank ℚ F) hm hc
  refine ⟨inst, hm.trans hg, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ F] at diff_on_diff_exists_lem_8
  have hDF : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  calc _ ≤ _ := diff_on_diff_exists_lem_8
    _ ≤ G' (g + finrank ℚ F) + G' (g + finrank ℚ F) * Real.log |(discr F : ℝ)| :=
        add_le_add (by exact_mod_cast hT) (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_11988) hDF)
    _ = _ := by ring

end Corollaries.LogCotangent
