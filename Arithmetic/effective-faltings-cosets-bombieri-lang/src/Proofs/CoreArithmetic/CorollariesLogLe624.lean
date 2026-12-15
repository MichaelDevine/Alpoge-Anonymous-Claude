module
public import Proofs.AbelianHeights.CorollariesLogNormAbs

namespace Corollaries

private lemma log_le_lem_624 (A B : ℤ) : 0 ≤ logAbsDef A B :=
  Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))

private lemma core_arithmetic_le_lem_716 {J j₀ g d : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) (hJ₀ : J < j₀) (hg : 0 < g)
    (hd : g * (j₀ + 1) ≤ d) : 1 / d * J ≤ 1 / g := by
  have hd₀ : 0 < d := lt_of_lt_of_le (mul_pos hg (by linarith)) hd
  rw [one_div_mul_eq_div, div_le_div_iff₀ hd₀ hg, one_mul]
  calc J * g ≤ (j₀ + 1) * g := mul_le_mul_of_nonneg_right (by linarith) hg.le
    _ = g * (j₀ + 1) := mul_comm _ _
    _ ≤ d := hd

private lemma core_arithmetic_lt_lem_264 (H : ℕ) : 0 < abelianHeightsDef_354 H := by
  unfold abelianHeightsDef_354
  positivity

public theorem core_arithmetic_eq_lem_21374 : IsAbelianHeightsEqPred876 := by
  intro K h_step_hyp_1820 h_le_hyp_930
  obtain ⟨hc, h_eq_hyp_6426⟩ := h_step_hyp_1820
  have hL : (0 : ℝ) < (abelianHeightsDef_642 : ℝ) := one_div_pos.mp hc
  have h_le_hyp_1704 : abelianHeightsDef_642 ≤ abelianHeightsDef_488 K := le_max_left _ _
  have h_step_hyp_56438 : abelianHeightsDef_354 (abelianHeightsDef_768 K) * (abelianHeightsDef_768 K + 1) ≤ abelianHeightsDef_488 K :=
    le_max_right abelianHeightsDef_642 (abelianHeightsDef_80 K)
  have h_le_hyp_6988 : (abelianHeightsDef_642 : ℝ) ≤ (abelianHeightsDef_488 K : ℝ) := by exact_mod_cast h_le_hyp_1704
  have h_le_hyp_9562 : (abelianHeightsDef_354 (abelianHeightsDef_768 K) : ℝ) * ((abelianHeightsDef_768 K : ℝ) + 1) ≤
      (abelianHeightsDef_488 K : ℝ) := by exact_mod_cast h_step_hyp_56438
  have hD : (0 : ℝ) < (abelianHeightsDef_488 K : ℝ) := hL.trans_le h_le_hyp_6988
  have hg : (0 : ℝ) < (abelianHeightsDef_354 (abelianHeightsDef_768 K) : ℝ) := by
    exact_mod_cast core_arithmetic_lt_lem_264 (abelianHeightsDef_768 K)
  unfold coreArithmeticDef_2072
  refine ⟨one_div_pos.mpr hD, fun A B hΔ h_step_hyp_26672 P hP ↦ ?_⟩
  have matrix_eq_zero_lem_168 := log_le_lem_624 A B
  by_cases h_eq_hyp_6070 : (abelianHeightsDef_768 K : ℝ) ≤ logAbsDef A B
  · calc 1 / (abelianHeightsDef_488 K : ℝ) * logAbsDef A B ≤ 1 / (abelianHeightsDef_642 : ℝ) * logAbsDef A B :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hL h_le_hyp_6988) matrix_eq_zero_lem_168
      _ ≤ logHeightDef_4 P := h_eq_hyp_6426 A B hΔ h_step_hyp_26672 h_eq_hyp_6070 P hP
  · rw [not_le] at h_eq_hyp_6070
    exact (core_arithmetic_le_lem_716 matrix_eq_zero_lem_168 h_eq_hyp_6070 hg h_le_hyp_9562).trans
      (h_le_hyp_930 A B hΔ (abelianHeightsDef_768 K) h_eq_hyp_6070.le P hP)

end Corollaries
