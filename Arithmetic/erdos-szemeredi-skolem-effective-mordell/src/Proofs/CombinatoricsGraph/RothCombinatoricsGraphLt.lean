module
public import Proofs.MatrixLinear.RothMvpolyPoly1302

@[expose] public section

namespace Arithmetic2.Roth

theorem combinatorics_graph_lt_lem_314 (s : ℝ) : sumDef_52 2 s = 3 * s ^ 2 - 2 * s ^ 3 := by
  simp only [sumDef_52, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose] <;> ring

theorem combinatorics_graph_eq_lem_3232 : IsSqrtLePred12 := by
  intro d κ _ hadm
  obtain ⟨hκ, hd⟩ := hadm
  have h_le_hyp_5262 : 0 < κ := by linarith
  have hs0 : 0 < 1 / κ := by positivity
  have det_eq_lem_132 : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ
  have hsk : 1 / κ * κ = 1 := one_div_mul_cancel h_le_hyp_5262.ne'
  have h2 : 2 * (1 / κ) ^ 2 ≤ sumDef_52 2 (1 / κ) := by
    rw [combinatorics_graph_lt_lem_314]
    nlinarith [mul_nonneg (sq_nonneg (1 / κ)) (by linarith : (0 : ℝ) ≤ 1 - 2 * (1 / κ))]
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h3 : (d : ℝ) * (2 * (1 / κ) ^ 2) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left h2 core_arithmetic_exists_lem_828) hd
  have h4 : 2 * (d : ℝ) ≤ κ ^ 2 := by
    have e1 : (1 / κ * κ) ^ 2 = 1 := by rw [hsk]; norm_num
    have e2 : (d : ℝ) * (2 * (1 / κ) ^ 2) * κ ^ 2 = 2 * d := by linear_combination (2 * (d : ℝ)) * e1
    calc 2 * (d : ℝ) = (d : ℝ) * (2 * (1 / κ) ^ 2) * κ ^ 2 := e2.symm
      _ ≤ 1 * κ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg κ)
      _ = κ ^ 2 := one_mul _
  calc Real.sqrt (2 * d) ≤ Real.sqrt (κ ^ 2) := Real.sqrt_le_sqrt h4
    _ = κ := Real.sqrt_sq h_le_hyp_5262.le

end Arithmetic2.Roth
