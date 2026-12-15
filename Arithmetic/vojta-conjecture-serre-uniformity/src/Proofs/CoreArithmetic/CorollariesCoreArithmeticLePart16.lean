module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticPred94Part2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

theorem core_arithmetic_le_lem_1446 {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    log x ^ m ≤ (8 * m) ^ m * x ^ (1 / 8 : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 8)
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h_le_hyp_8742 : (0 : ℝ) < 8 * m := by positivity
    set t := log x / (8 * m) with ht
    have matrix_linear_exists_lem_1318 : 0 ≤ t := div_nonneg (Real.log_nonneg hx) h_le_hyp_8742.le
    have hte : t ≤ exp t := by linarith [Real.add_one_le_exp t]
    have diff_on_diff_exists_lem_8 : log x = 8 * m * t := by rw [ht]; field_simp
    have deriv_coeff_nat_deg_le_lem_6 : t ^ m ≤ exp t ^ m := pow_le_pow_left₀ matrix_linear_exists_lem_1318 hte m
    have matrix_linear_eq_lem_5150 : exp t ^ m = x ^ (1 / 8 : ℝ) := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by linarith), diff_on_diff_exists_lem_8]
      congr 1
      ring
    rw [diff_on_diff_exists_lem_8, mul_pow, ← matrix_linear_eq_lem_5150]
    exact mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 (by positivity)

end Corollaries
