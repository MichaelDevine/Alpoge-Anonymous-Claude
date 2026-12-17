module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly12

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

theorem log_le_lem_168 {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    log x ^ m ≤ (8 * m) ^ m * x ^ (1 / 8 : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 8)
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h_step_31278 : (0 : ℝ) < 8 * m := by positivity
    set t := log x / (8 * m) with ht
    have aux_sym_9449 : 0 ≤ t := div_nonneg (Real.log_nonneg hx) h_step_31278.le
    have hte : t ≤ exp t := by linarith [Real.add_one_le_exp t]
    have aux_sym_5417 : log x = 8 * m * t := by rw [ht]; field_simp
    have aux_sym_5406 : t ^ m ≤ exp t ^ m := pow_le_pow_left₀ aux_sym_9449 hte m
    have aux_sym_4200 : exp t ^ m = x ^ (1 / 8 : ℝ) := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by linarith), aux_sym_5417]
      congr 1
      ring
    rw [aux_sym_5417, mul_pow, ← aux_sym_4200]
    exact mul_le_mul_of_nonneg_left aux_sym_5406 (by positivity)

end AuxNs3019
