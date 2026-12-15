module
public import Mathlib

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs3804

theorem log_sqrt_le_lem_26 {S L : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (diff_on_diff_exists_lem_8 : Real.log S ≤ L) :
    20 * Real.sqrt L * Real.sqrt (1 + Real.log (Real.sqrt L * S)) + 2 ≤ 100 * L ^ 2 := by
  have h_le_hyp_4022 : 0 < L := by linarith
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 h_le_hyp_4022
  have h_log_abs_hyp_6 : Real.log L ≤ L := by
    have := Real.log_le_sub_one_of_pos h_le_hyp_4022
    linarith
  have h1 : Real.log (Real.sqrt L * S) ≤ L / 2 + L := by
    rw [Real.log_mul hsL.ne' (by linarith), Real.log_sqrt h_le_hyp_4022.le]
    linarith
  have h2 : 1 + Real.log (Real.sqrt L * S) ≤ 2 * L := by linarith
  have h3 : Real.sqrt (1 + Real.log (Real.sqrt L * S)) ≤ Real.sqrt (2 * L) := Real.sqrt_le_sqrt h2
  have h4 : Real.sqrt L * Real.sqrt (2 * L) = Real.sqrt 2 * L := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (Real.sqrt 2), ← mul_assoc,
      Real.mul_self_sqrt h_le_hyp_4022.le]
    ring
  have h5 : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc 20 * Real.sqrt L * Real.sqrt (1 + Real.log (Real.sqrt L * S)) + 2
      ≤ 20 * Real.sqrt L * Real.sqrt (2 * L) + 2 := by gcongr
    _ = 20 * (Real.sqrt 2 * L) + 2 := by rw [mul_assoc, h4]
    _ ≤ 20 * (2 * L) + 2 := by gcongr
    _ ≤ 100 * L ^ 2 := by nlinarith

theorem core_arithmetic_le_lem_4558 {S : ℝ} (hS : 1 ≤ S) : 1 / S ≤ S ^ (-(1 / 2) : ℝ) := by
  have hS0 : 0 < S := by linarith
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hS (by norm_num)

theorem core_arithmetic_le_lem_1412 {L S : ℝ} (hL : 1 ≤ L) {c : ℕ} (h : L ^ (c + 1) ≤ S) : L ^ c ≤ S :=
  le_trans (pow_le_pow_right₀ hL (Nat.le_succ c)) h

theorem core_arithmetic_le_lem_6476 {S P b k : ℝ} (hS : 1 ≤ S) (hP : 0 < P) (hb : 8 * P * S ^ 21 ≤ b) (hk : k ≤ P) (core_arithmetic_exists_lem_758 : 0 ≤ k) :
    (6 * P + 2 * k) / b ≤ S⁻¹ ^ 20 := by
  have hS0 : 0 < S := by linarith
  have polynomial_rings_eq_lem_496 : 0 < b := lt_of_lt_of_le (by positivity) hb
  rw [div_le_iff₀ polynomial_rings_eq_lem_496, inv_pow]
  have h1 : 6 * P + 2 * k ≤ 8 * P := by linarith
  have h2 : 8 * P ≤ (S ^ 20)⁻¹ * b := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 8 * P)]
  linarith

theorem core_arithmetic_le_lem_6362 {S : ℝ} (hS : 16 ≤ S) : 2 * S ^ (1 / 4 : ℝ) ≤ S := by
  have hS0 : 0 ≤ S := by linarith
  set t := S ^ (1 / 4 : ℝ) with ht
  have matrix_linear_exists_lem_1318 : 0 ≤ t := Real.rpow_nonneg hS0 _
  have h4 : t ^ 4 = S := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hS0]
    norm_num
  have polynomial_rings_eq_lem_2624 : 2 ≤ t := by
    by_contra h
    push_neg at h
    have : t ^ 4 < 2 ^ 4 := by gcongr
    linarith
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) polynomial_rings_eq_lem_2624 3]

end AnalyticZeroFree.CoreArithmeticNs3804
