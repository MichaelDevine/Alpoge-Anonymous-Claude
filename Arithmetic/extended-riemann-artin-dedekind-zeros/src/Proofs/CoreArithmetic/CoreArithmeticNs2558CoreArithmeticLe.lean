module

public import Mathlib

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs2558

theorem core_arithmetic_le_lem_4212 (IsLogSumLePred8 : ℝ) {k MatrixLinearNs1918 a H : ℕ} (hk : 1 ≤ k) (h_step_hyp_14068 : 1 ≤ MatrixLinearNs1918) (ha : 1 ≤ a) (hH : 1 ≤ H) {SL : ℝ}
    (val_fld_5846 : SL ≤ k * (k * Real.log (2 * H))) :
    (k * (2 * MatrixLinearNs1918 : ℕ) ^ 2 * Real.log 4 + IsLogSumLePred8 * (k * (2 * MatrixLinearNs1918) : ℕ) * Real.log (2 * (k * (2 * MatrixLinearNs1918) : ℕ))) +
        Real.log a * (k * MatrixLinearNs1918) + 2 * (2 * MatrixLinearNs1918 : ℕ) * SL +
        2 * Real.log (Real.exp 1 * k) * ((2 * MatrixLinearNs1918 : ℕ) * ((k * (2 * MatrixLinearNs1918)) : ℕ)) ≤
      (max IsLogSumLePred8 0 + 5) * k * (2 * MatrixLinearNs1918 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
        (max IsLogSumLePred8 0 + 5) * k ^ 2 * (2 * MatrixLinearNs1918 : ℕ) * Real.log (2 * a * H * k * (2 * MatrixLinearNs1918 : ℕ)) := by
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by linarith
  have h_le_hyp_668 : (2 : ℝ) ≤ ((2 * MatrixLinearNs1918 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * MatrixLinearNs1918)
  have h_le_hyp_14276 : (MatrixLinearNs1918 : ℝ) ≤ ((2 * MatrixLinearNs1918 : ℕ) : ℝ) := by exact_mod_cast (by omega : MatrixLinearNs1918 ≤ 2 * MatrixLinearNs1918)
  have h_le_hyp_246 : (0 : ℝ) ≤ MatrixLinearNs1918 := by positivity
  have h_le_hyp_12796 : (((k * (2 * MatrixLinearNs1918)) : ℕ) : ℝ) = k * ((2 * MatrixLinearNs1918 : ℕ) : ℝ) := by push_cast; ring
  have polynomial_rings_lt_lem_106 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h_le_hyp_1782 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set R : ℝ := ((2 * MatrixLinearNs1918 : ℕ) : ℝ) with hR
  set L1 := Real.log (Real.exp 1 * k) with h_step_hyp_15578
  set L2 := Real.log (2 * a * H * k * R) with h_step_hyp_43022
  have h_le_hyp_14672 : (1 : ℝ) ≤ k * R := one_le_mul_of_one_le_of_one_le schemes_curves_mem_lem_272 (by linarith)
  have h_le_hyp_14448 : (1 : ℝ) ≤ H * (k * R) := one_le_mul_of_one_le_of_one_le h_le_hyp_1782 h_le_hyp_14672
  have h_eq_hyp_6070 : 2 * a * H * k * R = 2 * a * (H * (k * R)) := by ring
  have h_log_le_hyp_324 : Real.log a ≤ L2 := Real.log_le_log (by linarith) (by rw [h_eq_hyp_6070]; nlinarith)
  have h_log_hyp_154 : Real.log (2 * H) ≤ L2 := by
    refine Real.log_le_log (by linarith) ?_
    have : 2 * a * H * k * R = (2 * H) * (a * (k * R)) := by ring
    rw [this]
    have h1 : (1 : ℝ) ≤ a * (k * R) := one_le_mul_of_one_le_of_one_le polynomial_rings_lt_lem_106 h_le_hyp_14672
    nlinarith
  have h_log_hyp_510 : Real.log (2 * (k * R)) ≤ L2 := by
    refine Real.log_le_log (by linarith) ?_
    have : 2 * a * H * k * R = (2 * (k * R)) * (a * H) := by ring
    rw [this]
    have h1 : (1 : ℝ) ≤ a * H := one_le_mul_of_one_le_of_one_le polynomial_rings_lt_lem_106 h_le_hyp_1782
    nlinarith
  have h_log_le_hyp_620 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hL2 : 0 ≤ L2 := h_log_le_hyp_620.trans h_log_hyp_154
  have h_log_ne_zero_hyp : 0 ≤ Real.log (2 * (k * R)) := Real.log_nonneg (by linarith)
  have val_fld_5668 : 1 ≤ L1 := by
    rw [h_step_hyp_15578, Real.log_mul (Real.exp_pos 1).ne' core_arithmetic_exists_lem_758.ne', Real.log_exp]
    linarith [Real.log_nonneg schemes_curves_mem_lem_272]
  have h_log_le_hyp_508 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  rw [h_le_hyp_12796]
  have e2 : 2 * L1 * (R * (k * R)) = 2 * (k * R ^ 2 * L1) := by ring
  rw [e2]
  have g1 : k * R ^ 2 * Real.log 4 ≤ 3 * (k * R ^ 2 * L1) := by
    have := mul_le_mul_of_nonneg_left (h_log_le_hyp_508.trans (by linarith : (3 : ℝ) ≤ 3 * L1))
      (by positivity : (0 : ℝ) ≤ k * R ^ 2)
    linarith
  have h_le_hyp_916 : (k : ℝ) * R ≤ k ^ 2 * R := by
    have h : (k : ℝ) ≤ k ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right core_arithmetic_exists_lem_758.le schemes_curves_mem_lem_272
    exact mul_le_mul_of_nonneg_right h (by linarith)
  have hx0 : 0 ≤ k * R * Real.log (2 * (k * R)) := mul_nonneg (by positivity) h_log_ne_zero_hyp
  have hx1 : k * R * Real.log (2 * (k * R)) ≤ k ^ 2 * R * L2 := by
    have h1 := mul_le_mul_of_nonneg_left h_log_hyp_510 (by positivity : (0 : ℝ) ≤ k * R)
    have h2 := mul_le_mul_of_nonneg_right h_le_hyp_916 hL2
    linarith
  have g2 : IsLogSumLePred8 * (k * R) * Real.log (2 * (k * R)) ≤ max IsLogSumLePred8 0 * (k ^ 2 * R * L2) := by
    have h3 := mul_le_mul_of_nonneg_right (le_max_left IsLogSumLePred8 0) hx0
    have h4 := mul_le_mul_of_nonneg_left hx1 (le_max_right IsLogSumLePred8 0)
    linarith
  have coreArithmeticDef_2204 : Real.log a * (k * MatrixLinearNs1918) ≤ k ^ 2 * R * L2 := by
    have h1 : (k : ℝ) * MatrixLinearNs1918 ≤ k ^ 2 * R := (mul_le_mul_of_nonneg_left h_le_hyp_14276 core_arithmetic_exists_lem_758.le).trans h_le_hyp_916
    have := mul_le_mul h_log_le_hyp_324 h1 (by positivity) hL2
    linarith
  have artin_galois_eq_lem_10278 : 2 * R * SL ≤ 2 * (k ^ 2 * R * L2) := by
    have h1 : SL ≤ k ^ 2 * L2 := by
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_log_hyp_154 core_arithmetic_exists_lem_758.le) core_arithmetic_exists_lem_758.le
      have e : (k : ℝ) * (k * L2) = k ^ 2 * L2 := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * R)
    linarith
  have artin_galois_eq_lem_1364 : 0 ≤ max IsLogSumLePred8 0 * (k * R ^ 2 * L1) := mul_nonneg (le_max_right _ _) (by positivity)
  have artin_galois_eq_lem_4184 : 0 ≤ k ^ 2 * R * L2 := mul_nonneg (by positivity) hL2
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs2558
