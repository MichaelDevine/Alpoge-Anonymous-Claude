module

public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs492

theorem core_arithmetic_prop_lem_3014 {N h D Θ K n complexAnalyticDef_42 sqrtNormIntegralDef ε η S A b T q : ℝ} (hN1 : 1 ≤ N) (hh : 0 < h) (h_prod_le_hyp_10 : D ≤ h * Θ)
    (h_le_hyp_10286 : 1 ≤ Θ) (hK0 : 0 ≤ K) (hK : 2 * K ≤ Θ) (core_arithmetic_le_lem_1142 : 0 ≤ n) (h_le_hyp_1174 : n ≤ Θ) (hS0 : 0 ≤ S)
    (hE : 100 ≤ complexAnalyticDef_42 * sqrtNormIntegralDef) (h_log_le_hyp_640 : complexAnalyticDef_42 * sqrtNormIntegralDef ≤ Θ) (hε0 : 0 ≤ ε) (prop_fld_734 : ε ≤ 1 / 2) (h_lt_hyp_1032 : 0 ≤ η) (h_le_hyp_6070 : η ≤ 1 / 10000)
    (hQ : N * h * (S * (A + b)) ≤ N * h * ((K * n) * (5 * n))) (h_dvd_hyp_224 : N * Θ ^ 4 ≤ q ^ 51)
    (hT : 10 ^ 11 * q ^ 51 ≤ T ^ 2) :
    (N * D + h) - N * (h * S * (complexAnalyticDef_42 * sqrtNormIntegralDef - A - b)) +
        (K + K) * N * h * (20 * (ε + η) * n * (complexAnalyticDef_42 * sqrtNormIntegralDef) ^ 2 + 10 / (complexAnalyticDef_42 * sqrtNormIntegralDef)) ≤ h * T ^ 2 / 10 ^ 9 := by
  have val_fld_4070 : 0 ≤ N := by linarith
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  have h_step_hyp_4904 : 0 ≤ complexAnalyticDef_42 * sqrtNormIntegralDef := by linarith
  have h_eq_hyp_7904 : 0 ≤ N * h := mul_nonneg val_fld_4070 hh.le
  have core_arithmetic_prop_lem_2620 : 20 * (ε + η) * n * (complexAnalyticDef_42 * sqrtNormIntegralDef) ^ 2 + 10 / (complexAnalyticDef_42 * sqrtNormIntegralDef) ≤ 41 * Θ ^ 3 := by
    have h_le_hyp_6690 : n * (complexAnalyticDef_42 * sqrtNormIntegralDef) ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul h_le_hyp_1174 (pow_le_pow_left₀ h_step_hyp_4904 h_log_le_hyp_640 2) (sq_nonneg _) h_le_hyp_6660
    have h_le_hyp_10680 : (ε + η) * (n * (complexAnalyticDef_42 * sqrtNormIntegralDef) ^ 2) ≤ n * (complexAnalyticDef_42 * sqrtNormIntegralDef) ^ 2 :=
      mul_le_of_le_one_left (mul_nonneg core_arithmetic_le_lem_1142 (sq_nonneg _)) (by linarith)
    have h_step_hyp_48100 : 10 / (complexAnalyticDef_42 * sqrtNormIntegralDef) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h3 : Θ ≤ Θ ^ 3 := by simpa using pow_le_pow_right₀ h_le_hyp_10286 (show 1 ≤ 3 by norm_num)
    linarith
  have h_eq_zero_hyp_18 : 0 ≤ 20 * (ε + η) * n * (complexAnalyticDef_42 * sqrtNormIntegralDef) ^ 2 + 10 / (complexAnalyticDef_42 * sqrtNormIntegralDef) :=
    add_nonneg (mul_nonneg (mul_nonneg (by linarith) core_arithmetic_le_lem_1142) (sq_nonneg _)) (div_nonneg (by norm_num) h_step_hyp_4904)
  have hm : (K + K) * N * h * (20 * (ε + η) * n * (complexAnalyticDef_42 * sqrtNormIntegralDef) ^ 2 + 10 / (complexAnalyticDef_42 * sqrtNormIntegralDef)) ≤ (Θ * N * h) * (41 * Θ ^ 3) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) val_fld_4070) hh.le) core_arithmetic_prop_lem_2620 h_eq_zero_hyp_18
      (mul_nonneg (mul_nonneg h_le_hyp_6660 val_fld_4070) hh.le)
  have f1 : N * D ≤ N * h * Θ := by have := mul_le_mul_of_nonneg_left h_prod_le_hyp_10 val_fld_4070; linarith
  have h_le_hyp_10320 : K * n * n ≤ Θ * Θ * Θ :=
    mul_le_mul (mul_le_mul (by linarith) h_le_hyp_1174 core_arithmetic_le_lem_1142 h_le_hyp_6660) h_le_hyp_1174 core_arithmetic_le_lem_1142 (mul_nonneg h_le_hyp_6660 h_le_hyp_6660)
  have linear_recurrence_iff_lem_14 : N * h * (K * n * n) ≤ N * h * (Θ * Θ * Θ) := mul_le_mul_of_nonneg_left h_le_hyp_10320 h_eq_hyp_7904
  have linear_recurrence_eq_lem_360 : N * h * Θ ≤ N * h * Θ ^ 4 :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ h_le_hyp_10286 (show 1 ≤ 4 by norm_num)) h_eq_hyp_7904
  have h_le_hyp_4736 : N * h * Θ ^ 3 ≤ N * h * Θ ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)) h_eq_hyp_7904
  have core_arithmetic_eq_lem_2278 : h ≤ N * h * Θ ^ 4 := by
    have : (1 : ℝ) ≤ N * Θ ^ 4 := one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ h_le_hyp_10286)
    have := mul_le_mul_of_nonneg_left this hh.le
    linarith
  have core_arithmetic_eq_lem_20046 : h * (N * Θ ^ 4) ≤ h * q ^ 51 := mul_le_mul_of_nonneg_left h_dvd_hyp_224 hh.le
  have complex_analytic_eq_lem_314 : h * (10 ^ 11 * q ^ 51) ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left hT hh.le
  have h_step_hyp_35508 : 0 ≤ h * q ^ 51 := le_trans (mul_nonneg hh.le (mul_nonneg val_fld_4070 (pow_nonneg h_le_hyp_6660 _))) core_arithmetic_eq_lem_20046
  have hSE : 0 ≤ N * h * S * (complexAnalyticDef_42 * sqrtNormIntegralDef) := mul_nonneg (mul_nonneg h_eq_hyp_7904 hS0) h_step_hyp_4904
  linarith

theorem core_arithmetic_le_lem_136 {N h D K n complexAnalyticDef_42 sqrtNormIntegralDef ε η S A b T MatrixLinearNs1324 : ℝ} (hN1 : 1 ≤ N) (hh : 0 < h) (hK1 : 1 ≤ K) (hn1 : 1 ≤ n)
    (hε0 : 0 ≤ ε) (hE : 100 ≤ complexAnalyticDef_42 * sqrtNormIntegralDef) (h_step_hyp_42288 : η * (complexAnalyticDef_42 * sqrtNormIntegralDef) ^ 2 ≤ 1)
    (hQ : N * h * (S * (A + b)) ≤ N * h * ((K * n) * (5 * n))) (h_mem_hyp_1354 : T ^ 6 * MatrixLinearNs1324 ≤ h) :
    (N * D + h) - N * (h * S * (complexAnalyticDef_42 * sqrtNormIntegralDef - A - b)) +
        (K + K) * N * h * (20 * (ε + η) * n * (complexAnalyticDef_42 * sqrtNormIntegralDef) ^ 2 + 10 / (complexAnalyticDef_42 * sqrtNormIntegralDef)) + T ^ 6 * MatrixLinearNs1324 ≤
      N * (D - h * S * complexAnalyticDef_42 * sqrtNormIntegralDef) + 1000 * h * K * N * (n ^ 2 + ε * n * (complexAnalyticDef_42 * sqrtNormIntegralDef) ^ 2) := by
  have val_fld_4070 : 0 ≤ N := by linarith
  have core_arithmetic_le_lem_1142 : 0 ≤ n := by linarith
  have h_le_hyp_3408 : 0 ≤ K * N * h := mul_nonneg (mul_nonneg (by linarith) val_fld_4070) hh.le
  have core_arithmetic_prop_lem_2620 : 20 * (ε + η) * n * (complexAnalyticDef_42 * sqrtNormIntegralDef) ^ 2 + 10 / (complexAnalyticDef_42 * sqrtNormIntegralDef) ≤ 20 * ε * n * (complexAnalyticDef_42 * sqrtNormIntegralDef) ^ 2 + 20 * n + 1 / 10 := by
    have h1 : η * (complexAnalyticDef_42 * sqrtNormIntegralDef) ^ 2 * n ≤ n := mul_le_of_le_one_left core_arithmetic_le_lem_1142 h_step_hyp_42288
    have h_step_hyp_48100 : 10 / (complexAnalyticDef_42 * sqrtNormIntegralDef) ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hm : (K + K) * N * h * (20 * (ε + η) * n * (complexAnalyticDef_42 * sqrtNormIntegralDef) ^ 2 + 10 / (complexAnalyticDef_42 * sqrtNormIntegralDef)) ≤
      (K + K) * N * h * (20 * ε * n * (complexAnalyticDef_42 * sqrtNormIntegralDef) ^ 2 + 20 * n + 1 / 10) :=
    mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 (mul_nonneg (mul_nonneg (by linarith) val_fld_4070) hh.le)
  have coreArithmeticDef_2204 : 0 ≤ K * N * h * (ε * n * (complexAnalyticDef_42 * sqrtNormIntegralDef) ^ 2) := mul_nonneg h_le_hyp_3408 (mul_nonneg (mul_nonneg hε0 core_arithmetic_le_lem_1142) (sq_nonneg _))
  have hn2 : n ≤ n ^ 2 := le_self_pow₀ hn1 (by norm_num)
  have h_step_hyp_20410 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have artin_galois_eq_lem_10278 : K * N * h * n ≤ K * N * h * n ^ 2 := mul_le_mul_of_nonneg_left hn2 h_le_hyp_3408
  have artin_galois_eq_lem_1364 : K * N * h ≤ K * N * h * n ^ 2 := le_mul_of_one_le_right h_le_hyp_3408 h_step_hyp_20410
  have artin_galois_eq_lem_4184 : h ≤ K * N * h * n ^ 2 := by
    have : (1 : ℝ) ≤ K * N * n ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK1 hN1) h_step_hyp_20410
    have := mul_le_mul_of_nonneg_left this hh.le
    linarith
  have h_le_hyp_10320 : N * h * ((K * n) * (5 * n)) = 5 * (K * N * h * n ^ 2) := by ring
  linarith

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs492
