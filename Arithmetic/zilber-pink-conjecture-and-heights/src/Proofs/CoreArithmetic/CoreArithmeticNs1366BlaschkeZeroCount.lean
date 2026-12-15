module
public import Mathlib

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs1366

theorem blaschke_zero_count_mul_log_le_log_bound {d c S z Q : ℝ} (core_arithmetic_exists_lem_828 : 0 ≤ d) (hd : d ≤ c) (hc : 100 ≤ c) (h_mem_hyp_1054 : c ^ 10 ≤ S)
    (h_ne_zero_hyp_604 : 0 ≤ Real.log Q) (hQ : Real.log Q ≤ 7 * z) (h_step_hyp_3496 : z ≤ Real.sqrt S) :
    d * Real.log Q ≤ S / 2 := by
  have hc0 : 0 ≤ c := by linarith
  have hS0 : 0 ≤ S := le_trans (by positivity) h_mem_hyp_1054
  have h1 : Real.sqrt ((c ^ 5) ^ 2) ≤ Real.sqrt S :=
    Real.sqrt_le_sqrt (by rw [← pow_mul]; exact h_mem_hyp_1054)
  rw [Real.sqrt_sq (by positivity)] at h1
  have h4 : (10 : ℝ) ^ 8 ≤ c ^ 4 := by
    calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
      _ ≤ c ^ 4 := pow_le_pow_left₀ (by norm_num) hc 4
  have h_step_hyp_27294 : 14 * c ≤ c ^ 5 := by
    have : c ^ 5 = c * c ^ 4 := by ring
    rw [this]; nlinarith
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0
  have hs0 : 0 ≤ Real.sqrt S := Real.sqrt_nonneg S
  have h_step_hyp_21172 : 0 ≤ 7 * z := h_ne_zero_hyp_604.trans hQ
  calc d * Real.log Q ≤ c * (7 * z) := mul_le_mul hd hQ h_ne_zero_hyp_604 hc0
    _ ≤ c * (7 * Real.sqrt S) := by gcongr
    _ = (14 * c) * Real.sqrt S / 2 := by ring
    _ ≤ c ^ 5 * Real.sqrt S / 2 := by gcongr
    _ ≤ Real.sqrt S * Real.sqrt S / 2 := by gcongr
    _ = S / 2 := by rw [hsq]

theorem polynomial_rings_le_lem {S G CoreArithmeticNs428 z lam Y Q N d c : ℝ} (hN : 1 ≤ N) (hS : 100 ≤ S) (hG : 1 ≤ G) (hL2 : 2 ≤ CoreArithmeticNs428)
    (h_finrank_le_hyp_28 : Real.log S ≤ CoreArithmeticNs428) (h_eq_hyp_4060 : Real.log G ≤ CoreArithmeticNs428) (h_step_hyp_25244 : Real.log Y ≤ CoreArithmeticNs428) (hY : 1 ≤ Y) (matrix_linear_eq_lem_13028 : 1 ≤ z)
    (h_step_hyp_3496 : z ≤ Real.sqrt S) (hQ : 1 ≤ Q) (hQz : Real.log Q ≤ 7 * z) (val_fld_4140 : S ^ 40 ≤ lam) (core_arithmetic_exists_lem_828 : 0 ≤ d)
    (hd : d ≤ c) (hc1 : 1 ≤ c) (prop_fld_2202 : c ≤ CoreArithmeticNs428) :
    N * ((S ^ 30 + 4 * c * lam * (40 * Real.sqrt (2 * d * Real.log Q + 2) *
        (1 + Real.log (Real.sqrt (2 * d * Real.log Q + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * Y ^ 2)) + S ^ 30) +
      S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * CoreArithmeticNs428 ^ 5 := by
  set σ := Real.sqrt (2 * d * Real.log Q + 2) with hσ
  have h_le_hyp_7830 : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have h_log_le_hyp_822 : 0 ≤ d * Real.log Q := mul_nonneg core_arithmetic_exists_lem_828 h_le_hyp_7830
  have hσ2 : σ ^ 2 = 2 * d * Real.log Q + 2 := Real.sq_sqrt (by nlinarith)
  have hσ1 : 1 ≤ σ := by
    rw [hσ, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h_le_hyp_11494 : 0 < σ := by linarith
  have hc0 : 0 < c := by linarith
  have hS0 : 0 < S := by linarith
  have h_step_hyp_21172 : 0 < z := by linarith
  have h_step_hyp_3190 : d * Real.log Q ≤ c * (7 * z) := mul_le_mul hd hQz h_le_hyp_7830 hc0.le
  have h_step_hyp_25610 : σ ^ 2 ≤ 16 * c * z := by
    rw [hσ2]
    have : 2 ≤ 2 * c * z := by nlinarith
    nlinarith
  have h_step_hyp_13012 : Real.log z ≤ CoreArithmeticNs428 / 2 := by
    have h1 : Real.log z ≤ Real.log (Real.sqrt S) := Real.log_le_log h_step_hyp_21172 h_step_hyp_3496
    rw [Real.log_sqrt hS0.le] at h1
    linarith
  have h_log_hyp_482 : Real.log c ≤ CoreArithmeticNs428 := (Real.log_le_sub_one_of_pos hc0).trans (by linarith)
  have h_log_le_hyp_740 : Real.log σ ≤ 2 * CoreArithmeticNs428 := by
    have h1 : Real.log σ = Real.log (σ ^ 2) / 2 := by rw [Real.log_pow]; push_cast; ring
    have h2 : Real.log (σ ^ 2) ≤ Real.log (16 * c * z) := Real.log_le_log (by positivity) h_step_hyp_25610
    have h3 : Real.log (16 * c * z) = Real.log 16 + Real.log c + Real.log z := by
      rw [Real.log_mul (by positivity) h_step_hyp_21172.ne', Real.log_mul (by norm_num) hc0.ne']
    have h4 : Real.log 16 < 3 := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
      rw [this]; linarith [Real.log_two_lt_d9]
    rw [h1]; linarith
  have h_log_le_hyp_220 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have h_log_le_hyp_1070 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hA : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul h_le_hyp_11494.ne' (by positivity), Real.log_pow]; push_cast; ring
  set A := 1 + Real.log (σ * G ^ 2) with h_step_hyp_60346
  have h_ne_zero_hyp_1368 : 0 ≤ A := by rw [h_step_hyp_60346, hA]; linarith
  have val_fld_918 : A ≤ 5 * CoreArithmeticNs428 := by rw [h_step_hyp_60346, hA]; linarith
  set ρ := 40 * σ * A + 4 with hρ
  have h_lt_hyp_894 : 0 ≤ ρ := by positivity
  have h_step_hyp_33240 : 2 ≤ σ * CoreArithmeticNs428 := by
    have := mul_le_mul hσ1 hL2 (by norm_num) h_le_hyp_11494.le
    linarith
  have h_le_hyp_1860 : ρ ≤ 202 * σ * CoreArithmeticNs428 := by
    have : σ * A ≤ σ * (5 * CoreArithmeticNs428) := mul_le_mul_of_nonneg_left val_fld_918 h_le_hyp_11494.le
    rw [hρ]; linarith
  have h_le_hyp_5268 : ρ ^ 2 ≤ 652864 * c * z * CoreArithmeticNs428 ^ 2 := by
    have h1 : ρ ^ 2 ≤ (202 * σ * CoreArithmeticNs428) ^ 2 := pow_le_pow_left₀ h_lt_hyp_894 h_le_hyp_1860 2
    have h2 : (202 * σ * CoreArithmeticNs428) ^ 2 = 40804 * σ ^ 2 * CoreArithmeticNs428 ^ 2 := by ring
    have h3 : 40804 * σ ^ 2 * CoreArithmeticNs428 ^ 2 ≤ 40804 * (16 * c * z) * CoreArithmeticNs428 ^ 2 := by
      have := sq_nonneg CoreArithmeticNs428
      gcongr
    linarith
  have h_mem_hyp_2592 : Real.log (2 * Y ^ 2) ≤ 3 * CoreArithmeticNs428 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    push_cast; linarith
  have h_log_le_hyp_770 : 0 ≤ Real.log (2 * Y ^ 2) := Real.log_nonneg (by nlinarith)
  have h_le_hyp_11608 : 0 ≤ lam := le_trans (by positivity) val_fld_4140
  have hcc : c * c ≤ CoreArithmeticNs428 ^ 2 := by nlinarith
  have hT : 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2) ≤ 7834368 * (lam * z * CoreArithmeticNs428 ^ 5) := by
    have h1 : lam * ρ ^ 2 ≤ lam * (652864 * c * z * CoreArithmeticNs428 ^ 2) := mul_le_mul_of_nonneg_left h_le_hyp_5268 h_le_hyp_11608
    have h2 : lam * ρ ^ 2 * Real.log (2 * Y ^ 2) ≤ lam * (652864 * c * z * CoreArithmeticNs428 ^ 2) * (3 * CoreArithmeticNs428) :=
      mul_le_mul h1 h_mem_hyp_2592 h_log_le_hyp_770 (by positivity)
    have h3 : 4 * c * (lam * (652864 * c * z * CoreArithmeticNs428 ^ 2) * (3 * CoreArithmeticNs428)) =
        7834368 * (c * c) * (lam * z * CoreArithmeticNs428 ^ 3) := by ring
    have h4 : 7834368 * (c * c) * (lam * z * CoreArithmeticNs428 ^ 3) ≤ 7834368 * CoreArithmeticNs428 ^ 2 * (lam * z * CoreArithmeticNs428 ^ 3) := by
      have : 0 ≤ lam * z * CoreArithmeticNs428 ^ 3 := by positivity
      gcongr
    have h5 : 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2) = 4 * c * (lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) := by ring
    have core_arithmetic_eq_lem_23628 : 4 * c * (lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) ≤
        4 * c * (lam * (652864 * c * z * CoreArithmeticNs428 ^ 2) * (3 * CoreArithmeticNs428)) := by gcongr
    have h7 : 7834368 * CoreArithmeticNs428 ^ 2 * (lam * z * CoreArithmeticNs428 ^ 3) = 7834368 * (lam * z * CoreArithmeticNs428 ^ 5) := by ring
    linarith
  have val_fld_4070 : 0 ≤ N := by linarith
  have h_le_hyp_14602 : S ^ 30 ≤ lam := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) val_fld_4140
  have val_fld_2330 : 32 ≤ CoreArithmeticNs428 ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 5
    norm_num at this; linarith
  have h_mem_hyp_3538 : 32 ≤ z * CoreArithmeticNs428 ^ 5 := by
    have := mul_le_mul matrix_linear_eq_lem_13028 val_fld_2330 (by norm_num) h_step_hyp_21172.le
    linarith
  have h_dvd_hyp_98 : 8 * lam ≤ lam * z * CoreArithmeticNs428 ^ 5 := by
    have h1 := mul_le_mul_of_nonneg_left h_mem_hyp_3538 h_le_hyp_11608
    have h2 : lam * (z * CoreArithmeticNs428 ^ 5) = lam * z * CoreArithmeticNs428 ^ 5 := by ring
    linarith
  have h_step_hyp_44056 := mul_le_mul_of_nonneg_left hT val_fld_4070
  have h_le_hyp_12420 := mul_le_mul_of_nonneg_left h_le_hyp_14602 val_fld_4070
  have h_le_hyp_6158 := mul_le_mul_of_nonneg_left h_dvd_hyp_98 val_fld_4070
  have val_fld_3972 : S ^ 30 ≤ N * S ^ 30 := le_mul_of_one_le_left (by positivity) hN
  have hE : N * ((S ^ 30 + 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) + S ^ 30) + S ^ 30 + 2 * S ^ 30 =
      2 * (N * S ^ 30) + N * (4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) + 3 * S ^ 30 := by ring
  have hR : 10 ^ 7 * N * lam * z * CoreArithmeticNs428 ^ 5 = 10000000 * (N * (lam * z * CoreArithmeticNs428 ^ 5)) := by ring
  have h_le_hyp_668 : N * (7834368 * (lam * z * CoreArithmeticNs428 ^ 5)) = 7834368 * (N * (lam * z * CoreArithmeticNs428 ^ 5)) := by ring
  have h_le_hyp_13582 : N * (8 * lam) = 8 * (N * lam) := by ring
  rw [hE, hR]
  rw [h_le_hyp_668] at h_step_hyp_44056
  rw [h_le_hyp_13582] at h_le_hyp_6158
  have hX : 0 ≤ N * (lam * z * CoreArithmeticNs428 ^ 5) := by positivity
  linarith

end AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs1366
