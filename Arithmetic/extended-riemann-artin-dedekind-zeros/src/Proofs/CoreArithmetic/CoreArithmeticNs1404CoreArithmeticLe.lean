module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs1404

theorem core_arithmetic_le_lem_1926 {N r r' H ε e κ : ℝ} {K : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (hr' : 1 ≤ r')
    (hH : 0 ≤ H) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1) (he : 0 < e) (h_le_hyp_11620 : e ≤ (ε / (40 * N * r * r')) ^ 4)
    (hκ : 0 ≤ κ)
    (hK1 : 152 * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1)
    (hK2 : 152 * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) ≤ K) :
    e + 2 * κ ≤ 1 ∧
    2 * N * r * r' + ε / 2 + 2 * κ * N * (8 * N * r * r' / e) ≤ 8 * N * r * r' / e * e ∧
    2 * N * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) + 2 * κ * N * (8 * N * r * r' / e) ≤
      ε / 2 ∧
    8 * N * r * r' / e * (N * H) + N * (H + r * r) + N * (r * r) < K * (ε / 2) := by
  have val_fld_4070 : 0 ≤ N := by linarith
  have hr0 : 0 ≤ r := by linarith
  have h_ne_zero_hyp_844 : 0 ≤ r' := by linarith
  have log_le_fld_16 : N ≤ N * r := le_mul_of_one_le_right val_fld_4070 hr
  have h_le_hyp_1466 : N * r ≤ N * r * r' := le_mul_of_one_le_right (by linarith) hr'
  have h_le_hyp_4628 : r ≤ N * r := le_mul_of_one_le_left hr0 hN
  have hM1 : 1 ≤ N * r * r' := by linarith
  have hG : N * r * r' ≤ N * (H + 1) * r * r' := by
    rw [show N * (H + 1) * r * r' = N * r * r' * (H + 1) by ring]
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  have h_abs_hyp_8 : N * (H + 1) ≤ N * (H + 1) * r * r' := by
    rw [show N * (H + 1) * r * r' = N * (H + 1) * (r * r') by ring]
    exact le_mul_of_one_le_right (mul_nonneg val_fld_4070 (by linarith)) (one_le_mul_of_one_le_of_one_le hr hr')
  have hden : (0 : ℝ) < 40 * N * r * r' := by linarith
  have matrix_linear_exists_lem_1318 : 0 < ε / (40 * N * r * r') := div_pos hε hden
  have h_eq_hyp_2690 : ε / (40 * N * r * r') ≤ ε / 40 :=
    div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  have core_arithmetic_eq_lem_1284 : ε / (40 * N * r * r') ≤ 1 := by linarith
  have matrix_linear_prop_lem_1010 : (ε / (40 * N * r * r')) ^ 4 ≤ ε / (40 * N * r * r') :=
    pow_le_of_le_one matrix_linear_exists_lem_1318.le core_arithmetic_eq_lem_1284 (by norm_num)
  have h_le_hyp_7824 : 40 * e ≤ ε := by linarith
  have he1 : e ≤ 1 / 40 := by linarith
  obtain ⟨X, h_step_hyp_53260⟩ : ∃ X, X = N * (H + 1) * r * r' / e := ⟨_, rfl⟩
  rw [← h_step_hyp_53260] at hK1 hK2
  have hXe : X * e = N * (H + 1) * r * r' := by
    rw [h_step_hyp_53260]
    exact div_mul_cancel₀ _ he.ne'
  have hGX : N * (H + 1) * r * r' ≤ X := by
    rw [h_step_hyp_53260, le_div_iff₀ he]
    nlinarith
  have hX1 : 1 ≤ X := by linarith
  have h_step_hyp_61424 : 0 < X := by linarith
  have hX2 : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_le_hyp_8760 : X ^ 3 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_le_hyp_5974 : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_le_hyp_170 : X ^ 1 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_eq_hyp_6528 : X ^ 1 ≤ X ^ 2 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_eq_hyp_2772 : 1 ≤ X ^ 4 := one_le_pow₀ hX1
  have h_le_hyp_6882 : 1 ≤ X ^ 3 := one_le_pow₀ hX1
  have hXC : X ^ 4 ≤ X ^ (152 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hX1 (show (4 : ℝ) ≤ 152 by norm_num)
    rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  obtain ⟨q, h_step_hyp_4582⟩ : ∃ q, q = κ ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← h_step_hyp_4582] at hK1
  have polynomial_rings_eq_lem_1442 : 0 ≤ q := h_step_hyp_4582 ▸ Real.rpow_nonneg hκ _
  have h_step_hyp_9630 : κ = q ^ 4 := by
    rw [h_step_hyp_4582, ← Real.rpow_natCast, ← Real.rpow_mul hκ]
    norm_num
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h_step_hyp_29984 : 152 * X ^ 4 * q ≤ 1 := by
    have h1 : q ≤ (K + 1) * q := le_mul_of_one_le_left polynomial_rings_eq_lem_1442 (by linarith)
    have h2 : 152 * X ^ 4 ≤ 152 * X ^ (152 : ℝ) := by linarith
    calc 152 * X ^ 4 * q ≤ 152 * X ^ (152 : ℝ) * ((K + 1) * q) :=
          mul_le_mul h2 h1 polynomial_rings_eq_lem_1442 (by linarith)
      _ ≤ 1 := hK1
  have polynomial_rings_eq_lem_774 : q ≤ 1 / 152 := by nlinarith [mul_le_mul_of_nonneg_right h_eq_hyp_2772 polynomial_rings_eq_lem_1442]
  have h_log_hyp_244 : κ ≤ q := by
    rw [h_step_hyp_9630]
    exact pow_le_of_le_one polynomial_rings_eq_lem_1442 (by linarith) (by norm_num)
  have hKX : 152 * X ^ 4 ≤ K := by linarith
  have ha0 : 0 ≤ 8 * N * r * r' / e := div_nonneg (by linarith) he.le
  have hae : 8 * N * r * r' / e * e = 8 * N * r * r' := div_mul_cancel₀ _ he.ne'
  have h_lt_hyp_2120 : 8 * N * r * r' / e ≤ 8 * X := by
    rw [h_step_hyp_53260, div_le_iff₀ he,
      show 8 * (N * (H + 1) * r * r' / e) * e = 8 * (N * (H + 1) * r * r') by
        rw [mul_assoc, div_mul_cancel₀ _ he.ne']]
    linarith
  have hNX : N ≤ X := by linarith
  have h_le_hyp_11116 : N * H ≤ X := by linarith
  have val_fld_5182 : N * r * r' ≤ X := by linarith
  have hrX : r ≤ X := by linarith
  have h_le_hyp_1832 : N * r ≤ X := by linarith
  have h_le_hyp_8060 : 40 ≤ ε * X := by
    have h := mul_le_mul_of_nonneg_right h_le_hyp_7824 h_step_hyp_61424.le
    linarith
  have h_le_hyp_12422 : κ * N * (8 * N * r * r' / e) ≤ q * X * (8 * X) :=
    mul_le_mul (mul_le_mul h_log_hyp_244 hNX val_fld_4070 polynomial_rings_eq_lem_1442) h_lt_hyp_2120 ha0 (mul_nonneg polynomial_rings_eq_lem_1442 h_step_hyp_61424.le)
  have h_eq_hyp_4866 := mul_le_mul_of_nonneg_right hX2 polynomial_rings_eq_lem_1442
  have h_eq_hyp_8598 := mul_le_mul_of_nonneg_right h_le_hyp_8760 polynomial_rings_eq_lem_1442
  have hsq : √r' ≤ r' := by
    have h := Real.sqrt_le_sqrt (show r' ≤ r' ^ 2 by nlinarith)
    rwa [Real.sqrt_sq h_ne_zero_hyp_844] at h
  have h_le_hyp_7788 : 0 ≤ √r' := Real.sqrt_nonneg _
  obtain ⟨t, h_step_hyp_45322⟩ : ∃ t, t = ε / (40 * N * r * r') := ⟨_, rfl⟩
  rw [← h_step_hyp_45322] at matrix_linear_exists_lem_1318 matrix_linear_prop_lem_1010 h_le_hyp_11620
  have h_le_hyp_4090 : N * r * r' * t * 40 = ε := by
    rw [h_step_hyp_45322, show N * r * r' * (ε / (40 * N * r * r')) * 40 =
      ε / (40 * N * r * r') * (40 * N * r * r') by ring]
    exact div_mul_cancel₀ ε hden.ne'
  have h4 : e + 2 * κ ≤ (t + 2 * q) ^ 4 := by
    have matrix_linear_eq_lem_5150 : (t + 2 * q) ^ 4 =
        t ^ 4 + 16 * q ^ 4 + (8 * (t ^ 3 * q) + 24 * (t ^ 2 * q ^ 2) + 32 * (t * q ^ 3)) := by ring
    have h3 := mul_nonneg (pow_nonneg matrix_linear_exists_lem_1318.le 3) polynomial_rings_eq_lem_1442
    have h2 := mul_nonneg (pow_nonneg matrix_linear_exists_lem_1318.le 2) (pow_nonneg polynomial_rings_eq_lem_1442 2)
    have h1 := mul_nonneg matrix_linear_exists_lem_1318.le (pow_nonneg polynomial_rings_eq_lem_1442 3)
    have h0 := pow_nonneg polynomial_rings_eq_lem_1442 4
    rw [matrix_linear_eq_lem_5150, h_step_hyp_9630]
    linarith
  have hw : (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ t + 2 * q := by
    have h_step_hyp_27294 : (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
    calc (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ ((t + 2 * q) ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by linarith) h4 (by norm_num)
      _ = t + 2 * q := by
          rw [h_step_hyp_27294]
          exact Real.pow_rpow_inv_natCast (by linarith) (by norm_num)
  have hA1 : N * r * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ N * r * √r' * (t + 2 * q) :=
    mul_le_mul_of_nonneg_left hw (mul_nonneg (mul_nonneg val_fld_4070 hr0) h_le_hyp_7788)
  have hA2 : N * r * √r' ≤ N * r * r' := mul_le_mul_of_nonneg_left hsq (mul_nonneg val_fld_4070 hr0)
  have val_fld_2980 : N * r * √r' * t ≤ N * r * r' * t := mul_le_mul_of_nonneg_right hA2 matrix_linear_exists_lem_1318.le
  have val_fld_5760 : N * r * √r' * q ≤ X * q := mul_le_mul_of_nonneg_right (hA2.trans val_fld_5182) polynomial_rings_eq_lem_1442
  have val_fld_918 : N * κ ≤ X * q := mul_le_mul hNX h_log_hyp_244 hκ h_step_hyp_61424.le
  have h_le_hyp_15290 : (22 * X * q + 16 * X ^ 2 * q) * X ≤ 38 * (X ^ 4 * q) := by linarith
  have h_step_hyp_17852 : 22 * X * q + 16 * X ^ 2 * q ≤ ε / 4 := by
    have h : (22 * X * q + 16 * X ^ 2 * q) * X ≤ ε / 4 * X := by linarith
    exact le_of_mul_le_mul_right h h_step_hyp_61424
  have hB1 : 8 * N * r * r' / e * (N * H) ≤ 8 * X * X :=
    mul_le_mul h_lt_hyp_2120 h_le_hyp_11116 (mul_nonneg val_fld_4070 hH) (by linarith)
  have val_fld_2436 : N * (r * r) ≤ X * X := by
    rw [show N * (r * r) = N * r * r by ring]
    exact mul_le_mul h_le_hyp_1832 hrX hr0 h_step_hyp_61424.le
  have val_fld_5392 := mul_le_mul_of_nonneg_left h_le_hyp_8060 (pow_nonneg h_step_hyp_61424.le 3)
  have val_fld_3474 := mul_le_mul_of_nonneg_right hKX hε.le
  refine ⟨by linarith, ?_, by linarith, by linarith⟩
  rw [hae]
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs1404

