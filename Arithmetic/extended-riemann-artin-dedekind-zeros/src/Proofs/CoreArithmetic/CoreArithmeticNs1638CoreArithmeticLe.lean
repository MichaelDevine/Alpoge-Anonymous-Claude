module

public import Proofs.CoreArithmetic.AnalyticZeroFreeLogAbsLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogSum12

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1388.CoreArithmeticNs1638

open AnalyticZeroFree

theorem core_arithmetic_le_lem_3076 {v p T : ℝ} (abs_sum_le_lem_246 : 0 < v) (core_arithmetic_eq_lem_15176 : v ≤ 1 / 10) (h_val_lt_hyp_40 : T * v ^ 2 = 1) (hp0 : 0 ≤ p)
    (hp : p ≤ 101 / 50 * v ^ 20) : coreArithmeticDef_620 p (4 * T) ≤ 4 * v ^ 9 := by
  have h_ne_zero_hyp_1388 : 0 < v ^ 20 := pow_pos abs_sum_le_lem_246 20
  have hv1 : v ≤ 1 := by linarith
  have h_le_hyp_11598 : v ^ 20 ≤ v ^ 18 := pow_le_pow_of_le_one abs_sum_le_lem_246.le hv1 (by norm_num)
  have h_step_hyp_41014 : v ^ 18 ≤ 1 / 100 := by
    have h2 : v ^ 18 ≤ v ^ 2 := pow_le_pow_of_le_one abs_sum_le_lem_246.le hv1 (by norm_num)
    nlinarith
  set p₀ : ℝ := 101 / 50 * v ^ 20 with hp₀
  have h_lt_hyp_396 : 0 < p₀ := by positivity
  have h_le_hyp_14018 : p₀ ≤ 2⁻¹ := by rw [hp₀]; norm_num; nlinarith
  have hmono : Real.binEntropy p ≤ Real.binEntropy p₀ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp.trans h_le_hyp_14018⟩ ⟨h_lt_hyp_396.le, h_le_hyp_14018⟩ hp
  have hb2 : (1 - p₀) * Real.log (1 - p₀)⁻¹ ≤ p₀ := AnalyticZeroFree.log_le_lem_690 (by linarith)
  have h_step_hyp_27254 : Real.binEntropy p₀ = p₀ * Real.log p₀⁻¹ + (1 - p₀) * Real.log (1 - p₀)⁻¹ := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def, Real.log_inv]
    ring
  have h_step_hyp_10502 : Real.log v⁻¹ ≤ v⁻¹ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 abs_sum_le_lem_246); linarith
  have diff_on_diff_exists_lem_8 : Real.log p₀⁻¹ ≤ 20 * v⁻¹ := by
    have h1 : p₀⁻¹ ≤ (v ^ 20)⁻¹ := inv_anti₀ h_ne_zero_hyp_1388 (by rw [hp₀]; linarith)
    calc Real.log p₀⁻¹ ≤ Real.log (v ^ 20)⁻¹ := Real.log_le_log (inv_pos.2 h_lt_hyp_396) h1
      _ = 20 * Real.log v⁻¹ := by rw [← inv_pow, Real.log_pow]; norm_num
      _ ≤ 20 * v⁻¹ := by linarith
  have h_eq_hyp_9068 : v ^ 20 * v⁻¹ = v ^ 19 := by
    rw [show v ^ 20 = v ^ 19 * v by ring, mul_assoc, mul_inv_cancel₀ abs_sum_le_lem_246.ne', mul_one]
  have h_eq_hyp_1574 : v ^ 19 ≤ v ^ 18 / 10 := by
    rw [show v ^ 19 = v ^ 18 * v by ring]; have := pow_pos abs_sum_le_lem_246 18; nlinarith
  have h_abs_hyp_36 : p₀ * Real.log p₀⁻¹ ≤ 101 / 50 * 20 * (v ^ 18 / 10) := by
    calc p₀ * Real.log p₀⁻¹ ≤ p₀ * (20 * v⁻¹) := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 h_lt_hyp_396.le
      _ = 101 / 50 * 20 * (v ^ 20 * v⁻¹) := by rw [hp₀]; ring
      _ ≤ 101 / 50 * 20 * (v ^ 18 / 10) := by rw [h_eq_hyp_9068]; linarith
  have val_fld_2864 : 0 < T := by
    by_contra h
    push_neg at h
    nlinarith [pow_pos abs_sum_le_lem_246 2]
  have h_step_hyp_43026 : v ^ 20 * T = v ^ 18 := by
    rw [show v ^ 20 = v ^ 18 * v ^ 2 by ring, mul_assoc, mul_comm (v ^ 2) T, h_val_lt_hyp_40, mul_one]
  have hpT : p * (4 * T) ≤ 101 / 50 * 4 * v ^ 18 := by
    calc p * (4 * T) ≤ p₀ * (4 * T) := mul_le_mul_of_nonneg_right hp (by linarith)
      _ = 101 / 50 * 4 * (v ^ 20 * T) := by rw [hp₀]; ring
      _ = 101 / 50 * 4 * v ^ 18 := by rw [h_step_hyp_43026]
  have hsum : Real.binEntropy p + p * (4 * T) ≤ (4 * v ^ 9) ^ 2 := by
    rw [show (4 * v ^ 9) ^ 2 = 16 * v ^ 18 by ring]
    have h_le_hyp_10356 : p₀ ≤ 101 / 50 * v ^ 18 := by rw [hp₀]; linarith
    linarith
  unfold coreArithmeticDef_620
  calc √(Real.binEntropy p + p * (4 * T)) ≤ √((4 * v ^ 9) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 4 * v ^ 9 := Real.sqrt_sq (by positivity)

theorem core_arithmetic_le_lem_3550 {T τ₀ τ e' o H : ℝ} (hT : 100 ≤ T) (h_le_hyp_10232 : 0 ≤ τ₀) (h_step_hyp_15398 : τ₀ ≤ (T ^ 10)⁻¹) (h_le_hyp_8702 : 0 ≤ τ)
    (hτ : τ ≤ (T ^ 12)⁻¹) (he'0 : 0 ≤ e') (matrix_linear_eq_zero_lem_1192 : e' ≤ ((4 * T) ^ 5)⁻¹) (ho : o ≤ (T ^ 5)⁻¹) (h_ne_zero_hyp_280 : 0 ≤ H)
    (hH : 2 * H ≤ T) :
    2 * ((50 * e' + (20 * e' + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * τ) (4 * T))) +
      √(2 * o + 2 * (50 * e' + (20 * e' + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * τ) (4 * T))) * √H)) ≤ (4 * T)⁻¹ := by
  set v : ℝ := (√T)⁻¹ with h_step_hyp_52626
  have h_sum_hyp_338 : 10 ≤ √T := by
    rw [show (10 : ℝ) = √(10 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have abs_sum_le_lem_246 : 0 < v := inv_pos.2 (by linarith)
  have core_arithmetic_eq_lem_15176 : v ≤ 1 / 10 := by rw [h_step_hyp_52626, one_div]; exact inv_anti₀ (by norm_num) h_sum_hyp_338
  have matrix_linear_eq_lem_4296 : v ^ 2 = T⁻¹ := by rw [h_step_hyp_52626, inv_pow, Real.sq_sqrt (by linarith)]
  have h_val_lt_hyp_40 : T * v ^ 2 = 1 := by rw [matrix_linear_eq_lem_4296]; exact mul_inv_cancel₀ (by linarith)
  have hTi : ∀ k : ℕ, (T ^ k)⁻¹ = v ^ (2 * k) := fun k => by rw [pow_mul, matrix_linear_eq_lem_4296, inv_pow]
  have h_le_hyp_15062 : τ₀ ≤ v ^ 20 := h_step_hyp_15398.trans_eq (hTi 10)
  have h_step_hyp_32584 : τ ≤ v ^ 24 := hτ.trans_eq (hTi 12)
  have h_mem_hyp_1504 : o ≤ v ^ 10 := ho.trans_eq (hTi 5)
  have h_le_hyp_13664 : e' ≤ v ^ 10 / 1000 := by
    have h5 : ((4 * T) ^ 5)⁻¹ = (T ^ 5)⁻¹ / 1024 := by rw [mul_pow, mul_inv]; ring
    have h_le_hyp_6368 : 0 ≤ v ^ 10 := by positivity
    rw [h5, hTi 5] at matrix_linear_eq_zero_lem_1192
    linarith
  have h4 : v ^ 4 ≤ 1 / 10000 := by
    have := pow_le_pow_left₀ abs_sum_le_lem_246.le core_arithmetic_eq_lem_15176 4; norm_num at this ⊢; linarith
  have hp : 2 * τ₀ + 2 * τ ≤ 101 / 50 * v ^ 20 := by
    have h_le_hyp_12202 : v ^ 24 = v ^ 20 * v ^ 4 := by ring
    have : v ^ 24 ≤ v ^ 20 / 10000 := by rw [h_le_hyp_12202]; have := pow_pos abs_sum_le_lem_246 20; nlinarith
    linarith
  have hf := core_arithmetic_le_lem_3076 abs_sum_le_lem_246 core_arithmetic_eq_lem_15176 h_val_lt_hyp_40 (by positivity) hp
  have core_arithmetic_eq_zero_lem_46 : 0 ≤ coreArithmeticDef_620 (2 * τ₀ + 2 * τ) (4 * T) := Real.sqrt_nonneg _
  set E := 50 * e' + (20 * e' + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * τ) (4 * T)) with hE
  have h_eq_hyp_7148 : v ^ 10 ≤ v ^ 9 := pow_le_pow_of_le_one abs_sum_le_lem_246.le (by linarith) (by norm_num)
  have h_le_hyp_8260 : E ≤ 81 * v ^ 9 := by rw [hE]; linarith
  have h_exp_le_hyp_142 : √H ≤ 3 / 4 * v⁻¹ := by
    have h1 : H ≤ (3 / 4 * v⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow, matrix_linear_eq_lem_4296, inv_inv]; norm_num; linarith
    calc √H ≤ √((3 / 4 * v⁻¹) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 3 / 4 * v⁻¹ := Real.sqrt_sq (by positivity)
  have h_le_hyp_2444 : v ^ 9 * v⁻¹ = v ^ 8 := by
    rw [show v ^ 9 = v ^ 8 * v by ring, mul_assoc, mul_inv_cancel₀ abs_sum_le_lem_246.ne', mul_one]
  have h_log_le_hyp_294 : E * √H ≤ 243 / 4 * v ^ 8 := by
    calc E * √H ≤ 81 * v ^ 9 * (3 / 4 * v⁻¹) := mul_le_mul h_le_hyp_8260 h_exp_le_hyp_142 (Real.sqrt_nonneg _) (by positivity)
      _ = 243 / 4 * (v ^ 9 * v⁻¹) := by ring
      _ = 243 / 4 * v ^ 8 := by rw [h_le_hyp_2444]
  have h_le_hyp_558 : v ^ 2 ≤ 1 / 100 := by nlinarith
  have h_le_hyp_11286 : o ≤ v ^ 8 / 100 := by
    have : v ^ 10 = v ^ 8 * v ^ 2 := by ring
    have := pow_pos abs_sum_le_lem_246 8
    nlinarith
  have hX : 2 * o + 2 * E * √H ≤ (221 / 20 * v ^ 4) ^ 2 := by
    rw [show (221 / 20 * v ^ 4) ^ 2 = 48841 / 400 * v ^ 8 by ring]
    nlinarith
  have h_le_hyp_5052 : √(2 * o + 2 * E * √H) ≤ 221 / 20 * v ^ 4 :=
    (Real.sqrt_le_sqrt hX).trans_eq (Real.sqrt_sq (by positivity))
  have val_fld_1524 : (4 * T)⁻¹ = v ^ 2 / 4 := by rw [mul_inv, ← matrix_linear_eq_lem_4296]; ring
  rw [val_fld_1524]
  have h42 : v ^ 4 ≤ v ^ 2 / 100 := by
    have : v ^ 4 = v ^ 2 * v ^ 2 := by ring
    have := pow_pos abs_sum_le_lem_246 2
    nlinarith
  have h_step_hyp_38266 : v ^ 9 ≤ v ^ 2 / 10 ^ 6 := by
    have h7 : v ^ 7 ≤ (1 / 10) ^ 7 := pow_le_pow_left₀ abs_sum_le_lem_246.le core_arithmetic_eq_lem_15176 7
    have h_le_hyp_15158 : v ^ 9 = v ^ 2 * v ^ 7 := by ring
    have := pow_pos abs_sum_le_lem_246 2
    rw [h_le_hyp_15158]; norm_num at h7 ⊢; nlinarith
  linarith

theorem core_arithmetic_le_lem_1708 {T τ₀ τ e' o H : ℝ} (c₁ : ℕ) (hT : 100 ≤ T) (h_le_hyp_10232 : 0 ≤ τ₀)
    (h_step_hyp_15398 : τ₀ ≤ (T ^ (8 * c₁ + 10))⁻¹) (h_le_hyp_8702 : 0 ≤ τ) (hτ : τ ≤ (T ^ (8 * c₁ + 10))⁻¹) (he'0 : 0 ≤ e')
    (matrix_linear_eq_zero_lem_1192 : e' ≤ ((4 * T) ^ (2 * c₁ + 2 + 1))⁻¹) (ho : o ≤ (T ^ (2 * c₁ + 2))⁻¹) (h_ne_zero_hyp_280 : 0 ≤ H)
    (hH : 2 * H ≤ T) :
    2 * ((50 * e' + (20 * e' + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * τ) (4 * T))) +
      √(2 * o + 2 * (50 * e' + (20 * e' + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * τ) (4 * T))) * √H)) ≤ (T ^ c₁)⁻¹ := by
  set v : ℝ := (√T)⁻¹ with h_step_hyp_52626
  have h_sum_hyp_338 : 10 ≤ √T := by
    rw [show (10 : ℝ) = √(10 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have abs_sum_le_lem_246 : 0 < v := inv_pos.2 (by linarith)
  have core_arithmetic_eq_lem_15176 : v ≤ 1 / 10 := by rw [h_step_hyp_52626, one_div]; exact inv_anti₀ (by norm_num) h_sum_hyp_338
  have hv1 : v ≤ 1 := by linarith
  have matrix_linear_eq_lem_4296 : v ^ 2 = T⁻¹ := by rw [h_step_hyp_52626, inv_pow, Real.sq_sqrt (by linarith)]
  have hTi : ∀ k : ℕ, (T ^ k)⁻¹ = v ^ (2 * k) := fun k => by rw [pow_mul, matrix_linear_eq_lem_4296, inv_pow]
  set A : ℝ := v ^ (2 * c₁) with hA
  have h_ne_zero_hyp_1368 : 0 < A := by positivity
  have hA1 : A ≤ 1 := pow_le_one₀ abs_sum_le_lem_246.le hv1
  have hj : (T ^ (8 * c₁ + 10))⁻¹ = A ^ 8 * v ^ 20 := by rw [hTi, hA]; ring
  have h_mem_hyp_1504 : o ≤ A ^ 2 * v ^ 4 := ho.trans_eq (by rw [hTi, hA]; ring)
  have h_le_hyp_13664 : e' ≤ A ^ 2 * v ^ 6 := by
    have h1 : ((4 * T) ^ (2 * c₁ + 2 + 1))⁻¹ ≤ (T ^ (2 * c₁ + 2 + 1))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) _)
    exact matrix_linear_eq_zero_lem_1192.trans (h1.trans_eq (by rw [hTi, hA]; ring))
  set p := 2 * τ₀ + 2 * τ with h_step_hyp_13888
  have hp0 : 0 ≤ p := by positivity
  have hp : p ≤ 4 * (A ^ 8 * v ^ 20) := by rw [h_step_hyp_13888]; linarith [h_step_hyp_15398.trans_eq hj, hτ.trans_eq hj]
  have h_le_hyp_7926 : v ^ 8 ≤ 1 / 10 ^ 8 := by
    have := pow_le_pow_left₀ abs_sum_le_lem_246.le core_arithmetic_eq_lem_15176 8; norm_num at this ⊢; linarith
  have h_le_hyp_6368 : v ^ 10 ≤ 1 / 10 ^ 10 := by
    have := pow_le_pow_left₀ abs_sum_le_lem_246.le core_arithmetic_eq_lem_15176 10; norm_num at this ⊢; linarith
  have val_fld_5760 : A ^ 4 ≤ 1 := pow_le_one₀ h_ne_zero_hyp_1368.le hA1
  have h_step_hyp_51472 : A ^ 8 ≤ A ^ 4 := pow_le_pow_of_le_one h_ne_zero_hyp_1368.le hA1 (by norm_num)
  have hX2 : A ^ 8 * v ^ 20 ≤ A ^ 4 * v ^ 10 / 10 ^ 10 := by
    calc A ^ 8 * v ^ 20 = (A ^ 4 * v ^ 10) * (A ^ 4 * v ^ 10) := by ring
      _ ≤ (A ^ 4 * v ^ 10) * (1 * (1 / 10 ^ 10)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul val_fld_5760 h_le_hyp_6368 (by positivity) (by norm_num)) (by positivity)
      _ = A ^ 4 * v ^ 10 / 10 ^ 10 := by ring
  have hX1 : A ^ 8 * v ^ 18 ≤ A ^ 4 * v ^ 10 / 10 ^ 8 := by
    calc A ^ 8 * v ^ 18 = (A ^ 4 * v ^ 10) * (A ^ 4 * v ^ 8) := by ring
      _ ≤ (A ^ 4 * v ^ 10) * (1 * (1 / 10 ^ 8)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul val_fld_5760 h_le_hyp_7926 (by positivity) (by norm_num)) (by positivity)
      _ = A ^ 4 * v ^ 10 / 10 ^ 8 := by ring
  have hAv : 0 ≤ A ^ 4 * v ^ 10 := by positivity
  have hp1 : p < 1 := by
    have : A ^ 4 * v ^ 10 ≤ 1 / 10 ^ 10 := by
      calc A ^ 4 * v ^ 10 ≤ 1 * (1 / 10 ^ 10) := mul_le_mul val_fld_5760 h_le_hyp_6368 (by positivity) (by norm_num)
        _ = _ := one_mul _
    norm_num at this hX2 ⊢
    linarith
  have mvpoly_poly_submodule_exists_lem_6 : √p ≤ 2 * (A ^ 4 * v ^ 10) := by
    calc √p ≤ √((2 * (A ^ 4 * v ^ 10)) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [show (2 * (A ^ 4 * v ^ 10)) ^ 2 = 4 * (A ^ 8 * v ^ 20) by ring]; exact hp)
      _ = 2 * (A ^ 4 * v ^ 10) := Real.sqrt_sq (by positivity)
  have h_step_hyp_27254 : Real.binEntropy p ≤ 2 * √p + p := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    have h1 := AnalyticZeroFree.log_abs_le_lem_40 hp0
    have h2 := AnalyticZeroFree.log_le_lem_690 hp1
    rw [Real.log_inv] at h1 h2
    linarith
  have h_step_hyp_43026 : v ^ 20 * T = v ^ 18 := by
    have hT' : T = (v ^ 2)⁻¹ := by rw [matrix_linear_eq_lem_4296, inv_inv]
    rw [hT', show v ^ 20 = v ^ 18 * v ^ 2 by ring, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hpT : p * (4 * T) ≤ 16 * (A ^ 8 * v ^ 18) := by
    calc p * (4 * T) ≤ 4 * (A ^ 8 * v ^ 20) * (4 * T) := mul_le_mul_of_nonneg_right hp (by linarith)
      _ = 16 * (A ^ 8 * (v ^ 20 * T)) := by ring
      _ = 16 * (A ^ 8 * v ^ 18) := by rw [h_step_hyp_43026]
  have h_step_hyp_30140 : coreArithmeticDef_620 p (4 * T) ≤ 3 * (A ^ 2 * v ^ 5) := by
    unfold coreArithmeticDef_620
    have hs : Real.binEntropy p + p * (4 * T) ≤ (3 * (A ^ 2 * v ^ 5)) ^ 2 := by
      rw [show (3 * (A ^ 2 * v ^ 5)) ^ 2 = 9 * (A ^ 4 * v ^ 10) by ring]
      linarith
    calc √(Real.binEntropy p + p * (4 * T)) ≤ √((3 * (A ^ 2 * v ^ 5)) ^ 2) := Real.sqrt_le_sqrt hs
      _ = 3 * (A ^ 2 * v ^ 5) := Real.sqrt_sq (by positivity)
  have core_arithmetic_eq_zero_lem_46 : 0 ≤ coreArithmeticDef_620 p (4 * T) := Real.sqrt_nonneg _
  set E := 50 * e' + (20 * e' + 20 * coreArithmeticDef_620 p (4 * T)) with hE
  have h_step_hyp_5170 : A ^ 2 * v ^ 6 ≤ A ^ 2 * v ^ 5 / 10 := by
    calc A ^ 2 * v ^ 6 = (A ^ 2 * v ^ 5) * v := by ring
      _ ≤ (A ^ 2 * v ^ 5) * (1 / 10) := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_15176 (by positivity)
      _ = _ := by ring
  have h_le_hyp_8260 : E ≤ 67 * (A ^ 2 * v ^ 5) := by rw [hE]; linarith
  have h_exp_le_hyp_142 : √H ≤ v⁻¹ := by
    have h1 : H ≤ (v⁻¹) ^ 2 := by rw [inv_pow, matrix_linear_eq_lem_4296, inv_inv]; linarith
    calc √H ≤ √((v⁻¹) ^ 2) := Real.sqrt_le_sqrt h1
      _ = v⁻¹ := Real.sqrt_sq (by positivity)
  have h_log_le_hyp_294 : E * √H ≤ 67 * (A ^ 2 * v ^ 4) := by
    calc E * √H ≤ 67 * (A ^ 2 * v ^ 5) * v⁻¹ := mul_le_mul h_le_hyp_8260 h_exp_le_hyp_142 (Real.sqrt_nonneg _) (by positivity)
      _ = 67 * (A ^ 2 * (v ^ 5 * v⁻¹)) := by ring
      _ = 67 * (A ^ 2 * v ^ 4) := by
          rw [show v ^ 5 = v ^ 4 * v by ring, mul_assoc, mul_inv_cancel₀ abs_sum_le_lem_246.ne', mul_one]
  have hX : 2 * o + 2 * E * √H ≤ (12 * (A * v ^ 2)) ^ 2 := by
    rw [show (12 * (A * v ^ 2)) ^ 2 = 144 * (A ^ 2 * v ^ 4) by ring]
    have : 0 ≤ A ^ 2 * v ^ 4 := by positivity
    linarith
  have h_le_hyp_5052 : √(2 * o + 2 * E * √H) ≤ 12 * (A * v ^ 2) :=
    (Real.sqrt_le_sqrt hX).trans_eq (Real.sqrt_sq (by positivity))
  have h_mem_hyp_1064 : (T ^ c₁)⁻¹ = A := by rw [hTi, hA]
  rw [h_mem_hyp_1064]
  have hA2 : A ^ 2 ≤ A := pow_le_of_le_one h_ne_zero_hyp_1368.le hA1 (by norm_num)
  have h_le_hyp_7820 : v ^ 5 ≤ 1 / 10 ^ 5 := by
    have := pow_le_pow_left₀ abs_sum_le_lem_246.le core_arithmetic_eq_lem_15176 5; norm_num at this ⊢; linarith
  have h_le_hyp_558 : v ^ 2 ≤ 1 / 100 := by
    have := pow_le_pow_left₀ abs_sum_le_lem_246.le core_arithmetic_eq_lem_15176 2; norm_num at this ⊢; linarith
  have hb1 : A ^ 2 * v ^ 5 ≤ A * (1 / 10 ^ 5) := mul_le_mul hA2 h_le_hyp_7820 (by positivity) h_ne_zero_hyp_1368.le
  have hb2 : A * v ^ 2 ≤ A * (1 / 100) := mul_le_mul_of_nonneg_left h_le_hyp_558 h_ne_zero_hyp_1368.le
  norm_num at hb1 hb2
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1388.CoreArithmeticNs1638
