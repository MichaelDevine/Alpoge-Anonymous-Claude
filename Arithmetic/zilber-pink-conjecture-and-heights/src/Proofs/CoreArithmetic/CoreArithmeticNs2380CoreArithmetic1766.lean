module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs2380

set_option maxHeartbeats 800000 in
theorem core_arithmetic_prop_lem_1766 {val_fld_3224 T β MatrixLinearNs298 k ε t lo matrix_linear_eq_lem_3834 ny h_step_hyp_52440 h_norm_hyp_24 Or : ℝ} (hT : 100 ≤ val_fld_3224) (h_step_hyp_45116 : T = val_fld_3224 ^ 30)
    (hβ : 0 < β) (h_measurable_hyp_14 : β ≤ MatrixLinearNs298) (hk : 0 ≤ k)
    (hOr : Or = k * MatrixLinearNs298 * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ)))
    (hε : β / (2 * val_fld_3224) ≤ ε) (h_norm_hyp_50 : ε ≤ β) (matrix_linear_exists_lem_1318 : 0 ≤ t) (ht : t ≤ β * val_fld_3224 ^ 3) (h_le_hyp_15048 : 0 ≤ lo)
    (hlo : lo ≤ β * val_fld_3224 ^ 3) (h_le_hyp_6986 : 0 ≤ matrix_linear_eq_lem_3834) (h_le_hyp_9256 : matrix_linear_eq_lem_3834 ≤ val_fld_3224 ^ (-145 : ℤ)) (hy0 : 0 ≤ ny)
    (hy : ny ^ 2 ≤ val_fld_3224 ^ 6) (hF0 : 0 ≤ h_step_hyp_52440) (hF : h_step_hyp_52440 ^ 2 ≤ val_fld_3224) (h_step_hyp_2520 : 0 ≤ h_norm_hyp_24) (hω : h_norm_hyp_24 ^ 2 ≤ val_fld_3224 ^ 6 + 1) :
    t * matrix_linear_eq_lem_3834 + 20 * β * T ^ (-20 : ℤ) + 4 * T ^ (-9 : ℤ) * (t * h_step_hyp_52440 + ε * ny) +
      h_norm_hyp_24 * √(ε ^ 2 * ((ny + 1) * T ^ (-8 : ℤ)) + 2 * ε * (20 * β * T ^ (-20 : ℤ) + Or / (k * MatrixLinearNs298) + lo * matrix_linear_eq_lem_3834 +
        β * (ny + 1) * T ^ (-8 : ℤ) + β * Or / (k * MatrixLinearNs298 ^ 2) + t * h_step_hyp_52440 * (4 * T ^ (-9 : ℤ) + √(2 * Or / k) / MatrixLinearNs298))) ≤
      ε * val_fld_3224 ^ (-31 : ℤ) := by
  have hu : 0 < val_fld_3224 := by linarith
  have h_le_hyp_13260 : 0 < MatrixLinearNs298 := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  set v := val_fld_3224⁻¹ with core_arithmetic_eq_lem_15176
  have abs_sum_le_lem_246 : 0 < v := inv_pos.mpr hu
  have huv : val_fld_3224 * v = 1 := mul_inv_cancel₀ hu.ne'
  have hv1 : v ≤ 1 / 100 := by
    rw [core_arithmetic_eq_lem_15176, inv_le_comm₀ hu (by norm_num)]
    norm_num
    linarith
  have r : ∀ m n : ℕ, val_fld_3224 ^ m * v ^ (m + n) = v ^ n := fun m n => by
    rw [pow_add, ← mul_assoc, ← mul_pow, huv, one_pow, one_mul]
  have polynomial_rings_eq_lem_7108 : ∀ m n : ℕ, m ≤ n → v ^ n ≤ v ^ m := fun m n h =>
    pow_le_pow_of_le_one abs_sum_le_lem_246.le (by linarith) h
  have hz : ∀ n : ℕ, val_fld_3224 ^ (-(n : ℤ)) = v ^ n := fun n => by
    rw [zpow_neg, zpow_natCast, core_arithmetic_eq_lem_15176, inv_pow]
  have h_step_hyp_17190 : ∀ n : ℕ, T ^ (-(n : ℤ)) = v ^ (30 * n) := fun n => by
    rw [h_step_hyp_45116, zpow_neg, zpow_natCast, ← pow_mul, core_arithmetic_eq_lem_15176, inv_pow]
  have h_eq_hyp_7790 : T ^ (-8 : ℤ) = v ^ 240 := by
    rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, h_step_hyp_17190]
  have h_le_hyp_1528 : T ^ (-9 : ℤ) = v ^ 270 := by
    rw [show (-9 : ℤ) = -((9 : ℕ) : ℤ) by norm_num, h_step_hyp_17190]
  have h_le_hyp_12366 : T ^ (-20 : ℤ) = v ^ 600 := by
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, h_step_hyp_17190]
  have h31 : val_fld_3224 ^ (-31 : ℤ) = v ^ 31 := by
    rw [show (-31 : ℤ) = -((31 : ℕ) : ℤ) by norm_num, hz]
  have h_le_hyp_13678 : matrix_linear_eq_lem_3834 ≤ v ^ 145 := by
    rw [show (-145 : ℤ) = -((145 : ℕ) : ℤ) by norm_num, hz] at h_le_hyp_9256
    exact h_le_hyp_9256
  have val_fld_6406 : T ^ 2 = val_fld_3224 ^ 60 := by rw [h_step_hyp_45116]; ring
  have h_sum_hyp_338 : √T = val_fld_3224 ^ 15 := by
    rw [h_step_hyp_45116, show val_fld_3224 ^ 30 = (val_fld_3224 ^ 15) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [val_fld_6406, h_le_hyp_1528, h_eq_hyp_7790, h_sum_hyp_338] at hOr
  rw [h_le_hyp_12366, h_le_hyp_1528, h_eq_hyp_7790, h31]
  have h_step_hyp_2764 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq ha, Real.sqrt_sq hb] at this
  have h1 : 1 ≤ val_fld_3224 ^ 3 := one_le_pow₀ (by linarith)
  have hny : ny ≤ val_fld_3224 ^ 3 := h_step_hyp_2764 _ _ hy0 (by positivity) (by nlinarith)
  have h_ne_zero_hyp_980 : h_step_hyp_52440 ≤ val_fld_3224 := h_step_hyp_2764 _ _ hF0 hu.le (by nlinarith)
  have h_norm_lt_hyp_62 : h_norm_hyp_24 ≤ 2 * val_fld_3224 ^ 3 := h_step_hyp_2764 _ _ h_step_hyp_2520 (by positivity) (by nlinarith)
  have h_le_hyp_1696 : ny + 1 ≤ 2 * val_fld_3224 ^ 3 := by linarith
  have h_le_hyp_12778 : β ≤ 2 * ε * val_fld_3224 := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * val_fld_3224)).mp hε
    linarith
  have ht' : t ≤ 2 * ε * val_fld_3224 ^ 4 := by
    calc t ≤ β * val_fld_3224 ^ 3 := ht
      _ ≤ (2 * ε * val_fld_3224) * val_fld_3224 ^ 3 := by gcongr
      _ = 2 * ε * val_fld_3224 ^ 4 := by ring
  have hW : val_fld_3224 ^ 60 * (6 * (4 * v ^ 270) * val_fld_3224 ^ 15 + v ^ 240) = 24 * v ^ 195 + v ^ 180 := by
    have a : val_fld_3224 ^ 75 * v ^ 270 = v ^ 195 := r 75 195
    have b : val_fld_3224 ^ 60 * v ^ 240 = v ^ 180 := r 60 180
    linear_combination 24 * a + b
  have h_step_hyp_35798 : Or = k * MatrixLinearNs298 * β * (24 * v ^ 195 + v ^ 180) := by
    rw [hOr]; linear_combination (k * MatrixLinearNs298 * β) * hW
  have h_le_hyp_9018 : 24 * v ^ 195 + v ^ 180 ≤ 25 * v ^ 180 := by
    have := polynomial_rings_eq_lem_7108 180 195 (by norm_num); linarith
  have h_prod_ne_zero_hyp_6 : 0 ≤ 24 * v ^ 195 + v ^ 180 := by positivity
  have e1 : β * (24 * v ^ 195 + v ^ 180) ≤ MatrixLinearNs298 * (25 * v ^ 180) := mul_le_mul h_measurable_hyp_14 h_le_hyp_9018 h_prod_ne_zero_hyp_6 h_le_hyp_13260.le
  have WittSubspaceNs1172 : Or / (k * MatrixLinearNs298) ≤ 25 * β * v ^ 180 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, zero_mul, div_zero]; positivity
    · rw [div_le_iff₀ (mul_pos h h_le_hyp_13260), h_step_hyp_35798]
      have := mul_le_mul_of_nonneg_left h_le_hyp_9018 (mul_nonneg (mul_nonneg h.le h_le_hyp_13260.le) hβ.le)
      linarith
  have SchemesCurvesNs650 : β * Or / (k * MatrixLinearNs298 ^ 2) ≤ 25 * β * v ^ 180 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, zero_mul, div_zero]; positivity
    · rw [div_le_iff₀ (mul_pos h (pow_pos h_le_hyp_13260 2)), h_step_hyp_35798]
      have := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg h.le h_le_hyp_13260.le) hβ.le)
      linarith
  have CoreArithmeticNs626 : √(2 * Or / k) / MatrixLinearNs298 ≤ 8 * v ^ 90 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, div_zero, Real.sqrt_zero, zero_div]; positivity
    · rw [div_le_iff₀ h_le_hyp_13260]
      have h2 : 2 * Or / k ≤ (8 * v ^ 90 * MatrixLinearNs298) ^ 2 := by
        rw [div_le_iff₀ h, h_step_hyp_35798]
        have := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.le) h_le_hyp_13260.le)
        have : 0 ≤ k * MatrixLinearNs298 ^ 2 * v ^ 180 := by positivity
        linarith
      calc √(2 * Or / k) ≤ √((8 * v ^ 90 * MatrixLinearNs298) ^ 2) := Real.sqrt_le_sqrt h2
        _ = 8 * v ^ 90 * MatrixLinearNs298 := Real.sqrt_sq (by positivity)
  have matrix_linear_eq_lem_13958 : 20 * β * v ^ 600 ≤ 40 * ε * v ^ 85 := by
    calc 20 * β * v ^ 600 ≤ 20 * (2 * ε * val_fld_3224) * v ^ 600 := by gcongr
      _ = 40 * ε * (val_fld_3224 ^ 1 * v ^ (1 + 599)) := by ring
      _ = 40 * ε * v ^ 599 := by rw [r]
      _ ≤ 40 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (polynomial_rings_eq_lem_7108 85 599 (by norm_num)) (by linarith)
  have artin_galois_le_lem_2990 : Or / (k * MatrixLinearNs298) ≤ 50 * ε * v ^ 85 := by
    calc Or / (k * MatrixLinearNs298) ≤ 25 * β * v ^ 180 := WittSubspaceNs1172
      _ ≤ 25 * (2 * ε * val_fld_3224) * v ^ 180 := by gcongr
      _ = 50 * ε * (val_fld_3224 ^ 1 * v ^ (1 + 179)) := by ring
      _ = 50 * ε * v ^ 179 := by rw [r]
      _ ≤ 50 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (polynomial_rings_eq_lem_7108 85 179 (by norm_num)) (by linarith)
  have mvpoly_poly_eq_lem_1066 : lo * matrix_linear_eq_lem_3834 ≤ 2 * ε * v ^ 85 := by
    calc lo * matrix_linear_eq_lem_3834 ≤ (β * val_fld_3224 ^ 3) * v ^ 145 := mul_le_mul hlo h_le_hyp_13678 h_le_hyp_6986 (by positivity)
      _ ≤ ((2 * ε * val_fld_3224) * val_fld_3224 ^ 3) * v ^ 145 := by gcongr
      _ = 2 * ε * (val_fld_3224 ^ 4 * v ^ (4 + 141)) := by ring
      _ = 2 * ε * v ^ 141 := by rw [r]
      _ ≤ 2 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (polynomial_rings_eq_lem_7108 85 141 (by norm_num)) (by linarith)
  have core_arithmetic_exists_lem_920 : β * (ny + 1) * v ^ 240 ≤ 4 * ε * v ^ 85 := by
    calc β * (ny + 1) * v ^ 240 ≤ (2 * ε * val_fld_3224) * (2 * val_fld_3224 ^ 3) * v ^ 240 := by gcongr
      _ = 4 * ε * (val_fld_3224 ^ 4 * v ^ (4 + 236)) := by ring
      _ = 4 * ε * v ^ 236 := by rw [r]
      _ ≤ 4 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (polynomial_rings_eq_lem_7108 85 236 (by norm_num)) (by linarith)
  have complexAnalyticDef_42 : β * Or / (k * MatrixLinearNs298 ^ 2) ≤ 50 * ε * v ^ 85 := by
    calc β * Or / (k * MatrixLinearNs298 ^ 2) ≤ 25 * β * v ^ 180 := SchemesCurvesNs650
      _ ≤ 25 * (2 * ε * val_fld_3224) * v ^ 180 := by gcongr
      _ = 50 * ε * (val_fld_3224 ^ 1 * v ^ (1 + 179)) := by ring
      _ = 50 * ε * v ^ 179 := by rw [r]
      _ ≤ 50 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (polynomial_rings_eq_lem_7108 85 179 (by norm_num)) (by linarith)
  have g : 4 * v ^ 270 + √(2 * Or / k) / MatrixLinearNs298 ≤ 12 * v ^ 90 := by
    have := polynomial_rings_eq_lem_7108 90 270 (by norm_num); linarith
  have coreArithmeticDef_570 : t * h_step_hyp_52440 * (4 * v ^ 270 + √(2 * Or / k) / MatrixLinearNs298) ≤ 24 * ε * v ^ 85 := by
    calc t * h_step_hyp_52440 * (4 * v ^ 270 + √(2 * Or / k) / MatrixLinearNs298) ≤ (2 * ε * val_fld_3224 ^ 4) * val_fld_3224 * (12 * v ^ 90) := by
          gcongr
      _ = 24 * ε * (val_fld_3224 ^ 5 * v ^ (5 + 85)) := by ring
      _ = 24 * ε * v ^ 85 := by rw [r]
  have eg : ε ^ 2 * ((ny + 1) * v ^ 240) ≤ 2 * ε ^ 2 * v ^ 85 := by
    calc ε ^ 2 * ((ny + 1) * v ^ 240) ≤ ε ^ 2 * ((2 * val_fld_3224 ^ 3) * v ^ 240) := by gcongr
      _ = 2 * ε ^ 2 * (val_fld_3224 ^ 3 * v ^ (3 + 237)) := by ring
      _ = 2 * ε ^ 2 * v ^ 237 := by rw [r]
      _ ≤ 2 * ε ^ 2 * v ^ 85 := mul_le_mul_of_nonneg_left (polynomial_rings_eq_lem_7108 85 237 (by norm_num)) (by positivity)
  have hI : 20 * β * v ^ 600 + Or / (k * MatrixLinearNs298) + lo * matrix_linear_eq_lem_3834 + β * (ny + 1) * v ^ 240 + β * Or / (k * MatrixLinearNs298 ^ 2) +
      t * h_step_hyp_52440 * (4 * v ^ 270 + √(2 * Or / k) / MatrixLinearNs298) ≤ 170 * ε * v ^ 85 := by linarith
  have hI2 := mul_le_mul_of_nonneg_left hI (by linarith : (0 : ℝ) ≤ 2 * ε)
  have h_log_le_hyp_782 : v ^ 3 ≤ 1 / 1000000 := by
    calc v ^ 3 ≤ (1 / 100) ^ 3 := pow_le_pow_left₀ abs_sum_le_lem_246.le hv1 3
      _ = 1 / 1000000 := by norm_num
  have hX : ε ^ 2 * ((ny + 1) * v ^ 240) + 2 * ε * (20 * β * v ^ 600 + Or / (k * MatrixLinearNs298) + lo * matrix_linear_eq_lem_3834 +
      β * (ny + 1) * v ^ 240 + β * Or / (k * MatrixLinearNs298 ^ 2) + t * h_step_hyp_52440 * (4 * v ^ 270 + √(2 * Or / k) / MatrixLinearNs298)) ≤
      (ε * v ^ 41) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 342 * v ^ 3 ≤ 1) (by positivity : 0 ≤ ε ^ 2 * v ^ 82)
    linarith
  have hs := Real.sqrt_le_sqrt hX
  rw [Real.sqrt_sq (by positivity)] at hs
  have PolynomialRingsNs136 : h_norm_hyp_24 * √(ε ^ 2 * ((ny + 1) * v ^ 240) + 2 * ε * (20 * β * v ^ 600 + Or / (k * MatrixLinearNs298) + lo * matrix_linear_eq_lem_3834 +
      β * (ny + 1) * v ^ 240 + β * Or / (k * MatrixLinearNs298 ^ 2) + t * h_step_hyp_52440 * (4 * v ^ 270 + √(2 * Or / k) / MatrixLinearNs298))) ≤
      2 * ε * v ^ 38 := by
    calc _ ≤ (2 * val_fld_3224 ^ 3) * (ε * v ^ 41) := mul_le_mul h_norm_lt_hyp_62 hs (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * ε * (val_fld_3224 ^ 3 * v ^ (3 + 38)) := by ring
      _ = 2 * ε * v ^ 38 := by rw [r]
  have S1 : t * matrix_linear_eq_lem_3834 ≤ 2 * ε * v ^ 85 := by
    calc t * matrix_linear_eq_lem_3834 ≤ (2 * ε * val_fld_3224 ^ 4) * v ^ 145 := mul_le_mul ht' h_le_hyp_13678 h_le_hyp_6986 (by positivity)
      _ = 2 * ε * (val_fld_3224 ^ 4 * v ^ (4 + 141)) := by ring
      _ = 2 * ε * v ^ 141 := by rw [r]
      _ ≤ 2 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (polynomial_rings_eq_lem_7108 85 141 (by norm_num)) (by linarith)
  have MatrixLinearNs2454 : 4 * v ^ 270 * (t * h_step_hyp_52440 + ε * ny) ≤ 12 * ε * v ^ 85 := by
    have h5 : val_fld_3224 ^ 3 ≤ val_fld_3224 ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc 4 * v ^ 270 * (t * h_step_hyp_52440 + ε * ny) ≤ 4 * v ^ 270 * ((2 * ε * val_fld_3224 ^ 4) * val_fld_3224 + ε * val_fld_3224 ^ 5) := by
          gcongr
          exact hny.trans h5
      _ = 12 * ε * (val_fld_3224 ^ 5 * v ^ (5 + 265)) := by ring
      _ = 12 * ε * v ^ 265 := by rw [r]
      _ ≤ 12 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (polynomial_rings_eq_lem_7108 85 265 (by norm_num)) (by linarith)
  have h_sqrt_le_hyp_64 : v ^ 85 ≤ v ^ 38 := polynomial_rings_eq_lem_7108 38 85 (by norm_num)
  have h7 : v ^ 7 ≤ 1 / 100 := by
    calc v ^ 7 ≤ v ^ 1 := polynomial_rings_eq_lem_7108 1 7 (by norm_num)
      _ ≤ 1 / 100 := by simpa using hv1
  have hfin : 56 * v ^ 38 ≤ v ^ 31 := by
    have := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ v ^ 31)
    have : (0 : ℝ) ≤ v ^ 31 := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left h_sqrt_le_hyp_64 hε0.le
  have := mul_le_mul_of_nonneg_left hfin hε0.le
  linarith

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs2380
