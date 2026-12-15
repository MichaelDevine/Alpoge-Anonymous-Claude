module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs2342

theorem core_arithmetic_le_lem_4210 (d CoreArithmeticNs816 IsDiffExistsPred4 h_step_hyp_62784 : ℝ) (hd : 1 ≤ d) (h_step_hyp_5396 : 1 ≤ CoreArithmeticNs816) (h_eq_hyp_8466 : 1 ≤ IsDiffExistsPred4) (h_eq_hyp_1922 : 0 ≤ h_step_hyp_62784) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ lq h_step_hyp_60890 m h_log_hyp_48 : ℝ, 0 ≤ lq → lq ≤ Real.log 2 + CoreArithmeticNs816 * Real.log x →
      0 ≤ h_step_hyp_60890 → h_step_hyp_60890 ≤ IsDiffExistsPred4 * Real.log x → 0 ≤ m → m ≤ x * Real.log x ^ 2 + 1 → 0 ≤ h_log_hyp_48 → h_log_hyp_48 ≤ h_step_hyp_62784 →
      m * (2 * lq * (1 + 2 * lq)) * (Real.sqrt (d * m * h_step_hyp_60890 + 1) + x * Real.sqrt (2 * d * (x + 3 * lq + 1))) +
          h_log_hyp_48 * (2 * x ^ 2) * (x * Real.sqrt (2 * d * (x + 3 * lq + 1))) ≤ x ^ 5 := by
  have core_arithmetic_exists_lem_828 : 0 ≤ d := by linarith
  have h_le_hyp_2980 : 0 ≤ CoreArithmeticNs816 := by linarith
  have h_le_hyp_6282 : 0 ≤ IsDiffExistsPred4 := by linarith
  set C : ℝ := 210 * CoreArithmeticNs816 ^ 2 * (11 * d * IsDiffExistsPred4 + 22 * d * CoreArithmeticNs816) + 44 * d * CoreArithmeticNs816 * h_step_hyp_62784 with h_step_hyp_33144
  have val_fld_5594 : 0 ≤ C := by positivity
  refine ⟨max 16 (C ^ 2 + 1), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro x hx lq h_step_hyp_60890 m h_log_hyp_48 h_log_lt_hyp_62 hlq h_log_le_hyp_792 h_zmod_ne_zero_hyp_6 hm0 hm h_log_le_hyp_1176 h_le_hyp_7830
  have h_step_hyp_55622 : 16 ≤ x := le_trans (le_max_left _ _) hx
  have hxC : C ^ 2 + 1 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨y, hy0, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y ^ 2 :=
    ⟨Real.sqrt x, Real.sqrt_nonneg _, (Real.sq_sqrt (by linarith)).symm⟩
  have h_norm_le_hyp_32 : 4 ≤ y := by nlinarith
  have h_step_hyp_36306 : C ≤ y := by nlinarith
  have diff_on_diff_exists_lem_8 : Real.log (y ^ 2) ≤ 2 * y := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < y)
    push_cast
    linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (y ^ 2) := Real.log_nonneg (by nlinarith)
  have h_step_hyp_9014 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_le_hyp_9278 : 1 ≤ CoreArithmeticNs816 * y := by nlinarith
  have hq : lq ≤ 3 * CoreArithmeticNs816 * y := by nlinarith
  have IsConvexMeasureExistsPred82 : h_step_hyp_60890 ≤ 2 * IsDiffExistsPred4 * y := by nlinarith
  have h_step_hyp_32508 : m ≤ 5 * y ^ 4 := by
    have h1 : Real.log (y ^ 2) ^ 2 ≤ 4 * y ^ 2 := by nlinarith
    have h2 : y ^ 2 * Real.log (y ^ 2) ^ 2 ≤ y ^ 2 * (4 * y ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hs1 : Real.sqrt (d * m * h_step_hyp_60890 + 1) ≤ 11 * d * IsDiffExistsPred4 * y ^ 3 := by
    have hA : d * m * h_step_hyp_60890 ≤ d * (5 * y ^ 4) * (2 * IsDiffExistsPred4 * y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_step_hyp_32508 core_arithmetic_exists_lem_828) IsConvexMeasureExistsPred82 h_log_le_hyp_792 (by positivity)
    have h_le_hyp_12878 : 1 ≤ d * IsDiffExistsPred4 := one_le_mul_of_one_le_of_one_le hd h_eq_hyp_8466
    have h_step_hyp_14034 : 1 ≤ y ^ 5 := one_le_pow₀ (by linarith)
    have hP : 1 ≤ d * IsDiffExistsPred4 * y ^ 5 := one_le_mul_of_one_le_of_one_le h_le_hyp_12878 h_step_hyp_14034
    have hQ : 1 ≤ 11 * d * IsDiffExistsPred4 * y := by
      have := one_le_mul_of_one_le_of_one_le h_le_hyp_12878 (by linarith : (1 : ℝ) ≤ y)
      linarith
    have hR : 11 * (d * IsDiffExistsPred4 * y ^ 5) ≤ 11 * (d * IsDiffExistsPred4 * y ^ 5) * (11 * d * IsDiffExistsPred4 * y) :=
      le_mul_of_one_le_right (by positivity) hQ
    have hB : d * m * h_step_hyp_60890 + 1 ≤ (11 * d * IsDiffExistsPred4 * y ^ 3) ^ 2 := by linarith
    calc Real.sqrt (d * m * h_step_hyp_60890 + 1) ≤ Real.sqrt ((11 * d * IsDiffExistsPred4 * y ^ 3) ^ 2) := Real.sqrt_le_sqrt hB
      _ = 11 * d * IsDiffExistsPred4 * y ^ 3 := Real.sqrt_sq (by positivity)
  have det_eq_lem_132 : y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ 22 * d * CoreArithmeticNs816 * y ^ 3 := by
    have h_step_hyp_36740 : 1 ≤ y ^ 2 := by linarith
    have h_step_hyp_19990 : y * 1 ≤ y * y := mul_le_mul_of_nonneg_left (by linarith) hy0
    have e1 : 1 * y ^ 2 ≤ CoreArithmeticNs816 * y ^ 2 := mul_le_mul_of_nonneg_right h_step_hyp_5396 (by positivity)
    have e2 : CoreArithmeticNs816 * y ≤ CoreArithmeticNs816 * (y * y) := mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_2980
    have hI : y ^ 2 + 3 * lq + 1 ≤ 11 * CoreArithmeticNs816 * y ^ 2 := by linarith
    have h2 : 2 * d * (y ^ 2 + 3 * lq + 1) ≤ 2 * d * (11 * CoreArithmeticNs816 * y ^ 2) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    have h_le_hyp_11162 : 1 ≤ 22 * d * CoreArithmeticNs816 := by
      have := one_le_mul_of_one_le_of_one_le hd h_step_hyp_5396
      linarith
    have h3 : 22 * d * CoreArithmeticNs816 * y ^ 2 ≤ 22 * d * CoreArithmeticNs816 * y ^ 2 * (22 * d * CoreArithmeticNs816) :=
      le_mul_of_one_le_right (by positivity) h_le_hyp_11162
    have hB : 2 * d * (y ^ 2 + 3 * lq + 1) ≤ (22 * d * CoreArithmeticNs816 * y) ^ 2 := by linarith
    have hS : Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ 22 * d * CoreArithmeticNs816 * y :=
      calc Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ Real.sqrt ((22 * d * CoreArithmeticNs816 * y) ^ 2) :=
            Real.sqrt_le_sqrt hB
        _ = 22 * d * CoreArithmeticNs816 * y := Real.sqrt_sq (by positivity)
    calc y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ y ^ 2 * (22 * d * CoreArithmeticNs816 * y) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 22 * d * CoreArithmeticNs816 * y ^ 3 := by ring
  have hS1 := Real.sqrt_nonneg (d * m * h_step_hyp_60890 + 1)
  have hS2 := Real.sqrt_nonneg (2 * d * (y ^ 2 + 3 * lq + 1))
  have hB1 : 2 * lq * (1 + 2 * lq) ≤ 2 * (3 * CoreArithmeticNs816 * y) * (1 + 2 * (3 * CoreArithmeticNs816 * y)) := by
    have h := mul_le_mul hq hq h_log_lt_hyp_62 (by positivity)
    linarith
  have hT := add_le_add hs1 det_eq_lem_132
  have h1 : m * (2 * lq * (1 + 2 * lq)) ≤ 5 * y ^ 4 * (2 * (3 * CoreArithmeticNs816 * y) * (1 + 2 * (3 * CoreArithmeticNs816 * y))) :=
    mul_le_mul h_step_hyp_32508 hB1 (by positivity) (by positivity)
  have h2 := mul_le_mul h1 hT (by positivity) (by positivity)
  have h3 : h_log_hyp_48 * (2 * (y ^ 2) ^ 2) * (y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1))) ≤
      h_step_hyp_62784 * (2 * (y ^ 2) ^ 2) * (22 * d * CoreArithmeticNs816 * y ^ 3) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h_le_hyp_7830 (by positivity)) det_eq_lem_132 (by positivity) (by positivity)
  have hK : 0 ≤ 30 * CoreArithmeticNs816 * y ^ 8 * (11 * d * IsDiffExistsPred4 + 22 * d * CoreArithmeticNs816) := by positivity
  have h7 : 1 + 6 * CoreArithmeticNs816 * y ≤ 7 * CoreArithmeticNs816 * y := by linarith
  have h4 : 5 * y ^ 4 * (2 * (3 * CoreArithmeticNs816 * y) * (1 + 2 * (3 * CoreArithmeticNs816 * y))) *
      (11 * d * IsDiffExistsPred4 * y ^ 3 + 22 * d * CoreArithmeticNs816 * y ^ 3) ≤
      210 * CoreArithmeticNs816 ^ 2 * (11 * d * IsDiffExistsPred4 + 22 * d * CoreArithmeticNs816) * y ^ 9 :=
    calc _ = 30 * CoreArithmeticNs816 * y ^ 8 * (11 * d * IsDiffExistsPred4 + 22 * d * CoreArithmeticNs816) * (1 + 6 * CoreArithmeticNs816 * y) := by ring
      _ ≤ 30 * CoreArithmeticNs816 * y ^ 8 * (11 * d * IsDiffExistsPred4 + 22 * d * CoreArithmeticNs816) * (7 * CoreArithmeticNs816 * y) :=
          mul_le_mul_of_nonneg_left h7 hK
      _ = _ := by ring
  have hy2 : 1 ≤ y ^ 2 := by linarith
  have h5 : h_step_hyp_62784 * (2 * (y ^ 2) ^ 2) * (22 * d * CoreArithmeticNs816 * y ^ 3) ≤ 44 * d * CoreArithmeticNs816 * h_step_hyp_62784 * y ^ 9 :=
    calc _ = 44 * d * CoreArithmeticNs816 * h_step_hyp_62784 * y ^ 7 * 1 := by ring
      _ ≤ 44 * d * CoreArithmeticNs816 * h_step_hyp_62784 * y ^ 7 * y ^ 2 := mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ = _ := by ring
  have core_arithmetic_eq_lem_23628 : C * y ^ 9 ≤ y * y ^ 9 := mul_le_mul_of_nonneg_right h_step_hyp_36306 (by positivity)
  have h_dvd_hyp_98 : (y ^ 2) ^ 5 = y * y ^ 9 := by ring
  have h_eq_hyp_32 : 210 * CoreArithmeticNs816 ^ 2 * (11 * d * IsDiffExistsPred4 + 22 * d * CoreArithmeticNs816) * y ^ 9 + 44 * d * CoreArithmeticNs816 * h_step_hyp_62784 * y ^ 9 = C * y ^ 9 := by
    rw [h_step_hyp_33144]; ring
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs2342

end
