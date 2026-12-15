module

public import Proofs.ArtinGalois.SchemesCurvesNs564Index

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs150.ArtinGaloisNs2872

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 400000 in
theorem log_sqrt_le_lem_36 (a e C d : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e) (hC : 0 ≤ C) (hd : 0 ≤ d) :
    ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      (x * Real.log x ^ 2 + 1) ^ 2 * Real.sqrt (2 * C * x ^ 2 * Real.log x) * d * (3 + 3 * e * Real.log x) *
          (Real.sqrt 2 * x ^ (-(a + 30) / 2)) ≤ x ^ (-8 : ℝ) / 8 ∧
      (x * Real.log x ^ 2 + 1) * Real.sqrt (2 * C * x ^ 2 * Real.log x) * d * x ^ (-120 : ℝ) ≤ x ^ (-8 : ℝ) / 8 ∧
      x ^ (-80 : ℝ) ≤ x ^ (-8 : ℝ) / 8 := by
  set K₁ : ℝ := 50 * (4 * C + 1) * d * (3 + 6 * e) with hK₁
  set K₂ : ℝ := 5 * (4 * C + 1) * d with hK₂
  refine ⟨max 8 (max (8 * K₁) (8 * K₂)), le_trans (by norm_num) (le_max_left _ _), fun x hx => ?_⟩
  have h_le_hyp_6580 : 8 ≤ x := le_trans (le_max_left _ _) hx
  have h_le_hyp_7864 : 8 * K₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have h_le_hyp_4658 : 8 * K₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h_step_hyp_18298 : x ≠ 0 := hx0.ne'
  have h_le_hyp_7756 : 0 ≤ K₁ := by rw [hK₁]; have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 50 * (4 * C + 1)) hd) (by linarith : (0 : ℝ) ≤ 3 + 6 * e); linarith
  have h_le_hyp_9976 : 0 ≤ K₂ := by rw [hK₂]; exact mul_nonneg (by linarith) hd
  set s := Real.sqrt x with hs
  have det_eq_lem_132 : s ^ 2 = x := Real.sq_sqrt hx0.le
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hx1
  have hsx : s ≤ x := by
    have := mul_le_mul_of_nonneg_left hs1 (by linarith : (0 : ℝ) ≤ s)
    rw [← det_eq_lem_132, sq]; linarith
  have hs0 : 0 ≤ s := by linarith
  set MatrixLinearNs1324 := Real.log x with h_step_hyp_54720
  have h_le_hyp_4022 : 0 ≤ MatrixLinearNs1324 := Real.log_nonneg hx1
  have hL : MatrixLinearNs1324 ≤ 2 * s := by
    have h1 : Real.log s = MatrixLinearNs1324 / 2 := by rw [hs, Real.log_sqrt hx0.le]
    have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < s)
    linarith
  have hp : ∀ n : ℕ, x ^ (-(n : ℝ)) = (x ^ n)⁻¹ := fun n => by rw [Real.rpow_neg hx0.le, Real.rpow_natCast]
  have h_dvd_hyp_98 : x ^ (-8 : ℝ) = (x ^ 8)⁻¹ := by rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, hp]
  have h120 : x ^ (-120 : ℝ) = (x ^ 120)⁻¹ := by rw [show (-120 : ℝ) = -((120 : ℕ) : ℝ) by norm_num, hp]
  have h80 : x ^ (-80 : ℝ) = (x ^ 80)⁻¹ := by rw [show (-80 : ℝ) = -((80 : ℕ) : ℝ) by norm_num, hp]
  have h_step_hyp_56490 : x ^ (-(a + 30) / 2) ≤ (x ^ 15)⁻¹ := by
    rw [← hp 15]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hrp : 0 ≤ x ^ (-(a + 30) / 2) := Real.rpow_nonneg hx0.le _
  have h_ne_zero_hyp_1368 : 0 ≤ x * MatrixLinearNs1324 ^ 2 + 1 := by have := mul_nonneg hx0.le (sq_nonneg MatrixLinearNs1324); linarith
  have hA : x * MatrixLinearNs1324 ^ 2 + 1 ≤ 5 * x ^ 2 := by
    have h1 : MatrixLinearNs1324 ^ 2 ≤ 4 * x := by
      have := pow_le_pow_left₀ h_le_hyp_4022 hL 2
      rw [mul_pow, det_eq_lem_132] at this; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hx0.le
    have h3 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
    linarith
  have hB0 : 0 ≤ x * ((4 * C + 1) * s) := mul_nonneg hx0.le (mul_nonneg (by linarith) hs0)
  have hB : Real.sqrt (2 * C * x ^ 2 * MatrixLinearNs1324) ≤ x * ((4 * C + 1) * s) := by
    rw [show 2 * C * x ^ 2 * MatrixLinearNs1324 = x ^ 2 * (2 * C * MatrixLinearNs1324) by ring, Real.sqrt_mul (sq_nonneg x),
      Real.sqrt_sq hx0.le]
    refine mul_le_mul_of_nonneg_left ?_ hx0.le
    have hz : 2 * C * MatrixLinearNs1324 ≤ ((4 * C + 1) * s) ^ 2 := by
      have h1 : 2 * C * MatrixLinearNs1324 ≤ 4 * C * s := by
        have := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ 2 * C); linarith
      have hy : 1 ≤ (4 * C + 1) * s := one_le_mul_of_one_le_of_one_le (by linarith) hs1
      have h2 : (4 * C + 1) * s ≤ ((4 * C + 1) * s) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ (4 * C + 1) * s)
        rw [sq]; linarith
      have h3 : 0 ≤ C * s := mul_nonneg hC hs0
      linarith
    calc Real.sqrt (2 * C * MatrixLinearNs1324) ≤ Real.sqrt (((4 * C + 1) * s) ^ 2) := Real.sqrt_le_sqrt hz
      _ = (4 * C + 1) * s := Real.sqrt_sq (mul_nonneg (by linarith) hs0)
  have h_step_hyp_4904 : 0 ≤ 3 + 3 * e * MatrixLinearNs1324 := by have := mul_nonneg he h_le_hyp_4022; linarith
  have hE : 3 + 3 * e * MatrixLinearNs1324 ≤ (3 + 6 * e) * s := by linarith [mul_le_mul_of_nonneg_left hL he]
  have hq : Real.sqrt 2 ≤ 2 :=
    (Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)).trans (le_of_eq (Real.sqrt_sq (by norm_num)))
  have h_le_hyp_7788 : 0 ≤ Real.sqrt (2 * C * x ^ 2 * MatrixLinearNs1324) := Real.sqrt_nonneg _
  have hx2 : 0 ≤ (5 * x ^ 2) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have s1 : (x * MatrixLinearNs1324 ^ 2 + 1) ^ 2 ≤ (5 * x ^ 2) ^ 2 := pow_le_pow_left₀ h_ne_zero_hyp_1368 hA 2
    have s2 := mul_le_mul s1 hB h_le_hyp_7788 (by positivity)
    have witt_subspace_eq_lem_2272 := mul_le_mul_of_nonneg_right s2 hd
    have witt_subspace_eq_lem_3180 := mul_le_mul witt_subspace_eq_lem_2272 hE h_step_hyp_4904 (mul_nonneg (mul_nonneg (by positivity) hB0) hd)
    have witt_subspace_le_lem_560 := mul_le_mul hq h_step_hyp_56490 hrp (by norm_num)
    have core_arithmetic_eq_lem_5898 := mul_le_mul witt_subspace_eq_lem_3180 witt_subspace_le_lem_560 (mul_nonneg (Real.sqrt_nonneg 2) hrp)
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hB0) hd) (mul_nonneg (by linarith) hs0))
    have e0 : (5 * x ^ 2) ^ 2 * (x * ((4 * C + 1) * s)) * d * ((3 + 6 * e) * s) * (2 * (x ^ 15)⁻¹) =
        K₁ * x ^ 5 * s ^ 2 * (x ^ 15)⁻¹ := by rw [hK₁]; ring
    refine core_arithmetic_eq_lem_5898.trans (le_of_eq_of_le e0 ?_)
    rw [det_eq_lem_132, h_dvd_hyp_98]
    have e1 : K₁ * x ^ 5 * x * (x ^ 15)⁻¹ = K₁ * (x ^ 9)⁻¹ := by field_simp
    have e2 : (x ^ 8)⁻¹ / 8 = x * (x ^ 9)⁻¹ / 8 := by field_simp
    rw [e1, e2]
    have t0 : 0 ≤ (x ^ 9)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_right h_le_hyp_7864 t0
    linarith
  · have s2 := mul_le_mul hA hB h_le_hyp_7788 hx2
    have witt_subspace_eq_lem_2272 := mul_le_mul_of_nonneg_right s2 hd
    rw [h120, h_dvd_hyp_98]
    have t0 : 0 ≤ (x ^ 120)⁻¹ := by positivity
    have witt_subspace_eq_lem_3180 := mul_le_mul_of_nonneg_right witt_subspace_eq_lem_2272 t0
    refine witt_subspace_eq_lem_3180.trans ?_
    have e1 : 5 * x ^ 2 * (x * ((4 * C + 1) * s)) * d * (x ^ 120)⁻¹ = K₂ * x ^ 3 * s * (x ^ 120)⁻¹ := by
      rw [hK₂]; ring
    have e2 : (x ^ 8)⁻¹ / 8 = x ^ 112 * (x ^ 120)⁻¹ / 8 := by field_simp
    rw [e1, e2]
    have linear_recurrence_eq_lem_486 : K₂ * x ^ 3 * s * (x ^ 120)⁻¹ ≤ K₂ * x ^ 3 * x * (x ^ 120)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsx (mul_nonneg h_le_hyp_9976 (pow_nonneg hx0.le 3))) t0
    have linear_recurrence_eq_lem_500 : K₂ * (x ^ 4 * (x ^ 120)⁻¹) ≤ x / 8 * (x ^ 4 * (x ^ 120)⁻¹) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have linear_recurrence_eq_lem_320 : x ^ 5 ≤ x ^ 112 := pow_le_pow_right₀ hx1 (by norm_num)
    have linear_recurrence_eq_lem_844 := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_320 t0
    have linear_recurrence_eq_lem_372 : K₂ * x ^ 3 * x * (x ^ 120)⁻¹ = K₂ * (x ^ 4 * (x ^ 120)⁻¹) := by ring
    have core_arithmetic_le_of_matrix_zmod_lem : x / 8 * (x ^ 4 * (x ^ 120)⁻¹) = x ^ 5 * (x ^ 120)⁻¹ / 8 := by ring
    linarith
  · rw [h80, h_dvd_hyp_98]
    have matrix_linear_eq_lem_9940 : (x ^ 8)⁻¹ / 8 = x ^ 72 * (x ^ 80)⁻¹ / 8 := by field_simp
    have k : 8 ≤ x ^ 72 := le_trans h_le_hyp_6580 (by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ 72 by norm_num))
    have t0 : 0 ≤ (x ^ 80)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_right k t0
    rw [matrix_linear_eq_lem_9940]
    linarith

end ArtinDedekindLSeries.ArtinGaloisNs150.ArtinGaloisNs2872

end
