module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720

open PlacedTensorLiouville CoreArithmeticNs3666

variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem core_arithmetic_le_lem_4844 {x₁ x₂ Φ R : X} {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) (h₁ : norm_integral_eq_of_measurable_lem x₁ ≤ s + ε)
    (h₂ : norm_integral_eq_of_measurable_lem x₂ ≤ s + ε) (hΦ : dist Φ R ≤ s + ε) (h₁' : s ^ 2 - ε ≤ tensorLiouvilleDef_126 Φ x₁) (h₂' : s ^ 2 - ε ≤ tensorLiouvilleDef_126 Φ x₂)
    (hR : tensorLiouvilleDef_126 R (x₁ ⊞₂ x₂) ≤ norm_integral_eq_of_measurable_lem (x₁ ⊞₂ x₂) * ε) : dist x₁ x₂ ^ 2 ≤ 8 * ε * (3 * s + 2 * ε + 1) := by
  have hb := convex_measure_le_lem_3684 Φ x₁ x₂
  have hl : tensorLiouvilleDef_126 (x₁ ⊞₂ x₂) Φ - tensorLiouvilleDef_126 (x₁ ⊞₂ x₂) R ≤ norm_integral_eq_of_measurable_lem (x₁ ⊞₂ x₂) * dist Φ R := convex_measure_le_lem_66 _ _ _
  rw [convex_measure_eq_lem_500 (x₁ ⊞₂ x₂) Φ, convex_measure_eq_lem_500 (x₁ ⊞₂ x₂) R] at hl
  have hn := convex_measure_eq_zero_lem_728 (x₁ ⊞₂ x₂)
  have hn₁ := convex_measure_eq_zero_lem_728 x₁
  have hn₂ := convex_measure_eq_zero_lem_728 x₂
  have key : 2 * (s ^ 2 - ε) ≤ norm_integral_eq_of_measurable_lem (x₁ ⊞₂ x₂) * (s + 2 * ε) := by nlinarith
  have hd : dist x₁ x₂ ^ 2 = 2 * (norm_integral_eq_of_measurable_lem x₁ ^ 2 + norm_integral_eq_of_measurable_lem x₂ ^ 2) - norm_integral_eq_of_measurable_lem (x₁ ⊞₂ x₂) ^ 2 := by
    rw [abs_le_lem_16, convex_measure_le_lem_3988]; ring
  have hsq : norm_integral_eq_of_measurable_lem x₁ ^ 2 + norm_integral_eq_of_measurable_lem x₂ ^ 2 ≤ 2 * (s + ε) ^ 2 := by nlinarith
  rw [hd]
  rcases le_or_gt (s ^ 2) ε with artin_galois_eq_lem_7136 | artin_galois_eq_lem_7136
  · nlinarith
  · have hpos : 0 < s + 2 * ε := by nlinarith
    have core_arithmetic_eq_lem_1694 : (2 * (s ^ 2 - ε)) ^ 2 ≤ (norm_integral_eq_of_measurable_lem (x₁ ⊞₂ x₂) * (s + 2 * ε)) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) key 2
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : (4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1)) * (s + 2 * ε) ^ 2 ≤
        (2 * (s ^ 2 - ε)) ^ 2 := by
      nlinarith [mul_nonneg hε hs, mul_nonneg (mul_nonneg hε hs) hs, mul_nonneg (mul_nonneg hε hε) hs,
        mul_nonneg hε (mul_nonneg hε hε)]
    have hq : 4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1) ≤ norm_integral_eq_of_measurable_lem (x₁ ⊞₂ x₂) ^ 2 := by
      have h3 : (4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1)) * (s + 2 * ε) ^ 2 ≤
          norm_integral_eq_of_measurable_lem (x₁ ⊞₂ x₂) ^ 2 * (s + 2 * ε) ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right h3 (by positivity)
    nlinarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720

end
