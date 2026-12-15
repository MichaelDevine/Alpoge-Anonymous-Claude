module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_le_lem_3704 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (a b s p : w.A.M.F) {δ ε : ℝ}
    (hd : dist (a ⊞₂ p) (b ⊞₂ p) ≤ δ) (he : dist (a ⊞₂ s) (a ⊞₂ b) ≤ ε)
    (h1 : tensorLiouvilleDef_126 (a ⊞₂ p) (a ⊞₂ s) = norm_integral_eq_of_measurable_lem a ^ 2 + tensorLiouvilleDef_126 p s) (h2 : tensorLiouvilleDef_126 (a ⊞₂ p) a = norm_integral_eq_of_measurable_lem a ^ 2)
    (h3 : tensorLiouvilleDef_126 (b ⊞₂ p) b = norm_integral_eq_of_measurable_lem b ^ 2) (hab : norm_integral_eq_of_measurable_lem b = norm_integral_eq_of_measurable_lem a) :
    norm_integral_eq_of_measurable_lem a ^ 2 - norm_integral_eq_of_measurable_lem a * δ - norm_integral_eq_of_measurable_lem (a ⊞₂ p) * ε ≤ tensorLiouvilleDef_126 p s := by
  have core_arithmetic_le_lem_4728 := convex_measure_le_lem_3684 (a ⊞₂ p) a b
  have core_arithmetic_le_lem_2850 := abs_le_lem_896 b (a ⊞₂ p) (b ⊞₂ p)
  have core_arithmetic_le_lem_3670 := abs_le_lem_896 (a ⊞₂ p) (a ⊞₂ s) (a ⊞₂ b)
  rw [convex_measure_eq_lem_500 b (a ⊞₂ p), convex_measure_eq_lem_500 b (b ⊞₂ p), h3, hab] at core_arithmetic_le_lem_2850
  have polynomial_rings_eq_lem_496 := convex_measure_eq_zero_lem_728 a
  have hδ : norm_integral_eq_of_measurable_lem a * dist (a ⊞₂ p) (b ⊞₂ p) ≤ norm_integral_eq_of_measurable_lem a * δ := mul_le_mul_of_nonneg_left hd polynomial_rings_eq_lem_496
  have hε : norm_integral_eq_of_measurable_lem (a ⊞₂ p) * dist (a ⊞₂ s) (a ⊞₂ b) ≤ norm_integral_eq_of_measurable_lem (a ⊞₂ p) * ε :=
    mul_le_mul_of_nonneg_left he (convex_measure_eq_zero_lem_728 _)
  have a2 := abs_le.1 core_arithmetic_le_lem_2850
  have a3 := abs_le.1 core_arithmetic_le_lem_3670
  rw [h1] at a3
  linarith [a2.1, a2.2, a3.1, a3.2]

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146
