module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart62

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.ComplexAnalyticNs2

open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026 CoreArithmeticNs3666

theorem matrix_linear_eq_zero_of_matrix_det_lem_16 {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (hM : M.mass_2 = 1) {k' : ℕ} (D' : ConvexMeasureNs2026.Data2 M k')
    (hk' : 2 ≤ k') {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D'.MatrixLinearNs2764 (matrixMatrixDef_62 g)) :
    √(norm_integral_eq_of_measurable_lem (((k' : NNReal))⁻¹ • D'.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)) ^ 2 + D'.matrixLinearDef_38.convexMeasureDef_492 D'.matrixLinearDef_38 / (k' : ℝ) ^ 2 -
        2 * D'.matrixLinearDef_38.convex_measure_le_lem_46 g (((k' : NNReal))⁻¹ • D'.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)) / (k' : ℝ)) = 0 := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have hp : matrixMatrixDef_62 g ≠ 0 := by
    intro h
    apply hg
    simp only [matrixMatrixDef_62, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2]
    ring
  have h1 := ConvexMeasureNs2026.convex_measure_le_lem_840 D' hk' hg hoff (k' : NNReal) (by simp) (by positivity) D'.matrixLinearDef_38
  have h3 : D'.matrixLinearDef_38.convexMeasureDef_492 D'.matrixLinearDef_38 = norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)) ^ 2 := CoreArithmeticNs2430.matrix_linear_le_lem_1108 D'.matrixLinearDef_38 hp
  have h2 : norm_integral_eq_of_measurable_lem (((k' : NNReal))⁻¹ • D'.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)) =
      (k' : ℝ)⁻¹ * norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)) := by
    rw [convex_measure_eq_lem_6884]
    simp
  rw [Real.sqrt_eq_zero']
  rw [h2]
  rw [h3] at h1 ⊢
  simp only [NNReal.coe_natCast] at h1
  set N := norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g))
  set C := D'.matrixLinearDef_38.convex_measure_le_lem_46 g (((k' : NNReal))⁻¹ • D'.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g))
  have h4 : N ^ 2 / (k' : ℝ) ^ 2 ≤ C / k' := by
    rw [show N ^ 2 / (k' : ℝ) ^ 2 = N ^ 2 / k' / k' by ring]
    exact div_le_div_of_nonneg_right h1 core_arithmetic_exists_lem_758.le
  have h5 : ((k' : ℝ)⁻¹ * N) ^ 2 = N ^ 2 / (k' : ℝ) ^ 2 := by
    field_simp
  rw [h5]
  have : 2 * C / k' = 2 * (C / k') := by ring
  rw [this]
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs1810.ComplexAnalyticNs2
