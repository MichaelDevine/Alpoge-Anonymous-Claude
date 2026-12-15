module

public import Proofs.WittSubspace.CoreArithmeticNs1810ConvexMeasure306
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart11

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

namespace WittSubspaceNs1028

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

theorem sum_eq_lem_1744 {p : ℚ × ℚ} (hp : p ≠ 0) :
    F.CoreArithmeticNs3758 = (1 - 1 / (k : ℝ)) * ∑ v, tensorLiouvilleDef_126 (F.IsSchemesCurvesNeZeroPred10 v) ((F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((F.node v : ℚ), 1)).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) -
      (1 - 1 / (2 * k : ℝ)) * norm_integral_eq_of_measurable_lem ((F.E.matrixLinearDef_38.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) ^ 2 + 1 / 2 * ∑ v, norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) ^ 2 := by
  have hk : (k : ℝ) ≠ 0 := by
    have := F.two_le
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    exact this.ne'
  have h_eq_hyp_1778 : (F.E.PolynomialRingsNs1248 : ℝ) = k * F.MatrixLinearNs1918 := by
    have h : F.E.PolynomialRingsNs1248 = ∑ v, F.E.R v := rfl
    rw [h]
    simp [F.witt_subspace_eq_lem_1032]
  have h_cont_hyp_126 : ∀ v, (F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((F.node v : ℚ), 1)).integrable_integral_eq_of_tendsto_lem = ∑ v, (F.E.z v).integrable_integral_eq_of_tendsto_lem :=
    fun v => F.E.sum_eq_lem_2154 (by simp)
  have hmp : (F.E.matrixLinearDef_38.convex_measure_eq_lem_120 p).integrable_integral_eq_of_tendsto_lem = ∑ v, (F.E.z v).integrable_integral_eq_of_tendsto_lem := F.E.sum_eq_lem_2154 hp
  have h_step_hyp_16176 : ∀ (x : A.M.F) (c : ℝ),
      norm_integral_eq_of_measurable_lem (x.convex_measure_eq_lem_126 c) ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + 2 * c * x.integrable_integral_eq_of_tendsto_lem + c ^ 2 * PlacedTensorLiouville.mass_2 (A.M.Sub Unit) := by
    intro x c
    rw [← convex_measure_eq_zero_lem_266, FilteredRingGrading.convex_measure_eq_lem_1172, FilteredRingGrading.convex_measure_eq_lem_5708, FilteredRingGrading.convex_measure_eq_zero_lem_802, convex_measure_eq_zero_lem_266]
    ring
  have h_step_hyp_30434 : F.E.matrixLinearDef_38.convexMeasureDef_492 F.E.matrixLinearDef_38 = norm_integral_eq_of_measurable_lem (F.E.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2 := ConvexMeasureNs2026.CoreArithmeticNs2430.matrix_linear_le_lem_1108 _ hp
  have h1 : ∑ v, tensorLiouvilleDef_126 (F.IsSchemesCurvesNeZeroPred10 v) ((F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((F.node v : ℚ), 1)).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) =
      ∑ v, tensorLiouvilleDef_126 (F.E.z v) (F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((F.node v : ℚ), 1)) + (F.E.PolynomialRingsNs1248 : ℝ) * ∑ v, (F.E.z v).integrable_integral_eq_of_tendsto_lem +
        k * (F.MatrixLinearNs1918 * (∑ v, (F.E.z v).integrable_integral_eq_of_tendsto_lem + F.E.PolynomialRingsNs1248 * PlacedTensorLiouville.mass_2 (A.M.Sub Unit))) := by
    simp only [IsSchemesCurvesNeZeroPred10, FilteredRingGrading.convex_measure_eq_lem_1172, FilteredRingGrading.convex_measure_eq_lem_5708, FilteredRingGrading.convex_measure_eq_zero_lem_802, h_cont_hyp_126,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have h2 : ∑ v, norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) ^ 2 = ∑ v, norm_integral_eq_of_measurable_lem (F.E.z v) ^ 2 + 2 * F.MatrixLinearNs1918 * ∑ v, (F.E.z v).integrable_integral_eq_of_tendsto_lem +
      k * ((F.MatrixLinearNs1918 : ℝ) ^ 2 * PlacedTensorLiouville.mass_2 (A.M.Sub Unit)) := by
    simp only [IsSchemesCurvesNeZeroPred10, h_step_hyp_16176, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have h3 := h_step_hyp_16176 (F.E.matrixLinearDef_38.convex_measure_eq_lem_120 p) F.E.PolynomialRingsNs1248
  rw [hmp] at h3
  rw [h1, h2, h3, CoreArithmeticNs3758, h_step_hyp_30434, h_eq_hyp_1778]
  field_simp
  ring

end WittSubspaceNs1028

end ArtinDedekindLSeries.CoreArithmeticNs1810
