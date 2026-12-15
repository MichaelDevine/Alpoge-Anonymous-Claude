import Proofs.WittSubspace.PolynomialRingsNs34SchemesCurvesNs34Part2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.E.PolynomialRingsNs34
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 CoreArithmeticNs3666 PlacedTensorLiouville.CoreArithmeticNs170.Sub

theorem matrix_eq_lem_2436 : ArtinGaloisNs674 := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) ℚ := matrixMatrixDef_262 ℚ !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, matrixMatrixDef_262, Matrix.det_fin_two]
  have pt : matrixMatrixDef_62 g = ((s : ℚ), 1) := by simp [hg, matrixMatrixDef_262, matrixMatrixDef_62]
  have idx : E.IsArtinGaloisLtPred2 ((E.PolynomialRingsNs1248 : ℝ) - j) = j + 1 := by
    rw [Data2.IsArtinGaloisLtPred2, show ((E.PolynomialRingsNs1248 : ℝ) - j : ℝ) =
        ((E.PolynomialRingsNs1248 - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have mvpoly_poly_ideal_eq_zero_lem_10 := CoreArithmeticNs112.matrix_linear_eq_of_matrix_det_lem_156 E.toData2 hk det (pt ▸ hs) ((E.PolynomialRingsNs1248 : ℝ) - j) (j + 1)
  rw [pt, E.convex_measure_ne_zero_lem_170 hs, show E.matrixLinearDef_38.step ((E.PolynomialRingsNs1248 : ℝ) - j) =
      E.matrixLinearDef_1052 (j + 1) from congrArg E.matrixLinearDef_1052 idx] at mvpoly_poly_ideal_eq_zero_lem_10
  have one : trunc ℚ (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.polynomialRingsDef_1168 (j + 1)).tensorLiouvilleDef_10 (matrixDef_736 g (j + 1)) ≤ (E.matrixLinearDef_1052 (j + 1)).mvpoly_poly_ideal_eq_zero_lem_10 g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, CoreArithmeticNs170.Sub.matrix_eq_lem]; exact matrix_le_lem_8 _ (E.matrix_linear_ne_zero_lem_210 le_rfl))
  have unit := (det_ne_zero_of_matrix_lem_50 det (j + 1)).isUnit
  rw [IsAbsExistsPred156, WittSubspaceNs838.matrix_mem_lem_134, ← hg]
  have back : E.polynomialRingsDef_1168 (j + 1) = ((E.polynomialRingsDef_1168 (j + 1)).tensorLiouvilleDef_10 (matrixDef_736 g (j + 1))).map
      (matrixDef_736 g (j + 1)) := by
    rw [matrix_linear_eq_of_matrix_lem_1352 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), submodule_matrix_abs_lt_lem,
      Matrix.mul_nonsing_inv _ unit, matrix_eq_lem_2506]
  refine back.le.trans (matrix_le_lem_6 _ ((low.trans mvpoly_poly_ideal_eq_zero_lem_10).trans (convex_measure_le_lem_480 fun i => FilteredRingGrading.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end Arithmetic2.E.PolynomialRingsNs34
