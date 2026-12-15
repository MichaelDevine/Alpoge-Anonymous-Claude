import Proofs.CoreArithmetic.WittSubspaceNs334ConvexMeasureNs1842

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace CoreArithmeticNs1954

theorem witt_subspace_eq_lem_1248 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (e : ℕ) : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) :=
  (E.matrix_linear_prop_lem_1748 (fun v => (E.fin v).2) e e).2

theorem core_arithmetic_eq_lem_934 (F : Type) [Field F] (e : ℕ) : matrixMatrixDef_262 F (WittSubspaceNs806.ev 0 e) = matrixDef_770 ((0 : F), 1) e := by
  ext k i
  simp [matrixDef_770]

theorem core_arithmetic_eq_lem_23492 (F : Type) [Field F] (e : ℕ) : matrixMatrixDef_262 F (WittSubspaceNs806.mvpoly_poly_tot_deg_iff_lem_24 e) = matrixDef_328 (1 : F) 0 e := by
  ext i j
  simp [matrixDef_328]

theorem core_arithmetic_eq_lem_704 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (e : ℕ) :
    E.polynomialRingsDef_1168 (e + 1) ⊓ (⊥ : A.M.Sub Unit).tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (WittSubspaceNs806.ev 0 (e + 1))) =
      (E.polynomialRingsDef_1168 e).map (matrixMatrixDef_262 A.F (WittSubspaceNs806.mvpoly_poly_tot_deg_iff_lem_24 e)) := by
  have off : E.MatrixLinearNs2764 (0, -1) := ⟨by simp, fun v => by simpa [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] using h₀.2 v⟩
  rw [core_arithmetic_eq_lem_934, core_arithmetic_eq_lem_23492, matrix_linear_prop_lem_1500 (by simp), neg_zero, ← E.det_eq_lem_368 off e, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28,
    inf_comm]

theorem core_arithmetic_eq_lem_18326 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (e : ℕ) :
    (E.polynomialRingsDef_1168 (e + 1)).map (matrixMatrixDef_262 A.F (WittSubspaceNs806.ev 0 (e + 1))) = (E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - e) := by
  have hidx : E.IsArtinGaloisLtPred2 ((E.PolynomialRingsNs1248 : ℝ) - e) = e + 1 := by
    show ((E.PolynomialRingsNs1248 : ℤ) - ⌈(E.PolynomialRingsNs1248 : ℝ) - e⌉ + 1).toNat = e + 1
    have : ⌈(E.PolynomialRingsNs1248 : ℝ) - e⌉ = (E.PolynomialRingsNs1248 : ℤ) - e := by
      rw [show (E.PolynomialRingsNs1248 : ℝ) - e = (((E.PolynomialRingsNs1248 : ℤ) - e : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.matrix_linear_eq_lem_7882 h₀, hidx, core_arithmetic_eq_lem_934]

end CoreArithmeticNs1954

open CoreArithmeticNs1954 in
theorem log_sum_le_lem_204 : ∀ (_ : IsCoreArithmeticLePred152) (_ : CoreArithmeticNs1964), CoreArithmeticNs1954 := by
  intro h_step_hyp_34406 hMul A k E h₀ s e
  have part : ∑ ℓ ∈ s, (A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1))).toReal * Real.log ℓ ≤
      A.B.tau_2 (WittSubspaceNs806.ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1)) := by
    have sum := ENNReal.summable_toReal (A.dg.summable (WittSubspaceNs806.ev 0 (e + 1)) _ (witt_subspace_eq_lem_1248 A E (e + 1)))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
    simp only [mul_comm _ (Real.log _)]
    exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ := h_step_hyp_34406 A _ (witt_subspace_eq_lem_1248 A E (e + 1))
  have h₂ := hMul A _ (witt_subspace_eq_lem_1248 A E e)
  rw [core_arithmetic_eq_lem_704 A E h₀, core_arithmetic_eq_lem_18326 A E h₀] at h₁
  have h₄ : coreArithmeticDef_2634 (e + 1 + 1) ≤ coreArithmeticDef_2634 (2 * e + 2) := mono_abs_le_lem_30 (by omega)
  have h₅ : coreArithmeticDef_2634 (2 * e + 1) ≤ coreArithmeticDef_2634 (2 * e + 2) := mono_abs_le_lem_30 (by omega)
  unfold ConvexMeasureReductionNs.deg_ne_lem
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
