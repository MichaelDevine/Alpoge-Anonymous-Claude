import Proofs.CoreArithmetic.WittSubspaceNs334ConvexMeasureNs1842

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def IsCoreArithmeticLePred132 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (s : A.F) (j : ℕ), 2 ≤ k → E.MatrixLinearNs2764 (s, 1) →
    E.polynomialRingsDef_1168 (j + 1) ≤ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun i : Fin (j + 1) =>
      (E.convex_measure_eq_lem_120 (s, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j - (i : ℕ) * k)).map (ConvexMeasureNs2026.matrixDef_736 !![1, -s; 0, 1] (j + 1))

def CoreArithmeticNs2316 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (ℓ : Nat.Primes) (s u : A.CoreArithmeticNs16) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
    E.MatrixLinearNs2764 (0, 1) → E.MatrixLinearNs2764 ((s : A.F), 1) →
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ ((E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j)))
      (A.B.IsPolynomialRingsExistsPred102 ℓ ((E.convex_measure_eq_lem_120 ((s : A.F), 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j - G * k)) ⊔
        A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o) ≤
      A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (j + 1)) (E.polynomialRingsDef_1168 (j + 1))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
