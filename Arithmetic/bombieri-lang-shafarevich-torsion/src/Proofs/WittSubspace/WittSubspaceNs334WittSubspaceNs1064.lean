import Proofs.CoreArithmetic.WittSubspaceNs334ConvexMeasureNs1842

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def WittSubspaceNs1064 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}, E.MatrixLinearNs2764 (0, 1) → u ≠ 0 →
    E.MatrixLinearNs2764 ((u : A.F), 1) → A.ConvexMeasureReductionNs2 z → ConvexMeasureNs2026.ConvexMeasureNs836 z R → ∀ e : ℕ,
    padicValInt ℓ u * ((E.matrixLinearDef_1052 e).matrixDef_630 1 z R - z.integrable_integral_eq_of_tendsto_lem * E.rho e) -
        2 * R * (A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 e) (E.polynomialRingsDef_1168 e)).toReal ≤
      A.B.primePrimeDef_26 ℓ ((E.polynomialRingsDef_1168 e).map (matrixMatrixDef_262 A.F (WittSubspaceNs806.ev u e))) ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).nu_2 ((padicValInt ℓ u : ℝ≥0) • z))

def ConvexMeasureNs1670 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}, E.MatrixLinearNs2764 (0, 1) → u ≠ 0 →
    E.MatrixLinearNs2764 ((u : A.F), 1) → A.ConvexMeasureReductionNs2 z → ConvexMeasureNs2026.ConvexMeasureNs836 z R →
    padicValInt ℓ u * ((E.h A.mass_2).matrixDef_630 1 z R - z.integrable_integral_eq_of_tendsto_lem * ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem) - 2 * R * sumPrimeDef_2 A E ℓ ≤
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).b (E.convex_measure_eq_lem_120 ((u : A.F), 1)) ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).nu_2 ((padicValInt ℓ u : ℝ≥0) • z))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
