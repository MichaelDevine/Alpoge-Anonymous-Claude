import Proofs.CoreArithmetic.CoreArithmeticNs134PrimeNeZeroPart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

def CoreArithmeticNs606 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.CoreArithmeticNs2430 k R H N z) (s : A.CoreArithmeticNs16),
      (∀ v, s ≠ N v) →
    A.ConvexMeasureReductionNs2 (C.convex_measure_eq_lem_120 s) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (C.convex_measure_eq_lem_120 s) (k * R)

def ConvexMeasureNs1180 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (p : A.F × A.F), E.MatrixLinearNs2764 p →
    A.D (E.convex_measure_eq_lem_120 p) = -∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), A.deg_ne_lem ((E.polynomialRingsDef_1168 (j + 1)).map (matrixDef_770 p (j + 1)))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
