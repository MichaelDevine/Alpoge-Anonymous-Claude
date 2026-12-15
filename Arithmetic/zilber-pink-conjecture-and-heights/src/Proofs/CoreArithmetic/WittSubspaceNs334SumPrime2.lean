import Proofs.CoreArithmetic.CoreArithmeticNs134MatrixLinearNs2770
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEventuallyPart5

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def sumPrimeDef_2 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (ℓ : Nat.Primes) : ℝ :=
  ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), (A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1))).toReal

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
