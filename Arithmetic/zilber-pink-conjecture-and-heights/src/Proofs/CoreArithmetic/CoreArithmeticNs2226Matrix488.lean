import Proofs.CoreArithmetic.CoreArithmeticNs134MatrixLinearNs2770
import Proofs.MatrixLinear.PlacedTensorLiouvilleGraphCoreArithmeticMatrix
import Proofs.CoreArithmetic.PlacedTensorLiouvilleFieldConvexMeasureNs1754Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

def matrixDef_488 {R : Type} [CommRing R] (s : R) : Matrix (Fin 2) (Fin 2) R := !![1, s; 0, 1]

def coreArithmeticDef_2670 {A : ConvexMeasureReductionNs} {k : ℕ} (E : A.B.WittSubspaceNs624 k) (s : A.CoreArithmeticNs16) (e : ℕ) : A.M.Sub (Fin e) :=
  (E.polynomialRingsDef_1168 e).map (matrixLinearDef_18 (matrixDef_736 (matrixDef_488 s) e))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
