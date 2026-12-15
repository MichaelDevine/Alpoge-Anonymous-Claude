import Proofs.WittSubspace.AllDegreesFormAlgebraLiesOver2
import Proofs.ConvexMeasure.ConvexMeasureNs1770CombinatoricsGraphEqPart2
import Proofs.WittSubspace.ConvexMeasureNs1770OverPart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs808
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 Arithmetic2.AllDegreesForm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ}

def zmodDef_118 (ξ : MatrixZmodStruct10 W n) (E : G.MatrixLinearNs1586 dep → towerBound → ZMod (p ^ n)) (y : ι → WittSubspaceNs46 p)
    (T : Finset (WittSubspaceNs1048.ConvexMeasureNs106 dep)) : W.M.F :=
  ξ E (Matrix.of (G.matrix_linear_exists_lem dep y fun α => Pi.single α 1)) (G.wt dep (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0)

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs808
