module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.CombinatoricsGraph.WittSubspaceNs806MvpolyPolyTotPart2
import Proofs.WittSubspace.WittSubspaceNs806AbsLe760Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLePart2
import Proofs.MatrixLinear.MatrixLinearNs938MatrixLinearEqPart2

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370

def convexMeasureDef_306 (u : ℤ) : Matrix (Fin 2) (Fin 2) ℚ := !![1, -(u : ℚ); 0, 1]

end AnalyticZeroFree
