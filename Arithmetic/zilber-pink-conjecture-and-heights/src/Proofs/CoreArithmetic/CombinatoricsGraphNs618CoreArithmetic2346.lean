module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic1354
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart45
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense]

theorem core_arithmetic_prop_lem_2346 {I : Finset CombinatoricsGraphNs16} {u : W.M.F} (h : ConvexMeasureConeNs26 I u) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) (convexMeasureDef_424 W I) u :=
  (convex_measure_iff_lem_44 (disjoint_eq_lem_36 I)).1 h.polynomial_rings_prop_lem_2038

end AnalyticZeroFree
