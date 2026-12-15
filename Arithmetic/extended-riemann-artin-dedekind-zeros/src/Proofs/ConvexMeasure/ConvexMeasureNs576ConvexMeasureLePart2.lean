module
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs576

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem convex_measure_le_lem_38 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (P : Nat.Primes) (c : ℝ≥0) (x y : (w.core P).W'.M.F) :
    dist (c • x) (c • y) ≤ c * dist x y := by
  exact (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem c x y).le

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs576
