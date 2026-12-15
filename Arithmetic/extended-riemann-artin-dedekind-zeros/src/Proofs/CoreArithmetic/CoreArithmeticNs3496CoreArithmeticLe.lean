module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureLePart2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3496

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem core_arithmetic_le_lem_4690 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {y : w.A.M.F} {R B : ℝ} (hR : 0 ≤ R) (hy : IsRat w.d y R B) :
    norm_integral_eq_of_measurable_lem y ≤ R :=
  ConvexMeasureNs2096.convex_measure_le_lem_708 w.A.mass hR hy.range

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3496
