module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3184

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ]

theorem convex_measure_eq_lem_2230 (c : ℝ≥0) (y : ConvexMeasureNs1988 w Γ) : coreArithmeticDef_414 (y.smul c) = c * coreArithmeticDef_414 y := by
  unfold coreArithmeticDef_414
  split_ifs with h
  · exact CoreArithmeticNs3666.convex_measure_eq_lem_6884 c (y.Y h.choose)
  · simp

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3184
