module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesAuxConvexMeasureNs1988

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable (w : AnalyticZeroFree.CombinatoricsGraphNs232)

structure ZmodLogZmodStruct (sc : CoreArithmeticNs3364) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends ConvexMeasureNs1988 w (ZMod q) where
  cell : ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 → ∀ J : w.ConvexMeasureNs1206 sc Q a,
    ∀ (B : towerBound → ZMod Q) (X : towerBound → ZMod q), MatrixLinearNs1134 (fun o => (B o, X o)) →
      dist (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) (Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ 1 / sc.T

end ArtinDedekindLSeries
