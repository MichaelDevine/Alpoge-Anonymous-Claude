module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.MatrixLinear.ConvexMeasureNs1308MatrixLinearLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart29
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs966

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_le_lem_3868 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (y : w.A.M.F) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → dist y (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R y) ≤ 2 := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (MatrixLinearNs370.tendsto_abs_integral_eq_lem y) 1 one_pos
  refine ⟨N, fun R hR => ?_⟩
  have h1 := hN R hR
  have h2 := ConvexMeasureNs1308.matrix_linear_le_lem_706 (convex_measure_eq_lem_2252 w.A) R y
  rw [dist_comm] at h1
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs966
