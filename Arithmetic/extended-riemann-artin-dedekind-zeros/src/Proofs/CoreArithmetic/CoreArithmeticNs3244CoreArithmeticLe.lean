module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ConvexMeasureNs1564ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs24ArtinGaloisNs38Part3

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem core_arithmetic_le_lem_6662 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y : ConvexMeasureNs1988 w Γ} {R D o : ℝ} (h : WittSubspaceNs42 y R D o)
    (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) : norm_integral_eq_of_measurable_lem (y.Y X) ≤ R + o := by
  obtain ⟨u, hu, hd⟩ := h X hX
  have h1 : norm_integral_eq_of_measurable_lem u ≤ R := ConvexMeasureNs2096.convex_measure_le_lem_708 w.A.mass (CoreArithmeticNs24.IsRat.core_arithmetic_eventually_lem_16 hu) hu.range
  have h2 := ConvexMeasureNs1482.ConvexMeasureNs1564.convex_measure_le_lem_2176 (y.Y X) u
  rw [dist_comm] at h2
  linarith

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244
