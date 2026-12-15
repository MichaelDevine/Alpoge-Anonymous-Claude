module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesAuxConvexMeasureNs1988
public import Proofs.ConvexMeasure.WittSubspaceNs42ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs1156
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries

variable {w : CombinatoricsGraphNs232}

theorem convex_measure_eq_lem_5706 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : ConvexMeasureNs1988 w Δ) (C : towerBound → Γ) (Z : towerBound → Δ)
    (h_eq_hyp_8466 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C Z)) (ρ : ℝ≥0) :
    absDef_484 Z (y.Y Z ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) = y.Y Z := by
  obtain ⟨hC, IsConvexMeasureExistsPred82, h_step_hyp_6838⟩ := convex_measure_iff_lem_102.1 h_eq_hyp_8466
  exact PolynomialRingsNs50.WittSubspaceNs42.convex_measure_eq_lem_3932 w.A IsConvexMeasureExistsPred82.1 hC.1 h_step_hyp_6838.symm (y.mean Z IsConvexMeasureExistsPred82) (y.fix Z IsConvexMeasureExistsPred82) ρ

end ArtinDedekindLSeries.ConvexMeasureNs1156
