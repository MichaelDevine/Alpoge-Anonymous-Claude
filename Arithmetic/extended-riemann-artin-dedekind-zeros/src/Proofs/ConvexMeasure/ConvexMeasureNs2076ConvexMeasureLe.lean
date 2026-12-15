module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs2076
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n r : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

theorem convex_measure_le_lem_2406 {Γ : Type} {Y : towerBound → Γ} (hY : Loc Y) {ξ ζ : CurveReduction p W.M}
    (hξ : ∀ s, ConvexMeasureConeNs2 Y (ξ.convex_measure_eq_lem_120 s)) (hζ : ∀ u : W.M.F, ConvexMeasureNs956 u → 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) ζ) : 0 ≤ tensorLiouvilleDef_126 ξ ζ := by
  haveI : Infinite (OnePoint (AlgClosureLoc6 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hlim := ConvexMeasureNs1422.tendsto_eq_lem_522 (ξ := ξ) (η := ζ)
  refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun s => ?_)
  have h1 := ConvexMeasureNs1422.convex_measure_le_lem_186 (ξ := ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (ξ.convex_measure_eq_lem_120 s)) (η := ζ) (s := s)
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472] at h1
  exact (hζ _ ((hξ s).convex_measure_eq_lem_7594 hY)).trans h1

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs2076
