module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

theorem core_arithmetic_eq_lem_5888 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q₂ Q artinGaloisDef_686 : ℕ} [NeZero Q₂] [NeZero Q] [NeZero artinGaloisDef_686]
    (B' : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q) (Z : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686)
    (hU : MatrixLinearNs1134 fun o => (B' o, Z o)) :
    ∃ A : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂, MatrixLinearNs1134 fun o => (A o, (B' o, Z o)) := by
  obtain ⟨E, hE, hI⟩ := PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂) hU.1
  exact ⟨E, convex_measure_iff_lem_102.2 ⟨hE, hU, hI⟩⟩

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146
