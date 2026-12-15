module
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2154

open AnalyticZeroFree PlacedTensorLiouville CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem convex_measure_prop_lem_376 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y : ConvexMeasureNs1988 w Γ} {R R' o : ℝ} (h : WittSubspaceNs982 y R o)
    (hR : R ≤ R') : WittSubspaceNs982 y R' o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, hd⟩

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2154
