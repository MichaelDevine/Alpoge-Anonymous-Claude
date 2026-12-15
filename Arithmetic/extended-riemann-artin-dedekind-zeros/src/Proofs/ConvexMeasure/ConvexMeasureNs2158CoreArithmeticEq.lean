module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs2158

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem core_arithmetic_eq_lem_5888 {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (X₀ : towerBound → MatrixLinearNs2330 𝓔 N) (D : towerBound → (MatrixLinearNs1586 κ m → ZMod N₁))
    (h : MatrixLinearNs1134 (fun o => (X₀ o, D o))) :
    ∃ B' : towerBound → MatrixLinearNs796 (κ := κ) Q, MatrixLinearNs1134 (fun o => (X₀ o, D o, B' o)) := by
  obtain ⟨E, hE, hind⟩ := sum_eq_zero_of_submodule_card_lem (MatrixLinearNs796 (κ := κ) Q) h.1
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => (X₀ o, D o)) E) := convex_measure_iff_lem_102.mpr ⟨h, hE, hind.symm⟩
  exact ⟨E, convex_measure_eq_lem_4042 hP (Equiv.prodAssoc _ _ _)⟩

end ArtinDedekindLSeries.Filter.ConvexMeasureNs2158
