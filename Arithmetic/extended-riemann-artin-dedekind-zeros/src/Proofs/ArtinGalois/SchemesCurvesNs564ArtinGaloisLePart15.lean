module
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois902
public import Proofs.ConvexMeasure.ConvexMeasureNs288DisjointLe12
public import Proofs.ArtinGalois.ConvexMeasureNs288ArtinGaloisLe
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_3648 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (f : ArtinGaloisNs950 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r : ℝ) ≤ E.Z ^ 3 → E.Chain2 m r f →
      E.ArtinGaloisNs1166 m r (E.Z ^ k)⁻¹ (E.IsSubmoduleIffPred f) := by
  intro k
  obtain ⟨k', c₁, hA⟩ := artin_galois_le_lem_2 (L := L) k
  obtain ⟨c₂, hT⟩ := ConvexMeasureNs288.artin_galois_le_lem_3188 hH k'
  refine ⟨max c₁ c₂, fun E hE m r f h1 h_mem_hyp_2948 hmn hr hch => ?_⟩
  exact hA E (SchemesCurvesNs564.ConvexMeasureSitesNs2.mono (le_max_left _ _) hE) m r (E.IsSubmoduleIffPred f) h1 h_mem_hyp_2948 hmn (ConvexMeasureNs288.convex_measure_eq_lem_7096 E hch) hr
    (hT E (SchemesCurvesNs564.ConvexMeasureSitesNs2.mono (le_max_right _ _) hE) m r f h1 h_mem_hyp_2948 hmn hr hch)

end ArtinDedekindLSeries.SchemesCurvesNs564

end
