module

public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGalois458
public import Proofs.ArtinGalois.ArtinGaloisNs1954SumMem778
public import Proofs.ArtinGalois.ArtinGaloisNs1954ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs1050ArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_3388 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
      (E.A : ℝ) * norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 ^ 2 - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.artinGaloisDef_1116 (E.artinGaloisDef_548 (artinGaloisDef_458 F)) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs1954.artin_galois_eq_zero_lem_88 (L := L)
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs1954.artin_galois_le_lem_2000 hH κ k
  refine ⟨max c₁ c₂, fun E hE F hM => ?_⟩
  have hm := h₁ E (hE.mono (le_max_left _ _)) F
  have hi := h₂ E (hE.mono (le_max_right _ _)) F hM
  have key := (E.S.norm_iff_lem.convex_measure_eq_zero_lem_526 F.artinGaloisDef_1116 (E.A • artinGaloisDef_458 F)).1
  rw [ArtinGaloisNs1214.ArtinGaloisNs2370.ArtinGaloisNs1050.artin_galois_eq_lem_1116 E.w.toExt hm, convex_measure_eq_lem_5064] at key
  exact hi.trans key

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414

end
