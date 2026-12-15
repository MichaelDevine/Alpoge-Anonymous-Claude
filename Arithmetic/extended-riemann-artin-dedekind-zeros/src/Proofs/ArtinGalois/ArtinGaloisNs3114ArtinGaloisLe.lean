module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.ArtinGalois.QuantitativeCoreArithmeticNs3832
public import Proofs.CoreArithmetic.AnalyticZeroFreeDefect
public import Proofs.ArtinGalois.ArtinGaloisNs1090ArtinGaloisLe

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs3114
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L}
  (S : ConvexMeasureIncNs h c p)

theorem artin_galois_le_lem_1712 {u u' u'' α β β' : h.W.M.F} (hu : Quantitative.CoreArithmeticNs3832 h u) (hu' : Quantitative.CoreArithmeticNs3832 h u')
    (hu'' : Quantitative.CoreArithmeticNs3832 h u'') (h_step_hyp_928 : FilteredRingGrading.ConvexMeasureShiftNs u u') (h_step_hyp_60186 : FilteredRingGrading.ConvexMeasureShiftNs u u'') (hα : FilteredRingGrading.WittSubspacePointsNs4 u u' α)
    (hβ' : FilteredRingGrading.WittSubspacePointsNs4 u u' β') (hβ : FilteredRingGrading.WittSubspacePointsNs4 u u'' β) {o : ℝ} (hd : dist (β ⊞₂ u) (β' ⊞₂ u) ≤ o) :
    tensorLiouvilleDef_126 (S.zmodZmodDef α) (S.zmodZmodDef β) ≤ tensorLiouvilleDef_126 (S.zmodZmodDef α) (S.zmodZmodDef β') + norm_integral_eq_of_measurable_lem α * o := by
  obtain ⟨-, -, hb⟩ := ArtinGaloisNs1090.artin_galois_eq_lem_10246 S hu hu'' h_step_hyp_60186 hβ
  obtain ⟨h_step_hyp_8338, -, hb'⟩ := ArtinGaloisNs1090.artin_galois_eq_lem_10246 S hu hu' h_step_hyp_928 hβ'
  obtain ⟨hka, -, -⟩ := ArtinGaloisNs1090.artin_galois_eq_lem_10246 S hu hu' h_step_hyp_928 hα
  have hr' := ArtinGaloisNs1090.artin_galois_prop_lem_1314 S hu hu' h_step_hyp_928
  have hd' : dist (S.zmodZmodDef (β ⊞₂ u)) (S.zmodZmodDef (β' ⊞₂ u)) ≤ o := (CoreArithmeticNs2216.core_arithmetic_le_of_prime_lem_46 S.res _ _).trans hd
  rw [hb, hb'] at hd'
  have h1 : tensorLiouvilleDef_126 (S.zmodZmodDef β ⊞₂ S.zmodZmodDef u) (S.zmodZmodDef α) - tensorLiouvilleDef_126 (S.zmodZmodDef β' ⊞₂ S.zmodZmodDef u) (S.zmodZmodDef α) ≤
      dist (S.zmodZmodDef β ⊞₂ S.zmodZmodDef u) (S.zmodZmodDef β' ⊞₂ S.zmodZmodDef u) * norm_integral_eq_of_measurable_lem (S.zmodZmodDef α) :=
    AnalyticZeroFree.convex_measure_le_lem_66 (S.zmodZmodDef β ⊞₂ S.zmodZmodDef u) (S.zmodZmodDef β' ⊞₂ S.zmodZmodDef u) (S.zmodZmodDef α)
  have hn : norm_integral_eq_of_measurable_lem (S.zmodZmodDef α) = norm_integral_eq_of_measurable_lem α := (CoreArithmeticNs2216.convex_measure_eq_lem_1674 S.res α).2
  have h2 : tensorLiouvilleDef_126 (S.zmodZmodDef α) (S.zmodZmodDef β' ⊞₂ S.zmodZmodDef u) = tensorLiouvilleDef_126 (S.zmodZmodDef α) (S.zmodZmodDef β') + tensorLiouvilleDef_126 (S.zmodZmodDef α) (S.zmodZmodDef u) :=
    hr'.convex_measure_le_lem_3684 h_step_hyp_8338 hka
  have h3 : tensorLiouvilleDef_126 (S.zmodZmodDef α) (S.zmodZmodDef β) + tensorLiouvilleDef_126 (S.zmodZmodDef α) (S.zmodZmodDef u) ≤ tensorLiouvilleDef_126 (S.zmodZmodDef α) (S.zmodZmodDef β ⊞₂ S.zmodZmodDef u) :=
    CoreArithmeticNs3666.convex_measure_le_lem_3684 (S.zmodZmodDef α) (S.zmodZmodDef β) (S.zmodZmodDef u)
  have h4 : dist (S.zmodZmodDef β ⊞₂ S.zmodZmodDef u) (S.zmodZmodDef β' ⊞₂ S.zmodZmodDef u) * norm_integral_eq_of_measurable_lem α ≤ o * norm_integral_eq_of_measurable_lem α :=
    mul_le_mul_of_nonneg_right hd' (convex_measure_eq_zero_lem_728 α)
  rw [convex_measure_eq_lem_500 (S.zmodZmodDef β ⊞₂ S.zmodZmodDef u), convex_measure_eq_lem_500 (S.zmodZmodDef β' ⊞₂ S.zmodZmodDef u), hn] at h1
  linarith

end ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs3114
