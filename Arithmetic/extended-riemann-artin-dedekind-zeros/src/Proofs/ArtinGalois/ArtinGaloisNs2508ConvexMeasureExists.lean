module

public import Proofs.ArtinGalois.ArtinGaloisNs748CoreArithmeticEq
import Proofs.ArtinGalois.ArtinGaloisNs952ConvexMeasureEq
import Proofs.ArtinGalois.FieldConvexMeasureEq
import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart56
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.ArtinGaloisNs2508

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem convex_measure_exists_lem_492 (h : Ext L) {z : h.W.M.F} (hz : z.integrable_integral_eq_of_tendsto_lem = 0) {J : Finset CombinatoricsGraphNs16} (matrix_eq_zero_lem_168 : ConvexMeasureConeNs26 J z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : h.W.M.F, IsCardLePred12 z' ∧ IsCoreArithmeticExistsPred342 z' ∧ ConvexMeasureConeNs26 J z' ∧ dist z z' ≤ ε := by
  have hm : PlacedTensorLiouville.mass_2 (h.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact h.W.mass
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, dist z (z.convex_measure_le_lem_8 A) < ε := by
    obtain ⟨A, hA⟩ :=
      ((PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs2082.tendsto_abs_integral_eq_lem z).eventually (Metric.ball_mem_nhds z hε)).exists
    exact ⟨A, by rw [dist_comm]; exact hA⟩
  refine ⟨(z.convex_measure_le_lem_8 A).matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_zero_lem_532 hm _, ⟨A + |(z.convex_measure_le_lem_8 A).integrable_integral_eq_of_tendsto_lem|, ?_⟩, ?_, ?_⟩
  · have hr := (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_1712 A z).convex_measure_eq_lem_126 (-(z.convex_measure_le_lem_8 A).integrable_integral_eq_of_tendsto_lem)
    rw [abs_neg] at hr
    exact hr
  · exact AnalyticZeroFree.Field.ArtinGaloisNs526.artin_galois_eq_lem_2380 (AnalyticZeroFree.Field.ArtinGaloisNs952.ArtinGaloisNs2058.artin_galois_prop_lem_1222 matrix_eq_zero_lem_168 A)
  · have h1 := FilteredRingGrading.convex_measure_le_lem_2794 hm z (z.convex_measure_le_lem_8 A).matrix_linear_eq_lem_3254
    have h2 := FilteredRingGrading.convex_measure_le_lem_2794 hm z (z.convex_measure_le_lem_8 A)
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_670 hm, FilteredRingGrading.convex_measure_eq_zero_lem_532 hm, hz, sub_zero] at h1
    rw [hz] at h2
    have hle : dist z (z.convex_measure_le_lem_8 A).matrix_linear_eq_lem_3254 ^ 2 ≤ dist z (z.convex_measure_le_lem_8 A) ^ 2 := by
      rw [h1, h2]; nlinarith [sq_nonneg ((0:ℝ) - (z.convex_measure_le_lem_8 A).integrable_integral_eq_of_tendsto_lem)]
    nlinarith [dist_nonneg (x := z) (y := (z.convex_measure_le_lem_8 A).matrix_linear_eq_lem_3254), dist_nonneg (x := z) (y := z.convex_measure_le_lem_8 A)]

end ArtinDedekindLSeries.ArtinGaloisNs748.ArtinGaloisNs2508
