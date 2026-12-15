module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part4
import Proofs.ConvexMeasure.ConvexMeasureOneNsOneMeasurableIntegralEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

namespace ArtinGaloisNs1232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem artin_galois_le_lem_700 {y : h.W.M.F} {R R' δ : ℝ} {I : Finset CombinatoricsGraphNs16} (hδ : 0 < δ) (hy : h.ConvexMeasureReductionNs2 y)
    (hR : ConvexMeasureExactNs y R) (hR' : R + 2 * δ ≤ R') (hI : ConvexMeasureConeNs26 I y) :
    ∃ w : h.W.M.F, h.ConvexMeasureReductionNs2 w ∧ ConvexMeasureNs1194 w δ R' ∧ ConvexMeasureConeNs26 I w ∧ h.height_2 w ≤ h.height_2 y ∧ dist w y ≤ 2 * δ := by
  obtain ⟨θ, hθ, hle⟩ := h.convex_measure_exists_lem_156 hy hδ
  have hm : mass_2 (h.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact h.W.mass
  have hW : y.ConvexMeasureNs78 R := ⟨fun a ha => by
    have e := y.anti ha
    rw [hR.1] at e
    exact top_unique e, hR.2⟩
  have hM := FilteredRingGrading.convex_measure_prop_lem_984 hδ hW hθ
  have hfin : h.ConvexMeasureReductionNs2 ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)) := by
    simpa using h.convex_measure_lt_lem_70 1 (-θ) (h.convex_measure_eq_lem_5512 hδ hy)
  refine ⟨(y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ), hfin, hM.convex_measure_lt_lem_136 hR', ?_, ?_, ?_⟩
  · intro g I' hg hd
    have e := hI g I' hg hd
    rw [h.W.convex_measure_eq_lem_14] at e ⊢
    rw [h.W.convex_measure_eq_lem_1200]
    congr 1
    ext1
    funext a
    rw [h.W.convex_measure_eq_lem_2926, FilteredRingGrading.convex_measure_eq_lem_5548, ← h.W.convex_measure_eq_lem_2926, e]
  · have e := h.convex_measure_exists_lem_176 1 (-θ) (y.convex_measure_prop_lem δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hle
  · have d1 := ConvexMeasureOneNs.abs_le_lem_644 (y.convex_measure_prop_lem δ θ hδ) (-θ) 0
    have d2 := FilteredRingGrading.convex_measure_le_lem_3330 hδ y (θ := θ)
    rw [FilteredRingGrading.convex_measure_eq_lem_2798, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)) (y.convex_measure_prop_lem δ θ hδ) y
    rw [dist_comm (y.convex_measure_prop_lem δ θ hδ) y] at this
    have h_step_hyp_27092 : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    linarith

end ArtinGaloisNs1232

end AnalyticZeroFree.Field
