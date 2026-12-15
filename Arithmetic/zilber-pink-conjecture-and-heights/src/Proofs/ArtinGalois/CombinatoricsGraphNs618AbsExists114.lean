module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LatConvexMeasureLat
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem abs_exists_lem_114 (w : CombinatoricsGraphNs232 L) {y : w.W.M.F} {R B : ℝ} (h : w.IsRat y R B) {δ R' : ℝ}
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ u, w.ConvexMeasureReductionNs2 u ∧ IsConvexMeasureEqPred84 u δ R' ∧ w.height_2 u ≤ B ∧ dist u y ≤ 2 * δ ∧ |u.integrable_integral_eq_of_tendsto_lem| ≤ 2 * δ ∧
      ConvexMeasureLatNs (2 * δ) u y := by
  have hm : mass_2 (w.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact w.W.mass
  obtain ⟨θ, ⟨h_ne_zero_hyp_2022, h_step_hyp_50992⟩, hD⟩ := w.convex_measure_exists_lem_156 h.fin hδ
  have core_arithmetic_exists_lem_630 : ∀ a, ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := by
    intro a
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_5548]
    have e : a - -θ - θ = a := by ring
    rw [e]
  have hlo : ∀ a, a ≤ θ + δ * ⌈a / δ⌉ := by
    intro a
    have h1 := Int.le_ceil (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  have hhi : ∀ a, θ + δ * ⌈a / δ⌉ < a + 2 * δ := by
    intro a
    have h1 := Int.ceil_lt_add_one (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  obtain ⟨h_supp_eq_hyp_34, h_eq_hyp_6878⟩ := h.fin
  obtain ⟨hyT, h_mem_hyp_1420⟩ := h.range
  have hdist : dist ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)) y ≤ 2 * δ := by
    have hr := FilteredRingGrading.convex_measure_le_lem_3330 (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at hr
    calc dist ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)) y
        ≤ dist ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)) (y.convex_measure_prop_lem δ θ hδ) + dist (y.convex_measure_prop_lem δ θ hδ) y :=
          dist_triangle _ _ _
      _ = |-θ| + dist y (y.convex_measure_prop_lem δ θ hδ) := by
          rw [FilteredRingGrading.sqrt_abs_le_lem_10 hm, dist_comm (y.convex_measure_prop_lem δ θ hδ) y]
      _ ≤ δ + δ := by
          rw [abs_neg, abs_of_nonneg h_ne_zero_hyp_2022]
          exact add_le_add h_step_hyp_50992.le hr
      _ = 2 * δ := by ring
  refine ⟨(y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ), ⟨h_supp_eq_hyp_34.subset ?_, fun a => ?_⟩, ⟨fun a => ?_, ?_, ?_⟩, ?_, hdist, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, (core_arithmetic_exists_lem_630 a).symm⟩
  · rw [core_arithmetic_exists_lem_630 a]
    exact h_eq_hyp_6878 _
  · rw [core_arithmetic_exists_lem_630 a, core_arithmetic_exists_lem_630 (δ * ⌈a / δ⌉)]
    have e : δ * (⌈a / δ⌉ : ℝ) / δ = ⌈a / δ⌉ := by field_simp
    rw [e, Int.ceil_intCast]
  · rw [core_arithmetic_exists_lem_630]
    apply top_unique
    calc ⊤ = y.step (-R) := hyT.symm
      _ ≤ y.step (θ + δ * ⌈-R' / δ⌉) := y.anti (by linarith [hhi (-R')])
  · intro a ha
    rw [core_arithmetic_exists_lem_630]
    exact h_mem_hyp_1420 _ (by linarith [hlo a])
  · have e := w.convex_measure_exists_lem_176 1 (-θ) (y.convex_measure_prop_lem δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hD.trans h.ht
  · have hmn := FilteredRingGrading.abs_le_lem_2170 hm ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)) y
    rw [h.mean, sub_zero] at hmn
    exact hmn.trans hdist
  · intro a
    rw [core_arithmetic_exists_lem_630 a]
    exact ⟨y.anti (by linarith [hhi a]), y.anti (by linarith [hlo a])⟩

end AnalyticZeroFree.Field.Quantitative
