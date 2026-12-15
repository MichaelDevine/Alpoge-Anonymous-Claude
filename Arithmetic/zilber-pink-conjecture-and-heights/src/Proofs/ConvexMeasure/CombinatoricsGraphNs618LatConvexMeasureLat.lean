module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
import Proofs.ConvexMeasure.ConvexMeasureNs110LatticeConvexMeasureLatticePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def ConvexMeasureLatNs {L : Type*} [CoreArithmeticExtendNs4 L] (r : ℝ) (x y : FilteredRingGrading L) : Prop :=
  ∀ a, y.step (a + r) ≤ x.step a ∧ x.step a ≤ y.step (a - r)

section Lat
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem ConvexMeasureLatNs.symm {r : ℝ} {x y : FilteredRingGrading L} (h : ConvexMeasureLatNs r x y) : ConvexMeasureLatNs r y x := by
  intro a
  refine ⟨?_, ?_⟩
  · simpa using (h (a + r)).2
  · simpa using (h (a - r)).1

theorem ConvexMeasureLatNs.trans {r r' : ℝ} {x y z : FilteredRingGrading L} (h : ConvexMeasureLatNs r x y) (h' : ConvexMeasureLatNs r' y z) : ConvexMeasureLatNs (r + r') x z := by
  intro a
  refine ⟨?_, ?_⟩
  · calc z.step (a + (r + r')) = z.step (a + r + r') := by rw [add_assoc]
      _ ≤ y.step (a + r) := (h' (a + r)).1
      _ ≤ x.step a := (h a).1
  · calc x.step a ≤ y.step (a - r) := (h a).2
      _ ≤ z.step (a - r - r') := (h' (a - r)).2
      _ = z.step (a - (r + r')) := by rw [sub_add_eq_sub_sub]

theorem ConvexMeasureLatNs.mono {r r' : ℝ} {x y : FilteredRingGrading L} (h : ConvexMeasureLatNs r x y) (hr : r ≤ r') : ConvexMeasureLatNs r' x y := by
  intro a
  exact ⟨le_trans (y.anti (by linarith)) (h a).1, le_trans (h a).2 (y.anti (by linarith))⟩

theorem ConvexMeasureLatNs.convex_measure_eq_lem_7182 {r : ℝ} {x y : FilteredRingGrading L} (h : ConvexMeasureLatNs r x y) {t : ℝ≥0} (ht : t ≠ 0) (a : ℝ) :
    y.step (a / t + r) ≤ (t • x).step a ∧ (t • x).step a ≤ y.step (a / t - r) := by
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 ht]
  exact h (a / t)

end Lat

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A}

theorem abs_exists_lem_114 {C : ℝ} (hA : d.IsLogLePred30 C) {y : A.M.F} {R B : ℝ} (h : IsRat d y R B) {δ R' : ℝ}
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, A.ConvexMeasureReductionNs2 w ∧ IsConvexMeasureEqPred84 w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.integrable_integral_eq_of_tendsto_lem| ≤ 2 * δ ∧ ConvexMeasureLatNs (2 * δ) w y := by
  obtain ⟨θ, ⟨h_ne_zero_hyp_2022, h_step_hyp_50992⟩, hD⟩ := d.convex_measure_exists_lem_156 h.fin hδ
  have prop_fld_1140 : δ ≠ 0 := hδ.ne'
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
    rw [convex_measure_eq_lem_2252, Real.sqrt_one, mul_one] at hr
    calc dist ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)) y
        ≤ dist ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)) (y.convex_measure_prop_lem δ θ hδ) + dist (y.convex_measure_prop_lem δ θ hδ) y :=
          dist_triangle _ _ _
      _ = |-θ| + dist y (y.convex_measure_prop_lem δ θ hδ) := by
          rw [FilteredRingGrading.sqrt_abs_le_lem_10 (convex_measure_eq_lem_2252 A), dist_comm (y.convex_measure_prop_lem δ θ hδ) y]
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
  · have e := d.convex_measure_eq_lem_1554 1 (-θ) (y.convex_measure_prop_lem δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hD.trans h.ht
  · have hm := FilteredRingGrading.abs_le_lem_2170 (convex_measure_eq_lem_2252 A) ((y.convex_measure_prop_lem δ θ hδ).convex_measure_eq_lem_126 (-θ)) y
    rw [h.mean, sub_zero] at hm
    exact hm.trans hdist
  · intro a
    rw [core_arithmetic_exists_lem_630 a]
    exact ⟨y.anti (by linarith [hhi a]), y.anti (by linarith [hlo a])⟩

end AnalyticZeroFree
