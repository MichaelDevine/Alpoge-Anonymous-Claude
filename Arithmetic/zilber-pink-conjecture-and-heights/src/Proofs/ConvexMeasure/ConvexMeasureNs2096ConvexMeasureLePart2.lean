module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExactPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096
open CoreArithmeticNs3666

variable {L : Type*} [CoreArithmeticExtendNs4 L] {x z : FilteredRingGrading L} {R ϑ : ℝ} {r : ℕ}

theorem convex_measure_le_lem_2760 (hR : 0 ≤ R) : ConvexMeasureExactNs (0 : FilteredRingGrading L) R :=
  ⟨by rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]; exact ite_eq_left (by linarith),
    fun a ha => by rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]; exact ite_eq_right (not_le.2 (by linarith))⟩

theorem convex_measure_le_lem_708 (hL : mass_2 L = 1) (hR : 0 ≤ R) (hx : ConvexMeasureExactNs x R) : norm_integral_eq_of_measurable_lem x ≤ R := by
  have h := FilteredRingGrading.convex_measure_le_lem_3332 hx.1 hx.2
  rw [hL, mul_one] at h
  nlinarith [convex_measure_eq_zero_lem_728 x]

theorem convex_measure_le_lem_1518 (hL : mass_2 L = 1) (S : L) : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator S) ≤ 1 := by
  nlinarith [FilteredRingGrading.integral_eq_lem_300 S, CoreArithmeticExtendNs4.convex_measure_le_lem_156 S, convex_measure_eq_zero_lem_728 (FilteredRingGrading.propIndicator S)]

theorem abs_le_lem_462 (hL : mass_2 L = 1) (S : L) (x : FilteredRingGrading L) : |tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) x| ≤ norm_integral_eq_of_measurable_lem x :=
  (abs_le_lem_606 _ _).trans (mul_le_of_le_one_left (convex_measure_eq_zero_lem_728 x) (convex_measure_le_lem_1518 hL S))

theorem abs_le_lem_1222 (hL : mass_2 L = 1) (x : FilteredRingGrading L) : |x.integrable_integral_eq_of_tendsto_lem| ≤ norm_integral_eq_of_measurable_lem x := by
  have h := abs_le_lem_462 hL ⊤ x
  rwa [FilteredRingGrading.abs_eq_zero_lem_96, FilteredRingGrading.convex_measure_eq_lem_1096, one_mul] at h

theorem convex_measure_prop_of_sum_lem_56 (val_fld_2606 : 0 < ϑ) (hz : IsConvexMeasureEqPred84 z ϑ (r * ϑ)) (u : FilteredRingGrading L) :
    tensorLiouvilleDef_126 z u = -(r * ϑ) * u.integrable_integral_eq_of_tendsto_lem
      + ϑ * ∑ v : Fin (2 * r), tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (z.step (((v : ℕ) + 1 - r) * ϑ))) u := by
  obtain ⟨hm, h₁, h₂⟩ := hz
  rw [FilteredRingGrading.integral_eq_lem_346 (by positivity) h₁ h₂ u]
  congr 1
  have abs_exists_lem_108 (k : ℕ) : ∫ a in ((k : ℝ) - r) * ϑ..((k : ℝ) + 1 - r) * ϑ, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (z.step a)) u
      = ϑ * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (z.step (((k : ℝ) + 1 - r) * ϑ))) u := by
    rw [intervalIntegral.integral_congr_ae
      (g := fun _ => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (z.step (((k : ℝ) + 1 - r) * ϑ))) u),
      intervalIntegral.integral_const, smul_eq_mul]
    · ring
    refine Filter.Eventually.of_forall fun a ha => ?_
    rw [Set.uIoc_of_le (by linarith)] at ha
    have hc : ⌈a / ϑ⌉ = (k : ℤ) + 1 - r := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ val_fld_2606, div_le_iff₀ val_fld_2606]
      push_cast
      constructor <;> linarith [ha.1, ha.2]
    rw [hm a, hc]
    push_cast
    ring_nf
  have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun k : ℕ => ((k : ℝ) - r) * ϑ) (n := 2 * r) (f := fun a => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (z.step a)) u)
    fun k _ => FilteredRingGrading.integrable_eq_lem_222 z u _ _
  push_cast at hs
  rw [show (0 - (r : ℝ)) * ϑ = -(r * ϑ) by ring, show (2 * (r : ℝ) - r) * ϑ = r * ϑ by ring] at hs
  rw [← hs, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k => ϑ * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (z.step (((k : ℝ) + 1 - r) * ϑ))) u)]
  exact Finset.sum_congr rfl fun k _ => abs_exists_lem_108 k

theorem convex_measure_eq_lem_3364 (val_fld_2606 : 0 < ϑ) (hz : ConvexMeasureExactNs z R) (hr : R ≤ r * ϑ) :
    IsConvexMeasureEqPred84 (z.convex_measure_prop_lem ϑ 0 val_fld_2606) ϑ (r * ϑ) := by
  simp only [IsConvexMeasureEqPred84, ConvexMeasureExactNs, FilteredRingGrading.convex_measure_eq_lem_5548, sub_zero, zero_add]
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [mul_div_assoc, show ϑ * (⌈a / ϑ⌉ / ϑ) = (⌈a / ϑ⌉ : ℝ) by field_simp, Int.ceil_intCast]
  · rw [show -(r * ϑ) / ϑ = ((-(r : ℤ) : ℤ) : ℝ) by push_cast; field_simp, Int.ceil_intCast]
    exact top_unique (hz.1 ▸ z.anti (by push_cast; linarith))
  · exact hz.2 _ (by linarith [(div_le_iff₀' val_fld_2606).1 (Int.le_ceil (a / ϑ))])

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096
