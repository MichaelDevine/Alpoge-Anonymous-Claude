module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExact
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart38

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096
open CoreArithmeticNs3666

variable {L : Type*} [CoreArithmeticExtendNs4 L] {x z : FilteredRingGrading L} {R ϑ : ℝ} {r : ℕ}

theorem convex_measure_le_lem_2760 (hR : 0 ≤ R) : ConvexMeasureExactNs (0 : FilteredRingGrading L) R :=
  ⟨FilteredRingGrading.convex_measure_lt_lem_302 (neg_nonpos.2 hR), fun _ ha => FilteredRingGrading.convex_measure_le_lem_886 (hR.trans_lt ha)⟩

theorem convex_measure_le_lem_708 (hL : mass_2 L = 1) (hR : 0 ≤ R) (hx : ConvexMeasureExactNs x R) : norm_integral_eq_of_measurable_lem x ≤ R := by
  have := FilteredRingGrading.convex_measure_le_lem_3332 hx.1 hx.2
  rw [hL, mul_one] at this
  exact (abs_le_of_sq_le_sq' this hR).2

theorem convex_measure_le_lem_1518 (hL : mass_2 L = 1) (S : L) : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator S) ≤ 1 := by
  have := FilteredRingGrading.convex_measure_le_lem_156 S
  rw [hL, ← FilteredRingGrading.integral_eq_lem_300, ← one_pow 2] at this
  exact (abs_le_of_sq_le_sq' this zero_le_one).2

theorem abs_le_lem_462 (hL : mass_2 L = 1) (S : L) (x : FilteredRingGrading L) : |tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) x| ≤ norm_integral_eq_of_measurable_lem x :=
  (abs_le_lem_606 _ _).trans (mul_le_of_le_one_left (convex_measure_eq_zero_lem_728 x) (convex_measure_le_lem_1518 hL S))

theorem abs_le_lem_1222 (hL : mass_2 L = 1) (x : FilteredRingGrading L) : |x.integrable_integral_eq_of_tendsto_lem| ≤ norm_integral_eq_of_measurable_lem x := by
  simpa [FilteredRingGrading.abs_eq_zero_lem_96, FilteredRingGrading.convex_measure_eq_lem_1096] using abs_le_lem_462 hL ⊤ x

theorem convex_measure_prop_of_sum_lem_56 (val_fld_2606 : 0 < ϑ) (hz : IsConvexMeasureEqPred84 z ϑ (r * ϑ)) (u : FilteredRingGrading L) :
    tensorLiouvilleDef_126 z u = -(r * ϑ) * u.integrable_integral_eq_of_tendsto_lem + ϑ * ∑ v : Fin (2 * r), tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (z.step (((v : ℕ) + 1 - r) * ϑ))) u := by
  have convexMeasureDef_460 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * r)
    (a := fun k : ℕ => ((k : ℝ) - r) * ϑ) fun k _ => FilteredRingGrading.integrable_eq_lem_222 z u _ _
  have abs_exists_lem_108 : ∀ k : ℕ, ∫ a in ((k : ℝ) - r) * ϑ..(((k + 1 : ℕ) : ℝ) - r) * ϑ, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (z.step a)) u =
      ϑ * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (z.step (((k : ℝ) + 1 - r) * ϑ))) u := fun k => by
    have le : ((k : ℝ) - r) * ϑ ≤ (((k + 1 : ℕ) : ℝ) - r) * ϑ := by push_cast; nlinarith
    rw [intervalIntegral.integral_congr_ae (g := fun _ => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (z.step (((k : ℝ) + 1 - r) * ϑ))) u)
      (ae_of_all _ fun a ha => ?_), intervalIntegral.integral_const, smul_eq_mul]
    · push_cast; ring
    rw [Set.uIoc_of_le le] at ha
    have ceil : ⌈a / ϑ⌉ = (k : ℤ) + 1 - r := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ val_fld_2606, div_le_iff₀ val_fld_2606]
      push_cast at ha ⊢
      exact ⟨by linarith [ha.1], ha.2⟩
    rw [hz.1 a, ceil, mul_comm]
    push_cast
    rfl
  rw [FilteredRingGrading.integral_eq_lem_346 (by positivity) hz.2.1 hz.2.2, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => ϑ * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (z.step (((k : ℝ) + 1 - r) * ϑ))) u),
    ← Finset.sum_congr rfl fun k _ => abs_exists_lem_108 k, convexMeasureDef_460]
  congr 2 <;> push_cast <;> ring

theorem convex_measure_eq_lem_3364 (val_fld_2606 : 0 < ϑ) (hz : ConvexMeasureExactNs z R) (hr : R ≤ r * ϑ) : IsConvexMeasureEqPred84 (z.convex_measure_prop_lem ϑ 0 val_fld_2606) ϑ (r * ϑ) := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp [mul_div_cancel_left₀ _ val_fld_2606.ne']
  · have : -(r * ϑ) / ϑ = ((-r : ℤ) : ℝ) := by push_cast; field_simp
    rw [FilteredRingGrading.convex_measure_eq_lem_5548, sub_zero, this, Int.ceil_intCast, eq_top_iff, ← hz.1]
    exact z.anti (by push_cast; linarith)
  · refine hz.2 _ ?_
    have := Int.le_ceil (a / ϑ)
    rw [div_le_iff₀ val_fld_2606] at this
    rw [sub_zero]
    linarith

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2096
