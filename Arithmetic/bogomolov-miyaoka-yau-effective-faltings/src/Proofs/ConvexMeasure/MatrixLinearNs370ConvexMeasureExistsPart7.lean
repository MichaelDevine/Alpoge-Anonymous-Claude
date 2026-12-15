module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart8
import Proofs.CoreArithmetic.CoreArithmeticNs154CoreArithmeticEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M N : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem convex_measure_exists_lem_494 (hM : M.mass_2 = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' : M.F}
    (h : FilteredRingGrading.ConvexMeasureShiftNs α α') (ϱ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀, ∀ j ≥ j₀, ∀ (e c : ConvexMeasureNs2026.ConvexMeasureNs20 M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ v ∈ T, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (z v)) → FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α → FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α' →
      ConvexMeasureNs876 e c (fun m => convexMeasureDef_230 p h j (τ m) ϱ) → ∃ j₁, ∀ j' ≥ j₁,
        dist ((submoduleDef p T z).convexMeasureDef_436 j' (0 : K) (convexMeasureDef_230 p h j' 0 ϱ))
          ((convexMeasureDef_230 p h j' 0 ϱ).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 ((submoduleDef p T z).convexMeasureDef_436 j (0 : K) c)) ≤ ε := by
  obtain ⟨f, hf⟩ := ((Metric.tendsto_nhds.1 (tendsto_eq_lem_172 p T z)) (ε / 3) (by positivity)).exists
  obtain ⟨j₀, prop_fld_236⟩ := eventually_atTop.1 (CoreArithmeticNs154.core_arithmetic_eventually_lem_104 hM h ϱ f (IsInjInjEqZeroPred (ConvexMeasureNs412.convexMeasureDef_12 K p) T z f).matrixLinearDef_38
    (inv_ne_zero ((ConvexMeasureNs412.convexMeasureDef_12 K p).core_arithmetic_le_lem_6550 f).ne') (show 0 < ε / 3 by positivity))
  refine ⟨j₀, fun j hj e c τ hτ hz h₁ h₂ hc => ?_⟩
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (prop_fld_236 j hj e c τ hτ
    (fun u hu => CoreArithmeticNs154.core_arithmetic_le_lem_326 T z f u fun v core_arithmetic_eq_lem_15176 a => hu _ (hz v core_arithmetic_eq_lem_15176 a)) h₁ h₂ hc)
  refine ⟨j₁, fun j' hj' => (dist_triangle4 _ _ _ _).trans ((add_le_add_three
    ((ConvexMeasureNs1422.convex_measure_le_lem_1392 ..).trans ((dist_comm ..).trans_le hf.le)) (hj₁ j' hj')
    (((FilteredRingGrading.convex_measure_eq_lem_5148 _ _ _).dist_le_mul _ _).trans ?_)).trans (add_thirds ε).le)⟩
  rw [NNReal.coe_one, one_mul]
  exact (ConvexMeasureNs1422.convex_measure_le_lem_1392 ..).trans hf.le
theorem convex_measure_exists_lem_310 (hM : M.mass_2 = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' β β' : M.F}
    (H : ConvexMeasureFlatNs4 α α' β β') (hβ : FilteredRingGrading.ConvexMeasureShiftNs β' β) (hz : ∀ v ∈ T, FilteredRingGrading.WittSubspacePointsNs4 (α ⊞₂ β) (α' ⊞₂ β') (z v)) {ε : ℝ}
    (hε : 0 < ε) (j₀ h_step_hyp_9558 : ℕ) : ∃ ϱ ≥ h_step_hyp_9558, ∃ j ≥ j₀, ∃ j' ≥ j₀, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      dist ((submoduleDef p T z).convexMeasureDef_436 j' (0 : K) (convexMeasureDef_230 p H.prop_fld_1302 j' 0 ϱ))
        ((convexMeasureDef_230 p H.prop_fld_1302 j' 0 ϱ).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 ((submoduleDef p T z).convexMeasureDef_436 j (0 : K) (convexMeasureDef_230 p hβ j θ' ϱ))) ≤ ε := by
  obtain ⟨h_eq_hyp_7096, h_step_hyp_10964⟩ := convex_measure_prop_lem_638 H.val_fld_2618 H.prop_fld_1302 H.polynomial_rings_prop_lem_2038.1 H.polynomial_rings_prop_lem_2038.2
  obtain ⟨h_step_hyp_39640, mvpoly_poly_exists_of_card_lem_6⟩ := convex_measure_eq_zero_lem_826 H.val_fld_2618 H.prop_fld_1302 (H.val_fld_2618.convex_measure_iff_lem_44.1 h_eq_hyp_7096) (H.val_fld_2618.convex_measure_iff_lem_44.1 h_step_hyp_10964)
  have h_step_hyp_39640 : FilteredRingGrading.ConvexMeasureShiftNs (α ⊞₂ β) (α' ⊞₂ β') := h_step_hyp_39640
  have h_step_hyp_51440 {x} (h₁ : FilteredRingGrading.WittSubspacePointsNs4 α α' x) (h₂ : FilteredRingGrading.WittSubspacePointsNs4 β β' x) : FilteredRingGrading.WittSubspacePointsNs4 (α ⊞₂ β) (α' ⊞₂ β') x :=
    h_step_hyp_39640.convex_measure_iff_lem_44.2 (mvpoly_poly_exists_of_card_lem_6 x (H.val_fld_2618.convex_measure_iff_lem_44.1 h₂) (H.prop_fld_1302.convex_measure_iff_lem_44.1 h₁))
  have fib (t) : FilteredRingGrading.WittSubspacePointsNs4 (α ⊞₂ β) (α' ⊞₂ β') ((submoduleDef p T z).convex_measure_eq_lem_120 t) := convex_measure_eq_lem_6696 p T z t ▸ convex_measure_prop_lem_498 p T z t h_step_hyp_39640 hz
  obtain ⟨h_step_hyp_53804, J, matrix_eq_zero_lem_168, sum_ne_zero_of_abs_lem⟩ := convex_measure_exists_lem_278 hM H hβ (submoduleDef p T z) fib (0 : K) (half_pos hε)
  obtain ⟨j₁, refine⟩ := convex_measure_exists_lem_494 (p := p) hM T z H.prop_fld_1302 (max h_step_hyp_9558 h_step_hyp_53804) (half_pos hε)
  obtain ⟨e, c, polynomial_rings_prop_lem_2038, -, coreArithmeticDef_1216, sum⟩ := sum_ne_zero_of_abs_lem (max h_step_hyp_9558 h_step_hyp_53804) (le_max_right _ _) (max j₀ j₁)
  have : Nonempty (Fin J) := ⟨⟨0, matrix_eq_zero_lem_168⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (g := fun _ => ε / 2) Finset.univ_nonempty
    (sum.trans_eq (by simp))
  obtain ⟨j₂, coreArithmeticDef_826⟩ := refine (max j₀ j₁) (le_max_right _ _) e (c i) _
    (fun _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun v core_arithmetic_eq_lem_15176 t => polynomial_rings_prop_lem_2038 _ (hz v core_arithmetic_eq_lem_15176 t))
    (fun t => polynomial_rings_prop_lem_2038 _ (h_step_hyp_51440 H.prop_fld_1302.convex_measure_eq_lem_3640 h_eq_hyp_7096 t)) (fun t => polynomial_rings_prop_lem_2038 _ (h_step_hyp_51440 H.prop_fld_1302.convex_measure_eq_lem_1652 h_step_hyp_10964 t)) (coreArithmeticDef_1216 i)
  have pos : (0 : ℝ) < J := Nat.cast_pos.2 matrix_eq_zero_lem_168
  refine ⟨max h_step_hyp_9558 h_step_hyp_53804, le_max_left _ _, max j₀ j₁, le_max_left _ _, max j₀ j₂, le_max_left _ _, (i : ℕ) / J,
    ⟨by positivity, (div_lt_one pos).2 (Nat.cast_lt.2 i.2)⟩, ?_⟩
  have cut := (convex_measure_eq_lem_5392 (convexMeasureDef_230 p H.prop_fld_1302 (max j₀ j₂) 0 (max h_step_hyp_9558 h_step_hyp_53804)).core_arithmetic_le_of_poly_lem_2).dist_le_mul_of_le hi
  rw [NNReal.coe_one, one_mul] at cut
  exact (dist_triangle _ _ _).trans ((add_le_add (coreArithmeticDef_826 _ (le_max_right _ _)) cut).trans_eq (add_halves ε))

end PlacedTensorLiouville.MatrixLinearNs370
