module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart34
import Proofs.CoreArithmetic.CoreArithmeticNs154CoreArithmeticEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M N : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem convex_measure_exists_lem_494 (hM : M.mass_2 = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F)
    {α α' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs α α') (ϱ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀, ∀ j ≥ j₀, ∀ (e c : ConvexMeasureNs2026.ConvexMeasureNs20 M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ v ∈ T, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (z v)) → FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α → FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α' →
      ConvexMeasureNs876 e c (fun m => convexMeasureDef_230 p h j (τ m) ϱ) → ∃ j₁, ∀ j' ≥ j₁,
        dist ((submoduleDef p T z).convexMeasureDef_436 j' (0 : K) (convexMeasureDef_230 p h j' 0 ϱ))
          ((convexMeasureDef_230 p h j' 0 ϱ).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 ((submoduleDef p T z).convexMeasureDef_436 j (0 : K) c)) ≤ ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨f, hf⟩ := ((tendsto_eq_lem_172 p T z).eventually (Metric.ball_mem_nhds _ h3)).exists
  obtain ⟨j₀, prop_fld_236⟩ := eventually_atTop.1 (CoreArithmeticNs154.core_arithmetic_eventually_lem_104 hM h ϱ f
    (IsInjInjEqZeroPred (ConvexMeasureNs412.convexMeasureDef_12 K p) T z f).matrixLinearDef_38 (inv_ne_zero ((ConvexMeasureNs412.convexMeasureDef_12 K p).core_arithmetic_le_lem_6550 f).ne') h3)
  set ξ := ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • (IsInjInjEqZeroPred (ConvexMeasureNs412.convexMeasureDef_12 K p) T z f).matrixLinearDef_38.convexMeasureDef_74 (ConvexMeasureNs412.convexMeasureDef_12 K p) f
  refine ⟨j₀, fun j hj e c τ hτ hz h₁ h₂ hc => ?_⟩
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (prop_fld_236 j hj e c τ hτ
    (fun u hu => CoreArithmeticNs154.core_arithmetic_le_lem_326 T z f u fun v core_arithmetic_eq_lem_15176 a => hu _ (hz v core_arithmetic_eq_lem_15176 a)) h₁ h₂ hc)
  refine ⟨j₁, fun j' hj' => ?_⟩
  have b := (convex_measure_eq_lem_5392 (convexMeasureDef_230 p h j' 0 ϱ).core_arithmetic_le_of_poly_lem_2).dist_le_mul (ξ.convexMeasureDef_436 j (0 : K) c)
    ((submoduleDef p T z).convexMeasureDef_436 j (0 : K) c)
  simp at b
  refine (dist_triangle4 _ (ξ.convexMeasureDef_436 j' (0 : K) (convexMeasureDef_230 p h j' 0 ϱ))
    ((convexMeasureDef_230 p h j' 0 ϱ).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (ξ.convexMeasureDef_436 j (0 : K) c)) _).trans ?_
  linarith [ConvexMeasureNs1422.convex_measure_le_lem_1392 (submoduleDef p T z) ξ j' (0 : K) (convexMeasureDef_230 p h j' 0 ϱ), hj₁ j' hj',
    ConvexMeasureNs1422.convex_measure_le_lem_1392 ξ (submoduleDef p T z) j (0 : K) c, dist_comm ξ (submoduleDef p T z), hf.le]

theorem convex_measure_exists_lem_310 (hM : M.mass_2 = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F)
    {α α' β β' : M.F} (H : ConvexMeasureFlatNs4 α α' β β') (hβ : FilteredRingGrading.ConvexMeasureShiftNs β' β)
    (hz : ∀ v ∈ T, FilteredRingGrading.WittSubspacePointsNs4 (α ⊞₂ β) (α' ⊞₂ β') (z v)) {ε : ℝ}
    (hε : 0 < ε) (j₀ h_step_hyp_9558 : ℕ) : ∃ ϱ ≥ h_step_hyp_9558, ∃ j ≥ j₀, ∃ j' ≥ j₀, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      dist ((submoduleDef p T z).convexMeasureDef_436 j' (0 : K) (convexMeasureDef_230 p H.prop_fld_1302 j' 0 ϱ))
        ((convexMeasureDef_230 p H.prop_fld_1302 j' 0 ϱ).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 ((submoduleDef p T z).convexMeasureDef_436 j (0 : K) (convexMeasureDef_230 p hβ j θ' ϱ))) ≤ ε := by
  have e₁ := (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 H.prop_fld_1302 β).1 H.polynomial_rings_prop_lem_2038.1
  have e₂ := (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 H.prop_fld_1302 β').1 H.polynomial_rings_prop_lem_2038.2
  obtain ⟨hV, par⟩ := convex_measure_eq_zero_lem_826 H.prop_fld_1302 H.val_fld_2618 e₁ e₂
  rw [convex_measure_eq_lem_5090 β, convex_measure_eq_lem_5090 β'] at hV par
  have l₁ := FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_230 H.val_fld_2618 α
  have l₂ := FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_230 H.val_fld_2618 α'
  rw [convex_measure_eq_lem_500 β, convex_measure_eq_lem_500 β α'] at e₁
  rw [convex_measure_eq_lem_500 β', convex_measure_eq_lem_500 β' α'] at e₂
  have hα := (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 hV α).2 (par α (convex_measure_eq_lem_1828 H.prop_fld_1302) (by unfold ConvexMeasureNs1122; linarith))
  have hα' := (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 hV α').2
    (par α' (convex_measure_eq_lem_1828 (FilteredRingGrading.ConvexMeasureShiftNs.symm H.prop_fld_1302)).symm (by unfold ConvexMeasureNs1122; linarith))
  obtain ⟨h_step_hyp_53804, J, matrix_eq_zero_lem_168, sum_ne_zero_of_abs_lem⟩ := convex_measure_exists_lem_278 (p := p) hM H hβ (submoduleDef p T z)
    (fun t => convex_measure_eq_lem_6696 p T z t ▸ convex_measure_prop_lem_498 p T z t hV hz) (0 : K) (half_pos hε)
  obtain ⟨j₂, refine⟩ := convex_measure_exists_lem_494 hM T z H.prop_fld_1302 (max h_step_hyp_9558 h_step_hyp_53804) (half_pos hε)
  obtain ⟨e, c, he, -, hc, hsum⟩ := sum_ne_zero_of_abs_lem _ (le_max_right h_step_hyp_9558 h_step_hyp_53804) (max j₀ j₂)
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le ⟨⟨0, matrix_eq_zero_lem_168⟩, Finset.mem_univ _⟩
    (hsum.trans_eq (by simp) : _ ≤ ∑ _i : Fin J, ε / 2)
  obtain ⟨j₁, hj₁⟩ := refine _ (le_max_right j₀ j₂) e (c i) _
    (fun m => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun v core_arithmetic_eq_lem_15176 a => he _ (hz v core_arithmetic_eq_lem_15176 a))
    (fun a => he _ (hα a)) (fun a => he _ (hα' a)) (hc i)
  refine ⟨_, le_max_left _ _, _, le_max_left _ _, max j₀ j₁, le_max_left _ _, (i : ℕ) / J,
    ⟨by positivity, (div_lt_one (by exact_mod_cast matrix_eq_zero_lem_168)).2 (by exact_mod_cast i.2)⟩,
    ((dist_triangle _ _ _).trans (add_le_add (hj₁ _ (le_max_right _ _))
      (((convex_measure_eq_lem_5392 _).dist_le_mul _ _).trans (by simpa using hi)))).trans_eq
      (add_halves ε)⟩

end PlacedTensorLiouville.MatrixLinearNs370
