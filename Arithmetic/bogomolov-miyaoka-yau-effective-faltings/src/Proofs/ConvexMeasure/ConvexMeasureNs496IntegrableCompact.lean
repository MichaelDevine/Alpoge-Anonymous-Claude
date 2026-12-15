import Proofs.ConvexMeasure.ConvexMeasureNs1022ConvexMeasure846

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs496
open Arithmetic2.Hyperbolic.ConvexMeasureNs1022
variable {n : ℕ}

private theorem integrable_prop_of_compact_lem {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {u : Space2 n → ℂ}
    (hu : LocallyIntegrableOn u Ω) {K : Set (Space2 n)} (hK : IsCompact K) (h_subset_hyp_24 : K ⊆ Ω) :
    IntegrableOn (Ω.indicator u) K := by
  rw [IntegrableOn, integrable_indicator_iff h_step_hyp_61992.measurableSet, IntegrableOn,
    Measure.restrict_restrict h_step_hyp_61992.measurableSet, inter_eq_right.2 h_subset_hyp_24]
  exact hu.integrableOn_compact_subset h_subset_hyp_24 hK

private theorem measurable_prop_of_integrable_lem_2 {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {u : Space2 n → ℂ}
    (hu : LocallyIntegrableOn u Ω) : AEStronglyMeasurable (Ω.indicator u) volume :=
  (aestronglyMeasurable_indicator_iff h_step_hyp_61992.measurableSet).2 hu.aestronglyMeasurable

theorem integrable_eq_lem_156 {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ) {Ω : Set (Space2 n)}
    (h_step_hyp_61992 : IsOpen Ω) {u : Space2 n → ℂ} (hu : LocallyIntegrableOn u Ω) {s : ℝ} (hs : 0 < s) {y : Space2 n}
    (hy : closedBall y s ⊆ Ω) : Integrable fun x => convexMeasureDef_846 ρ s y x • Ω.indicator u x := by
  have hK := (integrable_prop_of_compact_lem h_step_hyp_61992 hu (isCompact_closedBall y s) hy).continuousOn_smul
    ((convex_measure_eq_of_cont_lem_30 hρ s).comp (Continuous.prodMk_right y)).continuousOn (isCompact_closedBall y s)
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hK
  intro x hx
  by_contra hxb
  rw [mem_closedBall, not_le] at hxb
  exact hx (by simp [convex_measure_eq_zero_lem_870 hρ hs hxb.le])

theorem integral_eq_of_cont_integrable_lem {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ) {Ω : Set (Space2 n)}
    (h_step_hyp_61992 : IsOpen Ω) {u : Space2 n → ℂ} (hu : LocallyIntegrableOn u Ω) {s : ℝ} (hs : 0 < s)
    {φ : Space2 n → ℝ} (hφ : Continuous φ) (h_surj_hyp_32 : HasCompactSupport φ) (h_step_hyp_31094 : cthickening s (tsupport φ) ⊆ Ω) :
    ∫ z, φ z • IsIntegralLePred2 ρ s (Ω.indicator u) z =
      ∫ x, (∫ z, φ z * convexMeasureDef_846 ρ s z x) • Ω.indicator u x := by
  set K := tsupport φ
  set L := cthickening s K
  have hL : IsCompact L := h_surj_hyp_32.isCompact.cthickening
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support h_surj_hyp_32
  obtain ⟨C, hC⟩ := convex_measure_exists_lem_154 hρ s
  have hg : Integrable (fun x => ‖L.indicator (Ω.indicator u) x‖) :=
    ((integrable_indicator_iff hL.measurableSet).2
      (integrable_prop_of_compact_lem h_step_hyp_61992 hu hL h_step_hyp_31094)).norm
  have hf : Integrable (K.indicator fun _ => M * C) :=
    (integrable_indicator_iff h_surj_hyp_32.isCompact.measurableSet).2
      (integrableOn_const h_surj_hyp_32.isCompact.measure_lt_top.ne)
  have hint : Integrable (Function.uncurry fun z x => (φ z * convexMeasureDef_846 ρ s z x) • Ω.indicator u x)
      (volume.prod volume) := by
    refine (hf.mul_prod hg).mono' ?_ (Eventually.of_forall fun p => ?_)
    · show AEStronglyMeasurable (fun p : Space2 n × Space2 n =>
        (φ p.1 * convexMeasureDef_846 ρ s p.1 p.2) • Ω.indicator u p.2) (volume.prod volume)
      exact (((hφ.comp continuous_fst).mul (convex_measure_eq_of_cont_lem_30 hρ s)).aestronglyMeasurable).smul
        (measurable_prop_of_integrable_lem_2 h_step_hyp_61992 hu).comp_snd
    · obtain ⟨z, x⟩ := p
      simp only [Function.uncurry_apply_pair]
      by_cases hz : z ∈ K
      · by_cases hx : dist x z < s
        · have hxL : x ∈ L := mem_cthickening_of_dist_le x z s K hz hx.le
          have h0 : 0 ≤ convexMeasureDef_846 ρ s z x := convex_measure_le_lem_1238 hρ s z x
          rw [indicator_of_mem hz, indicator_of_mem hxL, norm_smul, norm_mul, Real.norm_of_nonneg h0]
          gcongr
          · exact (norm_nonneg _).trans (hM z)
          · exact hM z
          · exact hC z x
        · rw [convex_measure_eq_zero_lem_870 hρ hs (not_lt.1 hx)]
          simp only [mul_zero, zero_smul, norm_zero]
          have prop_fld_1538 : 0 ≤ M := (norm_nonneg _).trans (hM z)
          have val_fld_5594 : 0 ≤ C := (convex_measure_le_lem_1238 hρ s z z).trans (hC z z)
          exact mul_nonneg (indicator_nonneg (fun _ _ => mul_nonneg prop_fld_1538 val_fld_5594) _) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hz]
        simp only [zero_mul, zero_smul, norm_zero]
        rw [indicator_of_notMem hz, zero_mul]
  calc ∫ z, φ z • IsIntegralLePred2 ρ s (Ω.indicator u) z
        = ∫ z, ∫ x, (φ z * convexMeasureDef_846 ρ s z x) • Ω.indicator u x := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only [IsIntegralLePred2, ← integral_smul, smul_smul]
    _ = ∫ x, ∫ z, (φ z * convexMeasureDef_846 ρ s z x) • Ω.indicator u x := integral_integral_swap hint
    _ = ∫ x, (∫ z, φ z * convexMeasureDef_846 ρ s z x) • Ω.indicator u x := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          exact integral_smul_const _ _

private theorem diff_prop_lem_4 {g : Space2 n → ℂ} {L : Space2 n →L[ℝ] ℂ}
    {y : Space2 n} (hg : HasFDerivAt g L y) (hL : ∀ j, L (I • convexMeasureDef_898 j) = I * L (convexMeasureDef_898 j)) :
    DifferentiableAt ℂ g y := by
  let L' : Space2 n →L[ℂ] ℂ := ∑ j, L (convexMeasureDef_898 j) • ContinuousLinearMap.proj j
  have h_step_hyp_62280 : ∀ v : Space2 n, L v = ∑ j, v j * L (convexMeasureDef_898 j) := by
    intro v
    have core_arithmetic_eq_lem_15176 : v = ∑ j, ((v j).re • convexMeasureDef_898 j + (v j).im • (I • convexMeasureDef_898 j)) := by
      ext k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, convexMeasureDef_898]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    conv_lhs => rw [core_arithmetic_eq_lem_15176]
    simp only [map_sum, map_add, map_smul, hL]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im (v j)]
    ring
  have hres : L'.restrictScalars ℝ = L := by
    ext v
    simp [L', h_step_hyp_62280 v, mul_comm]
  exact (hasFDerivAt_of_restrictScalars ℝ hg hres).differentiableAt

theorem diff_prop_of_integrable_integral_lem {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ) {Ω : Set (Space2 n)}
    (h_step_hyp_61992 : IsOpen Ω) {u : Space2 n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (h_integral_hyp_28 : ∀ θ, IsSuppSubsetPred4 Ω θ → ∀ j, ∫ y in Ω, u y * derivDef_32 θ y (convexMeasureDef_898 j) = 0) {s : ℝ} (hs : 0 < s)
    {y : Space2 n} (hy : closedBall y s ⊆ Ω) : DifferentiableAt ℂ (IsIntegralLePred2 ρ s (Ω.indicator u)) y := by
  obtain ⟨δ, hδ, h_step_hyp_39310⟩ := (isCompact_closedBall y s).exists_cthickening_subset_open h_step_hyp_61992 hy
  rw [cthickening_closedBall hδ.le hs.le] at h_step_hyp_39310
  set L := closedBall y (δ + s) with h_log_abs_hyp_20
  have hL : IsCompact L := isCompact_closedBall y _
  have h_le_hyp_10892 : HasCompactSupport ρ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  have h_step_hyp_29196 : Differentiable ℝ ρ := hρ.1.differentiable (by simp)
  have h_mem_hyp_3336 : Continuous (fderiv ℝ ρ) := hρ.1.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := h_mem_hyp_3336.bounded_above_of_compact_support (h_le_hyp_10892.fderiv (𝕜 := ℝ))
  set c : ℝ := (s ^ (2 * n))⁻¹ with hc
  set D : Space2 n → Space2 n → Space2 n →L[ℝ] ℝ := fun w x =>
    c • (fderiv ℝ ρ (s⁻¹ • (x - w))).comp (s⁻¹ • ContinuousLinearMap.id ℝ (Space2 n)) with hD
  have h_coeff_ne_zero_hyp_14 : ∀ w x, HasFDerivAt (fun x => convexMeasureDef_846 ρ s w x) (D w x) x := by
    intro w x
    exact ((h_step_hyp_29196 _).hasFDerivAt.comp x (((hasFDerivAt_id x).sub_const w).const_smul s⁻¹)).const_mul c
  have h_le_hyp_2874 : ∀ w x, HasFDerivAt (fun w => convexMeasureDef_846 ρ s w x) (-D w x) w := by
    intro w x
    have := ((h_step_hyp_29196 _).hasFDerivAt.comp w (((hasFDerivAt_id w).const_sub x).const_smul s⁻¹)).const_mul c
    convert this using 1
    · ext v
      rfl
    · ext v
      simp [hD, Pi.smul_apply]
  have h_le_hyp_15044 : ∀ w x, s ≤ dist x w → D w x = 0 := by
    intro w x hwx
    have hnot : s⁻¹ • (x - w) ∉ tsupport ρ := by
      intro hmem
      have h1 := hρ.2.2.1 hmem
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), ← dist_eq_norm] at h1
      have : 1 ≤ s⁻¹ * dist x w := by
        rw [le_inv_mul_iff₀ hs]
        simpa using hwx
      linarith
    have : fderiv ℝ ρ (s⁻¹ • (x - w)) = 0 :=
      Function.notMem_support.1 fun h => hnot (support_fderiv_subset ℝ h)
    simp [hD, this]
  set MatrixLinearNs1998 : ℝ := |c| * (B * |s⁻¹|)
  have h_prod_le_hyp_10 : ∀ w x, ‖D w x‖ ≤ MatrixLinearNs1998 := by
    intro w x
    simp only [hD]
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul (hB _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hB 0))
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  have h_log_le_hyp_706 : Integrable (fun x => ‖L.indicator (Ω.indicator u) x‖) :=
    ((integrable_indicator_iff hL.measurableSet).2
      (integrable_prop_of_compact_lem h_step_hyp_61992 hu hL h_step_hyp_39310)).norm
  have hum := measurable_prop_of_integrable_lem_2 h_step_hyp_61992 hu
  have h_step_hyp_3686 : ∀ w, Continuous fun x => D w x := by
    intro w
    exact ((h_mem_hyp_3336.comp ((continuous_id.sub continuous_const).const_smul s⁻¹)).clm_comp
      continuous_const).const_smul c
  set F' : Space2 n → Space2 n → Space2 n →L[ℝ] ℂ := fun w x => (-D w x).smulRight (Ω.indicator u x)
  have h_measurable_hyp_126 : ∀ w, AEStronglyMeasurable (F' w) volume := by
    intro w
    have hg : Continuous (Function.uncurry fun (A : Space2 n →L[ℝ] ℝ) (z : ℂ) => A.smulRight z) :=
      (ContinuousLinearMap.smulRightL ℝ (Space2 n) ℂ).continuous₂
    exact hg.comp_aestronglyMeasurable₂ (h_step_hyp_3686 w).neg.aestronglyMeasurable hum
  have hbound : ∀ x, ∀ w ∈ ball y δ, ‖F' w x‖ ≤ MatrixLinearNs1998 * ‖L.indicator (Ω.indicator u) x‖ := by
    intro x w hw
    simp only [F', ContinuousLinearMap.norm_smulRight_apply, norm_neg]
    by_cases hx : dist x w < s
    · have hxL : x ∈ L := by
        rw [h_log_abs_hyp_20, mem_closedBall]
        rw [mem_ball] at hw
        linarith [dist_triangle x w y]
      rw [indicator_of_mem hxL]
      gcongr
      exact h_prod_le_hyp_10 w x
    · rw [h_le_hyp_15044 w x (not_lt.1 hx), norm_zero, zero_mul]
      exact mul_nonneg ((norm_nonneg _).trans (h_prod_le_hyp_10 w x)) (norm_nonneg _)
  have h_integrable_hyp_8 : Integrable (F' y) :=
    (h_log_le_hyp_706.const_mul MatrixLinearNs1998).mono' (h_measurable_hyp_126 y)
      (Eventually.of_forall fun x => hbound x y (mem_ball_self hδ))
  have hderiv : HasFDerivAt (IsIntegralLePred2 ρ s (Ω.indicator u)) (∫ x, F' y x) y := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds y hδ)
      (Eventually.of_forall fun w => ?_) (integrable_eq_lem_156 hρ h_step_hyp_61992 hu hs hy)
      (h_measurable_hyp_126 y) (Eventually.of_forall hbound) (h_log_le_hyp_706.const_mul MatrixLinearNs1998)
      (Eventually.of_forall fun x w _ => (h_le_hyp_2874 w x).smul_const _)
    exact ((convex_measure_eq_of_cont_lem_30 hρ s).comp (Continuous.prodMk_right w)).aestronglyMeasurable.smul hum
  refine diff_prop_lem_4 hderiv fun j => ?_
  set θ : Space2 n → ℂ := fun x => ((convexMeasureDef_846 ρ s y x : ℝ) : ℂ) with hθ
  have hfd : ∀ x, fderiv ℝ θ x = Complex.ofRealCLM.comp (D y x) := fun x =>
    (Complex.ofRealCLM.hasFDerivAt.comp x (h_coeff_ne_zero_hyp_14 y x)).fderiv
  have hsupp : tsupport θ ⊆ closedBall y s := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    by_contra hxb
    rw [mem_closedBall, not_le] at hxb
    exact hx (by simp [hθ, convex_measure_eq_zero_lem_870 hρ hs hxb.le])
  have h_eq_hyp_1274 : IsSuppSubsetPred4 Ω θ := by
    refine ⟨?_, IsCompact.of_isClosed_subset (isCompact_closedBall y s) (isClosed_tsupport θ) hsupp,
      hsupp.trans hy⟩
    exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (hρ.1.comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹)))
  have hw := h_integral_hyp_28 θ h_eq_hyp_1274 j
  rw [← integral_indicator h_step_hyp_61992.measurableSet] at hw
  simp_rw [indicator_mul_left, derivDef_32, hfd] at hw
  have hav : ∀ v, Integrable fun x => Ω.indicator u x * ((D y x v : ℝ) : ℂ) := by
    intro v
    refine (h_integrable_hyp_8.apply_continuousLinearMap v).neg.congr (Eventually.of_forall fun x => ?_)
    simp [F', Complex.real_smul, mul_comm]
  have h_step_hyp_62280 : ∀ v, (∫ x, F' y x) v = -∫ x, Ω.indicator u x * ((D y x v : ℝ) : ℂ) := by
    intro v
    rw [ContinuousLinearMap.integral_apply h_integrable_hyp_8, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [F', Complex.real_smul, mul_comm]
  have hsplit : (fun x => Ω.indicator u x *
      (((Complex.ofRealCLM.comp (D y x)) (convexMeasureDef_898 j) + I * (Complex.ofRealCLM.comp (D y x)) (I • convexMeasureDef_898 j)) / 2)) =
      fun x => (1 / 2 : ℂ) * (Ω.indicator u x * ((D y x (convexMeasureDef_898 j) : ℝ) : ℂ)) +
        (I / 2) * (Ω.indicator u x * ((D y x (I • convexMeasureDef_898 j) : ℝ) : ℂ)) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    ring
  rw [hsplit, integral_add ((hav _).const_mul _) ((hav _).const_mul _), integral_const_mul,
    integral_const_mul] at hw
  rw [h_step_hyp_62280, h_step_hyp_62280]
  linear_combination (2 * I) * hw - (∫ x, Ω.indicator u x * ((D y x (I • convexMeasureDef_898 j) : ℝ) : ℂ)) * Complex.I_sq

end Arithmetic2.Hyperbolic.ConvexMeasureNs496
