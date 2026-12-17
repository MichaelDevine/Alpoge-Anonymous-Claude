import Proofs.Measure.MeasureIntegralFinrank

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.MeasurableMeasureNs28
open aux_sym_5167.AuxNs5459.MeasureIntegralNs18
variable {n : ℕ}

private theorem integrable_indicator_of_complex_lem {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {u : AuxStruct22 n → ℂ}
    (hu : LocallyIntegrableOn u Ω) {K : Set (AuxStruct22 n)} (hK : IsCompact K) (h_step_5514 : K ⊆ Ω) :
    IntegrableOn (Ω.indicator u) K := by
  rw [IntegrableOn, integrable_indicator_iff h_step_54887.measurableSet, IntegrableOn,
    Measure.restrict_restrict h_step_54887.measurableSet, inter_eq_right.2 h_step_5514]
  exact hu.integrableOn_compact_subset h_step_5514 hK

private theorem measurable_measure_of_complex_lem {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {u : AuxStruct22 n → ℂ}
    (hu : LocallyIntegrableOn u Ω) : AEStronglyMeasurable (Ω.indicator u) volume :=
  (aestronglyMeasurable_indicator_iff h_step_54887.measurableSet).2 hu.aestronglyMeasurable

theorem integrable_indicator_of_complex_lem_2 {ρ : AuxStruct22 n → ℝ} (hρ : AuxNs1583 ρ) {Ω : Set (AuxStruct22 n)}
    (h_step_54887 : IsOpen Ω) {u : AuxStruct22 n → ℂ} (hu : LocallyIntegrableOn u Ω) {s : ℝ} (hs : 0 < s) {y : AuxStruct22 n}
    (hy : closedBall y s ⊆ Ω) : Integrable fun x => auxDef_13300 ρ s y x • Ω.indicator u x := by
  have hK := (integrable_indicator_of_complex_lem h_step_54887 hu (isCompact_closedBall y s) hy).continuousOn_smul
    ((continuous_lem_98 hρ s).comp (Continuous.prodMk_right y)).continuousOn (isCompact_closedBall y s)
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hK
  intro x hx
  by_contra hxb
  rw [mem_closedBall, not_le] at hxb
  exact hx (by simp [eq_zero_of_dist_lem hρ hs hxb.le])

theorem integral_indicator_of_complex_lem {ρ : AuxStruct22 n → ℝ} (hρ : AuxNs1583 ρ) {Ω : Set (AuxStruct22 n)}
    (h_step_54887 : IsOpen Ω) {u : AuxStruct22 n → ℂ} (hu : LocallyIntegrableOn u Ω) {s : ℝ} (hs : 0 < s)
    {φ : AuxStruct22 n → ℝ} (hφ : Continuous φ) (h_step_22458 : HasCompactSupport φ) (h_step_27439 : cthickening s (tsupport φ) ⊆ Ω) :
    ∫ z, φ z • integralComplexDef_10 ρ s (Ω.indicator u) z =
      ∫ x, (∫ z, φ z * auxDef_13300 ρ s z x) • Ω.indicator u x := by
  set K := tsupport φ
  set L := cthickening s K
  have hL : IsCompact L := h_step_22458.isCompact.cthickening
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support h_step_22458
  obtain ⟨C, hC⟩ := aux_le_lem_3040 hρ s
  have hg : Integrable (fun x => ‖L.indicator (Ω.indicator u) x‖) :=
    ((integrable_indicator_iff hL.measurableSet).2
      (integrable_indicator_of_complex_lem h_step_54887 hu hL h_step_27439)).norm
  have hf : Integrable (K.indicator fun _ => M * C) :=
    (integrable_indicator_iff h_step_22458.isCompact.measurableSet).2
      (integrableOn_const h_step_22458.isCompact.measure_lt_top.ne)
  have hint : Integrable (Function.uncurry fun z x => (φ z * auxDef_13300 ρ s z x) • Ω.indicator u x)
      (volume.prod volume) := by
    refine (hf.mul_prod hg).mono' ?_ (Eventually.of_forall fun p => ?_)
    · show AEStronglyMeasurable (fun p : AuxStruct22 n × AuxStruct22 n =>
        (φ p.1 * auxDef_13300 ρ s p.1 p.2) • Ω.indicator u p.2) (volume.prod volume)
      exact (((hφ.comp continuous_fst).mul (continuous_lem_98 hρ s)).aestronglyMeasurable).smul
        (measurable_measure_of_complex_lem h_step_54887 hu).comp_snd
    · obtain ⟨z, x⟩ := p
      simp only [Function.uncurry_apply_pair]
      by_cases hz : z ∈ K
      · by_cases hx : dist x z < s
        · have hxL : x ∈ L := mem_cthickening_of_dist_le x z s K hz hx.le
          have h0 : 0 ≤ auxDef_13300 ρ s z x := aux_le_lem_3052 hρ s z x
          rw [indicator_of_mem hz, indicator_of_mem hxL, norm_smul, norm_mul, Real.norm_of_nonneg h0]
          gcongr
          · exact (norm_nonneg _).trans (hM z)
          · exact hM z
          · exact hC z x
        · rw [eq_zero_of_dist_lem hρ hs (not_lt.1 hx)]
          simp only [mul_zero, zero_smul, norm_zero]
          have aux_sym_7333 : 0 ≤ M := (norm_nonneg _).trans (hM z)
          have aux_sym_9176 : 0 ≤ C := (aux_le_lem_3052 hρ s z z).trans (hC z z)
          exact mul_nonneg (indicator_nonneg (fun _ _ => mul_nonneg aux_sym_7333 aux_sym_9176) _) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hz]
        simp only [zero_mul, zero_smul, norm_zero]
        rw [indicator_of_notMem hz, zero_mul]
  calc ∫ z, φ z • integralComplexDef_10 ρ s (Ω.indicator u) z
        = ∫ z, ∫ x, (φ z * auxDef_13300 ρ s z x) • Ω.indicator u x := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only [integralComplexDef_10, ← integral_smul, smul_smul]
    _ = ∫ x, ∫ z, (φ z * auxDef_13300 ρ s z x) • Ω.indicator u x := integral_integral_swap hint
    _ = ∫ x, (∫ z, φ z * auxDef_13300 ρ s z x) • Ω.indicator u x := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          exact integral_smul_const _ _

private theorem complex_deriv_lem_20 {g : AuxStruct22 n → ℂ} {L : AuxStruct22 n →L[ℝ] ℂ}
    {y : AuxStruct22 n} (hg : HasFDerivAt g L y) (hL : ∀ j, L (I • aux_decl_1015 j) = I * L (aux_decl_1015 j)) :
    DifferentiableAt ℂ g y := by
  let L' : AuxStruct22 n →L[ℂ] ℂ := ∑ j, L (aux_decl_1015 j) • ContinuousLinearMap.proj j
  have h_step_55136 : ∀ v : AuxStruct22 n, L v = ∑ j, v j * L (aux_decl_1015 j) := by
    intro v
    have aux_sym_6589 : v = ∑ j, ((v j).re • aux_decl_1015 j + (v j).im • (I • aux_decl_1015 j)) := by
      ext k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, aux_decl_1015]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    conv_lhs => rw [aux_sym_6589]
    simp only [map_sum, map_add, map_smul, hL]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im (v j)]
    ring
  have hres : L'.restrictScalars ℝ = L := by
    ext v
    simp [L', h_step_55136 v, mul_comm]
  exact (hasFDerivAt_of_restrictScalars ℝ hg hres).differentiableAt

theorem complex_deriv_of_integral_lem {ρ : AuxStruct22 n → ℝ} (hρ : AuxNs1583 ρ) {Ω : Set (AuxStruct22 n)}
    (h_step_54887 : IsOpen Ω) {u : AuxStruct22 n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (h_step_27722 : ∀ θ, auxDef_8083 Ω θ → ∀ j, ∫ y in Ω, u y * aux_sym_1609 θ y (aux_decl_1015 j) = 0) {s : ℝ} (hs : 0 < s)
    {y : AuxStruct22 n} (hy : closedBall y s ⊆ Ω) : DifferentiableAt ℂ (integralComplexDef_10 ρ s (Ω.indicator u)) y := by
  obtain ⟨δ, hδ, h_step_34741⟩ := (isCompact_closedBall y s).exists_cthickening_subset_open h_step_54887 hy
  rw [cthickening_closedBall hδ.le hs.le] at h_step_34741
  set L := closedBall y (δ + s) with h_step_47527
  have hL : IsCompact L := isCompact_closedBall y _
  have h_step_38953 : HasCompactSupport ρ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  have h_step_25798 : Differentiable ℝ ρ := hρ.1.differentiable (by simp)
  have h_step_43467 : Continuous (fderiv ℝ ρ) := hρ.1.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := h_step_43467.bounded_above_of_compact_support (h_step_38953.fderiv (𝕜 := ℝ))
  set c : ℝ := (s ^ (2 * n))⁻¹ with hc
  set D : AuxStruct22 n → AuxStruct22 n → AuxStruct22 n →L[ℝ] ℝ := fun w x =>
    c • (fderiv ℝ ρ (s⁻¹ • (x - w))).comp (s⁻¹ • ContinuousLinearMap.id ℝ (AuxStruct22 n)) with hD
  have h_step_14152 : ∀ w x, HasFDerivAt (fun x => auxDef_13300 ρ s w x) (D w x) x := by
    intro w x
    exact ((h_step_25798 _).hasFDerivAt.comp x (((hasFDerivAt_id x).sub_const w).const_smul s⁻¹)).const_mul c
  have h_step_10580 : ∀ w x, HasFDerivAt (fun w => auxDef_13300 ρ s w x) (-D w x) w := by
    intro w x
    have := ((h_step_25798 _).hasFDerivAt.comp w (((hasFDerivAt_id w).const_sub x).const_smul s⁻¹)).const_mul c
    convert this using 1
    · ext v
      rfl
    · ext v
      simp [hD, Pi.smul_apply]
  have h_step_54623 : ∀ w x, s ≤ dist x w → D w x = 0 := by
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
  set AuxStruct245 : ℝ := |c| * (B * |s⁻¹|)
  have h_step_19628 : ∀ w x, ‖D w x‖ ≤ AuxStruct245 := by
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
  have h_step_35218 : Integrable (fun x => ‖L.indicator (Ω.indicator u) x‖) :=
    ((integrable_indicator_iff hL.measurableSet).2
      (integrable_indicator_of_complex_lem h_step_54887 hu hL h_step_34741)).norm
  have hum := measurable_measure_of_complex_lem h_step_54887 hu
  have h_step_3241 : ∀ w, Continuous fun x => D w x := by
    intro w
    exact ((h_step_43467.comp ((continuous_id.sub continuous_const).const_smul s⁻¹)).clm_comp
      continuous_const).const_smul c
  set F' : AuxStruct22 n → AuxStruct22 n → AuxStruct22 n →L[ℝ] ℂ := fun w x => (-D w x).smulRight (Ω.indicator u x)
  have h_step_55873 : ∀ w, AEStronglyMeasurable (F' w) volume := by
    intro w
    have hg : Continuous (Function.uncurry fun (A : AuxStruct22 n →L[ℝ] ℝ) (z : ℂ) => A.smulRight z) :=
      (ContinuousLinearMap.smulRightL ℝ (AuxStruct22 n) ℂ).continuous₂
    exact hg.comp_aestronglyMeasurable₂ (h_step_3241 w).neg.aestronglyMeasurable hum
  have hbound : ∀ x, ∀ w ∈ ball y δ, ‖F' w x‖ ≤ AuxStruct245 * ‖L.indicator (Ω.indicator u) x‖ := by
    intro x w hw
    simp only [F', ContinuousLinearMap.norm_smulRight_apply, norm_neg]
    by_cases hx : dist x w < s
    · have hxL : x ∈ L := by
        rw [h_step_47527, mem_closedBall]
        rw [mem_ball] at hw
        linarith [dist_triangle x w y]
      rw [indicator_of_mem hxL]
      gcongr
      exact h_step_19628 w x
    · rw [h_step_54623 w x (not_lt.1 hx), norm_zero, zero_mul]
      exact mul_nonneg ((norm_nonneg _).trans (h_step_19628 w x)) (norm_nonneg _)
  have h_step_2335 : Integrable (F' y) :=
    (h_step_35218.const_mul AuxStruct245).mono' (h_step_55873 y)
      (Eventually.of_forall fun x => hbound x y (mem_ball_self hδ))
  have hderiv : HasFDerivAt (integralComplexDef_10 ρ s (Ω.indicator u)) (∫ x, F' y x) y := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds y hδ)
      (Eventually.of_forall fun w => ?_) (integrable_indicator_of_complex_lem_2 hρ h_step_54887 hu hs hy)
      (h_step_55873 y) (Eventually.of_forall hbound) (h_step_35218.const_mul AuxStruct245)
      (Eventually.of_forall fun x w _ => (h_step_10580 w x).smul_const _)
    exact ((continuous_lem_98 hρ s).comp (Continuous.prodMk_right w)).aestronglyMeasurable.smul hum
  refine complex_deriv_lem_20 hderiv fun j => ?_
  set θ : AuxStruct22 n → ℂ := fun x => ((auxDef_13300 ρ s y x : ℝ) : ℂ) with hθ
  have hfd : ∀ x, fderiv ℝ θ x = Complex.ofRealCLM.comp (D y x) := fun x =>
    (Complex.ofRealCLM.hasFDerivAt.comp x (h_step_14152 y x)).fderiv
  have hsupp : tsupport θ ⊆ closedBall y s := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    by_contra hxb
    rw [mem_closedBall, not_le] at hxb
    exact hx (by simp [hθ, eq_zero_of_dist_lem hρ hs hxb.le])
  have h_step_7366 : auxDef_8083 Ω θ := by
    refine ⟨?_, IsCompact.of_isClosed_subset (isCompact_closedBall y s) (isClosed_tsupport θ) hsupp,
      hsupp.trans hy⟩
    exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (hρ.1.comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹)))
  have hw := h_step_27722 θ h_step_7366 j
  rw [← integral_indicator h_step_54887.measurableSet] at hw
  simp_rw [indicator_mul_left, aux_sym_1609, hfd] at hw
  have hav : ∀ v, Integrable fun x => Ω.indicator u x * ((D y x v : ℝ) : ℂ) := by
    intro v
    refine (h_step_2335.apply_continuousLinearMap v).neg.congr (Eventually.of_forall fun x => ?_)
    simp [F', Complex.real_smul, mul_comm]
  have h_step_55136 : ∀ v, (∫ x, F' y x) v = -∫ x, Ω.indicator u x * ((D y x v : ℝ) : ℂ) := by
    intro v
    rw [ContinuousLinearMap.integral_apply h_step_2335, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [F', Complex.real_smul, mul_comm]
  have hsplit : (fun x => Ω.indicator u x *
      (((Complex.ofRealCLM.comp (D y x)) (aux_decl_1015 j) + I * (Complex.ofRealCLM.comp (D y x)) (I • aux_decl_1015 j)) / 2)) =
      fun x => (1 / 2 : ℂ) * (Ω.indicator u x * ((D y x (aux_decl_1015 j) : ℝ) : ℂ)) +
        (I / 2) * (Ω.indicator u x * ((D y x (I • aux_decl_1015 j) : ℝ) : ℂ)) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    ring
  rw [hsplit, integral_add ((hav _).const_mul _) ((hav _).const_mul _), integral_const_mul,
    integral_const_mul] at hw
  rw [h_step_55136, h_step_55136]
  linear_combination (2 * I) * hw - (∫ x, Ω.indicator u x * ((D y x (I • aux_decl_1015 j) : ℝ) : ℂ)) * Complex.I_sq

end aux_sym_5167.AuxNs5459.MeasurableMeasureNs28
