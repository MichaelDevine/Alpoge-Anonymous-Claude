import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1000

variable {n : ℕ}

theorem measurable_eq_lem_128 {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {f : Space2 n → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {v : Space2 n → Space2 n} (core_arithmetic_eq_lem_15176 : AEStronglyMeasurable v (volume.restrict Ω)) :
    AEStronglyMeasurable (fun y => derivDef_60 f y (v y)) (volume.restrict Ω) := by
  have h1 : ContDiffOn ℝ 1 (fun y => fderiv ℝ f y) Ω := hf.fderiv_of_isOpen h_step_hyp_61992 (WithTop.coe_le_coe.2 le_top)
  have h2 : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ f) y) Ω := h1.continuousOn_fderiv_of_isOpen h_step_hyp_61992 le_rfl
  have hD := h2.aestronglyMeasurable (μ := volume) h_step_hyp_61992.measurableSet
  have hc1 : Continuous (fun p : (Space2 n →L[ℝ] Space2 n →L[ℝ] ℝ) × Space2 n => p.1 p.2 p.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  have norm_le_lem_26 : Continuous (fun p : (Space2 n →L[ℝ] Space2 n →L[ℝ] ℝ) × Space2 n => p.1 (I • p.2) (I • p.2)) :=
    (continuous_fst.clm_apply (continuous_snd.const_smul I)).clm_apply (continuous_snd.const_smul I)
  exact ((hc1.add norm_le_lem_26).div_const 4).comp_aestronglyMeasurable (hD.prodMk core_arithmetic_eq_lem_15176)

theorem exp_norm_le_lem_98 (j : Fin n) : ‖(convexMeasureDef_898 j : Space2 n)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = j
  · subst h; simp [convexMeasureDef_898]
  · simp [convexMeasureDef_898, h]

theorem deriv_eq_of_diff_lem_44 {f : Space2 n → ℝ} {y : Space2 n} (hf : DifferentiableAt ℝ f y) :
    fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
  (ofRealCLM.hasFDerivAt.comp y hf.hasFDerivAt).fderiv

theorem deriv_norm_le_of_diff_lem_12 {f : Space2 n → ℝ} {y : Space2 n} (hf : DifferentiableAt ℝ f y) (v : Space2 n) :
    ‖derivDef_8 (fun z => (f z : ℂ)) y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
  have h1 : ‖fderiv ℝ f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := (fderiv ℝ f y).le_opNorm v
  have h2 : ‖fderiv ℝ f y (I • v)‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
    simpa [norm_smul] using (fderiv ℝ f y).le_opNorm (I • v)
  simp only [derivDef_8, deriv_eq_of_diff_lem_44 hf, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  rw [norm_div]
  have h3 := norm_sub_le ((fderiv ℝ f y v : ℂ)) (I * (fderiv ℝ f y (I • v) : ℂ))
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real] at h3
  simp only [Complex.norm_ofNat]
  linarith

theorem deriv_norm_le_of_diff_lem_8 {f : Space2 n → ℝ} {y : Space2 n} (hf : DifferentiableAt ℝ f y) (v : Space2 n) :
    ‖derivDef_32 (fun z => (f z : ℂ)) y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
  have h1 : ‖fderiv ℝ f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := (fderiv ℝ f y).le_opNorm v
  have h2 : ‖fderiv ℝ f y (I • v)‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
    simpa [norm_smul] using (fderiv ℝ f y).le_opNorm (I • v)
  simp only [derivDef_32, deriv_eq_of_diff_lem_44 hf, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  rw [norm_div]
  have h3 := norm_add_le ((fderiv ℝ f y v : ℂ)) (I * (fderiv ℝ f y (I • v) : ℂ))
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real] at h3
  simp only [Complex.norm_ofNat]
  linarith

theorem norm_sum_le_lem_42 (a c : Fin n → ℂ) : ‖∑ j, a j * c j‖ ^ 2 ≤ matrixNormSumDef a * matrixNormSumDef c := by
  unfold matrixNormSumDef
  calc ‖∑ j, a j * c j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖c j‖) ^ 2 := by
        gcongr; exact (norm_sum_le _ _).trans (by simp)
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem norm_le_lem_706 (a c : ℂ) : ‖a - c‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  nlinarith [norm_sub_le a c, norm_nonneg a, norm_nonneg c, norm_nonneg (a - c), sq_nonneg (‖a‖ - ‖c‖)]

theorem norm_le_lem_1186 (v : Space2 n) (l : Fin n) : ‖v l‖ ^ 2 ≤ matrixNormSumDef v := by
  unfold matrixNormSumDef
  exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ l)

theorem integrable_prop_of_measurable_compact_lem {Ω K : Set (Space2 n)} (hK : IsCompact K)
    {f : Space2 n → ℂ} (hf : AEStronglyMeasurable f (volume.restrict Ω)) (h0 : ∀ y ∉ K, f y = 0)
    {g : Space2 n → ℝ} (hg0 : ∀ y, 0 ≤ g y) (hg : ∫⁻ y in Ω, ENNReal.ofReal (g y) ≠ ⊤) {M : ℝ}
    (hfg : ∀ y ∈ K, ‖f y‖ ≤ M * (g y + 1)) : Integrable f (volume.restrict Ω) := by
  refine ⟨hf, ?_⟩
  have hM : ∀ y, ‖f y‖ₑ ≤ ENNReal.ofReal M * (ENNReal.ofReal (g y) + K.indicator 1 y) := by
    intro y
    by_cases hy : y ∈ K
    · rw [← ofReal_norm, indicator_of_mem hy, Pi.one_apply, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (hg0 y) zero_le_one, ← ENNReal.ofReal_mul' (by linarith [hg0 y])]
      exact ENNReal.ofReal_le_ofReal (hfg y hy)
    · simp [h0 y hy]
  have h_le_hyp_10896 : MeasurableSet K := hK.measurableSet
  calc ∫⁻ y, ‖f y‖ₑ ∂(volume.restrict Ω) ≤ ∫⁻ y in Ω, ENNReal.ofReal M *
        (ENNReal.ofReal (g y) + K.indicator 1 y) := lintegral_mono hM
    _ = ENNReal.ofReal M * ((∫⁻ y in Ω, ENNReal.ofReal (g y)) + (volume.restrict Ω) K) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_right' _ ((measurable_one.indicator h_le_hyp_10896).aemeasurable), lintegral_indicator_one h_le_hyp_10896]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hg.lt_top,
        (Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top⟩)

theorem integrable_eq_of_cont_measurable_lem {Ω K : Set (Space2 n)} (h_measurable_hyp_74 : MeasurableSet Ω) (hK : IsCompact K)
    (h_subset_hyp_24 : K ⊆ Ω) {a c : Space2 n → ℂ} {w : Space2 n → ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hw : ContinuousOn w Ω) (hg : ∫⁻ y in Ω, ENNReal.ofReal (‖a y‖ ^ 2 * Real.exp (-w y)) ≠ ⊤)
    (hc : ContinuousOn c Ω) (hc0 : ∀ y ∉ K, c y = 0) : Integrable (fun y => a y * c y) (volume.restrict Ω) := by
  obtain ⟨CoreArithmeticNs966, h_compact_hyp_6⟩ := hK.exists_bound_of_continuousOn (hc.mono h_subset_hyp_24)
  obtain ⟨CoreArithmeticNs1466, h_eq_hyp_8578⟩ := hK.exists_bound_of_continuousOn ((Real.continuous_exp.comp_continuousOn hw).mono h_subset_hyp_24)
  refine integrable_prop_of_measurable_compact_lem hK (ha.mul (hc.aestronglyMeasurable h_measurable_hyp_74)) (fun y hy => by simp [hc0 y hy])
    (g := fun y => ‖a y‖ ^ 2 * Real.exp (-w y)) (fun y => by positivity) hg
    (M := max CoreArithmeticNs966 0 * max CoreArithmeticNs1466 1) (fun y hy => ?_)
  have h1 : ‖c y‖ ≤ max CoreArithmeticNs966 0 := (h_compact_hyp_6 y hy).trans (le_max_left _ _)
  have h2 : Real.exp (w y) ≤ max CoreArithmeticNs1466 1 := by
    have := h_eq_hyp_8578 y hy
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
    exact this.trans (le_max_left _ _)
  have h3 : ‖a y‖ ≤ ‖a y‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖a y‖ - 1), norm_nonneg (a y)]
  have h4 : ‖a y‖ ^ 2 = ‖a y‖ ^ 2 * Real.exp (-w y) * Real.exp (w y) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  have hg0 : 0 ≤ ‖a y‖ ^ 2 * Real.exp (-w y) := by positivity
  have hM1 : 1 ≤ max CoreArithmeticNs1466 1 := le_max_right _ _
  have val_fld_5594 : 0 ≤ max CoreArithmeticNs966 0 := le_max_right _ _
  rw [norm_mul]
  have h5 : ‖a y‖ ≤ ‖a y‖ ^ 2 * Real.exp (-w y) * max CoreArithmeticNs1466 1 + 1 := by
    calc ‖a y‖ ≤ ‖a y‖ ^ 2 + 1 := h3
      _ = ‖a y‖ ^ 2 * Real.exp (-w y) * Real.exp (w y) + 1 := by rw [← h4]
      _ ≤ _ := by gcongr
  calc ‖a y‖ * ‖c y‖ ≤ (‖a y‖ ^ 2 * Real.exp (-w y) * max CoreArithmeticNs1466 1 + 1) * max CoreArithmeticNs966 0 :=
        mul_le_mul h5 h1 (norm_nonneg _) (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hM1 val_fld_5594, mul_nonneg val_fld_5594 hg0]

theorem deriv_eq_zero_of_supp_lem {f : Space2 n → ℂ} {y : Space2 n} (hy : y ∉ tsupport f) :
    fderiv ℝ f y = 0 := by
  rw [notMem_tsupport_iff_eventuallyEq] at hy
  rw [hy.fderiv_eq]; simp

end Arithmetic2.Hyperbolic.ConvexMeasureNs1000
