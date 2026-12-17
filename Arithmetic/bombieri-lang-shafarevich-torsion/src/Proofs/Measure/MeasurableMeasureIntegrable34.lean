import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.MeasurableMeasureNs57

variable {n : ℕ}

theorem measurable_measure_lem_2 {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {f : AuxStruct22 n → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {v : AuxStruct22 n → AuxStruct22 n} (aux_sym_6589 : AEStronglyMeasurable v (volume.restrict Ω)) :
    AEStronglyMeasurable (fun y => aux_sym_3547 f y (v y)) (volume.restrict Ω) := by
  have h1 : ContDiffOn ℝ 1 (fun y => fderiv ℝ f y) Ω := hf.fderiv_of_isOpen h_step_54887 (WithTop.coe_le_coe.2 le_top)
  have h2 : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ f) y) Ω := h1.continuousOn_fderiv_of_isOpen h_step_54887 le_rfl
  have hD := h2.aestronglyMeasurable (μ := volume) h_step_54887.measurableSet
  have hc1 : Continuous (fun p : (AuxStruct22 n →L[ℝ] AuxStruct22 n →L[ℝ] ℝ) × AuxStruct22 n => p.1 p.2 p.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  have aux_sym_514 : Continuous (fun p : (AuxStruct22 n →L[ℝ] AuxStruct22 n →L[ℝ] ℝ) × AuxStruct22 n => p.1 (I • p.2) (I • p.2)) :=
    (continuous_fst.clm_apply (continuous_snd.const_smul I)).clm_apply (continuous_snd.const_smul I)
  exact ((hc1.add aux_sym_514).div_const 4).comp_aestronglyMeasurable (hD.prodMk aux_sym_6589)

theorem norm_le_lem_234 (j : Fin n) : ‖(aux_decl_1015 j : AuxStruct22 n)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = j
  · subst h; simp [aux_decl_1015]
  · simp [aux_decl_1015, h]

theorem complex_deriv_eq_lem_31 {f : AuxStruct22 n → ℝ} {y : AuxStruct22 n} (hf : DifferentiableAt ℝ f y) :
    fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
  (ofRealCLM.hasFDerivAt.comp y hf.hasFDerivAt).fderiv

theorem complex_deriv_le_lem_12 {f : AuxStruct22 n → ℝ} {y : AuxStruct22 n} (hf : DifferentiableAt ℝ f y) (v : AuxStruct22 n) :
    ‖aux_sym_310 (fun z => (f z : ℂ)) y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
  have h1 : ‖fderiv ℝ f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := (fderiv ℝ f y).le_opNorm v
  have h2 : ‖fderiv ℝ f y (I • v)‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
    simpa [norm_smul] using (fderiv ℝ f y).le_opNorm (I • v)
  simp only [aux_sym_310, complex_deriv_eq_lem_31 hf, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  rw [norm_div]
  have h3 := norm_sub_le ((fderiv ℝ f y v : ℂ)) (I * (fderiv ℝ f y (I • v) : ℂ))
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real] at h3
  simp only [Complex.norm_ofNat]
  linarith

theorem complex_deriv_le_lem_11 {f : AuxStruct22 n → ℝ} {y : AuxStruct22 n} (hf : DifferentiableAt ℝ f y) (v : AuxStruct22 n) :
    ‖aux_sym_1609 (fun z => (f z : ℂ)) y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
  have h1 : ‖fderiv ℝ f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := (fderiv ℝ f y).le_opNorm v
  have h2 : ‖fderiv ℝ f y (I • v)‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
    simpa [norm_smul] using (fderiv ℝ f y).le_opNorm (I • v)
  simp only [aux_sym_1609, complex_deriv_eq_lem_31 hf, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  rw [norm_div]
  have h3 := norm_add_le ((fderiv ℝ f y v : ℂ)) (I * (fderiv ℝ f y (I • v) : ℂ))
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real] at h3
  simp only [Complex.norm_ofNat]
  linarith

theorem norm_sum_le_lem_9 (a c : Fin n → ℂ) : ‖∑ j, a j * c j‖ ^ 2 ≤ aux_sym_1914 a * aux_sym_1914 c := by
  unfold aux_sym_1914
  calc ‖∑ j, a j * c j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖c j‖) ^ 2 := by
        gcongr; exact (norm_sum_le _ _).trans (by simp)
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem norm_le_of_complex_lem_120 (a c : ℂ) : ‖a - c‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  nlinarith [norm_sub_le a c, norm_nonneg a, norm_nonneg c, norm_nonneg (a - c), sq_nonneg (‖a‖ - ‖c‖)]

theorem norm_le_lem_319 (v : AuxStruct22 n) (l : Fin n) : ‖v l‖ ^ 2 ≤ aux_sym_1914 v := by
  unfold aux_sym_1914
  exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ l)

theorem measure_integrable_of_measurable_lem {Ω K : Set (AuxStruct22 n)} (hK : IsCompact K)
    {f : AuxStruct22 n → ℂ} (hf : AEStronglyMeasurable f (volume.restrict Ω)) (h0 : ∀ y ∉ K, f y = 0)
    {g : AuxStruct22 n → ℝ} (hg0 : ∀ y, 0 ≤ g y) (hg : ∫⁻ y in Ω, ENNReal.ofReal (g y) ≠ ⊤) {M : ℝ}
    (hfg : ∀ y ∈ K, ‖f y‖ ≤ M * (g y + 1)) : Integrable f (volume.restrict Ω) := by
  refine ⟨hf, ?_⟩
  have hM : ∀ y, ‖f y‖ₑ ≤ ENNReal.ofReal M * (ENNReal.ofReal (g y) + K.indicator 1 y) := by
    intro y
    by_cases hy : y ∈ K
    · rw [← ofReal_norm, indicator_of_mem hy, Pi.one_apply, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (hg0 y) zero_le_one, ← ENNReal.ofReal_mul' (by linarith [hg0 y])]
      exact ENNReal.ofReal_le_ofReal (hfg y hy)
    · simp [h0 y hy]
  have h_step_38958 : MeasurableSet K := hK.measurableSet
  calc ∫⁻ y, ‖f y‖ₑ ∂(volume.restrict Ω) ≤ ∫⁻ y in Ω, ENNReal.ofReal M *
        (ENNReal.ofReal (g y) + K.indicator 1 y) := lintegral_mono hM
    _ = ENNReal.ofReal M * ((∫⁻ y in Ω, ENNReal.ofReal (g y)) + (volume.restrict Ω) K) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_right' _ ((measurable_one.indicator h_step_38958).aemeasurable), lintegral_indicator_one h_step_38958]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hg.lt_top,
        (Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top⟩)

theorem measure_integrable_of_measurable_lem_3 {Ω K : Set (AuxStruct22 n)} (h_step_34121 : MeasurableSet Ω) (hK : IsCompact K)
    (h_step_5514 : K ⊆ Ω) {a c : AuxStruct22 n → ℂ} {w : AuxStruct22 n → ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hw : ContinuousOn w Ω) (hg : ∫⁻ y in Ω, ENNReal.ofReal (‖a y‖ ^ 2 * Real.exp (-w y)) ≠ ⊤)
    (hc : ContinuousOn c Ω) (hc0 : ∀ y ∉ K, c y = 0) : Integrable (fun y => a y * c y) (volume.restrict Ω) := by
  obtain ⟨aux_sym_2428, h_step_10688⟩ := hK.exists_bound_of_continuousOn (hc.mono h_step_5514)
  obtain ⟨aux_sym_3725, h_step_49038⟩ := hK.exists_bound_of_continuousOn ((Real.continuous_exp.comp_continuousOn hw).mono h_step_5514)
  refine measure_integrable_of_measurable_lem hK (ha.mul (hc.aestronglyMeasurable h_step_34121)) (fun y hy => by simp [hc0 y hy])
    (g := fun y => ‖a y‖ ^ 2 * Real.exp (-w y)) (fun y => by positivity) hg
    (M := max aux_sym_2428 0 * max aux_sym_3725 1) (fun y hy => ?_)
  have h1 : ‖c y‖ ≤ max aux_sym_2428 0 := (h_step_10688 y hy).trans (le_max_left _ _)
  have h2 : Real.exp (w y) ≤ max aux_sym_3725 1 := by
    have := h_step_49038 y hy
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
    exact this.trans (le_max_left _ _)
  have h3 : ‖a y‖ ≤ ‖a y‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖a y‖ - 1), norm_nonneg (a y)]
  have h4 : ‖a y‖ ^ 2 = ‖a y‖ ^ 2 * Real.exp (-w y) * Real.exp (w y) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  have hg0 : 0 ≤ ‖a y‖ ^ 2 * Real.exp (-w y) := by positivity
  have hM1 : 1 ≤ max aux_sym_3725 1 := le_max_right _ _
  have aux_sym_9176 : 0 ≤ max aux_sym_2428 0 := le_max_right _ _
  rw [norm_mul]
  have h5 : ‖a y‖ ≤ ‖a y‖ ^ 2 * Real.exp (-w y) * max aux_sym_3725 1 + 1 := by
    calc ‖a y‖ ≤ ‖a y‖ ^ 2 + 1 := h3
      _ = ‖a y‖ ^ 2 * Real.exp (-w y) * Real.exp (w y) + 1 := by rw [← h4]
      _ ≤ _ := by gcongr
  calc ‖a y‖ * ‖c y‖ ≤ (‖a y‖ ^ 2 * Real.exp (-w y) * max aux_sym_3725 1 + 1) * max aux_sym_2428 0 :=
        mul_le_mul h5 h1 (norm_nonneg _) (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hM1 aux_sym_9176, mul_nonneg aux_sym_9176 hg0]

theorem deriv_eq_zero_of_complex_lem {f : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (hy : y ∉ tsupport f) :
    fderiv ℝ f y = 0 := by
  rw [notMem_tsupport_iff_eventuallyEq] at hy
  rw [hy.fderiv_eq]; simp

end aux_sym_5167.AuxNs5459.MeasurableMeasureNs57
