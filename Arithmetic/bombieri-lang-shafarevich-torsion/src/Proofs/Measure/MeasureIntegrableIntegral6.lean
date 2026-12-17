import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff Convolution

namespace aux_sym_5167.AuxNs5459.MeasureIntegrableNs40

variable {n : ℕ} {ρ : AuxStruct22 n → ℝ} {f : AuxStruct22 n → ℂ}

theorem complex_lem_337 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (y : AuxStruct22 n) :
    auxDef_8083 univ (fun x => ((ρ (y - x) : ℝ) : ℂ)) := by
  refine ⟨ofRealCLM.contDiff.comp (hρ.comp (contDiff_const.sub contDiff_id)), ?_, subset_univ _⟩
  have h1 : HasCompactSupport (fun x => ρ (y - x)) := hc.comp_homeomorph (Homeomorph.subLeft y)
  exact h1.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)

theorem measure_integral_eq_lem_2 (y : AuxStruct22 n) :
    (ρ ⋆[lsmul ℝ ℝ, volume] f) y = ∫ x, f x * ((ρ (y - x) : ℝ) : ℂ) := by
  rw [convolution_lsmul_swap]
  congr 1
  ext x
  rw [Complex.real_smul, mul_comm]

private theorem complex_deriv_eq_lem_21 (hρ : ContDiff ℝ ∞ ρ) (y x w : AuxStruct22 n) :
    fderiv ℝ (fun x => ((ρ (y - x) : ℝ) : ℂ)) x w = -((fderiv ℝ ρ (y - x) w : ℝ) : ℂ) := by
  have hd : HasFDerivAt ρ (fderiv ℝ ρ (y - x)) (y - x) :=
    ((hρ.differentiable (by simp)) (y - x)).hasFDerivAt
  have hs : HasFDerivAt (fun x : AuxStruct22 n => y - x) (-ContinuousLinearMap.id ℝ (AuxStruct22 n)) x := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) x).const_sub y
  have h : HasFDerivAt (fun x => ((ρ (y - x) : ℝ) : ℂ)) _ x :=
    (ofRealCLM.hasFDerivAt (x := ρ (y - x))).comp x (hd.comp x hs)
  rw [h.fderiv]
  simp

private theorem integrable_of_measure_complex_lem_2 (hf : LocallyIntegrable f volume) {g : AuxStruct22 n → ℂ}
    (hg : Continuous g) (hcg : HasCompactSupport g) : Integrable (fun x => f x * g x) := by
  simpa [smul_eq_mul] using hf.integrable_smul_right_of_hasCompactSupport hg hcg

theorem integrable_of_measure_complex_lem (hf : LocallyIntegrable f volume) {θ : AuxStruct22 n → ℂ} (hθ : auxDef_8083 univ θ)
    (v : AuxStruct22 n) : Integrable (fun x => f x * aux_sym_310 θ x v) := by
  have hd : Continuous (fderiv ℝ θ) := hθ.1.continuous_fderiv (by simp)
  refine integrable_of_measure_complex_lem_2 hf ?_ ?_
  · unfold aux_sym_310
    fun_prop
  · exact (hθ.2.1.fderiv ℝ).comp_left
      (g := fun T : AuxStruct22 n →L[ℝ] ℂ => (T v - I * T (I • v)) / 2) (by simp)

theorem integrable_of_complex_lem (hf : LocallyIntegrable f volume) {θ : AuxStruct22 n → ℂ} (hθ : auxDef_8083 univ θ)
    (v : AuxStruct22 n) : Integrable (fun x => f x * aux_sym_1609 θ x v) := by
  have hd : Continuous (fderiv ℝ θ) := hθ.1.continuous_fderiv (by simp)
  refine integrable_of_measure_complex_lem_2 hf ?_ ?_
  · unfold aux_sym_1609
    fun_prop
  · exact (hθ.2.1.fderiv ℝ).comp_left
      (g := fun T : AuxStruct22 n →L[ℝ] ℂ => (T v + I * T (I • v)) / 2) (by simp)

theorem aux_sym_75 (hf : LocallyIntegrable f volume) {θ : AuxStruct22 n → ℂ} (hθ : auxDef_8083 univ θ) :
    Integrable (fun x => f x * θ x) :=
  integrable_of_measure_complex_lem_2 hf hθ.1.continuous hθ.2.1

theorem measure_lem_3 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (ρ ⋆[lsmul ℝ ℝ, volume] f) :=
  hc.contDiff_convolution_left (lsmul ℝ ℝ) hρ hf

private theorem measure_integral_eq_lem_4 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y w : AuxStruct22 n) :
    fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, volume] f) y w = ∫ x, f x * ((fderiv ℝ ρ (y - x) w : ℝ) : ℂ) := by
  have h_step_36804 : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
  have hI : ConvolutionExistsAt (fderiv ℝ ρ) f y ((lsmul ℝ ℝ).precompL (AuxStruct22 n)) volume :=
    (hc.fderiv ℝ).convolutionExists_left _ (hρ.continuous_fderiv (by simp)) hf y
  rw [(hc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) h_step_36804 hf y).fderiv, convolution_def,
    ContinuousLinearMap.integral_apply (show Integrable (fun t =>
      (lsmul ℝ ℝ).precompL (AuxStruct22 n) (fderiv ℝ ρ t) (f (y - t))) volume from hI)]
  simp only [precompL_apply, lsmul_apply]
  rw [← integral_sub_left_eq_self _ volume y]
  congr 1
  ext x
  rw [sub_sub_cancel, Complex.real_smul, mul_comm]

private theorem integrable_complex_of_measure_lem (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y w : AuxStruct22 n) :
    Integrable (fun x => f x * ((fderiv ℝ ρ (y - x) w : ℝ) : ℂ)) := by
  have hd : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv (by simp)
  refine integrable_of_measure_complex_lem_2 hf (by fun_prop) ?_
  have h1 : HasCompactSupport (fun x => fderiv ℝ ρ (y - x)) :=
    (hc.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft y)
  exact h1.comp_left (g := fun T : AuxStruct22 n →L[ℝ] ℝ => ((T w : ℝ) : ℂ)) (by simp)

theorem measure_integral_eq_lem_3 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y v : AuxStruct22 n) :
    aux_sym_310 (ρ ⋆[lsmul ℝ ℝ, volume] f) y v = -∫ x, f x * aux_sym_310 (fun x => ((ρ (y - x) : ℝ) : ℂ)) x v := by
  have ha := integrable_complex_of_measure_lem hρ hc hf y v
  have hb := (integrable_complex_of_measure_lem hρ hc hf y (I • v)).const_mul I
  unfold aux_sym_310
  simp only [complex_deriv_eq_lem_21 hρ, measure_integral_eq_lem_4 hρ hc hf]
  rw [← integral_const_mul, ← integral_sub ha hb, ← integral_div, ← integral_neg]
  congr 1
  ext x
  ring

theorem measure_integral_eq_lem_5 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y v : AuxStruct22 n) :
    aux_sym_1609 (ρ ⋆[lsmul ℝ ℝ, volume] f) y v = -∫ x, f x * aux_sym_1609 (fun x => ((ρ (y - x) : ℝ) : ℂ)) x v := by
  have ha := integrable_complex_of_measure_lem hρ hc hf y v
  have hb := (integrable_complex_of_measure_lem hρ hc hf y (I • v)).const_mul I
  unfold aux_sym_1609
  simp only [complex_deriv_eq_lem_21 hρ, measure_integral_eq_lem_4 hρ hc hf]
  rw [← integral_const_mul, ← integral_add ha hb, ← integral_div, ← integral_neg]
  congr 1
  ext x
  ring

theorem measure_eq_zero_of_norm_lem_2 {r R : ℝ} (hρ : ∀ t : AuxStruct22 n, r ≤ ‖t‖ → ρ t = 0)
    (hf : ∀ x : AuxStruct22 n, R < ‖x‖ → f x = 0) (y : AuxStruct22 n) (hy : R + r < ‖y‖) :
    (ρ ⋆[lsmul ℝ ℝ, volume] f) y = 0 := by
  rw [convolution_lsmul]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : r ≤ ‖t‖
  · simp [hρ t ht]
  · have h1 : R < ‖y - t‖ := by
      have := norm_sub_norm_le y t
      linarith [not_le.mp ht]
    simp [hf _ h1]

end aux_sym_5167.AuxNs5459.MeasureIntegrableNs40
