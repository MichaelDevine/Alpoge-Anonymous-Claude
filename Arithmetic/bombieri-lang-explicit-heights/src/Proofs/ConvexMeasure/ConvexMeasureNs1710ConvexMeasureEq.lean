import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff Convolution

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1710

variable {n : ℕ} {ρ : Space2 n → ℝ} {f : Space2 n → ℂ}

theorem convex_measure_eq_lem_6574 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (y : Space2 n) :
    IsSuppSubsetPred4 univ (fun x => ((ρ (y - x) : ℝ) : ℂ)) := by
  refine ⟨ofRealCLM.contDiff.comp (hρ.comp (contDiff_const.sub contDiff_id)), ?_, subset_univ _⟩
  have h1 : HasCompactSupport (fun x => ρ (y - x)) := hc.comp_homeomorph (Homeomorph.subLeft y)
  exact h1.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)

theorem integral_eq_lem_148 (y : Space2 n) :
    (ρ ⋆[lsmul ℝ ℝ, volume] f) y = ∫ x, f x * ((ρ (y - x) : ℝ) : ℂ) := by
  rw [convolution_lsmul_swap]
  congr 1
  ext x
  rw [Complex.real_smul, mul_comm]

private theorem deriv_eq_lem_308 (hρ : ContDiff ℝ ∞ ρ) (y x w : Space2 n) :
    fderiv ℝ (fun x => ((ρ (y - x) : ℝ) : ℂ)) x w = -((fderiv ℝ ρ (y - x) w : ℝ) : ℂ) := by
  have hd : HasFDerivAt ρ (fderiv ℝ ρ (y - x)) (y - x) :=
    ((hρ.differentiable (by simp)) (y - x)).hasFDerivAt
  have hs : HasFDerivAt (fun x : Space2 n => y - x) (-ContinuousLinearMap.id ℝ (Space2 n)) x := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) x).const_sub y
  have h : HasFDerivAt (fun x => ((ρ (y - x) : ℝ) : ℂ)) _ x :=
    (ofRealCLM.hasFDerivAt (x := ρ (y - x))).comp x (hd.comp x hs)
  rw [h.fderiv]
  simp

private theorem integrable_eq_of_cont_lem_2 (hf : LocallyIntegrable f volume) {g : Space2 n → ℂ}
    (hg : Continuous g) (hcg : HasCompactSupport g) : Integrable (fun x => f x * g x) := by
  simpa [smul_eq_mul] using hf.integrable_smul_right_of_hasCompactSupport hg hcg

theorem integrable_eq_lem_26 (hf : LocallyIntegrable f volume) {θ : Space2 n → ℂ} (hθ : IsSuppSubsetPred4 univ θ)
    (v : Space2 n) : Integrable (fun x => f x * derivDef_8 θ x v) := by
  have hd : Continuous (fderiv ℝ θ) := hθ.1.continuous_fderiv (by simp)
  refine integrable_eq_of_cont_lem_2 hf ?_ ?_
  · unfold derivDef_8
    fun_prop
  · exact (hθ.2.1.fderiv ℝ).comp_left
      (g := fun T : Space2 n →L[ℝ] ℂ => (T v - I * T (I • v)) / 2) (by simp)

theorem integrable_eq_lem_22 (hf : LocallyIntegrable f volume) {θ : Space2 n → ℂ} (hθ : IsSuppSubsetPred4 univ θ)
    (v : Space2 n) : Integrable (fun x => f x * derivDef_32 θ x v) := by
  have hd : Continuous (fderiv ℝ θ) := hθ.1.continuous_fderiv (by simp)
  refine integrable_eq_of_cont_lem_2 hf ?_ ?_
  · unfold derivDef_32
    fun_prop
  · exact (hθ.2.1.fderiv ℝ).comp_left
      (g := fun T : Space2 n →L[ℝ] ℂ => (T v + I * T (I • v)) / 2) (by simp)

theorem integrable_abs_integral_eq_lem (hf : LocallyIntegrable f volume) {θ : Space2 n → ℂ} (hθ : IsSuppSubsetPred4 univ θ) :
    Integrable (fun x => f x * θ x) :=
  integrable_eq_of_cont_lem_2 hf hθ.1.continuous hθ.2.1

theorem convex_measure_prop_of_integrable_lem (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (ρ ⋆[lsmul ℝ ℝ, volume] f) :=
  hc.contDiff_convolution_left (lsmul ℝ ℝ) hρ hf

private theorem deriv_integral_eq_of_integrable_lem (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y w : Space2 n) :
    fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, volume] f) y w = ∫ x, f x * ((fderiv ℝ ρ (y - x) w : ℝ) : ℂ) := by
  have h_le_hyp_10326 : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
  have hI : ConvolutionExistsAt (fderiv ℝ ρ) f y ((lsmul ℝ ℝ).precompL (Space2 n)) volume :=
    (hc.fderiv ℝ).convolutionExists_left _ (hρ.continuous_fderiv (by simp)) hf y
  rw [(hc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) h_le_hyp_10326 hf y).fderiv, convolution_def,
    ContinuousLinearMap.integral_apply (show Integrable (fun t =>
      (lsmul ℝ ℝ).precompL (Space2 n) (fderiv ℝ ρ t) (f (y - t))) volume from hI)]
  simp only [precompL_apply, lsmul_apply]
  rw [← integral_sub_left_eq_self _ volume y]
  congr 1
  ext x
  rw [sub_sub_cancel, Complex.real_smul, mul_comm]

private theorem integrable_deriv_eq_lem_2 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y w : Space2 n) :
    Integrable (fun x => f x * ((fderiv ℝ ρ (y - x) w : ℝ) : ℂ)) := by
  have hd : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv (by simp)
  refine integrable_eq_of_cont_lem_2 hf (by fun_prop) ?_
  have h1 : HasCompactSupport (fun x => fderiv ℝ ρ (y - x)) :=
    (hc.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft y)
  exact h1.comp_left (g := fun T : Space2 n →L[ℝ] ℝ => ((T w : ℝ) : ℂ)) (by simp)

theorem integral_eq_of_integrable_lem_14 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y v : Space2 n) :
    derivDef_8 (ρ ⋆[lsmul ℝ ℝ, volume] f) y v = -∫ x, f x * derivDef_8 (fun x => ((ρ (y - x) : ℝ) : ℂ)) x v := by
  have ha := integrable_deriv_eq_lem_2 hρ hc hf y v
  have hb := (integrable_deriv_eq_lem_2 hρ hc hf y (I • v)).const_mul I
  unfold derivDef_8
  simp only [deriv_eq_lem_308 hρ, deriv_integral_eq_of_integrable_lem hρ hc hf]
  rw [← integral_const_mul, ← integral_sub ha hb, ← integral_div, ← integral_neg]
  congr 1
  ext x
  ring

theorem integral_eq_of_integrable_lem_22 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y v : Space2 n) :
    derivDef_32 (ρ ⋆[lsmul ℝ ℝ, volume] f) y v = -∫ x, f x * derivDef_32 (fun x => ((ρ (y - x) : ℝ) : ℂ)) x v := by
  have ha := integrable_deriv_eq_lem_2 hρ hc hf y v
  have hb := (integrable_deriv_eq_lem_2 hρ hc hf y (I • v)).const_mul I
  unfold derivDef_32
  simp only [deriv_eq_lem_308 hρ, deriv_integral_eq_of_integrable_lem hρ hc hf]
  rw [← integral_const_mul, ← integral_add ha hb, ← integral_div, ← integral_neg]
  congr 1
  ext x
  ring

theorem convex_measure_eq_zero_of_norm_lem_2 {r R : ℝ} (hρ : ∀ t : Space2 n, r ≤ ‖t‖ → ρ t = 0)
    (hf : ∀ x : Space2 n, R < ‖x‖ → f x = 0) (y : Space2 n) (hy : R + r < ‖y‖) :
    (ρ ⋆[lsmul ℝ ℝ, volume] f) y = 0 := by
  rw [convolution_lsmul]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : r ≤ ‖t‖
  · simp [hρ t ht]
  · have h1 : R < ‖y - t‖ := by
      have := norm_sub_norm_le y t
      linarith [not_le.mp ht]
    simp [hf _ h1]

end Arithmetic2.Hyperbolic.ConvexMeasureNs1710
