module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPred18

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Manifold



theorem norm_le_lem_1180 {f : ℍ → ℂ} (hf : MDiff f) (z₀ : ℍ) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ z : ℍ, dist z z₀ < δ → ‖f z - f z₀‖ ≤ C * dist z z₀ := by
  have hU : DifferentiableOn ℂ (f ∘ ofComplex) {w : ℂ | 0 < w.im} := mdifferentiable_iff.mp hf
  have val_fld_5610 : ContDiffAt ℂ 1 (f ∘ ofComplex) (z₀ : ℂ) :=
    (hU.contDiffOn isOpen_upperHalfPlaneSet).contDiffAt
      (isOpen_upperHalfPlaneSet.mem_nhds z₀.im_pos)
  obtain ⟨K, t, ht, hK⟩ := val_fld_5610.exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
  have core_arithmetic_eq_of_has_deriv_lem : 0 < z₀.im := z₀.im_pos
  refine ⟨K * (2 * z₀.im), min 1 (ε / (2 * z₀.im)), lt_min one_pos (by positivity), ?_⟩
  intro z hz
  have core_arithmetic_exists_lem_828 : 0 ≤ dist z z₀ := dist_nonneg
  have core_arithmetic_eq_lem_3242 : dist z z₀ < 1 := hz.trans_le (min_le_left _ _)
  have h_lt_hyp_1990 : dist z z₀ < ε / (2 * z₀.im) := hz.trans_le (min_le_right _ _)
  have matrix_linear_eq_lem_5150 : Real.exp (dist z z₀) - 1 ≤ 2 * dist z z₀ := by
    have h := Real.abs_exp_sub_one_le (x := dist z z₀) (by rw [abs_of_nonneg core_arithmetic_exists_lem_828]; exact core_arithmetic_eq_lem_3242.le)
    rw [abs_of_nonneg core_arithmetic_exists_lem_828] at h
    exact (le_abs_self _).trans h
  have h_step_hyp_29906 : dist (z : ℂ) z₀ ≤ 2 * z₀.im * dist z z₀ := by
    calc dist (z : ℂ) z₀ ≤ z₀.im * (Real.exp (dist z z₀) - 1) := dist_coe_le z z₀
      _ ≤ z₀.im * (2 * dist z z₀) := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 core_arithmetic_eq_of_has_deriv_lem.le
      _ = 2 * z₀.im * dist z z₀ := by ring
  have hzt : (z : ℂ) ∈ t := by
    apply hball
    rw [Metric.mem_ball]
    calc dist (z : ℂ) z₀ ≤ 2 * z₀.im * dist z z₀ := h_step_hyp_29906
      _ < 2 * z₀.im * (ε / (2 * z₀.im)) := mul_lt_mul_of_pos_left h_lt_hyp_1990 (by positivity)
      _ = ε := by field_simp
  have h_mem_hyp_1472 : (z₀ : ℂ) ∈ t := hball (Metric.mem_ball_self hε)
  have hL := hK.dist_le_mul (z : ℂ) hzt (z₀ : ℂ) h_mem_hyp_1472
  simp only [Function.comp_apply, ofComplex_apply] at hL
  rw [← dist_eq_norm]
  calc dist (f z) (f z₀) ≤ K * dist (z : ℂ) z₀ := hL
    _ ≤ K * (2 * z₀.im * dist z z₀) := mul_le_mul_of_nonneg_left h_step_hyp_29906 K.coe_nonneg
    _ = K * (2 * z₀.im) * dist z z₀ := by ring

end Corollaries
