module
public import Proofs.NumberField.NumberFieldMatrixAlgHom2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Manifold



theorem dist_norm_le_of_complex_lem_6 {f : ℍ → ℂ} (hf : MDiff f) (z₀ : ℍ) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ z : ℍ, dist z z₀ < δ → ‖f z - f z₀‖ ≤ C * dist z z₀ := by
  have hU : DifferentiableOn ℂ (f ∘ ofComplex) {w : ℂ | 0 < w.im} := mdifferentiable_iff.mp hf
  have aux_sym_9197 : ContDiffAt ℂ 1 (f ∘ ofComplex) (z₀ : ℂ) :=
    (hU.contDiffOn isOpen_upperHalfPlaneSet).contDiffAt
      (isOpen_upperHalfPlaneSet.mem_nhds z₀.im_pos)
  obtain ⟨K, t, ht, hK⟩ := aux_sym_9197.exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
  have aux_sym_6739 : 0 < z₀.im := z₀.im_pos
  refine ⟨K * (2 * z₀.im), min 1 (ε / (2 * z₀.im)), lt_min one_pos (by positivity), ?_⟩
  intro z hz
  have aux_sym_6653 : 0 ≤ dist z z₀ := dist_nonneg
  have aux_sym_1538 : dist z z₀ < 1 := hz.trans_le (min_le_left _ _)
  have h_step_47987 : dist z z₀ < ε / (2 * z₀.im) := hz.trans_le (min_le_right _ _)
  have aux_sym_4200 : Real.exp (dist z z₀) - 1 ≤ 2 * dist z z₀ := by
    have h := Real.abs_exp_sub_one_le (x := dist z z₀) (by rw [abs_of_nonneg aux_sym_6653]; exact aux_sym_1538.le)
    rw [abs_of_nonneg aux_sym_6653] at h
    exact (le_abs_self _).trans h
  have h_step_26406 : dist (z : ℂ) z₀ ≤ 2 * z₀.im * dist z z₀ := by
    calc dist (z : ℂ) z₀ ≤ z₀.im * (Real.exp (dist z z₀) - 1) := dist_coe_le z z₀
      _ ≤ z₀.im * (2 * dist z z₀) := mul_le_mul_of_nonneg_left aux_sym_4200 aux_sym_6739.le
      _ = 2 * z₀.im * dist z z₀ := by ring
  have hzt : (z : ℂ) ∈ t := by
    apply hball
    rw [Metric.mem_ball]
    calc dist (z : ℂ) z₀ ≤ 2 * z₀.im * dist z z₀ := h_step_26406
      _ < 2 * z₀.im * (ε / (2 * z₀.im)) := mul_lt_mul_of_pos_left h_step_47987 (by positivity)
      _ = ε := by field_simp
  have h_step_18192 : (z₀ : ℂ) ∈ t := hball (Metric.mem_ball_self hε)
  have hL := hK.dist_le_mul (z : ℂ) hzt (z₀ : ℂ) h_step_18192
  simp only [Function.comp_apply, ofComplex_apply] at hL
  rw [← dist_eq_norm]
  calc dist (f z) (f z₀) ≤ K * dist (z : ℂ) z₀ := hL
    _ ≤ K * (2 * z₀.im * dist z z₀) := mul_le_mul_of_nonneg_left h_step_26406 K.coe_nonneg
    _ = K * (2 * z₀.im) * dist z z₀ := by ring

end AuxNs3019
