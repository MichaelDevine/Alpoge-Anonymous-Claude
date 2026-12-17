import Mathlib
import Proofs.Calculus.ComplexDerivDist5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.K

open Metric Set Module

noncomputable section

namespace aux_sym_8014

open aux_sym_2033

theorem aux_decl_390 (e : ℂ) : (-(complexDef_343 / 3) * e).im = -(2 * Real.pi / 3) * e.re ∧
    (-(complexDef_343 / 3) * e).re = 2 * Real.pi / 3 * e.im ∧ (complexDef_343 / 6 * e).im = Real.pi / 3 * e.re := by
  simp only [complexDef_343]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> first | ring1 | (ring_nf; simp)

theorem aux_decl_53 (h0 : aux_sym_9461) {z : ℂ} (h : 12 ≤ z.im) :
    aux_sym_8567 z ≠ 0 ∧ aux_sym_1855 z ≠ 0 ∧ aux_decl_48 z ≠ 0 ∧ aux_decl_48 z * aux_sym_9820 z = 1 ∧ aux_sym_8567 z * aux_sym_8244 z * aux_sym_9820 z = aux_sym_3783 z / aux_sym_1855 z ∧
    9 / 10 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ≤ ‖aux_sym_8567 z‖ ∧ ‖aux_sym_8567 z‖ ≤ 11 / 10 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ∧
    4 / 5 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 2 ≤ ‖aux_sym_9820 z‖ ∧ ‖aux_sym_9820 z‖ ≤ 13 / 10 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 2 ∧
    ‖aux_sym_2418 z - 1‖ ≤ 120 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 6 ∧ ‖aux_sym_3783 z / aux_sym_1855 z - 1‖ ≤ 3800 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 6 ∧
    ‖aux_sym_8567 z * (aux_sym_74 z - aux_sym_8244 z * aux_sym_9820 z)‖ ≤ 4000 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 6 := by
  obtain ⟨a1, a2, a3, s1, s2, -⟩ := aux_sym_6827 h0 h
  have q := norm_le_of_complex_lem_185 h
  set E := ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ with hE
  have aux_sym_5432 : 0 < E := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have s0 : aux_sym_8567 z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  have aux_sym_9284 : 0 ≤ E ^ 6 := by positivity
  have ql := norm_le_of_complex_lem_109 a2
  have aux_sym_7115 := norm_le_of_complex_lem_83 a2
  have h_step_38708 : 99 / 100 ≤ ‖aux_sym_1855 z‖ := by linarith
  have h_step_3429 : ‖aux_sym_1855 z‖ ≤ 101 / 100 := by linarith
  have aux_sym_521 : 0 < ‖aux_sym_1855 z‖ := by linarith
  have q0 : aux_sym_1855 z ≠ 0 := norm_pos_iff.1 aux_sym_521
  have aux_sym_6713 : aux_decl_48 z ≠ 0 := div_ne_zero q0 (pow_ne_zero 2 s0)
  have hc : aux_decl_48 z * aux_sym_9820 z = 1 := mul_inv_cancel₀ aux_sym_6713
  have aux_sym_3395 : aux_sym_9820 z = aux_sym_8567 z ^ 2 / aux_sym_1855 z := by simp only [aux_sym_9820, aux_decl_48, inv_div]
  have hsg : aux_sym_8567 z * aux_sym_8244 z * aux_sym_9820 z = aux_sym_3783 z / aux_sym_1855 z := by
    rw [aux_sym_3395]
    simp only [aux_sym_8244]
    field_simp
  have nz : ‖aux_sym_9820 z‖ = ‖aux_sym_8567 z‖ ^ 2 / ‖aux_sym_1855 z‖ := by rw [aux_sym_3395, norm_div, norm_pow]
  have d : ‖aux_sym_3783 z / aux_sym_1855 z - 1‖ ≤ 3800 * E ^ 6 := by
    have e1 : aux_sym_3783 z / aux_sym_1855 z - 1 = ((aux_sym_3783 z - 1) - (aux_sym_1855 z - 1)) / aux_sym_1855 z := by field_simp; ring
    rw [e1, norm_div, div_le_iff₀ aux_sym_521]
    have := norm_sub_le (aux_sym_3783 z - 1) (aux_sym_1855 z - 1)
    have := mul_le_mul_of_nonneg_left h_step_38708 (by positivity : (0 : ℝ) ≤ 3800 * E ^ 6)
    linarith
  have hP : aux_sym_8567 z * (aux_sym_74 z - aux_sym_8244 z * aux_sym_9820 z) = aux_sym_2418 z - aux_sym_3783 z / aux_sym_1855 z := by
    rw [mul_sub, ← mul_assoc, hsg]
    simp only [aux_sym_74]
    field_simp
  have sl2 := pow_le_pow_left₀ (by positivity) s1 2
  have aux_sym_8936 := pow_le_pow_left₀ (by positivity) s2 2
  rw [mul_pow] at sl2 aux_sym_8936
  norm_num at sl2 aux_sym_8936
  refine ⟨s0, q0, aux_sym_6713, hc, hsg, s1, s2, ?_, ?_, a1, d, ?_⟩
  · rw [nz, le_div_iff₀ aux_sym_521]
    have := mul_le_mul_of_nonneg_left h_step_3429 (by positivity : (0 : ℝ) ≤ 4 / 5 * E ^ 2)
    linarith
  · rw [nz, div_le_iff₀ aux_sym_521]
    have := mul_le_mul_of_nonneg_left h_step_38708 (by positivity : (0 : ℝ) ≤ 13 / 10 * E ^ 2)
    linarith
  · rw [hP]
    have := norm_sub_le (aux_sym_2418 z - 1) (aux_sym_3783 z / aux_sym_1855 z - 1)
    rw [show aux_sym_2418 z - 1 - (aux_sym_3783 z / aux_sym_1855 z - 1) = aux_sym_2418 z - aux_sym_3783 z / aux_sym_1855 z by ring] at this
    linarith

end aux_sym_8014

end

end AuxNs1566.K
