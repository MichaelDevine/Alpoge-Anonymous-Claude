import Mathlib
import Proofs.Matrix.MatrixComplexDerivLe8

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.K

open Metric Set Module

noncomputable section

namespace aux_sym_8014

open aux_sym_2033

theorem eq_of_complex_lem_550 (z : ℂ) : (z / 6).im = z.im / 6 := by simp

theorem norm_eq_of_complex_lem_11 (z : ℂ) : ‖aux_sym_1422.aux_sym_2758 z‖ = ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 6 := by
  rw [norm_eq_lem_101, norm_eq_lem_101, ← Real.exp_nat_mul, eq_of_complex_lem_550]
  congr 1
  push_cast
  ring

theorem norm_le_of_complex_lem_96 {z : ℂ} (h : 12 ≤ z.im) : ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ≤ 1 / 10 ^ 5 := by
  rw [norm_eq_lem_101, Real.exp_neg, inv_eq_one_div, eq_of_complex_lem_550]
  apply one_div_le_one_div_of_le (by norm_num)
  have e1 : Real.exp 12 ≤ Real.exp (2 * Real.pi * (z.im / 6)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  have e2 : (27 / 10 : ℝ) ^ 12 ≤ Real.exp 1 ^ 12 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 12
  rw [Real.exp_one_pow] at e2
  have aux_sym_7858 : ((12 : ℕ) : ℝ) = 12 := by norm_num
  rw [aux_sym_7858] at e2
  have aux_sym_755 : (10 : ℝ) ^ 5 ≤ (27 / 10) ^ 12 := by norm_num
  linarith

theorem aux_sym_4653 {z : ℂ} (h : 12 ≤ z.im) : z.im * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ≤ 1 / 72 := by
  have aux_sym_3129 : (0 : ℝ) ≤ z.im := by linarith
  have e1 : ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ≤ Real.exp (-z.im) := by
    rw [norm_eq_lem_101, eq_of_complex_lem_550]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  have e2 := Real.pow_div_factorial_le_exp z.im aux_sym_3129 4
  have f : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [f] at e2
  have aux_sym_7858 : Real.exp (-z.im) * Real.exp z.im = 1 := by rw [← Real.exp_add]; simp
  have p := Real.exp_pos (-z.im)
  have k : z.im ^ 4 * Real.exp (-z.im) ≤ 24 := by
    have a := mul_le_mul_of_nonneg_left e2 p.le
    have b : z.im ^ 4 * Real.exp (-z.im) = 24 * (Real.exp (-z.im) * (z.im ^ 4 / 24)) := by ring
    rw [b]
    nlinarith
  have h_step_28263 : (1728 : ℝ) ≤ z.im ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12) h 3
    norm_num at this
    linarith
  have aux_sym_5555 : z.im * Real.exp (-z.im) ≤ 1 / 72 := by
    have a := mul_le_mul_of_nonneg_left h_step_28263 (mul_nonneg aux_sym_3129 p.le)
    nlinarith
  have := mul_le_mul_of_nonneg_left e1 aux_sym_3129
  linarith

theorem aux_sym_6827 (h0 : aux_sym_9461) {z : ℂ} (h : 12 ≤ z.im) :
    ‖aux_sym_2418 z - 1‖ ≤ 120 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 6 ∧ ‖aux_sym_1855 z - 1‖ ≤ 1200 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 6 ∧
    ‖aux_sym_3783 z - 1‖ ≤ 2520 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 6 ∧ 9 / 10 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ≤ ‖aux_sym_8567 z‖ ∧
    ‖aux_sym_8567 z‖ ≤ 11 / 10 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ∧ ‖aux_sym_8567 z / aux_sym_1422.aux_sym_2758 (z / 6) - 1‖ ≤ 10 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 6 := by
  obtain ⟨a1, a2, a3, aux_sym_6438⟩ := h0.2 z (by linarith)
  rw [norm_eq_of_complex_lem_11] at a1 a2 a3 aux_sym_6438
  have aux_sym_5432 := norm_nonneg (aux_sym_1422.aux_sym_2758 (z / 6))
  have q : 10 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 6 ≤ 1 / 10 := by
    have := pow_le_pow_left₀ aux_sym_5432 (norm_le_of_complex_lem_96 h) 6
    norm_num at this
    linarith
  have t0 : aux_sym_1422.aux_sym_2758 (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have aux_sym_4847 : ‖aux_sym_8567 z‖ = ‖aux_sym_8567 z / aux_sym_1422.aux_sym_2758 (z / 6)‖ * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ := by
    rw [← norm_mul, div_mul_cancel₀ _ t0]
  have aux_sym_8407 := norm_le_of_complex_lem_83 aux_sym_6438
  have aux_sym_6691 := norm_le_of_complex_lem_109 aux_sym_6438
  refine ⟨a1, a2, a3, ?_, ?_, aux_sym_6438⟩
  · rw [aux_sym_4847]; exact mul_le_mul_of_nonneg_right (by linarith) aux_sym_5432
  · rw [aux_sym_4847]; exact mul_le_mul_of_nonneg_right (by linarith) aux_sym_5432

theorem norm_le_of_complex_lem_185 {z : ℂ} (h : 12 ≤ z.im) : ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 30 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_complex_lem_96 h) 6
  norm_num at this ⊢
  linarith

def aux_sym_4184 (z : ℂ) : ℂ := aux_decl_48 z * aux_sym_1422.aux_sym_2758 (z / 6) ^ 2

theorem aux_lem_311 (z : ℂ) : HasDerivAt (fun w => aux_sym_1422.aux_sym_2758 (w / 6)) (aux_sym_1422.aux_sym_2758 (z / 6) * (complexDef_343 / 6)) z := by
  have k : HasDerivAt (fun w => aux_sym_1422.aux_sym_2758 (w / 6)) (Complex.exp (complexDef_343 * (z / 6)) * (complexDef_343 * (1 / 6))) z :=
    (((hasDerivAt_id z).div_const (6 : ℂ)).const_mul complexDef_343).cexp
  exact k.congr_deriv (by rw [show Complex.exp (complexDef_343 * (z / 6)) = aux_sym_1422.aux_sym_2758 (z / 6) from rfl]; ring)

theorem norm_le_of_complex_lem_106 (h0 : aux_sym_9461) {z : ℂ} (h : 12 ≤ z.im) : ‖aux_sym_4184 z - 1‖ ≤ 1 / 100 := by
  obtain ⟨-, a2, -, s1, -, aux_sym_6438⟩ := aux_sym_6827 h0 h
  have q := norm_le_of_complex_lem_185 h
  have t0 : aux_sym_1422.aux_sym_2758 (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have aux_sym_10280 : 0 < ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ := norm_pos_iff.2 t0
  have s0 : aux_sym_8567 z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  set s := aux_sym_8567 z / aux_sym_1422.aux_sym_2758 (z / 6) with hs
  have sl := norm_le_of_complex_lem_109 aux_sym_6438
  have sh := norm_le_of_complex_lem_83 aux_sym_6438
  have h_step_26275 : s ≠ 0 := div_ne_zero s0 t0
  have e : aux_sym_4184 z - 1 = (aux_sym_1855 z - 1 - (s - 1) * (s + 1)) / s ^ 2 := by
    simp only [aux_sym_4184, aux_decl_48, hs]
    field_simp
    ring
  rw [e, norm_div, norm_pow]
  have n1 : ‖s + 1‖ ≤ 3 := by
    have := norm_add_le (s - 1) 2
    rw [show s - 1 + 2 = s + 1 by ring] at this
    simp only [Complex.norm_ofNat] at this
    linarith
  have aux_sym_6544 : ‖aux_sym_1855 z - 1 - (s - 1) * (s + 1)‖ ≤ 1230 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 6 := by
    have := norm_sub_le (aux_sym_1855 z - 1) ((s - 1) * (s + 1))
    rw [norm_mul] at this
    nlinarith [norm_nonneg (s - 1), norm_nonneg (s + 1)]
  have aux_sym_1186 : (81 / 100 : ℝ) ≤ ‖s‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem deriv_of_complex_lem_32 (h0 : aux_sym_9461) {z : ℂ} (hz : z ∈ aux_sym_1422.AuxNs14) :
    HasDerivAt aux_sym_4184 (complexDef_343 / 3 * aux_sym_1422.aux_sym_2758 (z / 6) ^ 2 * (aux_decl_48 z - aux_sym_8567 z * aux_sym_8244 z)) z := by
  obtain ⟨-, -, -, -, -, d2, -⟩ := h0.1 z hz
  have k := d2.mul ((aux_lem_311 z).pow 2)
  refine k.congr_deriv ?_
  simp only [Nat.cast_ofNat, Pi.pow_apply]
  ring

theorem norm_le_of_complex_lem_7 (h0 : aux_sym_9461) {z : ℂ} (h : 12 ≤ z.im) :
    ‖complexDef_343 / 3 * aux_sym_1422.aux_sym_2758 (z / 6) ^ 2 * (aux_decl_48 z - aux_sym_8567 z * aux_sym_8244 z)‖ ≤ 1 / 10 ^ 20 := by
  obtain ⟨-, a2, a3, s1, -, aux_sym_6438⟩ := aux_sym_6827 h0 h
  have q := norm_le_of_complex_lem_185 h
  have t0 : aux_sym_1422.aux_sym_2758 (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have aux_sym_10280 : 0 < ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ := norm_pos_iff.2 t0
  have s0 : aux_sym_8567 z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  set s := aux_sym_8567 z / aux_sym_1422.aux_sym_2758 (z / 6) with hs
  have sl := norm_le_of_complex_lem_109 aux_sym_6438
  have h_step_26275 : s ≠ 0 := div_ne_zero s0 t0
  have e : complexDef_343 / 3 * aux_sym_1422.aux_sym_2758 (z / 6) ^ 2 * (aux_decl_48 z - aux_sym_8567 z * aux_sym_8244 z) = complexDef_343 / 3 * ((aux_sym_1855 z - 1) - (aux_sym_3783 z - 1)) / s ^ 2 := by
    simp only [aux_decl_48, aux_sym_8244, hs]
    field_simp
    ring
  rw [e, norm_div, norm_mul, norm_pow, norm_div]
  simp only [Complex.norm_ofNat]
  have aux_sym_6544 : ‖(aux_sym_1855 z - 1) - (aux_sym_3783 z - 1)‖ ≤ 3720 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 6 :=
    (norm_sub_le _ _).trans (by linarith)
  have aux_sym_1186 : (81 / 100 : ℝ) ≤ ‖s‖ ^ 2 := by nlinarith
  have t := norm_le_lem_99
  rw [div_le_iff₀ (by linarith)]
  have := mul_le_mul t aux_sym_6544 (norm_nonneg _) (by linarith [norm_nonneg complexDef_343])
  nlinarith [norm_nonneg ((aux_sym_1855 z - 1) - (aux_sym_3783 z - 1))]

end aux_sym_8014

end

end AuxNs1566.K
