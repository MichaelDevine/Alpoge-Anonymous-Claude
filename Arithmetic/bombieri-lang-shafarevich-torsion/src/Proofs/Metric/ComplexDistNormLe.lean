import Mathlib
import Proofs.Metric.ComplexDistNormEq2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.K

open Metric Set Module

noncomputable section

namespace aux_sym_8014

open aux_sym_2033

theorem aux_sym_8801 (h0 : aux_sym_9461) {z : ℂ} (h1 : 12 ≤ z.im) :
    0 < ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ∧ ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ≤ 1 / 10 ^ 5 ∧ z.im * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ≤ 1 / 72 ∧
    16 / 25 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 4 ≤ ‖aux_sym_9820 z‖ ^ 2 ∧ ‖aux_sym_9820 z‖ ^ 2 ≤ 169 / 100 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 4 ∧
    ‖aux_sym_9820 z‖ ^ 2 ≤ 1 ∧ ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 9 * ‖aux_sym_9820 z‖ ^ 2 ∧
    ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 5 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 5 ∧ ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 2 ≤ 1 / 10 ^ 10 ∧
    ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 4 ≤ 1 / 10 ^ 20 := by
  obtain ⟨-, -, -, -, -, -, -, aux_sym_7014, aux_sym_619, -⟩ := aux_decl_53 h0 h1
  have aux_sym_991 := norm_le_of_complex_lem_96 h1
  have aux_sym_4653 := aux_sym_4653 h1
  set E := ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ with hE
  have aux_sym_5432 : 0 < E := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have E2 : E ^ 2 ≤ 1 / 10 ^ 10 := by
    have := pow_le_pow_left₀ aux_sym_5432.le aux_sym_991 2
    norm_num at this ⊢
    linarith
  have aux_sym_6929 : E ^ 4 ≤ 1 / 10 ^ 20 := by
    have := pow_le_pow_left₀ aux_sym_5432.le aux_sym_991 4
    norm_num at this ⊢
    linarith
  have aux_sym_1545 : 16 / 25 * E ^ 4 ≤ ‖aux_sym_9820 z‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) aux_sym_7014 2
    rw [mul_pow, ← pow_mul] at this
    norm_num at this ⊢
    linarith
  have aux_sym_10014 : ‖aux_sym_9820 z‖ ^ 2 ≤ 169 / 100 * E ^ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) aux_sym_619 2
    rw [mul_pow, ← pow_mul] at this
    norm_num at this ⊢
    linarith
  have aux_sym_2117 : E ^ 6 ≤ 1 / 10 ^ 9 * ‖aux_sym_9820 z‖ ^ 2 := by
    have aux_sym_8197 : E ^ 6 = E ^ 2 * E ^ 4 := by ring
    have k := mul_le_mul_of_nonneg_right E2 (by positivity : (0 : ℝ) ≤ E ^ 4)
    have h_step_35339 : 0 ≤ E ^ 4 := by positivity
    linarith
  have h_step_43740 : E ^ 6 ≤ 1 / 10 ^ 5 * E ^ 5 := by
    have aux_sym_8197 : E ^ 6 = E * E ^ 5 := by ring
    have := mul_le_mul_of_nonneg_right aux_sym_991 (by positivity : (0 : ℝ) ≤ E ^ 5)
    linarith
  exact ⟨aux_sym_5432, aux_sym_991, aux_sym_4653, aux_sym_1545, aux_sym_10014, by linarith, aux_sym_2117, h_step_43740, E2, aux_sym_6929⟩

theorem aux_sym_3384 (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) : ‖z - (a : ℂ)‖ ≤ 1 + z.im := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  rw [abs_of_pos (show 0 < z.im by linarith)]
  linarith

theorem norm_le_of_complex_lem_126 (h0 : aux_sym_9461) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖(aux_sym_74 z - aux_sym_8244 z * aux_sym_9820 z) * (aux_decl_48 z * aux_decl_48 z)‖ < 1 ∧ ‖(z - a) * aux_sym_8567 z * (aux_sym_9820 z * aux_sym_9820 z)‖ ≤ 1 / 4 := by
  obtain ⟨s0, q0, aux_sym_6713, hc, hsg, s1, s2, aux_sym_7014, aux_sym_619, a1, dl, pb⟩ := aux_decl_53 h0 h1
  obtain ⟨aux_sym_5432, aux_sym_991, aux_sym_4653, aux_sym_1545, aux_sym_10014, n1, aux_sym_2117, h_step_43740, E2, aux_sym_6929⟩ := aux_sym_8801 h0 h1
  have aux_sym_10669 := aux_sym_3384 a h1 h2
  set E := ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ with hE
  have n0 : 0 ≤ ‖aux_sym_9820 z‖ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have p1 : ‖(aux_sym_74 z - aux_sym_8244 z * aux_sym_9820 z) * (aux_decl_48 z * aux_decl_48 z)‖ * (‖aux_sym_8567 z‖ * ‖aux_sym_9820 z‖ ^ 2) =
        ‖aux_sym_8567 z * (aux_sym_74 z - aux_sym_8244 z * aux_sym_9820 z)‖ := by
      rw [← norm_pow, ← norm_mul, ← norm_mul]
      congr 1
      linear_combination (aux_sym_8567 z * (aux_sym_74 z - aux_sym_8244 z * aux_sym_9820 z) * (aux_decl_48 z * aux_sym_9820 z + 1)) * hc
    have m1 : 576 / 1000 * E ^ 5 ≤ ‖aux_sym_8567 z‖ * ‖aux_sym_9820 z‖ ^ 2 := by
      have := mul_le_mul s1 aux_sym_1545 (by positivity) (norm_nonneg _)
      have aux_sym_6595 : 9 / 10 * E * (16 / 25 * E ^ 4) = 576 / 1000 * E ^ 5 := by ring
      linarith
    have aux_sym_3065 : 0 < E ^ 5 := by positivity
    by_contra k
    push Not at k
    have := mul_le_mul_of_nonneg_right k (by positivity : (0 : ℝ) ≤ ‖aux_sym_8567 z‖ * ‖aux_sym_9820 z‖ ^ 2)
    linarith
  · have p2 : ‖(z - a) * aux_sym_8567 z * (aux_sym_9820 z * aux_sym_9820 z)‖ = ‖z - (a : ℂ)‖ * ‖aux_sym_8567 z‖ * ‖aux_sym_9820 z‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, sq]
    rw [p2]
    have aux_sym_5336 : ‖z - (a : ℂ)‖ * ‖aux_sym_8567 z‖ ≤ (1 + z.im) * (11 / 10 * E) :=
      mul_le_mul aux_sym_10669 s2 (norm_nonneg _) (by linarith)
    have aux_sym_5555 : (1 + z.im) * (11 / 10 * E) ≤ 1 := by nlinarith
    have aux_sym_3657 := mul_le_mul (aux_sym_5336.trans aux_sym_5555) (aux_sym_10014.trans (show 169 / 100 * E ^ 4 ≤ 1 / 4 by linarith)) n0
      (by norm_num)
    linarith

theorem aux_sym_2759 (h0 : aux_sym_9461) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖aux_sym_8567 z * aux_sym_9820 z ^ 2 * (1 + (z - a) * complexDef_343 * (aux_sym_2418 z / 6 + 2 / 3 * (aux_sym_3783 z / aux_sym_1855 z)))‖ ≤ ‖aux_sym_9820 z‖ ^ 2 / 10 := by
  obtain ⟨s0, q0, aux_sym_6713, hc, hsg, s1, s2, aux_sym_7014, aux_sym_619, a1, dl, pb⟩ := aux_decl_53 h0 h1
  obtain ⟨aux_sym_5432, aux_sym_991, aux_sym_4653, aux_sym_1545, aux_sym_10014, n1, aux_sym_2117, h_step_43740, E2, aux_sym_6929⟩ := aux_sym_8801 h0 h1
  have aux_sym_10669 := aux_sym_3384 a h1 h2
  set E := ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ with hE
  have n0 : 0 ≤ ‖aux_sym_9820 z‖ ^ 2 := by positivity
  have aux_sym_1493 := norm_le_lem_99
  have aux_sym_4117 : E ^ 6 ≤ 1 / 10 ^ 9 := by nlinarith
  have m : ‖aux_sym_2418 z / 6 + 2 / 3 * (aux_sym_3783 z / aux_sym_1855 z)‖ ≤ 5 / 6 + 1 / 10 ^ 6 := by
    refine (norm_add_le _ _).trans ?_
    have k : ‖2 / 3 * (aux_sym_3783 z / aux_sym_1855 z)‖ = 2 / 3 * ‖aux_sym_3783 z / aux_sym_1855 z‖ := by
      rw [norm_mul]
      simp only [norm_div, Complex.norm_ofNat]
    rw [k, norm_div]
    simp only [Complex.norm_ofNat]
    have p1 := norm_le_of_complex_lem_83 a1
    have p2 := norm_le_of_complex_lem_83 dl
    linarith
  have aux_sym_10729 : ‖1 + (z - a) * complexDef_343 * (aux_sym_2418 z / 6 + 2 / 3 * (aux_sym_3783 z / aux_sym_1855 z))‖ ≤ 1 + (1 + z.im) * (584 / 100) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_mul]
    have k := mul_le_mul (mul_le_mul aux_sym_10669 aux_sym_1493 (norm_nonneg _) (by linarith)) m (norm_nonneg _) (by positivity)
    have aux_sym_5555 : (1 + z.im) * 7 * (5 / 6 + 1 / 10 ^ 6) ≤ (1 + z.im) * (584 / 100) := by nlinarith
    linarith
  rw [norm_mul, norm_mul, norm_pow]
  have aux_sym_5336 := mul_le_mul s2 aux_sym_10729 (norm_nonneg _) (by positivity)
  have aux_sym_5555 : 11 / 10 * E * (1 + (1 + z.im) * (584 / 100)) ≤ 1 / 10 := by nlinarith
  have aux_sym_3657 := mul_le_mul_of_nonneg_left (aux_sym_5336.trans aux_sym_5555) n0
  linarith

end aux_sym_8014

end

end AuxNs1566.K
