import Mathlib
import Proofs.Metric.ComplexDistNormLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.K

open Metric Set Module

noncomputable section

namespace aux_sym_8014

open aux_sym_2033

theorem aux_sym_3268 (h0 : aux_sym_9461) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖aux_sym_8567 z * (aux_sym_74 z - aux_sym_8244 z * aux_sym_9820 z) + (z - a) * complexDef_343 * aux_sym_8567 z ^ 2 *
      ((aux_sym_74 z - aux_sym_8244 z * aux_sym_9820 z) ^ 2 / 12 + 720 * aux_sym_9820 z ^ 2)‖ ≤ ‖aux_sym_9820 z‖ ^ 2 / 1000 := by
  obtain ⟨s0, q0, aux_sym_6713, hc, hsg, s1, s2, aux_sym_7014, aux_sym_619, a1, dl, pb⟩ := aux_decl_53 h0 h1
  obtain ⟨aux_sym_5432, aux_sym_991, aux_sym_4653, aux_sym_1545, aux_sym_10014, n1, aux_sym_2117, h_step_43740, E2, aux_sym_6929⟩ := aux_sym_8801 h0 h1
  have aux_sym_10669 := aux_sym_3384 a h1 h2
  have e2 : aux_sym_8567 z * (aux_sym_74 z - aux_sym_8244 z * aux_sym_9820 z) + (z - a) * complexDef_343 * aux_sym_8567 z ^ 2 *
      ((aux_sym_74 z - aux_sym_8244 z * aux_sym_9820 z) ^ 2 / 12 + 720 * aux_sym_9820 z ^ 2) = aux_sym_8567 z * (aux_sym_74 z - aux_sym_8244 z * aux_sym_9820 z) +
      (z - a) * complexDef_343 * ((aux_sym_8567 z * (aux_sym_74 z - aux_sym_8244 z * aux_sym_9820 z)) ^ 2 / 12 + 720 * (aux_sym_8567 z * aux_sym_9820 z) ^ 2) := by ring
  rw [e2]
  set P := aux_sym_8567 z * (aux_sym_74 z - aux_sym_8244 z * aux_sym_9820 z) with hP
  set E := ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ with hE
  set n := ‖aux_sym_9820 z‖ ^ 2 with hn
  have n0 : 0 ≤ n := by positivity
  have aux_sym_1493 := norm_le_lem_99
  have aux_sym_3065 : 0 ≤ E ^ 5 := by positivity
  have pp : ‖P‖ ≤ E ^ 5 := by linarith
  have pp2 : ‖P‖ ^ 2 ≤ E ^ 10 := by
    have := pow_le_pow_left₀ (norm_nonneg _) pp 2
    rw [← pow_mul] at this
    exact this
  have aux_sym_10327 : E ^ 10 ≤ E ^ 2 * n := by
    have aux_sym_5336 := mul_le_mul_of_nonneg_left aux_sym_6929 (by positivity : (0 : ℝ) ≤ E ^ 6)
    have aux_sym_5555 := mul_le_mul_of_nonneg_left aux_sym_1545 (by positivity : (0 : ℝ) ≤ E ^ 2)
    have x1 : E ^ 10 = E ^ 6 * E ^ 4 := by ring
    have aux_sym_9368 : E ^ 2 * (16 / 25 * E ^ 4) = 16 / 25 * E ^ 6 := by ring
    have E6 : 0 ≤ E ^ 6 := by positivity
    linarith
  have aux_sym_4762 : ‖aux_sym_8567 z‖ ^ 2 * n ≤ 121 / 100 * E ^ 2 * n := by
    have := pow_le_pow_left₀ (norm_nonneg _) s2 2
    have k := mul_le_mul_of_nonneg_right this n0
    rw [mul_pow] at k
    norm_num at k ⊢
    linarith
  have aux_sym_7635 : ‖P ^ 2 / 12 + 720 * (aux_sym_8567 z * aux_sym_9820 z) ^ 2‖ ≤ 873 * E ^ 2 * n := by
    refine (norm_add_le _ _).trans ?_
    have k : ‖720 * (aux_sym_8567 z * aux_sym_9820 z) ^ 2‖ = 720 * (‖aux_sym_8567 z‖ ^ 2 * n) := by
      rw [norm_mul, norm_pow, norm_mul, mul_pow, hn]
      simp
    rw [k, norm_div, norm_pow]
    simp only [Complex.norm_ofNat]
    have h_step_9822 : 0 ≤ E ^ 2 * n := by positivity
    linarith
  have aux_sym_2416 : (1 + z.im) * E ^ 2 ≤ 14 / 10 ^ 8 := by
    have x : (1 + z.im) * E ^ 2 = E * E + (z.im * E) * E := by ring
    have aux_sym_5336 := mul_le_mul_of_nonneg_right aux_sym_991 aux_sym_5432.le
    have aux_sym_5555 := mul_le_mul aux_sym_4653 aux_sym_991 aux_sym_5432.le (by norm_num)
    linarith
  have k := mul_le_mul (mul_le_mul aux_sym_10669 aux_sym_1493 (norm_nonneg _) (by linarith)) aux_sym_7635 (norm_nonneg _) (by positivity)
  have aux_sym_4183 : (1 + z.im) * 7 * (873 * E ^ 2 * n) ≤ 6111 * (14 / 10 ^ 8) * n := by
    have x : (1 + z.im) * 7 * (873 * E ^ 2 * n) = 6111 * ((1 + z.im) * E ^ 2) * n := by ring
    rw [x]
    exact mul_le_mul_of_nonneg_right (by linarith) n0
  have aux_sym_7150 : ‖P + (z - a) * complexDef_343 * (P ^ 2 / 12 + 720 * (aux_sym_8567 z * aux_sym_9820 z) ^ 2)‖ ≤
      ‖P‖ + ‖z - (a : ℂ)‖ * ‖complexDef_343‖ * ‖P ^ 2 / 12 + 720 * (aux_sym_8567 z * aux_sym_9820 z) ^ 2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul ((z - (a : ℂ)) * complexDef_343), norm_mul (z - (a : ℂ)) complexDef_343]
  linarith

theorem norm_le_of_complex_lem_127 (h0 : aux_sym_9461) {z : ℂ} (h1 : 12 ≤ z.im) (e : ℂ) :
    |(complexDef_343 * aux_sym_2418 z / 6 * e).im| ≤ 105 / 100 * |e.re| + 140 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 6 * ‖e‖ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, a1, -, -⟩ := aux_decl_53 h0 h1
  have e1 : complexDef_343 * aux_sym_2418 z / 6 * e = complexDef_343 / 6 * e + complexDef_343 * (aux_sym_2418 z - 1) / 6 * e := by ring
  rw [e1, Complex.add_im]
  refine (abs_add_le _ _).trans ?_
  rw [(aux_decl_390 e).2.2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 3)]
  have aux_sym_5555 : |(complexDef_343 * (aux_sym_2418 z - 1) / 6 * e).im| ≤ ‖complexDef_343‖ * ‖aux_sym_2418 z - 1‖ / 6 * ‖e‖ := by
    refine (Complex.abs_im_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_div, norm_mul]
    simp
  have aux_sym_3657 : ‖complexDef_343‖ * ‖aux_sym_2418 z - 1‖ ≤ 7 * (120 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 6) :=
    mul_le_mul norm_le_lem_99 a1 (norm_nonneg _) (by norm_num)
  have aux_sym_9236 := mul_le_mul_of_nonneg_right aux_sym_3657 (norm_nonneg e)
  have p : Real.pi / 3 ≤ 105 / 100 := by linarith [Real.pi_lt_d2]
  have aux_sym_4183 := mul_le_mul_of_nonneg_right p (abs_nonneg e.re)
  linarith

theorem norm_le_of_complex_lem_176 (h0 : aux_sym_9461) {z : ℂ} (h1 : 12 ≤ z.im) (e : ℂ) :
    2 * |e.re| ≤ |(complexDef_343 * aux_sym_8567 z * (-aux_sym_8244 z / 3) * e * aux_sym_9820 z).im| +
        7 / 3 * (3800 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 6) * ‖e‖ ∧
      2 * |e.im| ≤ |(complexDef_343 * aux_sym_8567 z * (-aux_sym_8244 z / 3) * e * aux_sym_9820 z).re| +
        7 / 3 * (3800 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 6) * ‖e‖ := by
  obtain ⟨-, -, -, -, hsg, -, -, -, -, -, dl, -⟩ := aux_decl_53 h0 h1
  have hX : complexDef_343 * aux_sym_8567 z * (-aux_sym_8244 z / 3) * e * aux_sym_9820 z =
      -(complexDef_343 / 3) * e + -(complexDef_343 / 3) * ((aux_sym_3783 z / aux_sym_1855 z - 1) * e) := by
    linear_combination (-(complexDef_343 / 3) * e) * hsg
  rw [hX]
  set u := -(complexDef_343 / 3) * ((aux_sym_3783 z / aux_sym_1855 z - 1) * e) with hu
  have err : ‖u‖ ≤ 7 / 3 * (3800 * ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ ^ 6) * ‖e‖ := by
    rw [hu, norm_mul, norm_mul, norm_neg, norm_div]
    simp only [Complex.norm_ofNat]
    have aux_sym_5336 := mul_le_mul norm_le_lem_99 dl (norm_nonneg _) (by norm_num)
    have aux_sym_5555 := mul_le_mul_of_nonneg_right aux_sym_5336 (norm_nonneg e)
    linarith
  have p2 : 2 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_gt_three]
  constructor
  · have k : -(2 * Real.pi / 3) * e.re = (-(complexDef_343 / 3) * e + u).im + -u.im := by
      rw [Complex.add_im, (aux_decl_390 e).1]
      ring
    have aux_sym_5555 : |-(2 * Real.pi / 3) * e.re| ≤ |(-(complexDef_343 / 3) * e + u).im| + |u.im| := by
      rw [k]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / 3)] at aux_sym_5555
    have := mul_le_mul_of_nonneg_right p2 (abs_nonneg e.re)
    have := (Complex.abs_im_le_norm u).trans err
    linarith
  · have k : 2 * Real.pi / 3 * e.im = (-(complexDef_343 / 3) * e + u).re + -u.re := by
      rw [Complex.add_re, (aux_decl_390 e).2.1]
      ring
    have aux_sym_5555 : |2 * Real.pi / 3 * e.im| ≤ |(-(complexDef_343 / 3) * e + u).re| + |u.re| := by
      rw [k]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / 3)] at aux_sym_5555
    have := mul_le_mul_of_nonneg_right p2 (abs_nonneg e.im)
    have := (Complex.abs_re_le_norm u).trans err
    linarith

theorem aux_decl_449 (h0 : aux_sym_9461) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖(aux_sym_74 z - aux_sym_8244 z * aux_sym_9820 z) * (aux_decl_48 z * aux_decl_48 z)‖ < 1 ∧ ‖(z - a) * aux_sym_8567 z * (aux_sym_9820 z * aux_sym_9820 z)‖ ≤ 1 / 4 ∧
    ∀ e : ℂ, |(complexDef_343 * aux_sym_2418 z / 6 * e).im| +
      4 * (‖deriv (fun w => (w - a) * aux_sym_8567 w * (aux_sym_9820 w * aux_sym_9820 w)) z‖ +
        ‖deriv (fun w => (w - a) * aux_sym_8567 w * (aux_sym_74 w - aux_sym_8244 w * aux_sym_9820 w)) z‖) * ‖e‖ ≤
      2 * |(complexDef_343 * aux_sym_8567 z * (-aux_sym_8244 z / 3) * e * aux_sym_9820 z).im| +
        2 * ‖aux_sym_9820 z‖ ^ 2 * |(complexDef_343 * aux_sym_8567 z * (-aux_sym_8244 z / 3) * e * aux_sym_9820 z).re| := by
  obtain ⟨c1, c2⟩ := norm_le_of_complex_lem_126 h0 a h1 h2
  refine ⟨c1, c2, fun e => ?_⟩
  obtain ⟨-, -, aux_sym_6713, -⟩ := aux_decl_53 h0 h1
  obtain ⟨-, -, -, -, -, n1, aux_sym_2117, -⟩ := aux_sym_8801 h0 h1
  have hz : z ∈ aux_sym_1422.AuxNs14 := show 0 < z.im by linarith
  rw [(aux_sym_1538 h0 (a : ℂ) hz aux_sym_6713).deriv, (aux_sym_5488 h0 (a : ℂ) hz aux_sym_6713).deriv]
  have aux_sym_8407 := aux_sym_2759 h0 a h1 h2
  have aux_sym_6691 := aux_sym_3268 h0 a h1 h2
  have bL := norm_le_of_complex_lem_127 h0 h1 e
  obtain ⟨aux_sym_6817, aux_sym_9032⟩ := norm_le_of_complex_lem_176 h0 h1 e
  set E := ‖aux_sym_1422.aux_sym_2758 (z / 6)‖ with hE
  set n := ‖aux_sym_9820 z‖ ^ 2 with hn
  set aux_sym_2730 := 7 / 3 * (3800 * E ^ 6) with h_step_3248
  have aux_sym_3759 : 0 ≤ ‖e‖ := norm_nonneg _
  have hAB : ‖e‖ ≤ |e.re| + |e.im| := Complex.norm_le_abs_re_add_abs_im e
  have n0 : 0 ≤ n := by positivity
  have aux_sym_2304 : 0 ≤ aux_sym_2730 := by positivity
  have aux_sym_2375 : n * aux_sym_2730 ≤ aux_sym_2730 := mul_le_of_le_one_left aux_sym_2304 n1
  have hc : 140 * E ^ 6 + 4 * (n / 10 + n / 1000) + 2 * aux_sym_2730 + 2 * (n * aux_sym_2730) ≤ 41 / 100 * n := by
    rw [h_step_3248] at aux_sym_2375 ⊢
    linarith
  have h_step_7475 := mul_le_mul hc hAB aux_sym_3759 (by positivity)
  have hnA : n * |e.re| ≤ |e.re| := mul_le_of_le_one_left (abs_nonneg _) n1
  have hnB : 0 ≤ n * |e.im| := by positivity
  have hd := mul_le_mul_of_nonneg_right (add_le_add aux_sym_8407 aux_sym_6691) aux_sym_3759
  have x1 := mul_le_mul_of_nonneg_left aux_sym_9032 (by positivity : (0 : ℝ) ≤ 2 * n)
  have aux_sym_2105 := abs_nonneg e.re
  linarith

end aux_sym_8014

end

end AuxNs1566.K
