import Mathlib
import Proofs.Calculus.ComplexDerivDistLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.K

open Metric Set Module

noncomputable section

namespace aux_sym_8014

open aux_sym_2033

theorem complex_exp_eq_lem_31 (z : ℂ) (a : ℝ) :
    aux_decl_48 z * Complex.exp (complexDef_343 * a / 3) = aux_sym_4184 z * Complex.exp (complexDef_343 * (a - z) / 3) := by
  have x1 : aux_sym_1422.aux_sym_2758 (z / 6) ^ 2 = Complex.exp (complexDef_343 * z / 3) := by
    show Complex.exp (2 * Real.pi * Complex.I * (z / 6)) ^ 2 = Complex.exp (complexDef_343 * z / 3)
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [complexDef_343]
    push_cast
    ring
  simp only [aux_sym_4184]
  rw [x1, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem complex_eq_lem_546 (z : ℂ) (a : ℝ) : (complexDef_343 * ((a : ℂ) - z) / 3).re = 2 * Real.pi * z.im / 3 ∧
    (complexDef_343 * ((a : ℂ) - z) / 3).im = 2 * Real.pi * (a - z.re) / 3 := by
  simp only [complexDef_343]
  constructor <;> simp

theorem aux_sym_8919 (h0 : aux_sym_9461) (a : ℝ) {z : ℂ} (h : 12 ≤ z.im) :
    |(aux_decl_48 z * Complex.exp (complexDef_343 * a / 3)).re -
        Real.exp (2 * Real.pi * z.im / 3) * Real.cos (2 * Real.pi * (a - z.re) / 3)| ≤
      Real.exp (2 * Real.pi * z.im / 3) / 100 ∧
    ‖aux_decl_48 z * Complex.exp (complexDef_343 * a / 3)‖ ≤ 101 / 100 * Real.exp (2 * Real.pi * z.im / 3) := by
  have p := norm_le_of_complex_lem_106 h0 h
  obtain ⟨aux_sym_3055, aux_sym_2416⟩ := complex_eq_lem_546 z a
  rw [complex_exp_eq_lem_31]
  set w := Complex.exp (complexDef_343 * ((a : ℂ) - z) / 3) with hw
  have aux_sym_9502 : ‖w‖ = Real.exp (2 * Real.pi * z.im / 3) := by rw [hw, Complex.norm_exp, aux_sym_3055]
  have aux_sym_7274 : w.re = Real.exp (2 * Real.pi * z.im / 3) * Real.cos (2 * Real.pi * (a - z.re) / 3) := by
    rw [hw, Complex.exp_re, aux_sym_3055, aux_sym_2416]
  have e : aux_sym_4184 z * w = w + (aux_sym_4184 z - 1) * w := by ring
  constructor
  · rw [e, Complex.add_re, aux_sym_7274, add_sub_cancel_left]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, aux_sym_9502]
    have := mul_le_mul_of_nonneg_right p (Real.exp_pos (2 * Real.pi * z.im / 3)).le
    linarith
  · rw [norm_mul, aux_sym_9502]
    have := norm_le_of_complex_lem_83 p
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem complex_exp_lt_lem_2 (h0 : aux_sym_9461) (a : ℝ) {z : ℂ} (hx : |z.re - a| ≤ 1 / 8) (hy : 20 ≤ z.im) :
    0 < (aux_decl_48 z * Complex.exp (complexDef_343 * a / 3)).re - 2 * Real.exp (8 * Real.pi) := by
  obtain ⟨k, -⟩ := aux_sym_8919 h0 a (show 12 ≤ z.im by linarith)
  set R := Real.exp (2 * Real.pi * z.im / 3) with hR
  set θ := 2 * Real.pi * (a - z.re) / 3 with hθ
  have aux_sym_838 := Real.pi_gt_three
  have aux_sym_2364 := Real.pi_lt_d2
  have t2 : θ ^ 2 ≤ 1 / 10 := by
    have aux_sym_5336 : |a - z.re| ≤ 1 / 8 := by rw [abs_sub_comm]; exact hx
    have aux_sym_5555 : θ ^ 2 = (2 * Real.pi / 3) ^ 2 * (a - z.re) ^ 2 := by rw [hθ]; ring
    have aux_sym_3657 : (a - z.re) ^ 2 ≤ 1 / 64 := by
      have := sq_le_sq' (abs_le.1 aux_sym_5336).1 (abs_le.1 aux_sym_5336).2
      linarith
    have aux_sym_9236 : (2 * Real.pi / 3) ^ 2 ≤ 5 := by nlinarith
    rw [aux_sym_5555]
    nlinarith
  have c : 1 / 2 ≤ Real.cos θ := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ)
    linarith
  have aux_sym_7579 : 0 < R := Real.exp_pos _
  have aux_sym_6736 : 17 * Real.exp (8 * Real.pi) ≤ R := by
    have a1 : 8 * Real.pi + 16 ≤ 2 * Real.pi * z.im / 3 := by nlinarith
    have a2 := Real.exp_le_exp.2 a1
    rw [Real.exp_add] at a2
    have a3 : (17 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
    have aux_sym_6438 := mul_le_mul_of_nonneg_left a3 (Real.exp_pos (8 * Real.pi)).le
    rw [← hR] at a2
    linarith
  have aux_sym_5555 := (abs_le.1 k).1
  have aux_sym_3657 := mul_le_mul_of_nonneg_left c aux_sym_7579.le
  have aux_sym_8291 := Real.exp_pos (8 * Real.pi)
  linarith

theorem aux_eq_lem_3190 (t : ℝ) (ht : |t| = 1) : Real.cos (2 * Real.pi * t / 3) = -1 / 2 := by
  have c : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  rcases abs_eq (zero_le_one) |>.1 ht with h | h
  · rw [h, mul_one]; exact c
  · rw [h, show 2 * Real.pi * -1 / 3 = -(2 * Real.pi / 3) by ring, Real.cos_neg]; exact c

theorem aux_sym_249 (h0 : aux_sym_9461) (a : ℝ) {z : ℂ} (hx : |z.re - a| ≤ 1) (hy : 12 ≤ z.im)
    (hp : 0 < (aux_decl_48 z * Complex.exp (complexDef_343 * a / 3)).re - 2 * Real.exp (8 * Real.pi)) :
    |z.re - a| < 1 ∧ 12 < z.im := by
  obtain ⟨k, aux_sym_3546⟩ := aux_sym_8919 h0 a hy
  have aux_sym_8291 := Real.exp_pos (8 * Real.pi)
  have aux_sym_7579 := Real.exp_pos (2 * Real.pi * z.im / 3)
  constructor
  · by_contra q
    have aux_sym_1323 : |a - z.re| = 1 := by rw [abs_sub_comm]; linarith
    rw [aux_eq_lem_3190 _ aux_sym_1323] at k
    have := (abs_le.1 k).2
    linarith
  · by_contra q
    have aux_sym_1323 : z.im = 12 := by linarith
    have aux_sym_5555 := (Complex.re_le_norm _).trans aux_sym_3546
    rw [aux_sym_1323, show 2 * Real.pi * 12 / 3 = 8 * Real.pi by ring] at aux_sym_5555
    linarith

theorem aux_sym_6823 (h0 : aux_sym_9461) {z : ℂ} (h : 12 ≤ z.im) :
    z.im ≤ (aux_decl_48 z).re * (aux_decl_48 z).re + (aux_decl_48 z).im * (aux_decl_48 z).im := by
  obtain ⟨-, -, -, hc, -, -, -, -, aux_sym_619, -⟩ := aux_decl_53 h0 h
  obtain ⟨aux_sym_5432, aux_sym_991, aux_sym_4653, -⟩ := aux_sym_8801 h0 h
  have e : (aux_decl_48 z).re * (aux_decl_48 z).re + (aux_decl_48 z).im * (aux_decl_48 z).im = ‖aux_decl_48 z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [e]
  have n1 : ‖aux_decl_48 z‖ * ‖aux_sym_9820 z‖ = 1 := by rw [← norm_mul, hc, norm_one]
  set E := ‖aux_sym_1422.aux_sym_2758 (z / 6)‖
  have aux_sym_2634 : z.im * ‖aux_sym_9820 z‖ ≤ 1 := by
    have aux_sym_5336 := mul_le_mul_of_nonneg_left aux_sym_619 (show (0 : ℝ) ≤ z.im by linarith)
    have aux_sym_5555 : z.im * (13 / 10 * E ^ 2) = 13 / 10 * (z.im * E) * E := by ring
    have aux_sym_3657 := mul_le_mul aux_sym_4653 aux_sym_991 aux_sym_5432.le (by norm_num)
    nlinarith
  have aux_sym_6603 : ‖aux_sym_9820 z‖ ≤ 1 := by
    have : (1 : ℝ) ≤ z.im := by linarith
    nlinarith [norm_nonneg (aux_sym_9820 z)]
  have g1 : 1 ≤ ‖aux_decl_48 z‖ := by nlinarith [norm_nonneg (aux_decl_48 z), norm_nonneg (aux_sym_9820 z)]
  have aux_sym_2778 : z.im ≤ ‖aux_decl_48 z‖ := by nlinarith [norm_nonneg (aux_decl_48 z), norm_nonneg (aux_sym_9820 z)]
  nlinarith

end aux_sym_8014

end

end AuxNs1566.K
