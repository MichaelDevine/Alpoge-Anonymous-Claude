import Mathlib
import Proofs.MatrixLinear.HProd94

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.H.MatrixLinearNs424

open Metric

theorem core_arithmetic_lt_lem_606 {u : ℂ} (hu : 0 < u.im) : PolynomialRingsNs360.complexAnalyticDef_42 u ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, PolynomialRingsNs360.exp_norm_eq_lem_42]
  have := Real.pi_pos
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
    _ = 1 := Real.exp_zero

theorem matrix_linear_eq_lem_7786 {n : ℕ} (P : PolynomialRingsNs360.ArtinGaloisNs1844 n) (u : ℂ) (k : Fin n) :
    (P.β u k).re = (P.e k : ℝ) * u.re + (P.φ k (PolynomialRingsNs360.complexAnalyticDef_42 u)).re := by
  simp [PolynomialRingsNs360.ArtinGaloisNs1844.β]

theorem core_arithmetic_le_lem_3652 {n : ℕ} (P : PolynomialRingsNs360.ArtinGaloisNs1844 n) (u : ℂ) (k : Fin n) :
    (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (PolynomialRingsNs360.complexAnalyticDef_42 u)).im := by
  simp [PolynomialRingsNs360.ArtinGaloisNs1844.β]

theorem norm_abs_le_lem_40 {n : ℕ} (P : PolynomialRingsNs360.ArtinGaloisNs1844 n) {u : ℂ} (hu : 0 < u.im) (k : Fin n) :
    ‖P.φ k (PolynomialRingsNs360.complexAnalyticDef_42 u)‖ ≤ |P.B| :=
  (P.bound k _ (core_arithmetic_lt_lem_606 hu)).trans (le_abs_self _)

theorem abs_sum_le_lem_68 {n : ℕ} (P : PolynomialRingsNs360.ArtinGaloisNs1844 n) {u : ℂ} (hu : u ∈ PolynomialRingsNs360.R) (k : Fin n) :
    |(P.β u k).re| ≤ (∑ j, (P.e j : ℝ)) + |P.B| ∧
      (P.e k : ℝ) * u.im + P.sumDef_200 ≤ (P.β u k).im := by
  obtain ⟨h0, h1, h2⟩ := hu
  have hpos : 0 < u.im := by linarith
  have hφ := norm_abs_le_lem_40 P hpos k
  have h_le_hyp_12408 : (P.e k : ℝ) ≤ ∑ j, (P.e j : ℝ) :=
    Finset.single_le_sum (f := fun j => (P.e j : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (Finset.mem_univ k)
  have he0 : (0 : ℝ) ≤ P.e k := Nat.cast_nonneg _
  constructor
  · rw [matrix_linear_eq_lem_7786]
    have h3 := Complex.abs_re_le_norm (P.φ k (PolynomialRingsNs360.complexAnalyticDef_42 u))
    have h4 : |(P.e k : ℝ) * u.re| ≤ P.e k := by
      rw [abs_mul, abs_of_nonneg he0, abs_of_nonneg h0]
      nlinarith
    calc |(P.e k : ℝ) * u.re + (P.φ k (PolynomialRingsNs360.complexAnalyticDef_42 u)).re|
        ≤ |(P.e k : ℝ) * u.re| + |(P.φ k (PolynomialRingsNs360.complexAnalyticDef_42 u)).re| := abs_add_le _ _
      _ ≤ (∑ j, (P.e j : ℝ)) + |P.B| := by linarith
  · rw [core_arithmetic_le_lem_3652]
    have := P.prop_fld_328 k _ (core_arithmetic_lt_lem_606 hpos)
    linarith

theorem matrix_linear_eq_of_matrix_lem_604 {g : Matrix (Fin 2) (Fin 2) ℤ} {z w : ℂ} (h : PolynomialRingsNs360.IsDetMatrixLtPred g z w) :
    (g 0 0 : ℝ) * z.re + g 0 1 = w.re * ((g 1 0 : ℝ) * z.re + g 1 1) - w.im * ((g 1 0 : ℝ) * z.im) ∧
      (g 0 0 : ℝ) * z.im = w.im * ((g 1 0 : ℝ) * z.re + g 1 1) + w.re * ((g 1 0 : ℝ) * z.im) := by
  have h2 := h.2
  constructor
  · have := congrArg Complex.re h2
    simp [Complex.mul_re, Complex.mul_im] at this
    linarith
  · have := congrArg Complex.im h2
    simp [Complex.mul_re, Complex.mul_im] at this
    linarith

theorem abs_eq_zero_lem_258 (m : ℤ) : (m : ℝ) = 0 ∨ 1 ≤ |(m : ℝ)| := by
  rcases eq_or_ne m 0 with h | h
  · left; simp [h]
  · right
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs h
    rw [← Int.cast_abs]
    exact_mod_cast this

theorem matrix_linear_eq_lem_1392 (a b c d x1 core_arithmetic_le_lem_1694 core_arithmetic_le_lem_5742 y2 : ℝ)
    (core_arithmetic_eq_of_has_deriv_lem_2 : a * x1 + b = core_arithmetic_le_lem_5742 * (c * x1 + d) - y2 * (c * core_arithmetic_le_lem_1694))
    (core_arithmetic_eq_of_has_deriv_lem : a * core_arithmetic_le_lem_1694 = y2 * (c * x1 + d) + core_arithmetic_le_lem_5742 * (c * core_arithmetic_le_lem_1694)) :
    y2 * ((c * x1 + d) ^ 2 + (c * core_arithmetic_le_lem_1694) ^ 2) = (a * d - b * c) * core_arithmetic_le_lem_1694 := by
  linear_combination (-(c * x1 + d)) * core_arithmetic_eq_of_has_deriv_lem + (c * core_arithmetic_le_lem_1694) * core_arithmetic_eq_of_has_deriv_lem_2

theorem matrix_linear_le_lem_1382 (A X : ℝ) (hA : 1 ≤ A) (hX : 1 ≤ X) :
    A * X + A ^ 2 * X * A ≤ 2 * A ^ 3 * X ^ 2 ∧ A * X * (A * X) + A * (A * X) ≤ 2 * A ^ 2 * X ^ 2 ∧
      A * (A * X) + X + 2 * A ^ 3 * X ^ 2 * A ≤ 4 * A ^ 4 * X ^ 2 ∧
        2 * A ^ 3 * X ^ 2 ≤ 4 * A ^ 4 * X ^ 2 ∧ A ^ 2 * X ≤ 4 * A ^ 4 * X ^ 2 ∧
          X ≤ 4 * A ^ 4 * X ^ 2 ∧ 2 * A * X ≤ 4 * A ^ 4 * X ^ 2 := by
  have h_step_hyp_30444 : X ≤ X ^ 2 := by nlinarith
  have hA2 : A ≤ A ^ 2 := by nlinarith
  have val_fld_2980 : A ^ 2 ≤ A ^ 3 := by nlinarith
  have h_le_hyp_3128 : A ^ 3 ≤ A ^ 4 := by nlinarith
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have val_fld_5760 : 1 ≤ A ^ 4 := by nlinarith
  have e1 : A * X ≤ A ^ 3 * X ^ 2 := by nlinarith
  have e2 : A ^ 2 * X * A = A ^ 3 * X := by ring
  have matrix_linear_eq_lem_9940 : A ^ 3 * X ≤ A ^ 3 * X ^ 2 := by nlinarith
  have matrix_linear_eq_lem_662 : A * X * (A * X) = A ^ 2 * X ^ 2 := by ring
  have matrix_linear_eq_lem_8308 : A * (A * X) ≤ A ^ 2 * X ^ 2 := by nlinarith
  have core_arithmetic_eq_lem_18972 : A ^ 2 * X ^ 2 ≤ A ^ 4 * X ^ 2 := by nlinarith
  have h_eq_hyp_5750 : X ≤ A ^ 4 * X ^ 2 := by nlinarith
  have witt_subspace_eq_lem_2668 : 2 * A ^ 3 * X ^ 2 * A = 2 * A ^ 4 * X ^ 2 := by ring
  have core_arithmetic_eq_lem_2660 : A ^ 3 * X ^ 2 ≤ A ^ 4 * X ^ 2 := by nlinarith
  have artin_galois_ne_zero_lem_828 : A ^ 2 * X ≤ A ^ 4 * X ^ 2 := by nlinarith
  have h_eq_hyp_3380 : A * X ≤ A ^ 4 * X ^ 2 := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem matrix_linear_prop_of_abs_lem_4 (a b c d x1 core_arithmetic_le_lem_1694 core_arithmetic_le_lem_5742 y2 K sumDef_200 X A : ℝ)
    (ha : a = 0 ∨ 1 ≤ |a|) (hc : c = 0 ∨ 1 ≤ |c|) (hd : d = 0 ∨ 1 ≤ |d|)
    (hx1 : |x1| ≤ K) (hx2 : |core_arithmetic_le_lem_5742| ≤ K) (hy0 : 0 < sumDef_200) (hy1 : sumDef_200 ≤ core_arithmetic_le_lem_1694) (hy2 : sumDef_200 ≤ y2)
    (hN : 0 < a * d - b * c) (hNX : a * d - b * c ≤ X) (hX : 1 ≤ X)
    (hA1 : 1 ≤ A) (hKA : K ≤ A) (hyA : sumDef_200⁻¹ ≤ A)
    (core_arithmetic_eq_of_has_deriv_lem_2 : a * x1 + b = core_arithmetic_le_lem_5742 * (c * x1 + d) - y2 * (c * core_arithmetic_le_lem_1694))
    (core_arithmetic_eq_of_has_deriv_lem : a * core_arithmetic_le_lem_1694 = y2 * (c * x1 + d) + core_arithmetic_le_lem_5742 * (c * core_arithmetic_le_lem_1694)) :
    |a| ≤ 4 * A ^ 4 * X ^ 2 ∧ |b| ≤ 4 * A ^ 4 * X ^ 2 ∧ |c| ≤ 4 * A ^ 4 * X ^ 2 ∧
      |d| ≤ 4 * A ^ 4 * X ^ 2 := by
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, matrix_linear_eq_zero_lem_944⟩ := matrix_linear_le_lem_1382 A X hA1 hX
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hx1
  have h_ne_zero_hyp_1368 : 0 ≤ A := by linarith
  have h_step_hyp_49166 : 1 ≤ A * sumDef_200 := by
    have := mul_le_mul_of_nonneg_right hyA hy0.le
    rwa [inv_mul_cancel₀ hy0.ne'] at this
  have h_step_hyp_61424 : 0 ≤ X := by linarith
  have h_le_hyp_2712 : 0 ≤ A * X := mul_nonneg h_ne_zero_hyp_1368 h_step_hyp_61424
  have h_lt_hyp_1022 : 0 < core_arithmetic_le_lem_1694 := by linarith
  have h_lt_hyp_1490 : 0 < y2 := by linarith
  have h_step_hyp_6226 : ∀ t M : ℝ, 0 ≤ t → t * sumDef_200 ≤ M → t ≤ A * M := by
    intro t M ht h
    calc t = t * 1 := by ring
      _ ≤ t * (A * sumDef_200) := mul_le_mul_of_nonneg_left h_step_hyp_49166 ht
      _ = A * (t * sumDef_200) := by ring
      _ ≤ A * M := mul_le_mul_of_nonneg_left h h_ne_zero_hyp_1368
  have key := matrix_linear_eq_lem_1392 a b c d x1 core_arithmetic_le_lem_1694 core_arithmetic_le_lem_5742 y2 core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
  rcases hc with hc0 | hc1
  ·
    subst hc0
    have matrix_det_le_of_cont_lem : 0 < a * d := by linarith
    have polynomial_rings_lt_lem_106 : 1 ≤ |a| := by
      rcases ha with h | h
      · simp [h] at matrix_det_le_of_cont_lem
      · exact h
    have core_arithmetic_eq_lem_3242 : 1 ≤ |d| := by
      rcases hd with h | h
      · simp [h] at matrix_det_le_of_cont_lem
      · exact h
    have h_abs_hyp_120 : |a| * |d| ≤ X := by
      rw [← abs_mul, abs_of_pos matrix_det_le_of_cont_lem]; linarith
    have h_lt_hyp_2120 : |a| ≤ X :=
      (le_mul_of_one_le_right (abs_nonneg a) core_arithmetic_eq_lem_3242).trans h_abs_hyp_120
    have h_step_hyp_19662 : |d| ≤ X :=
      (le_mul_of_one_le_left (abs_nonneg d) polynomial_rings_lt_lem_106).trans h_abs_hyp_120
    have hb : b = core_arithmetic_le_lem_5742 * d - a * x1 := by linarith
    have h_le_hyp_12828 : |b| ≤ 2 * A * X := by
      rw [hb]
      calc |core_arithmetic_le_lem_5742 * d - a * x1| ≤ |core_arithmetic_le_lem_5742 * d| + |a * x1| := abs_sub _ _
        _ = |core_arithmetic_le_lem_5742| * |d| + |a| * |x1| := by rw [abs_mul, abs_mul]
        _ ≤ A * X + X * A := by
            apply add_le_add
            · exact mul_le_mul (hx2.trans hKA) h_step_hyp_19662 (abs_nonneg _) h_ne_zero_hyp_1368
            · exact mul_le_mul h_lt_hyp_2120 (hx1.trans hKA) (abs_nonneg _) h_step_hyp_61424
        _ = 2 * A * X := by ring
    have h_eq_hyp_1426 : |(0 : ℝ)| ≤ 4 * A ^ 4 * X ^ 2 := by
      rw [abs_zero]; linarith
    exact ⟨by linarith, by linarith, h_eq_hyp_1426, by linarith⟩
  ·
    have norm_le_lem_26 : 1 ≤ c ^ 2 := by
      have := one_le_pow₀ (n := 2) hc1
      rwa [sq_abs] at this
    have hcc : |c| ≤ c ^ 2 := by
      have : |c| * 1 ≤ |c| * |c| := mul_le_mul_of_nonneg_left hc1 (abs_nonneg c)
      rw [mul_one, abs_mul_abs_self] at this
      rwa [sq]
    generalize hp : c * x1 + d = p at core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem key
    generalize h_tot_deg_le_hyp_6 : a * d - b * c = N at hN hNX key
    have hq : core_arithmetic_le_lem_1694 * (c ^ 2 * core_arithmetic_le_lem_1694 * y2) ≤ core_arithmetic_le_lem_1694 * N := by
      have : y2 * (c * core_arithmetic_le_lem_1694) ^ 2 ≤ y2 * (p ^ 2 + (c * core_arithmetic_le_lem_1694) ^ 2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg p)) h_lt_hyp_1490.le
      calc core_arithmetic_le_lem_1694 * (c ^ 2 * core_arithmetic_le_lem_1694 * y2) = y2 * (c * core_arithmetic_le_lem_1694) ^ 2 := by ring
        _ ≤ y2 * (p ^ 2 + (c * core_arithmetic_le_lem_1694) ^ 2) := this
        _ = core_arithmetic_le_lem_1694 * N := by rw [key]; ring
    have h_eq_hyp_7272 : c ^ 2 * core_arithmetic_le_lem_1694 * y2 ≤ N := le_of_mul_le_mul_left hq h_lt_hyp_1022
    have h_le_hyp_1508 : c ^ 2 * core_arithmetic_le_lem_1694 * y2 ≤ X := h_eq_hyp_7272.trans hNX
    have h1 : core_arithmetic_le_lem_1694 * sumDef_200 ≤ X := by
      have : 1 * core_arithmetic_le_lem_1694 * sumDef_200 ≤ c ^ 2 * core_arithmetic_le_lem_1694 * y2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right norm_le_lem_26 h_lt_hyp_1022.le) hy2 hy0.le (by positivity)
      linarith
    have h2 : y2 * sumDef_200 ≤ X := by
      have : 1 * sumDef_200 * y2 ≤ c ^ 2 * core_arithmetic_le_lem_1694 * y2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul norm_le_lem_26 hy1 hy0.le (by positivity)) h_lt_hyp_1490.le
      linarith
    have h_le_hyp_6008 : core_arithmetic_le_lem_1694 ≤ A * X := h_step_hyp_6226 core_arithmetic_le_lem_1694 X h_lt_hyp_1022.le h1
    have h_le_hyp_8526 : y2 ≤ A * X := h_step_hyp_6226 y2 X h_lt_hyp_1490.le h2
    have h_abs_le_hyp_116 : |c| * core_arithmetic_le_lem_1694 ≤ A * X := by
      apply h_step_hyp_6226 _ _ (by positivity)
      have h5 : |c| * core_arithmetic_le_lem_1694 * sumDef_200 ≤ c ^ 2 * core_arithmetic_le_lem_1694 * sumDef_200 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc h_lt_hyp_1022.le) hy0.le
      have core_arithmetic_eq_lem_23628 : c ^ 2 * core_arithmetic_le_lem_1694 * sumDef_200 ≤ c ^ 2 * core_arithmetic_le_lem_1694 * y2 :=
        mul_le_mul_of_nonneg_left hy2 (by positivity)
      linarith
    have h_subset_hyp_160 : |c| ≤ A ^ 2 * X := by
      have h_dvd_hyp_98 : sumDef_200 * sumDef_200 ≤ core_arithmetic_le_lem_1694 * y2 := mul_le_mul hy1 hy2 hy0.le h_lt_hyp_1022.le
      have h7 : c ^ 2 * sumDef_200 ≤ A * X := by
        apply h_step_hyp_6226 _ _ (by positivity)
        have : c ^ 2 * (sumDef_200 * sumDef_200) ≤ c ^ 2 * (core_arithmetic_le_lem_1694 * y2) := mul_le_mul_of_nonneg_left h_dvd_hyp_98 (sq_nonneg c)
        calc c ^ 2 * sumDef_200 * sumDef_200 = c ^ 2 * (sumDef_200 * sumDef_200) := by ring
          _ ≤ c ^ 2 * (core_arithmetic_le_lem_1694 * y2) := this
          _ = c ^ 2 * core_arithmetic_le_lem_1694 * y2 := by ring
          _ ≤ X := h_le_hyp_1508
      have h_eq_hyp_32 : c ^ 2 ≤ A * (A * X) := h_step_hyp_6226 _ _ (sq_nonneg c) h7
      calc |c| ≤ c ^ 2 := hcc
        _ ≤ A * (A * X) := h_eq_hyp_32
        _ = A ^ 2 * X := by ring
    have hp2 : p ^ 2 * sumDef_200 ≤ A * X * X := by
      have h_step_hyp_48100 : y2 * p ^ 2 ≤ N * core_arithmetic_le_lem_1694 := by
        rw [← key]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) h_lt_hyp_1490.le
      have h_step_hyp_13094 : N * core_arithmetic_le_lem_1694 ≤ X * (A * X) := mul_le_mul hNX h_le_hyp_6008 h_lt_hyp_1022.le h_step_hyp_61424
      have h12 : sumDef_200 * p ^ 2 ≤ y2 * p ^ 2 := mul_le_mul_of_nonneg_right hy2 (sq_nonneg p)
      calc p ^ 2 * sumDef_200 = sumDef_200 * p ^ 2 := by ring
        _ ≤ X * (A * X) := by linarith
        _ = A * X * X := by ring
    have hpX : |p| ≤ A * X := by
      have h13 : p ^ 2 ≤ A * (A * X * X) := h_step_hyp_6226 _ _ (sq_nonneg p) hp2
      have h_step_hyp_27294 : p ^ 2 ≤ (A * X) ^ 2 := by
        calc p ^ 2 ≤ A * (A * X * X) := h13
          _ = (A * X) ^ 2 := by ring
      exact abs_le_of_sq_le_sq h_step_hyp_27294 h_le_hyp_2712
    have h_step_hyp_19662 : |d| ≤ 2 * A ^ 3 * X ^ 2 := by
      have hd' : d = p - c * x1 := by rw [← hp]; ring
      rw [hd']
      calc |p - c * x1| ≤ |p| + |c * x1| := abs_sub _ _
        _ = |p| + |c| * |x1| := by rw [abs_mul]
        _ ≤ A * X + A ^ 2 * X * A := by
            apply add_le_add hpX
            exact mul_le_mul h_subset_hyp_160 (hx1.trans hKA) (abs_nonneg _) (by positivity)
        _ ≤ 2 * A ^ 3 * X ^ 2 := f1
    have h_lt_hyp_2120 : |a| ≤ 2 * A ^ 3 * X ^ 2 := by
      have h_norm_lt_hyp_10 : |a| * core_arithmetic_le_lem_1694 ≤ 2 * A ^ 2 * X ^ 2 := by
        have : |a| * core_arithmetic_le_lem_1694 = |y2 * p + core_arithmetic_le_lem_5742 * (c * core_arithmetic_le_lem_1694)| := by
          rw [← core_arithmetic_eq_of_has_deriv_lem, abs_mul, abs_of_pos h_lt_hyp_1022]
        rw [this]
        calc |y2 * p + core_arithmetic_le_lem_5742 * (c * core_arithmetic_le_lem_1694)| ≤ |y2 * p| + |core_arithmetic_le_lem_5742 * (c * core_arithmetic_le_lem_1694)| := abs_add_le _ _
          _ = y2 * |p| + |core_arithmetic_le_lem_5742| * (|c| * core_arithmetic_le_lem_1694) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos h_lt_hyp_1490, abs_of_pos h_lt_hyp_1022]
          _ ≤ A * X * (A * X) + A * (A * X) := by
              apply add_le_add
              · exact mul_le_mul h_le_hyp_8526 hpX (abs_nonneg _) h_le_hyp_2712
              · exact mul_le_mul (hx2.trans hKA) h_abs_le_hyp_116 (by positivity) h_ne_zero_hyp_1368
          _ ≤ 2 * A ^ 2 * X ^ 2 := f2
      have h_norm_lt_hyp_22 : |a| * sumDef_200 ≤ 2 * A ^ 2 * X ^ 2 := by
        have := mul_le_mul_of_nonneg_left hy1 (abs_nonneg a)
        linarith
      have h_le_hyp_4630 : |a| ≤ A * (2 * A ^ 2 * X ^ 2) := h_step_hyp_6226 _ _ (abs_nonneg a) h_norm_lt_hyp_22
      calc |a| ≤ A * (2 * A ^ 2 * X ^ 2) := h_le_hyp_4630
        _ = 2 * A ^ 3 * X ^ 2 := by ring
    have h_le_hyp_12828 : |b| ≤ 4 * A ^ 4 * X ^ 2 := by
      have hb' : b = core_arithmetic_le_lem_5742 * p - y2 * (c * core_arithmetic_le_lem_1694) - a * x1 := by linarith
      have h_step_hyp_41014 : y2 * (|c| * core_arithmetic_le_lem_1694) ≤ X := by
        have : y2 * (|c| * core_arithmetic_le_lem_1694) ≤ y2 * (c ^ 2 * core_arithmetic_le_lem_1694) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcc h_lt_hyp_1022.le) h_lt_hyp_1490.le
        calc y2 * (|c| * core_arithmetic_le_lem_1694) ≤ y2 * (c ^ 2 * core_arithmetic_le_lem_1694) := this
          _ = c ^ 2 * core_arithmetic_le_lem_1694 * y2 := by ring
          _ ≤ X := h_le_hyp_1508
      rw [hb']
      calc |core_arithmetic_le_lem_5742 * p - y2 * (c * core_arithmetic_le_lem_1694) - a * x1| ≤ |core_arithmetic_le_lem_5742 * p - y2 * (c * core_arithmetic_le_lem_1694)| + |a * x1| := abs_sub _ _
        _ ≤ |core_arithmetic_le_lem_5742 * p| + |y2 * (c * core_arithmetic_le_lem_1694)| + |a * x1| := by
            have := abs_sub (core_arithmetic_le_lem_5742 * p) (y2 * (c * core_arithmetic_le_lem_1694)); linarith
        _ = |core_arithmetic_le_lem_5742| * |p| + y2 * (|c| * core_arithmetic_le_lem_1694) + |a| * |x1| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos h_lt_hyp_1490, abs_of_pos h_lt_hyp_1022]
        _ ≤ A * (A * X) + X + 2 * A ^ 3 * X ^ 2 * A := by
            apply add_le_add (add_le_add ?_ h_step_hyp_41014)
            · exact mul_le_mul h_lt_hyp_2120 (hx1.trans hKA) (abs_nonneg _) (by positivity)
            · exact mul_le_mul (hx2.trans hKA) hpX (abs_nonneg _) h_ne_zero_hyp_1368
        _ ≤ 4 * A ^ 4 * X ^ 2 := linear_recurrence_eq_lem_228
    exact ⟨by linarith, h_le_hyp_12828, by linarith, by linarith⟩

end PolynomialRingsNs360.H.MatrixLinearNs424

namespace PolynomialRingsNs360.H

open PolynomialRingsNs360.H.MatrixLinearNs424 in
theorem abs_sum_eq_lem_16 : IsMatrixDetAbsExistsPred8 := by
  intro n P
  refine ⟨4 * (1 + ((∑ j, (P.e j : ℝ)) + |P.B|) + P.sumDef_200⁻¹) ^ 4, ?_⟩
  intro X u g i k hX hu hrel diff_det_eq_of_matrix_lem_6
  have matrix_linear_eq_lem_7622 := abs_sum_le_lem_68 P hu i
  have h_le_hyp_774 := abs_sum_le_lem_68 P hu k
  have he0 : ∀ j, (0 : ℝ) ≤ (P.e j : ℝ) * u.im := fun j =>
    mul_nonneg (Nat.cast_nonneg _) (by linarith [hu.2.2])
  obtain ⟨core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem⟩ := matrix_linear_eq_of_matrix_lem_604 hrel
  have hdet' : (g.det : ℝ) = (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  have hpos : (0 : ℝ) < g.det := by exact_mod_cast hrel.1
  have hK0 : (0 : ℝ) ≤ (∑ j, (P.e j : ℝ)) + |P.B| := (abs_nonneg _).trans matrix_linear_eq_lem_7622.1
  have hy : 0 < P.sumDef_200 := P.val_fld_6608
  have hs := matrix_linear_prop_of_abs_lem_4 (g 0 0) (g 0 1) (g 1 0) (g 1 1) (P.β u i).re (P.β u i).im
    (P.β u k).re (P.β u k).im ((∑ j, (P.e j : ℝ)) + |P.B|) P.sumDef_200 X
    (1 + ((∑ j, (P.e j : ℝ)) + |P.B|) + P.sumDef_200⁻¹)
    (abs_eq_zero_lem_258 _) (abs_eq_zero_lem_258 _) (abs_eq_zero_lem_258 _) matrix_linear_eq_lem_7622.1 h_le_hyp_774.1 hy
    (by linarith [matrix_linear_eq_lem_7622.2, he0 i]) (by linarith [h_le_hyp_774.2, he0 k]) (by rw [← hdet']; exact hpos)
    (by rw [← hdet']; exact diff_det_eq_of_matrix_lem_6) hX (by have := inv_pos.2 hy; linarith)
    (by have := inv_pos.2 hy; linarith) (by linarith) core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
  intro a b
  fin_cases a <;> fin_cases b
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2.1
  · exact hs.2.2.2

end PolynomialRingsNs360.H
