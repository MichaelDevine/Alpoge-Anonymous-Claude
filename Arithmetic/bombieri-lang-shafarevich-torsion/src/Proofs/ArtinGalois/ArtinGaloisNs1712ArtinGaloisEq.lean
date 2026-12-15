import Mathlib
import Proofs.ArtinGalois.ZHyp
import Proofs.PolynomialRings.PolynomialRingsNs576PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs3272DiscrDiffOn
import Proofs.MatrixLinear.MatrixLinearNs1378CoreArithmeticNs180
import Proofs.CoreArithmetic.CCoreArithmeticEqPart8
import Proofs.CoreArithmetic.GCoreArithmeticEqPart7

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.Z.ArtinGaloisNs1712

theorem artin_galois_eq_lem_5516 (a b c d x y u v : ℝ) (core_arithmetic_eq_of_has_deriv_lem_2 : a * x + b = c * (u * x - v * y) + d * u)
    (core_arithmetic_eq_of_has_deriv_lem : a * y = c * (u * y + v * x) + d * v) :
    v * ((c * x + d) ^ 2 + (c * y) ^ 2) = (a * d - b * c) * y := by
  linear_combination (-(c * x + d)) * core_arithmetic_eq_of_has_deriv_lem + (c * y) * core_arithmetic_eq_of_has_deriv_lem_2

theorem abs_le_lem_1084 {c : ℝ} (h : ∃ m : ℤ, c = m) (hc : c ≠ 0) : 1 ≤ |c| := by
  obtain ⟨m, rfl⟩ := h
  have hm : m ≠ 0 := by exact_mod_cast hc
  have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast h1
  simpa [Int.cast_abs] using h2

theorem abs_le_lem_844 (a b c d x y u v : ℝ) (ha : ∃ m : ℤ, a = m) (hb : ∃ m : ℤ, b = m)
    (hc : ∃ m : ℤ, c = m) (hd : ∃ m : ℤ, d = m) (hN : 0 < a * d - b * c)
    (hx : |x| ≤ 1 / 2) (hu : |u| ≤ 1 / 2) (hy : 4 / 5 ≤ y) (core_arithmetic_eq_lem_15176 : 4 / 5 ≤ v)
    (core_arithmetic_eq_of_has_deriv_lem_2 : a * x + b = c * (u * x - v * y) + d * u)
    (core_arithmetic_eq_of_has_deriv_lem : a * y = c * (u * y + v * x) + d * v) :
    |a| ≤ 10 * (a * d - b * c) ^ 2 ∧ |b| ≤ 10 * (a * d - b * c) ^ 2 ∧
      |c| ≤ 10 * (a * d - b * c) ^ 2 ∧ |d| ≤ 10 * (a * d - b * c) ^ 2 := by
  have hN1 : 1 ≤ a * d - b * c := by
    obtain ⟨matrix_eq_lem_2602, rfl⟩ := ha
    obtain ⟨coreArithmeticDef_2492, rfl⟩ := hb
    obtain ⟨polynomial_rings_eq_of_matrix_lem_166, rfl⟩ := hc
    obtain ⟨finrankDef_12, rfl⟩ := hd
    have e : (matrix_eq_lem_2602 : ℝ) * finrankDef_12 - coreArithmeticDef_2492 * polynomial_rings_eq_of_matrix_lem_166 = ((matrix_eq_lem_2602 * finrankDef_12 - coreArithmeticDef_2492 * polynomial_rings_eq_of_matrix_lem_166 : ℤ) : ℝ) := by push_cast; ring
    rw [e] at hN ⊢
    have h0 : (0 : ℤ) < matrix_eq_lem_2602 * finrankDef_12 - coreArithmeticDef_2492 * polynomial_rings_eq_of_matrix_lem_166 := by exact_mod_cast hN
    have h1 : (1 : ℤ) ≤ matrix_eq_lem_2602 * finrankDef_12 - coreArithmeticDef_2492 * polynomial_rings_eq_of_matrix_lem_166 := h0
    exact_mod_cast h1
  have hy0 : 0 < y := by linarith
  have abs_sum_le_lem_246 : 0 < v := by linarith
  have K1 := artin_galois_eq_lem_5516 a b c d x y u v core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
  have K2 := artin_galois_eq_lem_5516 d (-b) (-c) a u v x y (by linear_combination -core_arithmetic_eq_of_has_deriv_lem_2) (by linear_combination -core_arithmetic_eq_of_has_deriv_lem)
  generalize h_step_hyp_57466 : a * d - b * c = N at *
  have hNN : N ≤ N ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hN1 hN.le
    rw [mul_one] at h; rw [sq]; exact h
  have IsMvpolyPolyEventuallyPred : y * ((a - c * u) ^ 2 + (c * v) ^ 2) = N * v := by
    have e : d * a - -b * -c = N := by rw [← h_step_hyp_57466]; ring
    rw [← e, ← K2]; ring
  by_cases hc0 : c = 0
  · subst hc0
    have hN' : N = a * d := by rw [← h_step_hyp_57466]; ring
    have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hN'; linarith
    have core_arithmetic_exists_lem_828 : d ≠ 0 := by intro h; rw [h, mul_zero] at hN'; linarith
    have polynomial_rings_lt_lem_106 := abs_le_lem_1084 ha ha0
    have core_arithmetic_eq_lem_3242 := abs_le_lem_1084 hd core_arithmetic_exists_lem_828
    have h_abs_hyp_92 : |a| * |d| = N := by rw [← abs_mul, ← hN']; exact abs_of_pos hN
    have haN : |a| ≤ N := by
      have := le_mul_of_one_le_right (abs_nonneg a) core_arithmetic_eq_lem_3242; linarith only [this, h_abs_hyp_92]
    have h_le_hyp_7720 : |d| ≤ N := by
      have := le_mul_of_one_le_left (abs_nonneg d) polynomial_rings_lt_lem_106; linarith only [this, h_abs_hyp_92]
    have hb' : b = d * u - a * x := by linarith
    have h_le_hyp_5800 : |b| ≤ N := by
      rw [hb']
      calc |d * u - a * x| ≤ |d * u| + |a * x| := abs_sub _ _
        _ = |d| * |u| + |a| * |x| := by rw [abs_mul, abs_mul]
        _ ≤ |d| * (1 / 2) + |a| * (1 / 2) := by gcongr
        _ ≤ N := by linarith only [haN, h_le_hyp_7720]
    refine ⟨by linarith only [haN, hNN, hN1], by linarith only [h_le_hyp_5800, hNN, hN1], ?_,
      by linarith only [h_le_hyp_7720, hNN, hN1]⟩
    simp only [abs_zero]; positivity
  · have hc1 := abs_le_lem_1084 hc hc0
    have norm_le_lem_26 : 1 ≤ c ^ 2 := by
      rw [← sq_abs, sq]; exact one_le_mul_of_one_le_of_one_le hc1 hc1
    have hcc : |c| ≤ c ^ 2 := by
      rw [← sq_abs, sq]; exact le_mul_of_one_le_left (abs_nonneg c) hc1
    have A1 : v * c ^ 2 * y * y ≤ N * y := by
      have e : v * c ^ 2 * y * y = N * y - v * (c * x + d) ^ 2 := by rw [← K1]; ring
      have := mul_nonneg abs_sum_le_lem_246.le (sq_nonneg (c * x + d))
      linarith only [e, this]
    have A2 : v * c ^ 2 * y ≤ N := le_of_mul_le_mul_right A1 hy0
    have hyv : y * v ≤ N := by
      have h := mul_le_mul_of_nonneg_left norm_le_lem_26 (mul_pos hy0 abs_sum_le_lem_246).le
      have e : y * v * c ^ 2 = v * c ^ 2 * y := by ring
      linarith only [h, e, A2]
    have h_le_hyp_1584 : 16 / 25 ≤ y * v := by
      have h := mul_le_mul hy core_arithmetic_eq_lem_15176 (by norm_num) hy0.le
      linarith only [h]
    have h_le_hyp_3302 : c ^ 2 ≤ 2 * N := by
      have h1 := mul_le_mul_of_nonneg_left h_le_hyp_1584 (sq_nonneg c)
      have e : c ^ 2 * (y * v) = v * c ^ 2 * y := by ring
      linarith
    have h_le_hyp_12796 : 0 ≤ N := by linarith
    have h_le_hyp_5110 : y ≤ 5 / 4 * N := by
      have h1 := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_15176 hy0.le
      linarith
    have h_card_hyp_180 : v ≤ 5 / 4 * N := by
      have h1 := mul_le_mul_of_nonneg_left hy abs_sum_le_lem_246.le
      linarith
    have matrix_linear_eq_lem_662 : (2 * N) ^ 2 = 4 * N ^ 2 := by ring
    have PolynomialRingsNs244 : (c * x + d) ^ 2 ≤ (2 * N) ^ 2 := by
      have h0 : v * (c * x + d) ^ 2 ≤ N * y := by
        have e : v * (c * x + d) ^ 2 = N * y - v * (c * y) ^ 2 := by rw [← K1]; ring
        have := mul_nonneg abs_sum_le_lem_246.le (sq_nonneg (c * y))
        linarith
      have h1 := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_15176 (sq_nonneg (c * x + d))
      have h2 := mul_le_mul_of_nonneg_left h_le_hyp_5110 h_le_hyp_12796
      have e : N * (5 / 4 * N) = 5 / 4 * N ^ 2 := by ring
      rw [matrix_linear_eq_lem_662]; have := sq_nonneg N; linarith
    have BinaryPolynomial : (a - c * u) ^ 2 ≤ (2 * N) ^ 2 := by
      have h0 : y * (a - c * u) ^ 2 ≤ N * v := by
        have e : y * (a - c * u) ^ 2 = N * v - y * (c * v) ^ 2 := by rw [← IsMvpolyPolyEventuallyPred]; ring
        have := mul_nonneg hy0.le (sq_nonneg (c * v))
        linarith
      have h1 := mul_le_mul_of_nonneg_right hy (sq_nonneg (a - c * u))
      have h2 := mul_le_mul_of_nonneg_left h_card_hyp_180 h_le_hyp_12796
      have e : N * (5 / 4 * N) = 5 / 4 * N ^ 2 := by ring
      rw [matrix_linear_eq_lem_662]; have := sq_nonneg N; linarith
    have val_fld_4070 : 0 ≤ 2 * N := by linarith
    have CoreArithmeticNs1878 : |c * x + d| ≤ 2 * N := by
      have := sq_le_sq.mp PolynomialRingsNs244; rwa [abs_of_nonneg val_fld_4070] at this
    have IsValProdExistsPred : |a - c * u| ≤ 2 * N := by
      have := sq_le_sq.mp BinaryPolynomial; rwa [abs_of_nonneg val_fld_4070] at this
    have h_le_hyp_7720 : |d| ≤ 3 * N := by
      have e : d = (c * x + d) - c * x := by ring
      calc |d| = |(c * x + d) - c * x| := by rw [← e]
        _ ≤ |c * x + d| + |c * x| := abs_sub _ _
        _ = |c * x + d| + |c| * |x| := by rw [abs_mul]
        _ ≤ 2 * N + |c| * (1 / 2) := by gcongr
        _ ≤ 3 * N := by linarith only [hcc, h_le_hyp_3302]
    have haN : |a| ≤ 3 * N := by
      have e : a = (a - c * u) + c * u := by ring
      calc |a| = |(a - c * u) + c * u| := by rw [← e]
        _ ≤ |a - c * u| + |c * u| := abs_add_le _ _
        _ = |a - c * u| + |c| * |u| := by rw [abs_mul]
        _ ≤ 2 * N + |c| * (1 / 2) := by gcongr
        _ ≤ 3 * N := by linarith only [hcc, h_le_hyp_3302]
    have h_le_hyp_5800 : |b| ≤ 10 * N ^ 2 := by
      have e : b * c = a * d - N := by rw [← h_step_hyp_57466]; ring
      have h1 : |b| ≤ |b| * |c| := le_mul_of_one_le_right (abs_nonneg b) hc1
      have h2 : |b| * |c| = |a * d - N| := by rw [← abs_mul, e]
      have h3 : |a * d - N| ≤ |a| * |d| + N := by
        calc |a * d - N| ≤ |a * d| + |N| := abs_sub _ _
          _ = |a| * |d| + N := by rw [abs_mul, abs_of_pos hN]
      have h4 : |a| * |d| ≤ 3 * N * (3 * N) := by
        apply mul_le_mul haN h_le_hyp_7720 (abs_nonneg _); linarith only [hN1]
      have core_arithmetic_eq_lem_2660 : 3 * N * (3 * N) = 9 * N ^ 2 := by ring
      linarith only [h1, h2, h3, h4, core_arithmetic_eq_lem_2660, hNN]
    refine ⟨by linarith only [haN, hNN, hN1], h_le_hyp_5800, by linarith only [hcc, h_le_hyp_3302, hNN, hN1],
      by linarith only [h_le_hyp_7720, hNN, hN1]⟩

theorem det_abs_le_of_matrix_lem_6 (g : Matrix (Fin 2) (Fin 2) ℝ) (z w : ℂ) (hint : ∀ r s : Fin 2, ∃ m : ℤ, g r s = m)
    (diff_det_eq_of_matrix_lem_6 : 0 < g.det) (hzr : |z.re| ≤ 1 / 2) (hzi : Real.sqrt 3 / 2 ≤ z.im) (hwr : |w.re| ≤ 1 / 2)
    (hwi : Real.sqrt 3 / 2 ≤ w.im)
    (heq : ((g 0 0 : ℝ) : ℂ) * z + ((g 0 1 : ℝ) : ℂ) = w * (((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ)))
    (r s : Fin 2) : |g r s| ≤ 10 * g.det ^ 2 := by
  have h_sqrt_le_hyp_64 : (8 / 5 : ℝ) ≤ Real.sqrt 3 := by
    rw [show (8 / 5 : ℝ) = Real.sqrt ((8 / 5) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hy : 4 / 5 ≤ z.im := by linarith
  have core_arithmetic_eq_lem_15176 : 4 / 5 ≤ w.im := by linarith
  have core_arithmetic_eq_of_has_deriv_lem_2 : g 0 0 * z.re + g 0 1 = g 1 0 * (w.re * z.re - w.im * z.im) + g 1 1 * w.re := by
    have := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im] at this
    linear_combination this
  have core_arithmetic_eq_of_has_deriv_lem : g 0 0 * z.im = g 1 0 * (w.re * z.im + w.im * z.re) + g 1 1 * w.im := by
    have := congrArg Complex.im heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im] at this
    linear_combination this
  have hdet' : g.det = g 0 0 * g 1 1 - g 0 1 * g 1 0 := Matrix.det_fin_two g
  rw [hdet'] at diff_det_eq_of_matrix_lem_6 ⊢
  obtain ⟨h1, h2, h3, h4⟩ := abs_le_lem_844 (g 0 0) (g 0 1) (g 1 0) (g 1 1) z.re z.im w.re w.im
    (hint 0 0) (hint 0 1) (hint 1 0) (hint 1 1) diff_det_eq_of_matrix_lem_6 hzr hwr hy core_arithmetic_eq_lem_15176 core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
  fin_cases r <;> fin_cases s
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem artin_galois_eventually_lem_16 : TensorLiouvilleNs66.Z.PolynomialRingsNs736 :=
  ⟨10, fun g z w hint diff_det_eq_of_matrix_lem_6 hzr hzi hwr hwi heq r s => det_abs_le_of_matrix_lem_6 g z w hint diff_det_eq_of_matrix_lem_6 hzr hzi hwr hwi heq r s⟩

end TensorLiouvilleNs66.Z.ArtinGaloisNs1712

namespace TensorLiouvilleNs66.Z.ArtinGaloisNs1712

open Filter

theorem artin_galois_eventually_lem_146 {β : Type} [Finite β] (P : ℕ → β → Prop) (h : ∀ᶠ m in hyp, ∃ b, P m b) :
    ∃ b, ∀ᶠ m in hyp, P m b := by
  have h' : ∀ᶠ m in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      ∃ b ∈ (Set.univ : Set β), P m b := by
    filter_upwards [h] with m hm
    obtain ⟨b, hb⟩ := hm
    exact ⟨b, Set.mem_univ _, hb⟩
  obtain ⟨b, -, hb⟩ := (Ultrafilter.eventually_exists_mem_iff (f := Filter.hyperfilter ℕ)
    (P := fun b m => P m b) Set.finite_univ).1 h'
  exact ⟨b, hb⟩

theorem polynomial_rings_eq_lem_4932 (y : ℂ) : PolynomialRingsNs360.IsPolynomialRingsExistsPred266 1 y y := by
  obtain ⟨τ, rfl⟩ := PolynomialRingsNs360.J.matrix_linear_mem_lem_374 y
  exact ⟨τ, τ, by simp, rfl, rfl⟩

theorem artin_galois_lt_lem_318 (τ : UpperHalfPlane) : TensorLiouvilleNs66.artinGaloisDef_834 (τ : ℂ) = PolynomialRingsNs360.discrDef_12 τ := by
  have h : 0 < (τ : ℂ).im := τ.im_pos
  unfold TensorLiouvilleNs66.artinGaloisDef_834
  rw [dif_pos h]

theorem artin_galois_eq_lem_5492 {z : ℂ} (hz : 0 < z.im) : TensorLiouvilleNs66.artinGaloisDef_834 z = PolynomialRingsNs360.artinGaloisDef_834 z := by
  have e : z = ((UpperHalfPlane.mk z hz : UpperHalfPlane) : ℂ) := rfl
  rw [e, artin_galois_lt_lem_318, PolynomialRingsNs360.norm_iff_lem_6]

theorem norm_abs_le_lem_38 (y : ℂ) :
    ∃ z : ℂ, 0 < z.im ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖ ∧ TensorLiouvilleNs66.artinGaloisDef_834 z = y := by
  obtain ⟨τ, rfl⟩ := PolynomialRingsNs360.J.matrix_linear_mem_lem_374 y
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  refine ⟨((γ • τ : UpperHalfPlane) : ℂ), (γ • τ).im_pos, hγ.2, ?_, ?_⟩
  · have h1 : 1 ≤ Complex.normSq ((γ • τ : UpperHalfPlane) : ℂ) := hγ.1
    have h2 := Complex.sq_norm ((γ • τ : UpperHalfPlane) : ℂ)
    by_contra hlt
    rw [not_le] at hlt
    have h3 := norm_nonneg ((γ • τ : UpperHalfPlane) : ℂ)
    nlinarith
  · rw [artin_galois_lt_lem_318]
    exact (PolynomialRingsNs360.J.matrix_linear_eq_lem_2860.2.1 γ τ).1

theorem sqrt_le_of_norm_abs_lem {z : ℂ} (hz : 0 < z.im) (hr : |z.re| ≤ 1 / 2) (hn : 1 ≤ ‖z‖) :
    Real.sqrt 3 / 2 ≤ z.im := by
  have h1 : 1 ≤ z.re ^ 2 + z.im ^ 2 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z]
  have h2 : z.re ^ 2 ≤ 1 / 4 := by
    have h := sq_abs z.re
    nlinarith [abs_nonneg z.re]
  have h3 : (3 : ℝ) ≤ (2 * z.im) ^ 2 := by nlinarith
  have h4 : Real.sqrt 3 ≤ 2 * z.im := by
    calc Real.sqrt 3 ≤ Real.sqrt ((2 * z.im) ^ 2) := Real.sqrt_le_sqrt h3
      _ = 2 * z.im := Real.sqrt_sq (by linarith)
  linarith

theorem artin_galois_ne_zero_of_matrix_det_lem_4 (g : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) (hz : 0 < z.im) (hp : PolynomialRingsNs360.J.MatrixLinearNs120 g)
    (hm : PolynomialRingsNs360.IsDetMatrixLtPred g z z) (h2 : 2 ≤ g.det) : g 1 0 ≠ 0 := by
  intro h0
  obtain ⟨-, heq⟩ := hm
  rw [h0] at heq
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im heq
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re heq
  simp only [Int.cast_zero, zero_mul, zero_add, Complex.add_im, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.add_re, Complex.mul_re] at core_arithmetic_eq_of_has_deriv_lem core_arithmetic_eq_of_has_deriv_lem_2
  have matrix_det_le_of_cont_lem : ((g 0 0 : ℤ) : ℝ) = ((g 1 1 : ℤ) : ℝ) := by
    have h : (((g 0 0 : ℤ) : ℝ) - ((g 1 1 : ℤ) : ℝ)) * z.im = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact absurd h hz.ne'
  have h_step_hyp_25312 : g 0 0 = g 1 1 := by exact_mod_cast matrix_det_le_of_cont_lem
  have hb : g 0 1 = 0 := by
    have h : ((g 0 1 : ℤ) : ℝ) = 0 := by rw [matrix_det_le_of_cont_lem] at core_arithmetic_eq_of_has_deriv_lem_2; linarith
    exact_mod_cast h
  have diff_det_eq_of_matrix_lem_6 : g.det = g 0 0 * g 0 0 := by rw [Matrix.det_fin_two, h0, hb, ← h_step_hyp_25312]; ring
  have hu := hp (g 0 0) (fun i j => by
    fin_cases i <;> fin_cases j <;> simp [h0, hb, h_step_hyp_25312])
  rcases Int.isUnit_iff.1 hu with h | h <;> rw [diff_det_eq_of_matrix_lem_6, h] at h2 <;> norm_num at h2

end TensorLiouvilleNs66.Z.ArtinGaloisNs1712

namespace TensorLiouvilleNs66.Z.ArtinGaloisNs1712

noncomputable section

def IsNatDegLePred14 (c κ : ℝ) : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
    (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (PolynomialRingsNs360.C.MatrixLinearNs972 t) x → IsAlgebraic (PolynomialRingsNs360.C.MatrixLinearNs972 t) y →
        (minpoly (PolynomialRingsNs360.C.MatrixLinearNs972 t) x).natDegree ≤ m → (minpoly (PolynomialRingsNs360.C.MatrixLinearNs972 t) y).natDegree ≤ m →
          ¬ PolynomialRingsNs360.IsCM x → PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ)) ∧
      ∀ x : ℂ, IsAlgebraic (PolynomialRingsNs360.C.MatrixLinearNs972 t) x → (minpoly (PolynomialRingsNs360.C.MatrixLinearNs972 t) x).natDegree ≤ m →
        PolynomialRingsNs360.IsCM x → ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N x x

theorem artin_galois_eq_lem_9666 (c κ : ℝ) (hb : IsFinrankExistsPred52 c κ) (m : ℕ) : (PolynomialRingsNs360.C.IsNatDegAbsLePred m).Finite := by
  obtain ⟨hκ, hc, hF⟩ := hb
  refine (Set.Finite.biUnion (Set.finite_Icc 2 ⌊c * (m : ℝ) ^ κ⌋₊)
    fun N hN => PolynomialRingsNs360.C.artin_galois_eq_lem_5402 N hN.1).subset ?_
  rintro x ⟨abs_eq_lem_1044, hq, IsPolyCoeffNatDegLePred6⟩
  have hint : IsIntegral ℚ x := (mem_algebraicClosure_iff.1 hq).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨N, hN2, h_abs_le_hyp_192, hrel⟩ := (hF (IntermediateField.adjoin ℚ {x}) inferInstance).2 x
    (IntermediateField.mem_adjoin_simple_self ℚ x) abs_eq_lem_1044
  rw [IntermediateField.adjoin.finrank hint] at h_abs_le_hyp_192
  have hle : (N : ℝ) ≤ c * (m : ℝ) ^ κ := h_abs_le_hyp_192.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast IsPolyCoeffNatDegLePred6)
      (by linarith)) (by linarith))
  exact Set.mem_biUnion ⟨hN2, Nat.le_floor hle⟩ hrel

open Polynomial IntermediateField in
theorem artin_galois_eq_lem_4486 (c κ : ℝ) (hb : IsFinrankExistsPred52 c κ) : IsNatDegLePred14 c κ := by
  have h_ne_zero_hyp_1506 := PolynomialRingsNs360.C.polynomial_rings_eq_lem_4868
  have h_step_hyp_20296 := PolynomialRingsNs360.G.card_eq_lem_362
  have h_eq_hyp_3868 := PolynomialRingsNs360.J.matrix_linear_eq_lem_2022
  have val_fld_1626 := PolynomialRingsNs360.C.core_arithmetic_eq_lem_9286
  have val_fld_4990 := PolynomialRingsNs360.C.core_arithmetic_eq_lem_1946
  have h_eq_hyp_7796 := PolynomialRingsNs360.C.core_arithmetic_eq_lem_9166
  obtain ⟨hκ, hc, hF⟩ := hb
  intro r t ht m
  refine ⟨?_, ?_⟩
  · intro x y N hxa hya hdx hdy h_not_hyp_142 absDef_164
    classical
    have hfin := artin_galois_eq_lem_9666 c κ ⟨hκ, hc, hF⟩ m
    let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
    have hbx : aeval x b ≠ 0 := by
      simp only [b, map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro c' hc' h0
      rw [Set.Finite.mem_toFinset] at hc'
      exact h_not_hyp_142 (PolynomialRingsNs360.C.ArtinGaloisNs866.artin_galois_prop_lem_578 h_ne_zero_hyp_1506 h_step_hyp_20296 h_eq_hyp_3868 c' x hc'.1
        (PolynomialRingsNs360.C.ArtinGaloisNs866.poly_eq_lem_198 c' hc'.2.1) h0)
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        exact absurd absDef_164 (PolynomialRingsNs360.polynomial_rings_eq_lem_5200 _ _)
      · exact h0
    obtain ⟨q, Ψ, hΨ⟩ := val_fld_1626 N hN
    have hxy := (hΨ x y).1 absDef_164
    obtain ⟨a, x', y', h_step_hyp_25058, h_mem_hyp_1130, h_mem_hyp_934, hP⟩ := val_fld_4990 r t ht m x y hxa hya hdx hdy b hbx
    have h_step_hyp_48954 : PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N (x' : ℂ) (y' : ℂ) := by
      refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
      have h1 := hP (PolynomialRingsNs360.C.ArtinGaloisNs866.mvpolyPolyDef_430 (Ψ j)) (by
        rw [PolynomialRingsNs360.C.ArtinGaloisNs866.mvpoly_poly_eq_lem_1294]
        simpa using hxy j)
      rw [PolynomialRingsNs360.C.ArtinGaloisNs866.mvpoly_poly_eq_lem_1294] at h1
      simpa using h1
    have h_not_hyp_106 : ¬ PolynomialRingsNs360.IsCM (x' : ℂ) := by
      intro abs_eq_lem_1044
      apply h_step_hyp_25058
      simp only [b, map_prod]
      refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
      rw [Set.Finite.mem_toFinset]
      exact ⟨abs_eq_lem_1044, x'.2, h_mem_hyp_1130⟩
    have hix := PolynomialRingsNs360.C.ArtinGaloisNs866.poly_eq_lem_198 (x' : ℂ) x'.2
    have h_lt_hyp_560 := PolynomialRingsNs360.C.ArtinGaloisNs866.poly_eq_lem_198 (y' : ℂ) y'.2
    have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
    have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional h_lt_hyp_560
    have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
    have hbound := (hF (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd).1 (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) h_not_hyp_106 h_step_hyp_48954
    have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
      refine (finrank_sup_le _ _).trans ?_
      rw [adjoin.finrank hix, adjoin.finrank h_lt_hyp_560]
      exact Nat.mul_le_mul h_mem_hyp_1130 h_mem_hyp_934
    have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
    refine hbound.trans ?_
    rw [← PolynomialRingsNs360.C.ArtinGaloisNs866.artin_galois_mem_lem_1244]
    refine PolynomialRingsNs360.C.ArtinGaloisNs866.artin_galois_le_lem_1178 hc hκ (by exact_mod_cast hpos) ?_
    have : ((Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) :=
      by exact_mod_cast hfr
    simpa [sq] using this
  · intro x hxa hdx abs_eq_lem_1044
    obtain ⟨MatrixLinearNs996, val_fld_4070, hm0⟩ := (h_eq_hyp_3868 x).1 abs_eq_lem_1044
    have h_mem_hyp_4264 : x ∈ algebraicClosure ℚ ℂ := h_eq_hyp_7796 MatrixLinearNs996 val_fld_4070 x hm0
    have h_diff_hyp_96 := PolynomialRingsNs360.C.artin_galois_eq_lem_5950 val_fld_4990 r t ht m x h_mem_hyp_4264 hdx
    have hix := PolynomialRingsNs360.C.ArtinGaloisNs866.poly_eq_lem_198 x h_mem_hyp_4264
    have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
    obtain ⟨N, hN2, h_le_hyp_4398, hmN⟩ := (hF ℚ⟮x⟯ hfd).2 x (mem_adjoin_simple_self ℚ x) abs_eq_lem_1044
    refine ⟨N, hN2, h_le_hyp_4398.trans ?_, hmN⟩
    rw [adjoin.finrank hix]
    have core_arithmetic_eq_lem_3242 : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast core_arithmetic_eq_lem_3242.trans h_diff_hyp_96
    refine (PolynomialRingsNs360.C.ArtinGaloisNs866.artin_galois_le_lem_1178 (M := (m : ℝ)) hc hκ (by exact_mod_cast core_arithmetic_eq_lem_3242)
      (by exact_mod_cast h_diff_hyp_96)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith))
      (by linarith)

end

end TensorLiouvilleNs66.Z.ArtinGaloisNs1712

namespace TensorLiouvilleNs66.Z.ArtinGaloisNs1712

noncomputable section

theorem artin_galois_exists_lem_642 (S : Finset ℂ) : ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
    (∀ i, t i ∈ S) ∧ ∀ s ∈ S, IsAlgebraic (PolynomialRingsNs360.C.MatrixLinearNs972 t) s := by
  obtain ⟨u, -, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (∅ : Set ℂ) (S : Set ℂ)
    (Set.empty_subset _) (by
      unfold AlgebraicIndepOn
      exact (algebraicIndependent_empty_iff ℚ ℂ).2 (algebraMap ℚ ℂ).injective)
  have h_step_hyp_39884 : u ⊆ S := hu.prop.2
  have hui : AlgebraicIndepOn ℚ id u := hu.prop.1
  have hfin : u.Finite := (S.finite_toSet).subset h_step_hyp_39884
  obtain ⟨r, ⟨e⟩⟩ : ∃ r : ℕ, Nonempty (u ≃ Fin r) := by
    have := hfin.fintype
    exact ⟨_, ⟨Fintype.equivFin u⟩⟩
  let t : Fin r → ℂ := fun i => (e.symm i : ℂ)
  have hr : Set.range t = u := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp [t]⟩
  have hti : AlgebraicIndependent ℚ t := by
    have h1 : AlgebraicIndependent ℚ (fun i : u => (i : ℂ)) := hui
    exact h1.comp e.symm e.symm.injective
  refine ⟨r, t, hti, fun i => h_step_hyp_39884 (e.symm i).2, fun s hs => ?_⟩
  have h_step_hyp_45786 : PolynomialRingsNs360.C.MatrixLinearNs972 t = IntermediateField.adjoin ℚ u := by
    unfold PolynomialRingsNs360.C.MatrixLinearNs972
    rw [hr]
  by_cases artin_galois_eq_lem_9628 : s ∈ u
  · have hmem : s ∈ PolynomialRingsNs360.C.MatrixLinearNs972 t := by
      rw [h_step_hyp_45786]
      exact IntermediateField.subset_adjoin ℚ u artin_galois_eq_lem_9628
    exact isAlgebraic_algebraMap (⟨s, hmem⟩ : PolynomialRingsNs360.C.MatrixLinearNs972 t)
  · by_contra hna
    have matrix_linear_mem_lem_1702 : Transcendental (Algebra.adjoin ℚ (id '' u)) (id s) := by
      rw [Set.image_id]
      intro halg
      apply hna
      rw [h_step_hyp_45786]
      exact (IntermediateField.isAlgebraic_adjoin_iff).2 halg
    have h_mem_hyp_2722 := hui.insert matrix_linear_mem_lem_1702
    have hle := hu.2 ⟨h_mem_hyp_2722, Set.insert_subset (Finset.mem_coe.2 hs) h_step_hyp_39884⟩ (Set.subset_insert s u)
    exact artin_galois_eq_lem_9628 (hle (Set.mem_insert s u))

theorem finrank_nat_deg_le_lem (K0 : IntermediateField ℚ ℂ) (hK0 : K0.FG) :
    ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧ ∃ e : ℕ, 1 ≤ e ∧
      ∀ (L : IntermediateField K0 ℂ), FiniteDimensional K0 L → ∀ y ∈ L,
        IsAlgebraic (PolynomialRingsNs360.C.MatrixLinearNs972 t) y ∧
          (minpoly (PolynomialRingsNs360.C.MatrixLinearNs972 t) y).natDegree ≤ e * Module.finrank K0 L := by
  obtain ⟨S, hS⟩ := hK0
  obtain ⟨r, t, ht, htS, halg⟩ := artin_galois_exists_lem_642 S
  subst hS
  refine ⟨r, t, ht, ?_⟩
  have h_step_hyp_24142 : PolynomialRingsNs360.C.MatrixLinearNs972 t ≤ IntermediateField.adjoin ℚ (S : Set ℂ) := by
    unfold PolynomialRingsNs360.C.MatrixLinearNs972
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin ℚ _ (htS i)
  have h_finite_hyp_86 : FiniteDimensional (PolynomialRingsNs360.C.MatrixLinearNs972 t) (IntermediateField.extendScalars h_step_hyp_24142) := by
    rw [IntermediateField.extendScalars_adjoin h_step_hyp_24142]
    exact IntermediateField.finiteDimensional_adjoin (fun s hs => (halg s hs).isIntegral)
  set K0 := IntermediateField.adjoin ℚ (S : Set ℂ) with h_step_hyp_60462
  refine ⟨IntermediateField.relfinrank (PolynomialRingsNs360.C.MatrixLinearNs972 t) K0, ?_, ?_⟩
  · rw [IntermediateField.relfinrank_eq_finrank_of_le h_step_hyp_24142]
    exact Module.finrank_pos
  intro L hL y hy
  let L' : IntermediateField ℚ ℂ := L.restrictScalars ℚ
  have hKL : K0 ≤ L' := fun k hk => L.algebraMap_mem (⟨k, hk⟩ : K0)
  have schemes_curves_eq_lem_3492 : IntermediateField.extendScalars hKL = L := by
    ext z; exact Iff.rfl
  have h_finrank_hyp_56 : IntermediateField.relfinrank K0 L' = Module.finrank K0 L := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hKL, schemes_curves_eq_lem_3492]
  have hmul := IntermediateField.relfinrank_mul_relfinrank h_step_hyp_24142 hKL
  rw [h_finrank_hyp_56] at hmul
  have prop_fld_480 : PolynomialRingsNs360.C.MatrixLinearNs972 t ≤ L' := h_step_hyp_24142.trans hKL
  set B := IntermediateField.extendScalars prop_fld_480 with h_step_hyp_21066
  have hB : Module.finrank (PolynomialRingsNs360.C.MatrixLinearNs972 t) B =
      IntermediateField.relfinrank (PolynomialRingsNs360.C.MatrixLinearNs972 t) K0 * Module.finrank K0 L := by
    rw [hmul, IntermediateField.relfinrank_eq_finrank_of_le prop_fld_480]
  have h_lt_hyp_2276 : 0 < IntermediateField.relfinrank (PolynomialRingsNs360.C.MatrixLinearNs972 t) K0 := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le h_step_hyp_24142]
    exact Module.finrank_pos
  have hpos : 0 < Module.finrank (PolynomialRingsNs360.C.MatrixLinearNs972 t) B := by
    rw [hB]; exact Nat.mul_pos h_lt_hyp_2276 Module.finrank_pos
  have h_finite_hyp_102 : FiniteDimensional (PolynomialRingsNs360.C.MatrixLinearNs972 t) B := Module.finite_of_finrank_pos hpos
  have h_mem_hyp_1420 : y ∈ B := hy
  let core_arithmetic_lt_lem_170 : B := ⟨y, h_mem_hyp_1420⟩
  have hint : IsIntegral (PolynomialRingsNs360.C.MatrixLinearNs972 t) core_arithmetic_lt_lem_170 := IsIntegral.of_finite _ _
  have artin_galois_exists_of_submodule_matrix_lem : minpoly (PolynomialRingsNs360.C.MatrixLinearNs972 t) y = minpoly (PolynomialRingsNs360.C.MatrixLinearNs972 t) core_arithmetic_lt_lem_170 :=
    minpoly.algebraMap_eq (algebraMap B ℂ).injective core_arithmetic_lt_lem_170
  refine ⟨?_, ?_⟩
  · have h2 : IsIntegral (PolynomialRingsNs360.C.MatrixLinearNs972 t) (algebraMap B ℂ core_arithmetic_lt_lem_170) := hint.algebraMap
    exact h2.isAlgebraic
  · haveI : Module.Free (PolynomialRingsNs360.C.MatrixLinearNs972 t) B := Module.Free.of_divisionRing _ _
    rw [artin_galois_exists_of_submodule_matrix_lem, ← hB]
    exact minpoly.natDegree_le core_arithmetic_lt_lem_170

end

end TensorLiouvilleNs66.Z.ArtinGaloisNs1712

namespace TensorLiouvilleNs66.Z.ArtinGaloisNs1712

noncomputable section

theorem artin_galois_eq_lem_1888 {K E E' : Type} [Field K] [Field E] [Field E'] [Algebra K E] [Algebra K E']
    (f : E →ₐ[K] E') (s : Set E) : TensorLiouvilleNs66.artinGaloisDef_56 K (f '' s) = TensorLiouvilleNs66.artinGaloisDef_56 K s := by
  have hinj : Function.Injective f := f.toRingHom.injective
  apply le_antisymm
  · unfold TensorLiouvilleNs66.artinGaloisDef_56
    obtain ⟨I', h_step_hyp_40532, hI', h_step_hyp_18304⟩ :=
      Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K E').eRk (f '' s)))
    have heq : f '' (f ⁻¹' I' ∩ s) = I' := by
      apply le_antisymm
      · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩; exact hx
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := h_step_hyp_40532 hy
        exact ⟨x, ⟨hy, hx⟩, rfl⟩
    refine Matroid.le_eRk_iff.2 ⟨f ⁻¹' I' ∩ s, Set.inter_subset_right, ?_, ?_⟩
    · rw [AlgebraicIndependent.matroid_indep_iff] at hI' ⊢
      rw [← heq] at hI'
      have h1 := (algebraicIndependent_image hinj.injOn).2 hI'
      exact AlgebraicIndependent.of_comp f h1
    · rw [← h_step_hyp_18304]
      calc (f ⁻¹' I' ∩ s).encard = (f '' (f ⁻¹' I' ∩ s)).encard := (hinj.encard_image _).symm
        _ = I'.encard := by rw [heq]
  · unfold TensorLiouvilleNs66.artinGaloisDef_56
    obtain ⟨I, hIs, hI, hIc⟩ :=
      Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K E).eRk s))
    refine Matroid.le_eRk_iff.2 ⟨f '' I, Set.image_mono hIs, ?_, by rw [hinj.encard_image, hIc]⟩
    rw [AlgebraicIndependent.matroid_indep_iff] at hI ⊢
    have h1 : AlgebraicIndependent K (fun x : I => f (x : E)) := hI.map' hinj
    exact (algebraicIndependent_image hinj.injOn).1 h1

def artinGaloisDef_1232 (σ : ℕ → ℂ →+* ℂ) : CoreArithmeticNs212 ℂ →+* CoreArithmeticNs212 ℂ where
  toFun := Filter.Germ.map' (fun f m => σ m (f m)) (by
    intro f g h
    filter_upwards [h] with m hm
    simp [hm])
  map_one' := congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_one)
  map_mul' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_mul (u m) (v m))
  map_zero' := congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_zero)
  map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_add (u m) (v m))

theorem artin_galois_eq_lem_9574 (σ : ℕ → ℂ →+* ℂ) (f : ℕ → ℂ) :
    artinGaloisDef_1232 σ (Filter.Germ.ofFun f : CoreArithmeticNs212 ℂ) = Filter.Germ.ofFun (fun m => σ m (f m)) := rfl

theorem artin_galois_eq_lem_9916 (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ) (s : Set (CoreArithmeticNs212 ℂ)) :
    artinGaloisDef_1600 K0 (artinGaloisDef_1232 (fun m => (σ m).toRingHom) '' s) = artinGaloisDef_1600 K0 s := by
  letI : Algebra K0 (CoreArithmeticNs212 ℂ) := (artinGaloisDef_494.comp (algebraMap K0 ℂ)).toAlgebra
  have hcomm : ∀ k : K0, artinGaloisDef_1232 (fun m => (σ m).toRingHom) (algebraMap K0 (CoreArithmeticNs212 ℂ) k) =
      algebraMap K0 (CoreArithmeticNs212 ℂ) k := by
    intro k
    show artinGaloisDef_1232 (fun m => (σ m).toRingHom) (Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ k)) =
      Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ k)
    rw [artin_galois_eq_lem_9574]
    exact congrArg Filter.Germ.ofFun (funext fun m => (σ m).commutes k)
  let Ψ : CoreArithmeticNs212 ℂ →ₐ[K0] CoreArithmeticNs212 ℂ := { artinGaloisDef_1232 (fun m => (σ m).toRingHom) with commutes' := hcomm }
  exact artin_galois_eq_lem_1888 Ψ s

theorem artin_galois_eq_lem_8120 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ)
    (x : ℕ → Fin n → ℂ) :
    Set.range (artinGaloisDef_308 (fun m i => σ m (x m i))) =
      artinGaloisDef_1232 (fun m => (σ m).toRingHom) '' Set.range (artinGaloisDef_308 x) := by
  rw [← Set.range_comp]
  rfl

theorem artin_galois_eq_lem_2562 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ)
    (x : ℕ → Fin n → ℂ) :
    artinGaloisDef_1600 K0 (Set.range (artinGaloisDef_308 (fun m i => σ m (x m i)))) = artinGaloisDef_1600 K0 (Set.range (artinGaloisDef_308 x)) := by
  rw [artin_galois_eq_lem_8120, artin_galois_eq_lem_9916]

end

end TensorLiouvilleNs66.Z.ArtinGaloisNs1712

namespace TensorLiouvilleNs66.Z.ArtinGaloisNs1712

noncomputable section

theorem card_le_lem_620 {n : ℕ} (y : Fin n → ℂ) (r : ℕ) (h : IsArtinGaloisEqPred1350 y r) :
    ∃ p : Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n),
      p.1.card ≤ r ∧ WittSubspaceNs8 p.1 p.2.1 p.2.2 y := by
  classical
  unfold IsArtinGaloisEqPred1350 TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred108 at h
  obtain ⟨T, hT, hi⟩ := h
  let CoreArithmeticNs782 : Finset (Fin n) := Finset.univ.filter (fun i => PolynomialRingsNs360.IsCM (y i))
  have prop_fld_2190 : ∀ i, i ∈ CoreArithmeticNs782 ↔ PolynomialRingsNs360.IsCM (y i) := fun i => by simp [CoreArithmeticNs782]
  have hex : ∀ i, ∃ j, ((i ∈ CoreArithmeticNs782 ∨ i ∈ T) → j = i) ∧
      (i ∉ CoreArithmeticNs782 → j ∈ T ∧ j ∉ CoreArithmeticNs782 ∧ ∃ N : ℕ, PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N (y j) (y i)) := by
    intro i
    by_cases hc : i ∈ CoreArithmeticNs782
    · exact ⟨i, fun _ => rfl, fun h => absurd hc h⟩
    by_cases h_mem_hyp_4128 : i ∈ T
    · exact ⟨i, fun _ => rfl, fun _ => ⟨h_mem_hyp_4128, hc, 1, polynomial_rings_eq_lem_4932 _⟩⟩
    rcases hi i with ⟨c, abs_eq_lem_1044, h_exp_le_hyp_16⟩ | ⟨j, hj, N, hN⟩
    · exact absurd ((prop_fld_2190 i).2 (by rw [h_exp_le_hyp_16 y (Set.mem_singleton y)]; exact abs_eq_lem_1044)) hc
    · refine ⟨j, fun h => ?_, fun _ => ⟨hj, fun hjc => hc ((prop_fld_2190 i).2 ?_), N,
        hN y (Set.mem_singleton y)⟩⟩
      · rcases h with h | h
        · exact absurd h hc
        · exact absurd h h_mem_hyp_4128
      · exact (PolynomialRingsNs360.J.matrix_linear_eq_lem_7946 N _ _ (hN y (Set.mem_singleton y))).1 ((prop_fld_2190 j).1 hjc)
  choose a ha using hex
  exact ⟨⟨T, CoreArithmeticNs782, a⟩, hT, prop_fld_2190, fun i hi => (ha i).1 (Or.inl hi), fun i hi => (ha i).1 (Or.inr hi),
    fun i hi => (ha i).2 hi⟩

theorem artin_galois_mem_lem_1270 {n : ℕ} {T CoreArithmeticNs782 : Finset (Fin n)} {a : Fin n → Fin n} {y : Fin n → ℂ}
    (h : WittSubspaceNs8 T CoreArithmeticNs782 a y) : (∀ i, a (a i) = a i) ∧ (∀ i, a i ∈ CoreArithmeticNs782 → i ∈ CoreArithmeticNs782) := by
  obtain ⟨-, prop_fld_2190, hT, hoff⟩ := h
  refine ⟨fun i => ?_, fun i hai => ?_⟩
  · by_cases hi : i ∈ CoreArithmeticNs782
    · rw [prop_fld_2190 i hi, prop_fld_2190 i hi]
    · exact hT _ (hoff i hi).1
  · by_contra hi
    exact (hoff i hi).2.1 hai

theorem artin_galois_eq_lem_7714 {n : ℕ} {T CoreArithmeticNs782 : Finset (Fin n)} {a : Fin n → Fin n} {y : Fin n → ℂ}
    (σ : ℂ →+* ℂ) (h : WittSubspaceNs8 T CoreArithmeticNs782 a y) : WittSubspaceNs8 T CoreArithmeticNs782 a (fun i => σ (y i)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i => (h1 i).trans ((TensorLiouvilleNs66.Z.PolynomialRingsNs576.polynomial_rings_iff_lem_502 σ).2 (y i)).symm, h2, h3, fun i hi => ?_⟩
  obtain ⟨ha, hac, N, hN⟩ := h4 i hi
  exact ⟨ha, hac, N, ((TensorLiouvilleNs66.Z.PolynomialRingsNs576.polynomial_rings_iff_lem_502 σ).1 N _ _).2 hN⟩

def mvpolyPolyIdealDef_110 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    Ideal (MvPolynomial (Fin n) K0) where
  carrier := mvpolyPolyDef_840 K0 x
  add_mem' := fun {F G} hF hG => by
    have hF' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0 := hF
    have hG' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0 := hG
    show ∀ᶠ m in hyp, MvPolynomial.aeval (x m) (F + G) = 0
    filter_upwards [hF', hG'] with m h1 h2
    rw [map_add, h1, h2, add_zero]
  zero_mem' := Filter.Eventually.of_forall fun m => map_zero _
  smul_mem' := fun c {F} hF => by
    have hF' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0 := hF
    show ∀ᶠ m in hyp, MvPolynomial.aeval (x m) (c * F) = 0
    filter_upwards [hF'] with m h
    rw [map_mul, h, mul_zero]

theorem ideal_eq_lem_98 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    ∃ PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) K0),
      ∀ F, F ∈ mvpolyPolyDef_840 K0 x ↔ F ∈ Ideal.span (PolynomialRingsNs1066 : Set (MvPolynomial (Fin n) K0)) := by
  obtain ⟨PolynomialRingsNs1066, h_le_hyp_6126⟩ := IsNoetherian.noetherian (mvpolyPolyIdealDef_110 K0 x)
  refine ⟨PolynomialRingsNs1066, fun F => ?_⟩
  rw [show Ideal.span (PolynomialRingsNs1066 : Set (MvPolynomial (Fin n) K0)) = mvpolyPolyIdealDef_110 K0 x from h_le_hyp_6126]
  exact Iff.rfl

theorem artin_galois_mem_of_mvpoly_poly_lem_140 {n : ℕ} {K0 : IntermediateField ℚ ℂ}
    (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) K0)) (y : Fin n → ℂ)
    (h : ∀ F ∈ PolynomialRingsNs1066, MvPolynomial.aeval y F = 0) : y ∈ TensorLiouvilleNs66.IsMvpolyPolyAbsEqZeroPred2 (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) := by
  intro F hF
  unfold mvpolyPolyMvpolyDef_328 at hF
  obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hF
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  exact h G hG

theorem matrix_linear_eq_of_matrix_lem_16 {n : ℕ} {K0 : IntermediateField ℚ ℂ} (σ : ℂ →ₐ[K0] ℂ) (y : Fin n → ℂ)
    (F : MvPolynomial (Fin n) K0) :
    MvPolynomial.aeval (fun i => σ (y i)) F = σ (MvPolynomial.aeval y F) :=
  (MvPolynomial.comp_aeval_apply y σ F).symm

theorem sqrt_lt_lem_6 (A : ℝ) : ∃ D : ℝ, ∀ d : ℝ, D < d → A * Real.sqrt d < d := by
  refine ⟨A ^ 2 + 1, fun d hd => ?_⟩
  have core_arithmetic_exists_lem_828 : 0 < d := by nlinarith [sq_nonneg A]
  have hs : |A| < Real.sqrt d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg A) (by linarith)
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.2 core_arithmetic_exists_lem_828
  calc A * Real.sqrt d ≤ |A| * Real.sqrt d := mul_le_mul_of_nonneg_right (le_abs_self A) hs0.le
    _ < Real.sqrt d * Real.sqrt d := mul_lt_mul_of_pos_right hs hs0
    _ = d := Real.mul_self_sqrt core_arithmetic_exists_lem_828.le

theorem sqrt_eq_lem_24 (c κ e d : ℝ) (_hc : 0 ≤ c) (hκ : 0 < κ) (he : 0 ≤ e) (hd : 0 ≤ d) :
    (10 * (c * (e * d) ^ (2 * κ)) ^ 2) ^ (1 / (8 * κ)) =
      ((10 * c ^ 2) ^ (1 / (8 * κ)) * Real.sqrt e) * Real.sqrt d := by
  have hM : 0 ≤ e * d := mul_nonneg he hd
  have h1 : (c * (e * d) ^ (2 * κ)) ^ 2 = c ^ 2 * (e * d) ^ (4 * κ) := by
    rw [mul_pow, ← Real.rpow_natCast ((e * d) ^ (2 * κ)) 2, ← Real.rpow_mul hM,
      show (2 * κ * ((2 : ℕ) : ℝ)) = 4 * κ by push_cast; ring]
  rw [h1, ← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg hM _), ← Real.rpow_mul hM,
    show 4 * κ * (1 / (8 * κ)) = 1 / 2 by field_simp; ring, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul he]
  ring

theorem artin_galois_le_lem_2646 {c κ e : ℝ} (hc : 1 ≤ c) (hκ : 0 < κ) (he : 1 ≤ e) (D : ℝ) :
    ∃ B : ℕ, ∀ d : ℝ, 0 ≤ d → (B : ℝ) < c * (e * d) ^ (2 * κ) → D < d := by
  refine ⟨⌈c * (e * max D 0) ^ (2 * κ)⌉₊, fun d hd h => ?_⟩
  have h1 : c * (e * max D 0) ^ (2 * κ) < c * (e * d) ^ (2 * κ) := lt_of_le_of_lt (Nat.le_ceil _) h
  have h2 : (e * max D 0) ^ (2 * κ) < (e * d) ^ (2 * κ) := lt_of_mul_lt_mul_left h1 (by linarith)
  have h3 : e * max D 0 < e * d :=
    (Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by linarith)).1 h2
  have h4 : max D 0 < d := lt_of_mul_lt_mul_left h3 (by linarith)
  exact lt_of_le_of_lt (le_max_left _ _) h4

end

end TensorLiouvilleNs66.Z.ArtinGaloisNs1712

namespace TensorLiouvilleNs66.Z.ArtinGaloisNs1712

noncomputable section

theorem artin_galois_prop_of_mvpoly_poly_lem_416 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) K0))
    (T CoreArithmeticNs782 : Finset (Fin n)) (a : Fin n → Fin n) (ε h_step_hyp_4322 : ℝ)
    (h_step_hyp_30 : ∀ T' : ℝ, 1 ≤ T' → ∀ (N : Fin n → ℕ) (MatrixLinearNs1282 : Finset (Fin n → ℂ)),
      (∀ z ∈ MatrixLinearNs1282, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
          (∀ i, (g i).det = N i) ∧ TensorLiouvilleNs66.IsMvpolyPolyPropPred20 (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 g z) →
      h_step_hyp_4322 * T' ^ ε < (MatrixLinearNs1282.card : ℝ) →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          IsMvpolyPolyCoeffEqZeroPred2 (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 g z ∧ z 0 ∈ MatrixLinearNs1282)
    (sumDef_200 : Fin n → ℂ) (hfd : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range sumDef_200)))
    (h_coeff_eq_hyp_48 : WittSubspaceNs8 T CoreArithmeticNs782 a sumDef_200) (h_le_hyp_6126 : ∀ F ∈ PolynomialRingsNs1066, MvPolynomial.aeval sumDef_200 F = 0)
    (IsPolynomialRingsExistsPred208 : Fin n → ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hrel : ∀ i, PolynomialRingsNs360.IsPolynomialRingsExistsPred266 (IsPolynomialRingsExistsPred208 i) (sumDef_200 (a i)) (sumDef_200 i)) (h_le_hyp_3122 : ∀ i ∈ CoreArithmeticNs782, 2 ≤ IsPolynomialRingsExistsPred208 i)
    (hNX : ∀ i, (IsPolynomialRingsExistsPred208 i : ℝ) ≤ X)
    (hineq : h_step_hyp_4322 * (10 * X ^ 2) ^ ε <
      (Module.finrank K0 (IntermediateField.adjoin K0 (Set.range sumDef_200)) : ℝ)) :
    ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (sumDef_200 i)) ∧
      ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
        IsMvpolyPolyCoeffEqZeroPred2 (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 g z ∧ TensorLiouvilleNs66.artinGaloisDef_534 (z 0) = y := by
  classical
  set L := IntermediateField.adjoin K0 (Set.range sumDef_200) with h_log_abs_hyp_20
  have h_mem_hyp_3774 : ∀ i, sumDef_200 i ∈ L := fun i => IntermediateField.subset_adjoin K0 _ ⟨i, rfl⟩
  let matrixLinearDef_1036 : (L →ₐ[K0] ℂ) → Fin n → ℂ := fun ι i => ι ⟨sumDef_200 i, h_mem_hyp_3774 i⟩
  have schemes_curves_eq_lem_3492 : ∀ ι : L →ₐ[K0] ℂ, ∃ σ : ℂ →ₐ[K0] ℂ, matrixLinearDef_1036 ι = fun i => σ (sumDef_200 i) := by
    intro ι
    have : Algebra.IsAlgebraic K0 L := Algebra.IsAlgebraic.of_finite K0 L
    obtain ⟨σ, hσ⟩ := PolynomialRingsNs360.C.polynomial_rings_eq_lem_4868.1 K0 L (L.val) ι
    exact ⟨σ, funext fun i => (congrArg (fun f : L →ₐ[K0] ℂ => f ⟨sumDef_200 i, h_mem_hyp_3774 i⟩) hσ).symm⟩
  have hlift := fun (w : ℂ) => norm_abs_le_lem_38 w
  choose matrixLinearDef_1552 h_step_hyp_46210 h_step_hyp_60962 h_step_hyp_31480 h_step_hyp_28390 using hlift
  let mvpolyPolyDef_626 : (Fin n → ℂ) → (Fin n → ℂ) := fun y i => matrixLinearDef_1552 (y i)
  have h_step_hyp_16642 : ∀ y, TensorLiouvilleNs66.artinGaloisDef_534 (mvpolyPolyDef_626 y) = y := fun y => funext fun i => h_step_hyp_28390 (y i)
  let MatrixLinearNs1282 : Finset (Fin n → ℂ) := Finset.univ.image (fun ι => mvpolyPolyDef_626 (matrixLinearDef_1036 ι))
  have hinj : Function.Injective (fun ι : L →ₐ[K0] ℂ => mvpolyPolyDef_626 (matrixLinearDef_1036 ι)) := by
    intro ι ι' h
    have h1 : matrixLinearDef_1036 ι = matrixLinearDef_1036 ι' := by
      have h2 := congrArg TensorLiouvilleNs66.artinGaloisDef_534 h
      simp only [h_step_hyp_16642] at h2
      exact h2
    refine IntermediateField.algHom_ext_of_eq_adjoin (↥K0) h_log_abs_hyp_20 ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun h1 i
  have hcard : (MatrixLinearNs1282.card : ℝ) = Module.finrank K0 L := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card]
  have h_exists_hyp_196 : ∀ z ∈ MatrixLinearNs1282, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ 10 * X ^ 2) ∧
        (∀ i, (g i).det = IsPolynomialRingsExistsPred208 i) ∧ TensorLiouvilleNs66.IsMvpolyPolyPropPred20 (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 g z := by
    intro z hz
    obtain ⟨ι, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨σ, hσ⟩ := schemes_curves_eq_lem_3492 ι
    have h_step_hyp_35116 : ∀ i, PolynomialRingsNs360.IsPolynomialRingsExistsPred266 (IsPolynomialRingsExistsPred208 i) (matrixLinearDef_1036 ι (a i)) (matrixLinearDef_1036 ι i) := by
      intro i
      rw [hσ]
      exact ((TensorLiouvilleNs66.Z.PolynomialRingsNs576.polynomial_rings_iff_lem_502 σ.toRingHom).1 _ _ _).2 (hrel i)
    have hg : ∀ i, ∃ g : Matrix (Fin 2) (Fin 2) ℤ, PolynomialRingsNs360.J.MatrixLinearNs120 g ∧ g.det = (IsPolynomialRingsExistsPred208 i : ℤ) ∧
        PolynomialRingsNs360.IsDetMatrixLtPred g (mvpolyPolyDef_626 (matrixLinearDef_1036 ι) (a i)) (mvpolyPolyDef_626 (matrixLinearDef_1036 ι) i) := by
      intro i
      have h1 : PolynomialRingsNs360.IsPolynomialRingsExistsPred266 (IsPolynomialRingsExistsPred208 i) (PolynomialRingsNs360.artinGaloisDef_834 (mvpolyPolyDef_626 (matrixLinearDef_1036 ι) (a i))) (PolynomialRingsNs360.artinGaloisDef_834 (mvpolyPolyDef_626 (matrixLinearDef_1036 ι) i)) := by
        rw [← artin_galois_eq_lem_5492 (h_step_hyp_46210 _), ← artin_galois_eq_lem_5492 (h_step_hyp_46210 _)]
        show PolynomialRingsNs360.IsPolynomialRingsExistsPred266 (IsPolynomialRingsExistsPred208 i) (TensorLiouvilleNs66.artinGaloisDef_834 (matrixLinearDef_1552 (matrixLinearDef_1036 ι (a i)))) (TensorLiouvilleNs66.artinGaloisDef_834 (matrixLinearDef_1552 (matrixLinearDef_1036 ι i)))
        rw [h_step_hyp_28390, h_step_hyp_28390]
        exact h_step_hyp_35116 i
      exact PolynomialRingsNs360.J.matrix_linear_eq_lem_4496 (IsPolynomialRingsExistsPred208 i) _ _ (h_step_hyp_46210 _) (h_step_hyp_46210 _) h1
    choose h_step_hyp_1028 h_step_hyp_13988 h_mem_hyp_16 h_le_hyp_15442 using hg
    have h_det_hyp_34 : ∀ i, ((h_step_hyp_1028 i).map (Int.cast : ℤ → ℝ)).det = (IsPolynomialRingsExistsPred208 i : ℝ) := by
      intro i
      have h := h_mem_hyp_16 i
      rw [Matrix.det_fin_two] at h ⊢
      simp only [Matrix.map_apply]
      have h' : (((h_step_hyp_1028 i 0 0 * h_step_hyp_1028 i 1 1 - h_step_hyp_1028 i 0 1 * h_step_hyp_1028 i 1 0 : ℤ)) : ℝ) = ((IsPolynomialRingsExistsPred208 i : ℤ) : ℝ) := by
        rw [h]
      push_cast at h'
      exact h'
    have heqR : ∀ i, ((((h_step_hyp_1028 i).map (Int.cast : ℤ → ℝ)) 0 0 : ℝ) : ℂ) * mvpolyPolyDef_626 (matrixLinearDef_1036 ι) (a i) +
        ((((h_step_hyp_1028 i).map (Int.cast : ℤ → ℝ)) 0 1 : ℝ) : ℂ) =
        mvpolyPolyDef_626 (matrixLinearDef_1036 ι) i * (((((h_step_hyp_1028 i).map (Int.cast : ℤ → ℝ)) 1 0 : ℝ) : ℂ) * mvpolyPolyDef_626 (matrixLinearDef_1036 ι) (a i) +
          ((((h_step_hyp_1028 i).map (Int.cast : ℤ → ℝ)) 1 1 : ℝ) : ℂ)) := by
      intro i
      have h := (h_le_hyp_15442 i).2
      simp only [Matrix.map_apply, Complex.ofReal_intCast]
      exact h
    refine ⟨fun i => (h_step_hyp_1028 i).map (Int.cast : ℤ → ℝ), fun i r s => ⟨⟨h_step_hyp_1028 i r s, rfl⟩, ?_⟩,
      h_det_hyp_34, ?_, fun i => ⟨h_step_hyp_60962 _, h_step_hyp_31480 _, h_step_hyp_46210 _, ?_, heqR i, fun hi => ⟨h_coeff_eq_hyp_48.2.1 i hi, ?_⟩⟩⟩
    · have hb := det_abs_le_of_matrix_lem_6 ((h_step_hyp_1028 i).map (Int.cast : ℤ → ℝ)) (mvpolyPolyDef_626 (matrixLinearDef_1036 ι) (a i)) (mvpolyPolyDef_626 (matrixLinearDef_1036 ι) i)
        (fun r s => ⟨h_step_hyp_1028 i r s, rfl⟩) (by rw [h_det_hyp_34]; exact_mod_cast (by
          have := (h_le_hyp_15442 i).1; rw [h_mem_hyp_16 i] at this; exact_mod_cast this))
        (h_step_hyp_60962 _) (sqrt_le_of_norm_abs_lem (h_step_hyp_46210 _) (h_step_hyp_60962 _) (h_step_hyp_31480 _)) (h_step_hyp_60962 _)
        (sqrt_le_of_norm_abs_lem (h_step_hyp_46210 _) (h_step_hyp_60962 _) (h_step_hyp_31480 _)) (heqR i) r s
      rw [h_det_hyp_34] at hb
      have val_fld_4070 : (0 : ℝ) ≤ IsPolynomialRingsExistsPred208 i := Nat.cast_nonneg _
      have hsq : (IsPolynomialRingsExistsPred208 i : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ val_fld_4070 (hNX i) 2
      linarith
    · exact artin_galois_mem_of_mvpoly_poly_lem_140 PolynomialRingsNs1066 _ (by
        rw [h_step_hyp_16642, hσ]
        intro F hF
        rw [matrix_linear_eq_of_matrix_lem_16, h_le_hyp_6126 F hF, map_zero])
    · rw [h_det_hyp_34]
      have := (h_le_hyp_15442 i).1
      rw [h_mem_hyp_16 i] at this
      exact_mod_cast this
    · have hai := h_coeff_eq_hyp_48.2.1 i hi
      have hM := h_le_hyp_15442 i
      rw [hai] at hM
      have h2 : (2 : ℤ) ≤ (h_step_hyp_1028 i).det := by rw [h_mem_hyp_16 i]; exact_mod_cast h_le_hyp_3122 i hi
      have := artin_galois_ne_zero_of_matrix_det_lem_4 (h_step_hyp_1028 i) (mvpolyPolyDef_626 (matrixLinearDef_1036 ι) i) (h_step_hyp_46210 _) (h_step_hyp_13988 i) hM h2
      simp only [Matrix.map_apply]
      exact_mod_cast this
  have val_fld_5822 : (1 : ℝ) ≤ 10 * X ^ 2 := by nlinarith
  have hlt : h_step_hyp_4322 * (10 * X ^ 2) ^ ε < (MatrixLinearNs1282.card : ℝ) := by rw [hcard]; exact hineq
  obtain ⟨g, z, h_step_hyp_44144, h_step_hyp_21172⟩ := h_step_hyp_30 _ val_fld_5822 IsPolynomialRingsExistsPred208 MatrixLinearNs1282 h_exists_hyp_196 hlt
  obtain ⟨ι, -, hι⟩ := Finset.mem_image.1 h_step_hyp_21172
  obtain ⟨σ, hσ⟩ := schemes_curves_eq_lem_3492 ι
  refine ⟨matrixLinearDef_1036 ι, ⟨σ, hσ⟩, g, z, h_step_hyp_44144, ?_⟩
  rw [← hι, h_step_hyp_16642]

end

end TensorLiouvilleNs66.Z.ArtinGaloisNs1712

namespace TensorLiouvilleNs66.Z.ArtinGaloisNs1712

noncomputable section

theorem artin_galois_le_lem_2624 : TensorLiouvilleNs66.Z.IsMvpolyPolyEventuallyPred := by
  intro c κ hb h_step_hyp_48220 n K0 hK0 x r hrn h_norm_lt_hyp_26 halg
  classical
  have hκ : 1 ≤ κ := hb.1
  have hc : 1 ≤ c := hb.2.1
  have hL := artin_galois_eq_lem_4486 c κ hb
  obtain ⟨IsMvpolyPolyCoeffNeZeroPred, t, ht, e, he1, IsPolyCoeffNatDegLePred6⟩ := finrank_nat_deg_le_lem K0 hK0
  obtain ⟨PolynomialRingsNs1066, h_le_hyp_6126⟩ := ideal_eq_lem_98 K0 x
  have h_mvpoly_poly_eventually_hyp : ∀ᶠ m in hyp, ∀ F ∈ PolynomialRingsNs1066, MvPolynomial.aeval (x m) F = 0 :=
    (Filter.eventually_all_finset PolynomialRingsNs1066).2 fun F hF => (h_le_hyp_6126 F).2 (Ideal.subset_span hF)
  have h_ne_zero_hyp_1144 : ∀ᶠ m in hyp, ∃ p : Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n),
      p.1.card ≤ r ∧ WittSubspaceNs8 p.1 p.2.1 p.2.2 (x m) := by
    filter_upwards [h_norm_lt_hyp_26.1] with m hm
    exact card_le_lem_620 (x m) r hm.1
  obtain ⟨⟨T, CoreArithmeticNs782, a⟩, h_step_hyp_12492⟩ := artin_galois_eventually_lem_146 _ h_ne_zero_hyp_1144
  obtain ⟨m0, hm0⟩ := h_step_hyp_12492.exists
  have h_le_hyp_5486 : T.card ≤ r := hm0.1
  obtain ⟨prop_fld_1970, h_step_hyp_47950⟩ := artin_galois_mem_lem_1270 hm0.2
  let matrixLinearDef_510 : ℕ → ℕ := fun m => Module.finrank K0 (IntermediateField.adjoin K0 (Set.range (x m)))
  let CoreArithmeticNs3780 : ℕ → ℕ := fun m => e * matrixLinearDef_510 m
  have h_eventually_hyp_32 : ∀ᶠ m in hyp,
      FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range (x m))) := by
    filter_upwards [halg] with m hm
    refine IntermediateField.finiteDimensional_adjoin (fun y hy => ?_)
    obtain ⟨i, rfl⟩ := hy
    exact (hm i).isIntegral
  have h_poly_hyp_4 : ∀ᶠ m in hyp, ∀ i, ∃ N : ℕ, PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N (x m (a i)) (x m i) ∧
      (i ∈ CoreArithmeticNs782 → 2 ≤ N) ∧ (N : ℝ) ≤ c * (CoreArithmeticNs3780 m : ℝ) ^ (2 * κ) := by
    filter_upwards [h_eventually_hyp_32, h_step_hyp_12492] with m hfd h_coeff_eq_hyp_48
    obtain ⟨-, h_step_hyp_12602, h_step_hyp_20124, -, hoff⟩ := h_coeff_eq_hyp_48
    intro i
    have hd := fun j => IsPolyCoeffNatDegLePred6 _ hfd (x m j) (IntermediateField.subset_adjoin K0 _ ⟨j, rfl⟩)
    by_cases hi : i ∈ CoreArithmeticNs782
    · have hai : a i = i := h_step_hyp_20124 i hi
      obtain ⟨N, hN2, h_le_hyp_4398, h_eq_hyp_1912⟩ :=
        (hL IsMvpolyPolyCoeffNeZeroPred t ht (CoreArithmeticNs3780 m)).2 (x m i) (hd i).1 (hd i).2 ((h_step_hyp_12602 i).1 hi)
      exact ⟨N, by rw [hai]; exact h_eq_hyp_1912, fun _ => hN2, h_le_hyp_4398⟩
    · obtain ⟨-, hac, N, hN⟩ := hoff i hi
      have h_not_hyp_142 : ¬ PolynomialRingsNs360.IsCM (x m (a i)) := fun h => hac ((h_step_hyp_12602 (a i)).2 h)
      exact ⟨N, hN, fun h => absurd h hi,
        (hL IsMvpolyPolyCoeffNeZeroPred t ht (CoreArithmeticNs3780 m)).1 _ _ N (hd (a i)).1 (hd i).1 (hd (a i)).2 (hd i).2 h_not_hyp_142 hN⟩
  obtain ⟨i0, -, matrix_linear_eq_zero_lem_1390⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), i ∉ T :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have h_step_hyp_23322 : ∀ B : ℕ, ∀ᶠ m in hyp, (B : ℝ) < c * (CoreArithmeticNs3780 m : ℝ) ^ (2 * κ) := by
    intro B
    by_contra hB
    have hB' : ∀ᶠ m in hyp, c * (CoreArithmeticNs3780 m : ℝ) ^ (2 * κ) ≤ B := by
      have h1 := (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 hB
      filter_upwards [h1] with m hm
      exact not_lt.1 hm
    have hfix : ∀ᶠ m in hyp, ∃ N : Fin (B + 1),
        PolynomialRingsNs360.IsPolynomialRingsExistsPred266 (N : ℕ) (x m (a i0)) (x m i0) ∧ (i0 ∈ CoreArithmeticNs782 → 2 ≤ (N : ℕ)) := by
      filter_upwards [h_poly_hyp_4, hB'] with m hN hb'
      obtain ⟨N, h1, h2, h3⟩ := hN i0
      have h4 : (N : ℝ) ≤ B := h3.trans hb'
      have h5 : N ≤ B := by exact_mod_cast h4
      exact ⟨⟨N, by omega⟩, h1, h2⟩
    obtain ⟨N, hN⟩ := artin_galois_eventually_lem_146 _ hfix
    have h_mem_hyp_3830 : a i0 ≠ i0 ∨ 2 ≤ (N : ℕ) := by
      by_cases hi : i0 ∈ CoreArithmeticNs782
      · obtain ⟨m1, hm1⟩ := hN.exists
        exact Or.inr (hm1.2 hi)
      · left
        intro h
        have h1 : a i0 ∈ T := (hm0.2.2.2.2 i0 hi).1
        rw [h] at h1
        exact matrix_linear_eq_zero_lem_1390 h1
    have hno := h_norm_lt_hyp_26.2 (N : ℕ) (a i0) i0 h_mem_hyp_3830
    obtain ⟨m1, hm1, matrix_linear_eq_zero_lem_508⟩ := (hN.and hno).exists
    exact matrix_linear_eq_zero_lem_508 hm1.1
  have h_le_hyp_5262 : 0 < κ := by linarith
  obtain ⟨h_step_hyp_4322, h_step_hyp_47506⟩ := h_step_hyp_48220 n (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 prop_fld_1970 h_step_hyp_47950 (1 / (8 * κ)) (by positivity)
  obtain ⟨D, hD⟩ := sqrt_lt_lem_6 (h_step_hyp_4322 * ((10 * c ^ 2) ^ (1 / (8 * κ)) * Real.sqrt e))
  obtain ⟨B, hB⟩ := artin_galois_le_lem_2646 hc h_le_hyp_5262 (show (1 : ℝ) ≤ e by exact_mod_cast he1) D
  have h_eventually_hyp_22 : ∀ᶠ m in hyp,
      h_step_hyp_4322 * (10 * (c * (CoreArithmeticNs3780 m : ℝ) ^ (2 * κ)) ^ 2) ^ (1 / (8 * κ)) < (matrixLinearDef_510 m : ℝ) := by
    filter_upwards [h_step_hyp_23322 B] with m hm
    have h_step_hyp_27176 : (CoreArithmeticNs3780 m : ℝ) = (e : ℝ) * (matrixLinearDef_510 m : ℝ) := by
      show ((e * matrixLinearDef_510 m : ℕ) : ℝ) = _
      push_cast
      ring
    rw [h_step_hyp_27176] at hm ⊢
    have h_le_hyp_4568 := hB (matrixLinearDef_510 m) (Nat.cast_nonneg _) hm
    rw [sqrt_eq_lem_24 c κ e (matrixLinearDef_510 m) (by linarith) h_le_hyp_5262 (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_assoc]
    exact hD _ h_le_hyp_4568
  have hP : ∀ᶠ m in hyp, ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (x m i)) ∧
      ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
        IsMvpolyPolyCoeffEqZeroPred2 (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 g z ∧ TensorLiouvilleNs66.artinGaloisDef_534 (z 0) = y := by
    filter_upwards [h_eventually_hyp_32, h_step_hyp_12492, h_mvpoly_poly_eventually_hyp, h_poly_hyp_4, h_eventually_hyp_22] with m hfd h_coeff_eq_hyp_48 hgs hN core_arithmetic_prop_lem_2620
    choose IsPolynomialRingsExistsPred208 h_step_hyp_50134 h_step_hyp_56274 h_step_hyp_30028 using hN
    have hX : (1 : ℝ) ≤ c * (CoreArithmeticNs3780 m : ℝ) ^ (2 * κ) := by
      have core_arithmetic_eq_lem_3242 : 0 < matrixLinearDef_510 m := Module.finrank_pos
      have h_le_hyp_13224 : 0 < CoreArithmeticNs3780 m := Nat.mul_pos (by omega) core_arithmetic_eq_lem_3242
      have hM1 : (1 : ℝ) ≤ (CoreArithmeticNs3780 m : ℝ) := by exact_mod_cast h_le_hyp_13224
      have h1 := Real.one_le_rpow hM1 (by linarith : (0 : ℝ) ≤ 2 * κ)
      nlinarith
    exact artin_galois_prop_of_mvpoly_poly_lem_416 K0 PolynomialRingsNs1066 T CoreArithmeticNs782 a (1 / (8 * κ)) h_step_hyp_4322 h_step_hyp_47506 (x m) hfd h_coeff_eq_hyp_48.2 hgs IsPolynomialRingsExistsPred208 _ hX h_step_hyp_50134
      (fun i hi => h_step_hyp_56274 i hi) h_step_hyp_30028 core_arithmetic_prop_lem_2620
  have hex : ∀ m, ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (x m i)) ∧
      ((∃ y' : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y' = fun i => σ (x m i)) ∧
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          IsMvpolyPolyCoeffEqZeroPred2 (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 g z ∧ TensorLiouvilleNs66.artinGaloisDef_534 (z 0) = y') →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          IsMvpolyPolyCoeffEqZeroPred2 (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 g z ∧ TensorLiouvilleNs66.artinGaloisDef_534 (z 0) = y) := by
    intro m
    by_cases h : ∃ y' : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y' = fun i => σ (x m i)) ∧
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          IsMvpolyPolyCoeffEqZeroPred2 (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 g z ∧ TensorLiouvilleNs66.artinGaloisDef_534 (z 0) = y'
    · obtain ⟨y', h_step_hyp_42432, hy'⟩ := h
      exact ⟨y', h_step_hyp_42432, fun _ => hy'⟩
    · exact ⟨x m, ⟨AlgHom.id K0 ℂ, rfl⟩, fun h' => absurd h' h⟩
  choose x' h_step_hyp_47020 h_step_hyp_60248 using hex
  choose σ hσ using h_step_hyp_47020
  have h_step_hyp_2490 : x' = fun m i => σ m (x m i) := funext fun m => hσ m
  refine ⟨x', T, CoreArithmeticNs782, a, PolynomialRingsNs1066, fun m => ⟨σ m, hσ m⟩, ?_, ?_, h_le_hyp_5486, ?_, ?_⟩
  · rw [h_step_hyp_2490]
    exact (TensorLiouvilleNs66.Z.PolynomialRingsNs576.inj_eq_lem_252 n K0 x r 0 σ).1 h_norm_lt_hyp_26
  · rw [h_step_hyp_2490]
    exact artin_galois_eq_lem_2562 K0 σ x
  · intro F
    rw [h_step_hyp_2490, (TensorLiouvilleNs66.Z.PolynomialRingsNs576.inj_eq_lem_252 n K0 x r 0 σ).2]
    exact h_le_hyp_6126 F
  · filter_upwards [hP, h_step_hyp_12492] with m hg h_coeff_eq_hyp_48
    obtain ⟨g, z, h_step_hyp_44144, hz⟩ := h_step_hyp_60248 m hg
    refine ⟨?_, g, z, h_step_hyp_44144, hz⟩
    rw [hσ m]
    exact artin_galois_eq_lem_7714 (σ m).toRingHom h_coeff_eq_hyp_48.2

theorem artin_galois_eq_lem_3040 : TensorLiouvilleNs66.Z.CoreArithmeticNs234 := TensorLiouvilleNs66.Z.artin_galois_eq_lem_8924 PolynomialRingsNs360.G.core_arithmetic_eq_lem_8568 artin_galois_le_lem_2624

end

end TensorLiouvilleNs66.Z.ArtinGaloisNs1712
