import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly38
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq19
import Proofs.Matrix.MatrixComplexAnalytic5
import Proofs.Matrix.MatrixDetSubmodule5
import Proofs.General.AuxLemmas536
import Proofs.General.AuxLemmas449

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.Z.IntermediateFieldMvpolyNs33

theorem aux_eq_lem_8800 (a b c d x y u v : ℝ) (aux_sym_8919 : a * x + b = c * (u * x - v * y) + d * u)
    (aux_sym_6739 : a * y = c * (u * y + v * x) + d * v) :
    v * ((c * x + d) ^ 2 + (c * y) ^ 2) = (a * d - b * c) * y := by
  linear_combination (-(c * x + d)) * aux_sym_6739 + (c * y) * aux_sym_8919

theorem aux_le_lem_4806 {c : ℝ} (h : ∃ m : ℤ, c = m) (hc : c ≠ 0) : 1 ≤ |c| := by
  obtain ⟨m, rfl⟩ := h
  have hm : m ≠ 0 := by exact_mod_cast hc
  have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast h1
  simpa [Int.cast_abs] using h2

theorem aux_le_lem_3773 (a b c d x y u v : ℝ) (ha : ∃ m : ℤ, a = m) (hb : ∃ m : ℤ, b = m)
    (hc : ∃ m : ℤ, c = m) (hd : ∃ m : ℤ, d = m) (hN : 0 < a * d - b * c)
    (hx : |x| ≤ 1 / 2) (hu : |u| ≤ 1 / 2) (hy : 4 / 5 ≤ y) (aux_sym_6589 : 4 / 5 ≤ v)
    (aux_sym_8919 : a * x + b = c * (u * x - v * y) + d * u)
    (aux_sym_6739 : a * y = c * (u * y + v * x) + d * v) :
    |a| ≤ 10 * (a * d - b * c) ^ 2 ∧ |b| ≤ 10 * (a * d - b * c) ^ 2 ∧
      |c| ≤ 10 * (a * d - b * c) ^ 2 ∧ |d| ≤ 10 * (a * d - b * c) ^ 2 := by
  have hN1 : 1 ≤ a * d - b * c := by
    obtain ⟨aux_sym_9440, rfl⟩ := ha
    obtain ⟨aux_sym_9404, rfl⟩ := hb
    obtain ⟨aux_sym_9701, rfl⟩ := hc
    obtain ⟨aux_sym_5355, rfl⟩ := hd
    have e : (aux_sym_9440 : ℝ) * aux_sym_5355 - aux_sym_9404 * aux_sym_9701 = ((aux_sym_9440 * aux_sym_5355 - aux_sym_9404 * aux_sym_9701 : ℤ) : ℝ) := by push_cast; ring
    rw [e] at hN ⊢
    have h0 : (0 : ℤ) < aux_sym_9440 * aux_sym_5355 - aux_sym_9404 * aux_sym_9701 := by exact_mod_cast hN
    have h1 : (1 : ℤ) ≤ aux_sym_9440 * aux_sym_5355 - aux_sym_9404 * aux_sym_9701 := h0
    exact_mod_cast h1
  have hy0 : 0 < y := by linarith
  have aux_sym_10642 : 0 < v := by linarith
  have K1 := aux_eq_lem_8800 a b c d x y u v aux_sym_8919 aux_sym_6739
  have K2 := aux_eq_lem_8800 d (-b) (-c) a u v x y (by linear_combination -aux_sym_8919) (by linear_combination -aux_sym_6739)
  generalize h_step_50861 : a * d - b * c = N at *
  have hNN : N ≤ N ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hN1 hN.le
    rw [mul_one] at h; rw [sq]; exact h
  have aux_sym_3878 : y * ((a - c * u) ^ 2 + (c * v) ^ 2) = N * v := by
    have e : d * a - -b * -c = N := by rw [← h_step_50861]; ring
    rw [← e, ← K2]; ring
  by_cases hc0 : c = 0
  · subst hc0
    have hN' : N = a * d := by rw [← h_step_50861]; ring
    have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hN'; linarith
    have aux_sym_6653 : d ≠ 0 := by intro h; rw [h, mul_zero] at hN'; linarith
    have aux_sym_4153 := aux_le_lem_4806 ha ha0
    have aux_sym_1538 := aux_le_lem_4806 hd aux_sym_6653
    have h_step_34053 : |a| * |d| = N := by rw [← abs_mul, ← hN']; exact abs_of_pos hN
    have haN : |a| ≤ N := by
      have := le_mul_of_one_le_right (abs_nonneg a) aux_sym_1538; linarith only [this, h_step_34053]
    have h_step_27621 : |d| ≤ N := by
      have := le_mul_of_one_le_left (abs_nonneg d) aux_sym_4153; linarith only [this, h_step_34053]
    have hb' : b = d * u - a * x := by linarith
    have h_step_20824 : |b| ≤ N := by
      rw [hb']
      calc |d * u - a * x| ≤ |d * u| + |a * x| := abs_sub _ _
        _ = |d| * |u| + |a| * |x| := by rw [abs_mul, abs_mul]
        _ ≤ |d| * (1 / 2) + |a| * (1 / 2) := by gcongr
        _ ≤ N := by linarith only [haN, h_step_27621]
    refine ⟨by linarith only [haN, hNN, hN1], by linarith only [h_step_20824, hNN, hN1], ?_,
      by linarith only [h_step_27621, hNN, hN1]⟩
    simp only [abs_zero]; positivity
  · have hc1 := aux_le_lem_4806 hc hc0
    have aux_sym_514 : 1 ≤ c ^ 2 := by
      rw [← sq_abs, sq]; exact one_le_mul_of_one_le_of_one_le hc1 hc1
    have hcc : |c| ≤ c ^ 2 := by
      rw [← sq_abs, sq]; exact le_mul_of_one_le_left (abs_nonneg c) hc1
    have A1 : v * c ^ 2 * y * y ≤ N * y := by
      have e : v * c ^ 2 * y * y = N * y - v * (c * x + d) ^ 2 := by rw [← K1]; ring
      have := mul_nonneg aux_sym_10642.le (sq_nonneg (c * x + d))
      linarith only [e, this]
    have A2 : v * c ^ 2 * y ≤ N := le_of_mul_le_mul_right A1 hy0
    have hyv : y * v ≤ N := by
      have h := mul_le_mul_of_nonneg_left aux_sym_514 (mul_pos hy0 aux_sym_10642).le
      have e : y * v * c ^ 2 = v * c ^ 2 * y := by ring
      linarith only [h, e, A2]
    have h_step_5886 : 16 / 25 ≤ y * v := by
      have h := mul_le_mul hy aux_sym_6589 (by norm_num) hy0.le
      linarith only [h]
    have h_step_12069 : c ^ 2 ≤ 2 * N := by
      have h1 := mul_le_mul_of_nonneg_left h_step_5886 (sq_nonneg c)
      have e : c ^ 2 * (y * v) = v * c ^ 2 * y := by ring
      linarith
    have h_step_45970 : 0 ≤ N := by linarith
    have h_step_18367 : y ≤ 5 / 4 * N := by
      have h1 := mul_le_mul_of_nonneg_left aux_sym_6589 hy0.le
      linarith
    have h_step_54789 : v ≤ 5 / 4 * N := by
      have h1 := mul_le_mul_of_nonneg_left hy aux_sym_10642.le
      linarith
    have aux_sym_755 : (2 * N) ^ 2 = 4 * N ^ 2 := by ring
    have aux_sym_918 : (c * x + d) ^ 2 ≤ (2 * N) ^ 2 := by
      have h0 : v * (c * x + d) ^ 2 ≤ N * y := by
        have e : v * (c * x + d) ^ 2 = N * y - v * (c * y) ^ 2 := by rw [← K1]; ring
        have := mul_nonneg aux_sym_10642.le (sq_nonneg (c * y))
        linarith
      have h1 := mul_le_mul_of_nonneg_right aux_sym_6589 (sq_nonneg (c * x + d))
      have h2 := mul_le_mul_of_nonneg_left h_step_18367 h_step_45970
      have e : N * (5 / 4 * N) = 5 / 4 * N ^ 2 := by ring
      rw [aux_sym_755]; have := sq_nonneg N; linarith
    have aux_sym_3199 : (a - c * u) ^ 2 ≤ (2 * N) ^ 2 := by
      have h0 : y * (a - c * u) ^ 2 ≤ N * v := by
        have e : y * (a - c * u) ^ 2 = N * v - y * (c * v) ^ 2 := by rw [← aux_sym_3878]; ring
        have := mul_nonneg hy0.le (sq_nonneg (c * v))
        linarith
      have h1 := mul_le_mul_of_nonneg_right hy (sq_nonneg (a - c * u))
      have h2 := mul_le_mul_of_nonneg_left h_step_54789 h_step_45970
      have e : N * (5 / 4 * N) = 5 / 4 * N ^ 2 := by ring
      rw [aux_sym_755]; have := sq_nonneg N; linarith
    have aux_sym_6804 : 0 ≤ 2 * N := by linarith
    have aux_sym_4884 : |c * x + d| ≤ 2 * N := by
      have := sq_le_sq.mp aux_sym_918; rwa [abs_of_nonneg aux_sym_6804] at this
    have aux_sym_6486 : |a - c * u| ≤ 2 * N := by
      have := sq_le_sq.mp aux_sym_3199; rwa [abs_of_nonneg aux_sym_6804] at this
    have h_step_27621 : |d| ≤ 3 * N := by
      have e : d = (c * x + d) - c * x := by ring
      calc |d| = |(c * x + d) - c * x| := by rw [← e]
        _ ≤ |c * x + d| + |c * x| := abs_sub _ _
        _ = |c * x + d| + |c| * |x| := by rw [abs_mul]
        _ ≤ 2 * N + |c| * (1 / 2) := by gcongr
        _ ≤ 3 * N := by linarith only [hcc, h_step_12069]
    have haN : |a| ≤ 3 * N := by
      have e : a = (a - c * u) + c * u := by ring
      calc |a| = |(a - c * u) + c * u| := by rw [← e]
        _ ≤ |a - c * u| + |c * u| := abs_add_le _ _
        _ = |a - c * u| + |c| * |u| := by rw [abs_mul]
        _ ≤ 2 * N + |c| * (1 / 2) := by gcongr
        _ ≤ 3 * N := by linarith only [hcc, h_step_12069]
    have h_step_20824 : |b| ≤ 10 * N ^ 2 := by
      have e : b * c = a * d - N := by rw [← h_step_50861]; ring
      have h1 : |b| ≤ |b| * |c| := le_mul_of_one_le_right (abs_nonneg b) hc1
      have h2 : |b| * |c| = |a * d - N| := by rw [← abs_mul, e]
      have h3 : |a * d - N| ≤ |a| * |d| + N := by
        calc |a * d - N| ≤ |a * d| + |N| := abs_sub _ _
          _ = |a| * |d| + N := by rw [abs_mul, abs_of_pos hN]
      have h4 : |a| * |d| ≤ 3 * N * (3 * N) := by
        apply mul_le_mul haN h_step_27621 (abs_nonneg _); linarith only [hN1]
      have aux_sym_1340 : 3 * N * (3 * N) = 9 * N ^ 2 := by ring
      linarith only [h1, h2, h3, h4, aux_sym_1340, hNN]
    refine ⟨by linarith only [haN, hNN, hN1], h_step_20824, by linarith only [hcc, h_step_12069, hNN, hN1],
      by linarith only [h_step_27621, hNN, hN1]⟩

theorem det_le_of_matrix_complex_lem (g : Matrix (Fin 2) (Fin 2) ℝ) (z w : ℂ) (hint : ∀ r s : Fin 2, ∃ m : ℤ, g r s = m)
    (aux_sym_6395 : 0 < g.det) (hzr : |z.re| ≤ 1 / 2) (hzi : Real.sqrt 3 / 2 ≤ z.im) (hwr : |w.re| ≤ 1 / 2)
    (hwi : Real.sqrt 3 / 2 ≤ w.im)
    (heq : ((g 0 0 : ℝ) : ℂ) * z + ((g 0 1 : ℝ) : ℂ) = w * (((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ)))
    (r s : Fin 2) : |g r s| ≤ 10 * g.det ^ 2 := by
  have h_step_25985 : (8 / 5 : ℝ) ≤ Real.sqrt 3 := by
    rw [show (8 / 5 : ℝ) = Real.sqrt ((8 / 5) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hy : 4 / 5 ≤ z.im := by linarith
  have aux_sym_6589 : 4 / 5 ≤ w.im := by linarith
  have aux_sym_8919 : g 0 0 * z.re + g 0 1 = g 1 0 * (w.re * z.re - w.im * z.im) + g 1 1 * w.re := by
    have := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im] at this
    linear_combination this
  have aux_sym_6739 : g 0 0 * z.im = g 1 0 * (w.re * z.im + w.im * z.re) + g 1 1 * w.im := by
    have := congrArg Complex.im heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im] at this
    linear_combination this
  have hdet' : g.det = g 0 0 * g 1 1 - g 0 1 * g 1 0 := Matrix.det_fin_two g
  rw [hdet'] at aux_sym_6395 ⊢
  obtain ⟨h1, h2, h3, h4⟩ := aux_le_lem_3773 (g 0 0) (g 0 1) (g 1 0) (g 1 1) z.re z.im w.re w.im
    (hint 0 0) (hint 0 1) (hint 1 0) (hint 1 1) aux_sym_6395 hzr hwr hy aux_sym_6589 aux_sym_8919 aux_sym_6739
  fin_cases r <;> fin_cases s
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem aux_lem_1329 : aux_sym_2662.Z.aux_sym_3388 :=
  ⟨10, fun g z w hint aux_sym_6395 hzr hzi hwr hwi heq r s => det_le_of_matrix_complex_lem g z w hint aux_sym_6395 hzr hzi hwr hwi heq r s⟩

end aux_sym_2662.Z.IntermediateFieldMvpolyNs33

namespace aux_sym_2662.Z.IntermediateFieldMvpolyNs33

open Filter

theorem eventually_exists_lem_4 {β : Type} [Finite β] (P : ℕ → β → Prop) (h : ∀ᶠ m in hyp, ∃ b, P m b) :
    ∃ b, ∀ᶠ m in hyp, P m b := by
  have h' : ∀ᶠ m in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      ∃ b ∈ (Set.univ : Set β), P m b := by
    filter_upwards [h] with m hm
    obtain ⟨b, hb⟩ := hm
    exact ⟨b, Set.mem_univ _, hb⟩
  obtain ⟨b, -, hb⟩ := (Ultrafilter.eventually_exists_mem_iff (f := Filter.hyperfilter ℕ)
    (P := fun b m => P m b) Set.finite_univ).1 h'
  exact ⟨b, hb⟩

theorem aux_lem_22186 (y : ℂ) : aux_sym_1422.complexDef_349 1 y y := by
  obtain ⟨τ, rfl⟩ := aux_sym_1422.J.aux_lem_4689 y
  exact ⟨τ, τ, by simp, rfl, rfl⟩

theorem complex_eq_lem_286 (τ : UpperHalfPlane) : aux_sym_2662.aux_sym_5590 (τ : ℂ) = aux_sym_1422.aux_sym_8934 τ := by
  have h : 0 < (τ : ℂ).im := τ.im_pos
  unfold aux_sym_2662.aux_sym_5590
  rw [dif_pos h]

theorem eq_of_complex_lem_566 {z : ℂ} (hz : 0 < z.im) : aux_sym_2662.aux_sym_5590 z = aux_sym_1422.aux_sym_5590 z := by
  have e : z = ((UpperHalfPlane.mk z hz : UpperHalfPlane) : ℂ) := rfl
  rw [e, complex_eq_lem_286, aux_sym_1422.complex_eq_lem_22]

theorem complex_norm_le_lem_40 (y : ℂ) :
    ∃ z : ℂ, 0 < z.im ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖ ∧ aux_sym_2662.aux_sym_5590 z = y := by
  obtain ⟨τ, rfl⟩ := aux_sym_1422.J.aux_lem_4689 y
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  refine ⟨((γ • τ : UpperHalfPlane) : ℂ), (γ • τ).im_pos, hγ.2, ?_, ?_⟩
  · have h1 : 1 ≤ Complex.normSq ((γ • τ : UpperHalfPlane) : ℂ) := hγ.1
    have h2 := Complex.sq_norm ((γ • τ : UpperHalfPlane) : ℂ)
    by_contra hlt
    rw [not_le] at hlt
    have h3 := norm_nonneg ((γ • τ : UpperHalfPlane) : ℂ)
    nlinarith
  · rw [complex_eq_lem_286]
    exact (aux_sym_1422.J.aux_lem_6848.2.1 γ τ).1

theorem sqrt_le_of_complex_norm_lem {z : ℂ} (hz : 0 < z.im) (hr : |z.re| ≤ 1 / 2) (hn : 1 ≤ ‖z‖) :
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

theorem ne_zero_of_matrix_det_lem_14 (g : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) (hz : 0 < z.im) (hp : aux_sym_1422.J.AuxNs369 g)
    (hm : aux_sym_1422.matrixDetComplexDef_46 g z z) (h2 : 2 ≤ g.det) : g 1 0 ≠ 0 := by
  intro h0
  obtain ⟨-, heq⟩ := hm
  rw [h0] at heq
  have aux_sym_6739 := congrArg Complex.im heq
  have aux_sym_8919 := congrArg Complex.re heq
  simp only [Int.cast_zero, zero_mul, zero_add, Complex.add_im, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.add_re, Complex.mul_re] at aux_sym_6739 aux_sym_8919
  have aux_sym_5150 : ((g 0 0 : ℤ) : ℝ) = ((g 1 1 : ℤ) : ℝ) := by
    have h : (((g 0 0 : ℤ) : ℝ) - ((g 1 1 : ℤ) : ℝ)) * z.im = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact absurd h hz.ne'
  have h_step_22395 : g 0 0 = g 1 1 := by exact_mod_cast aux_sym_5150
  have hb : g 0 1 = 0 := by
    have h : ((g 0 1 : ℤ) : ℝ) = 0 := by rw [aux_sym_5150] at aux_sym_8919; linarith
    exact_mod_cast h
  have aux_sym_6395 : g.det = g 0 0 * g 0 0 := by rw [Matrix.det_fin_two, h0, hb, ← h_step_22395]; ring
  have hu := hp (g 0 0) (fun i j => by
    fin_cases i <;> fin_cases j <;> simp [h0, hb, h_step_22395])
  rcases Int.isUnit_iff.1 hu with h | h <;> rw [aux_sym_6395, h] at h2 <;> norm_num at h2

end aux_sym_2662.Z.IntermediateFieldMvpolyNs33

namespace aux_sym_2662.Z.IntermediateFieldMvpolyNs33

noncomputable section

def polyComplexDef_14 (c κ : ℝ) : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
    (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (aux_sym_1422.C.aux_sym_3604 t) x → IsAlgebraic (aux_sym_1422.C.aux_sym_3604 t) y →
        (minpoly (aux_sym_1422.C.aux_sym_3604 t) x).natDegree ≤ m → (minpoly (aux_sym_1422.C.aux_sym_3604 t) y).natDegree ≤ m →
          ¬ aux_sym_1422.complexDef_637 x → aux_sym_1422.complexDef_349 N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ)) ∧
      ∀ x : ℂ, IsAlgebraic (aux_sym_1422.C.aux_sym_3604 t) x → (minpoly (aux_sym_1422.C.aux_sym_3604 t) x).natDegree ≤ m →
        aux_sym_1422.complexDef_637 x → ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ aux_sym_1422.complexDef_349 N x x

theorem aux_lem_30481 (c κ : ℝ) (hb : intermediateFieldFinrankComplexDef_2 c κ) (m : ℕ) : (aux_sym_1422.C.aux_sym_2485 m).Finite := by
  obtain ⟨hκ, hc, hF⟩ := hb
  refine (Set.Finite.biUnion (Set.finite_Icc 2 ⌊c * (m : ℝ) ^ κ⌋₊)
    fun N hN => aux_sym_1422.C.aux_lem_17292 N hN.1).subset ?_
  rintro x ⟨aux_sym_7610, hq, aux_sym_8921⟩
  have hint : IsIntegral ℚ x := (mem_algebraicClosure_iff.1 hq).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨N, hN2, h_step_41110, hrel⟩ := (hF (IntermediateField.adjoin ℚ {x}) inferInstance).2 x
    (IntermediateField.mem_adjoin_simple_self ℚ x) aux_sym_7610
  rw [IntermediateField.adjoin.finrank hint] at h_step_41110
  have hle : (N : ℝ) ≤ c * (m : ℝ) ^ κ := h_step_41110.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast aux_sym_8921)
      (by linarith)) (by linarith))
  exact Set.mem_biUnion ⟨hN2, Nat.le_floor hle⟩ hrel

open Polynomial IntermediateField in
theorem aux_lem_14527 (c κ : ℝ) (hb : intermediateFieldFinrankComplexDef_2 c κ) : polyComplexDef_14 c κ := by
  have h_step_41509 := aux_sym_1422.C.aux_lem_21909
  have h_step_17952 := aux_sym_1422.G.aux_lem_17992
  have h_step_21902 := aux_sym_1422.J.aux_lem_4817
  have aux_sym_2909 := aux_sym_1422.C.aux_lem_12005
  have aux_sym_8179 := aux_sym_1422.C.aux_lem_2668
  have h_step_44840 := aux_sym_1422.C.aux_lem_11870
  obtain ⟨hκ, hc, hF⟩ := hb
  intro r t ht m
  refine ⟨?_, ?_⟩
  · intro x y N hxa hya hdx hdy h_step_36138 aux_sym_3024
    classical
    have hfin := aux_lem_30481 c κ ⟨hκ, hc, hF⟩ m
    let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
    have hbx : aeval x b ≠ 0 := by
      simp only [b, map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro c' hc' h0
      rw [Set.Finite.mem_toFinset] at hc'
      exact h_step_36138 (aux_sym_1422.C.AuxNs2065.of_complex_aeval_lem_2 h_step_41509 h_step_17952 h_step_21902 c' x hc'.1
        (aux_sym_1422.C.AuxNs2065.of_complex_lem_513 c' hc'.2.1) h0)
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        exact absurd aux_sym_3024 (aux_sym_1422.of_complex_lem_649 _ _)
      · exact h0
    obtain ⟨q, Ψ, hΨ⟩ := aux_sym_2909 N hN
    have hxy := (hΨ x y).1 aux_sym_3024
    obtain ⟨a, x', y', h_step_22186, h_step_14100, h_step_11672, hP⟩ := aux_sym_8179 r t ht m x y hxa hya hdx hdy b hbx
    have h_step_43319 : aux_sym_1422.complexDef_349 N (x' : ℂ) (y' : ℂ) := by
      refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
      have h1 := hP (aux_sym_1422.C.AuxNs2065.mvpolyPolyEvalDef_2 (Ψ j)) (by
        rw [aux_sym_1422.C.AuxNs2065.mvpoly_aeval_eq_of_poly_lem_6]
        simpa using hxy j)
      rw [aux_sym_1422.C.AuxNs2065.mvpoly_aeval_eq_of_poly_lem_6] at h1
      simpa using h1
    have h_step_22958 : ¬ aux_sym_1422.complexDef_637 (x' : ℂ) := by
      intro aux_sym_7610
      apply h_step_22186
      simp only [b, map_prod]
      refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
      rw [Set.Finite.mem_toFinset]
      exact ⟨aux_sym_7610, x'.2, h_step_14100⟩
    have hix := aux_sym_1422.C.AuxNs2065.of_complex_lem_513 (x' : ℂ) x'.2
    have h_step_14855 := aux_sym_1422.C.AuxNs2065.of_complex_lem_513 (y' : ℂ) y'.2
    have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
    have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional h_step_14855
    have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
    have hbound := (hF (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd).1 (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) h_step_22958 h_step_43319
    have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
      refine (finrank_sup_le _ _).trans ?_
      rw [adjoin.finrank hix, adjoin.finrank h_step_14855]
      exact Nat.mul_le_mul h_step_14100 h_step_11672
    have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
    refine hbound.trans ?_
    rw [← aux_sym_1422.C.AuxNs2065.aux_eq_lem_14619]
    refine aux_sym_1422.C.AuxNs2065.aux_le_lem_3405 hc hκ (by exact_mod_cast hpos) ?_
    have : ((Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) :=
      by exact_mod_cast hfr
    simpa [sq] using this
  · intro x hxa hdx aux_sym_7610
    obtain ⟨aux_sym_3759, aux_sym_6804, hm0⟩ := (h_step_21902 x).1 aux_sym_7610
    have h_step_54860 : x ∈ algebraicClosure ℚ ℂ := h_step_44840 aux_sym_3759 aux_sym_6804 x hm0
    have h_step_49406 := aux_sym_1422.C.aux_lem_19066 aux_sym_8179 r t ht m x h_step_54860 hdx
    have hix := aux_sym_1422.C.AuxNs2065.of_complex_lem_513 x h_step_54860
    have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
    obtain ⟨N, hN2, h_step_16038, hmN⟩ := (hF ℚ⟮x⟯ hfd).2 x (mem_adjoin_simple_self ℚ x) aux_sym_7610
    refine ⟨N, hN2, h_step_16038.trans ?_, hmN⟩
    rw [adjoin.finrank hix]
    have aux_sym_1538 : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast aux_sym_1538.trans h_step_49406
    refine (aux_sym_1422.C.AuxNs2065.aux_le_lem_3405 (M := (m : ℝ)) hc hκ (by exact_mod_cast aux_sym_1538)
      (by exact_mod_cast h_step_49406)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith))
      (by linarith)

end

end aux_sym_2662.Z.IntermediateFieldMvpolyNs33

namespace aux_sym_2662.Z.IntermediateFieldMvpolyNs33

noncomputable section

theorem complex_mem_of_finset_lem (S : Finset ℂ) : ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
    (∀ i, t i ∈ S) ∧ ∀ s ∈ S, IsAlgebraic (aux_sym_1422.C.aux_sym_3604 t) s := by
  obtain ⟨u, -, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (∅ : Set ℂ) (S : Set ℂ)
    (Set.empty_subset _) (by
      unfold AlgebraicIndepOn
      exact (algebraicIndependent_empty_iff ℚ ℂ).2 (algebraMap ℚ ℂ).injective)
  have h_step_35209 : u ⊆ S := hu.prop.2
  have hui : AlgebraicIndepOn ℚ id u := hu.prop.1
  have hfin : u.Finite := (S.finite_toSet).subset h_step_35209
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
  refine ⟨r, t, hti, fun i => h_step_35209 (e.symm i).2, fun s hs => ?_⟩
  have h_step_40429 : aux_sym_1422.C.aux_sym_3604 t = IntermediateField.adjoin ℚ u := by
    unfold aux_sym_1422.C.aux_sym_3604
    rw [hr]
  by_cases aux_sym_10045 : s ∈ u
  · have hmem : s ∈ aux_sym_1422.C.aux_sym_3604 t := by
      rw [h_step_40429]
      exact IntermediateField.subset_adjoin ℚ u aux_sym_10045
    exact isAlgebraic_algebraMap (⟨s, hmem⟩ : aux_sym_1422.C.aux_sym_3604 t)
  · by_contra hna
    have aux_sym_6778 : Transcendental (Algebra.adjoin ℚ (id '' u)) (id s) := by
      rw [Set.image_id]
      intro halg
      apply hna
      rw [h_step_40429]
      exact (IntermediateField.isAlgebraic_adjoin_iff).2 halg
    have h_step_35346 := hui.insert aux_sym_6778
    have hle := hu.2 ⟨h_step_35346, Set.insert_subset (Finset.mem_coe.2 hs) h_step_35209⟩ (Set.subset_insert s u)
    exact aux_sym_10045 (hle (Set.mem_insert s u))

theorem aux_le_lem_382 (K0 : IntermediateField ℚ ℂ) (hK0 : K0.FG) :
    ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧ ∃ e : ℕ, 1 ≤ e ∧
      ∀ (L : IntermediateField K0 ℂ), FiniteDimensional K0 L → ∀ y ∈ L,
        IsAlgebraic (aux_sym_1422.C.aux_sym_3604 t) y ∧
          (minpoly (aux_sym_1422.C.aux_sym_3604 t) y).natDegree ≤ e * Module.finrank K0 L := by
  obtain ⟨S, hS⟩ := hK0
  obtain ⟨r, t, ht, htS, halg⟩ := complex_mem_of_finset_lem S
  subst hS
  refine ⟨r, t, ht, ?_⟩
  have h_step_21389 : aux_sym_1422.C.aux_sym_3604 t ≤ IntermediateField.adjoin ℚ (S : Set ℂ) := by
    unfold aux_sym_1422.C.aux_sym_3604
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin ℚ _ (htS i)
  have h_step_23983 : FiniteDimensional (aux_sym_1422.C.aux_sym_3604 t) (IntermediateField.extendScalars h_step_21389) := by
    rw [IntermediateField.extendScalars_adjoin h_step_21389]
    exact IntermediateField.finiteDimensional_adjoin (fun s hs => (halg s hs).isIntegral)
  set K0 := IntermediateField.adjoin ℚ (S : Set ℂ) with h_step_53510
  refine ⟨IntermediateField.relfinrank (aux_sym_1422.C.aux_sym_3604 t) K0, ?_, ?_⟩
  · rw [IntermediateField.relfinrank_eq_finrank_of_le h_step_21389]
    exact Module.finrank_pos
  intro L hL y hy
  let L' : IntermediateField ℚ ℂ := L.restrictScalars ℚ
  have hKL : K0 ≤ L' := fun k hk => L.algebraMap_mem (⟨k, hk⟩ : K0)
  have aux_sym_9549 : IntermediateField.extendScalars hKL = L := by
    ext z; exact Iff.rfl
  have h_step_45836 : IntermediateField.relfinrank K0 L' = Module.finrank K0 L := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hKL, aux_sym_9549]
  have hmul := IntermediateField.relfinrank_mul_relfinrank h_step_21389 hKL
  rw [h_step_45836] at hmul
  have aux_sym_2575 : aux_sym_1422.C.aux_sym_3604 t ≤ L' := h_step_21389.trans hKL
  set B := IntermediateField.extendScalars aux_sym_2575 with h_step_18648
  have hB : Module.finrank (aux_sym_1422.C.aux_sym_3604 t) B =
      IntermediateField.relfinrank (aux_sym_1422.C.aux_sym_3604 t) K0 * Module.finrank K0 L := by
    rw [hmul, IntermediateField.relfinrank_eq_finrank_of_le aux_sym_2575]
  have h_step_55469 : 0 < IntermediateField.relfinrank (aux_sym_1422.C.aux_sym_3604 t) K0 := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le h_step_21389]
    exact Module.finrank_pos
  have hpos : 0 < Module.finrank (aux_sym_1422.C.aux_sym_3604 t) B := by
    rw [hB]; exact Nat.mul_pos h_step_55469 Module.finrank_pos
  have h_step_27573 : FiniteDimensional (aux_sym_1422.C.aux_sym_3604 t) B := Module.finite_of_finrank_pos hpos
  have h_step_17361 : y ∈ B := hy
  let aux_sym_2552 : B := ⟨y, h_step_17361⟩
  have hint : IsIntegral (aux_sym_1422.C.aux_sym_3604 t) aux_sym_2552 := IsIntegral.of_finite _ _
  have aux_sym_2099 : minpoly (aux_sym_1422.C.aux_sym_3604 t) y = minpoly (aux_sym_1422.C.aux_sym_3604 t) aux_sym_2552 :=
    minpoly.algebraMap_eq (algebraMap B ℂ).injective aux_sym_2552
  refine ⟨?_, ?_⟩
  · have h2 : IsIntegral (aux_sym_1422.C.aux_sym_3604 t) (algebraMap B ℂ aux_sym_2552) := hint.algebraMap
    exact h2.isAlgebraic
  · haveI : Module.Free (aux_sym_1422.C.aux_sym_3604 t) B := Module.Free.of_divisionRing _ _
    rw [aux_sym_2099, ← hB]
    exact minpoly.natDegree_le aux_sym_2552

end

end aux_sym_2662.Z.IntermediateFieldMvpolyNs33

namespace aux_sym_2662.Z.IntermediateFieldMvpolyNs33

noncomputable section

theorem eq_of_alg_hom_lem_47 {K E E' : Type} [Field K] [Field E] [Field E'] [Algebra K E] [Algebra K E']
    (f : E →ₐ[K] E') (s : Set E) : aux_sym_2662.aux_sym_332 K (f '' s) = aux_sym_2662.aux_sym_332 K s := by
  have hinj : Function.Injective f := f.toRingHom.injective
  apply le_antisymm
  · unfold aux_sym_2662.aux_sym_332
    obtain ⟨I', h_step_35792, hI', h_step_16184⟩ :=
      Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K E').eRk (f '' s)))
    have heq : f '' (f ⁻¹' I' ∩ s) = I' := by
      apply le_antisymm
      · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩; exact hx
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := h_step_35792 hy
        exact ⟨x, ⟨hy, hx⟩, rfl⟩
    refine Matroid.le_eRk_iff.2 ⟨f ⁻¹' I' ∩ s, Set.inter_subset_right, ?_, ?_⟩
    · rw [AlgebraicIndependent.matroid_indep_iff] at hI' ⊢
      rw [← heq] at hI'
      have h1 := (algebraicIndependent_image hinj.injOn).2 hI'
      exact AlgebraicIndependent.of_comp f h1
    · rw [← h_step_16184]
      calc (f ⁻¹' I' ∩ s).encard = (f '' (f ⁻¹' I' ∩ s)).encard := (hinj.encard_image _).symm
        _ = I'.encard := by rw [heq]
  · unfold aux_sym_2662.aux_sym_332
    obtain ⟨I, hIs, hI, hIc⟩ :=
      Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K E).eRk s))
    refine Matroid.le_eRk_iff.2 ⟨f '' I, Set.image_mono hIs, ?_, by rw [hinj.encard_image, hIc]⟩
    rw [AlgebraicIndependent.matroid_indep_iff] at hI ⊢
    have h1 : AlgebraicIndependent K (fun x : I => f (x : E)) := hI.map' hinj
    exact (algebraicIndependent_image hinj.injOn).1 h1

def ringHomComplexFilterDef_2 (σ : ℕ → ℂ →+* ℂ) : aux_sym_348 ℂ →+* aux_sym_348 ℂ where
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

theorem complex_filter_eq_of_ring_hom_lem (σ : ℕ → ℂ →+* ℂ) (f : ℕ → ℂ) :
    ringHomComplexFilterDef_2 σ (Filter.Germ.ofFun f : aux_sym_348 ℂ) = Filter.Germ.ofFun (fun m => σ m (f m)) := rfl

theorem eq_of_intermediate_field_alg_hom_lem_19 (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ) (s : Set (aux_sym_348 ℂ)) :
    intermediateFieldAlgHomComplexDef_4 K0 (ringHomComplexFilterDef_2 (fun m => (σ m).toRingHom) '' s) = intermediateFieldAlgHomComplexDef_4 K0 s := by
  letI : Algebra K0 (aux_sym_348 ℂ) := (ringHomComplexFilterDef.comp (algebraMap K0 ℂ)).toAlgebra
  have hcomm : ∀ k : K0, ringHomComplexFilterDef_2 (fun m => (σ m).toRingHom) (algebraMap K0 (aux_sym_348 ℂ) k) =
      algebraMap K0 (aux_sym_348 ℂ) k := by
    intro k
    show ringHomComplexFilterDef_2 (fun m => (σ m).toRingHom) (Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ k)) =
      Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ k)
    rw [complex_filter_eq_of_ring_hom_lem]
    exact congrArg Filter.Germ.ofFun (funext fun m => (σ m).commutes k)
  let Ψ : aux_sym_348 ℂ →ₐ[K0] aux_sym_348 ℂ := { ringHomComplexFilterDef_2 (fun m => (σ m).toRingHom) with commutes' := hcomm }
  exact eq_of_alg_hom_lem_47 Ψ s

theorem of_intermediate_field_alg_hom_lem_17 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ)
    (x : ℕ → Fin n → ℂ) :
    Set.range (complexFilterDef_2 (fun m i => σ m (x m i))) =
      ringHomComplexFilterDef_2 (fun m => (σ m).toRingHom) '' Set.range (complexFilterDef_2 x) := by
  rw [← Set.range_comp]
  rfl

theorem eq_of_intermediate_field_alg_hom_lem_8 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ)
    (x : ℕ → Fin n → ℂ) :
    intermediateFieldAlgHomComplexDef_4 K0 (Set.range (complexFilterDef_2 (fun m i => σ m (x m i)))) = intermediateFieldAlgHomComplexDef_4 K0 (Set.range (complexFilterDef_2 x)) := by
  rw [of_intermediate_field_alg_hom_lem_17, eq_of_intermediate_field_alg_hom_lem_19]

end

end aux_sym_2662.Z.IntermediateFieldMvpolyNs33

namespace aux_sym_2662.Z.IntermediateFieldMvpolyNs33

noncomputable section

theorem finset_card_le_of_complex_lem {n : ℕ} (y : Fin n → ℂ) (r : ℕ) (h : complexDef_406 y r) :
    ∃ p : Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n),
      p.1.card ≤ r ∧ AuxNs38 p.1 p.2.1 p.2.2 y := by
  classical
  unfold complexDef_406 aux_sym_2662.complexFinsetCardDef_6 at h
  obtain ⟨T, hT, hi⟩ := h
  let aux_sym_1951 : Finset (Fin n) := Finset.univ.filter (fun i => aux_sym_1422.complexDef_637 (y i))
  have aux_sym_10051 : ∀ i, i ∈ aux_sym_1951 ↔ aux_sym_1422.complexDef_637 (y i) := fun i => by simp [aux_sym_1951]
  have hex : ∀ i, ∃ j, ((i ∈ aux_sym_1951 ∨ i ∈ T) → j = i) ∧
      (i ∉ aux_sym_1951 → j ∈ T ∧ j ∉ aux_sym_1951 ∧ ∃ N : ℕ, aux_sym_1422.complexDef_349 N (y j) (y i)) := by
    intro i
    by_cases hc : i ∈ aux_sym_1951
    · exact ⟨i, fun _ => rfl, fun h => absurd hc h⟩
    by_cases h_step_53039 : i ∈ T
    · exact ⟨i, fun _ => rfl, fun _ => ⟨h_step_53039, hc, 1, aux_lem_22186 _⟩⟩
    rcases hi i with ⟨c, aux_sym_7610, h_step_8070⟩ | ⟨j, hj, N, hN⟩
    · exact absurd ((aux_sym_10051 i).2 (by rw [h_step_8070 y (Set.mem_singleton y)]; exact aux_sym_7610)) hc
    · refine ⟨j, fun h => ?_, fun _ => ⟨hj, fun hjc => hc ((aux_sym_10051 i).2 ?_), N,
        hN y (Set.mem_singleton y)⟩⟩
      · rcases h with h | h
        · exact absurd h hc
        · exact absurd h h_step_53039
      · exact (aux_sym_1422.J.aux_lem_18687 N _ _ (hN y (Set.mem_singleton y))).1 ((aux_sym_10051 j).1 hjc)
  choose a ha using hex
  exact ⟨⟨T, aux_sym_1951, a⟩, hT, aux_sym_10051, fun i hi => (ha i).1 (Or.inl hi), fun i hi => (ha i).1 (Or.inr hi),
    fun i hi => (ha i).2 hi⟩

theorem eq_of_complex_finset_lem_9 {n : ℕ} {T aux_sym_1951 : Finset (Fin n)} {a : Fin n → Fin n} {y : Fin n → ℂ}
    (h : AuxNs38 T aux_sym_1951 a y) : (∀ i, a (a i) = a i) ∧ (∀ i, a i ∈ aux_sym_1951 → i ∈ aux_sym_1951) := by
  obtain ⟨-, aux_sym_10051, hT, hoff⟩ := h
  refine ⟨fun i => ?_, fun i hai => ?_⟩
  · by_cases hi : i ∈ aux_sym_1951
    · rw [aux_sym_10051 i hi, aux_sym_10051 i hi]
    · exact hT _ (hoff i hi).1
  · by_contra hi
    exact (hoff i hi).2.1 hai

theorem of_ring_hom_lem_163 {n : ℕ} {T aux_sym_1951 : Finset (Fin n)} {a : Fin n → Fin n} {y : Fin n → ℂ}
    (σ : ℂ →+* ℂ) (h : AuxNs38 T aux_sym_1951 a y) : AuxNs38 T aux_sym_1951 a (fun i => σ (y i)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i => (h1 i).trans ((aux_sym_2662.Z.IntermediateFieldMvpolyNs15.aux_lem_29435 σ).2 (y i)).symm, h2, h3, fun i hi => ?_⟩
  obtain ⟨ha, hac, N, hN⟩ := h4 i hi
  exact ⟨ha, hac, N, ((aux_sym_2662.Z.IntermediateFieldMvpolyNs15.aux_lem_29435 σ).1 N _ _).2 hN⟩

def intermediateFieldMvpolyIdealDef_6 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    Ideal (MvPolynomial (Fin n) K0) where
  carrier := intermediateFieldMvpolyComplexDef_6 K0 x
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

theorem aux_lem_5915 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    ∃ aux_sym_4881 : Finset (MvPolynomial (Fin n) K0),
      ∀ F, F ∈ intermediateFieldMvpolyComplexDef_6 K0 x ↔ F ∈ Ideal.span (aux_sym_4881 : Set (MvPolynomial (Fin n) K0)) := by
  obtain ⟨aux_sym_4881, h_step_22058⟩ := IsNoetherian.noetherian (intermediateFieldMvpolyIdealDef_6 K0 x)
  refine ⟨aux_sym_4881, fun F => ?_⟩
  rw [show Ideal.span (aux_sym_4881 : Set (MvPolynomial (Fin n) K0)) = intermediateFieldMvpolyIdealDef_6 K0 x from h_step_22058]
  exact Iff.rfl

theorem mem_of_intermediate_field_mvpoly_lem_3 {n : ℕ} {K0 : IntermediateField ℚ ℂ}
    (aux_sym_4881 : Finset (MvPolynomial (Fin n) K0)) (y : Fin n → ℂ)
    (h : ∀ F ∈ aux_sym_4881, MvPolynomial.aeval y F = 0) : y ∈ aux_sym_2662.mvpolyComplexFinsetDef_5 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) := by
  intro F hF
  unfold intermediateFieldMvpolyAlgHomDef_8 at hF
  obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hF
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  exact h G hG

theorem aeval_eq_lem_3 {n : ℕ} {K0 : IntermediateField ℚ ℂ} (σ : ℂ →ₐ[K0] ℂ) (y : Fin n → ℂ)
    (F : MvPolynomial (Fin n) K0) :
    MvPolynomial.aeval (fun i => σ (y i)) F = σ (MvPolynomial.aeval y F) :=
  (MvPolynomial.comp_aeval_apply y σ F).symm

theorem sqrt_lt_lem_2 (A : ℝ) : ∃ D : ℝ, ∀ d : ℝ, D < d → A * Real.sqrt d < d := by
  refine ⟨A ^ 2 + 1, fun d hd => ?_⟩
  have aux_sym_6653 : 0 < d := by nlinarith [sq_nonneg A]
  have hs : |A| < Real.sqrt d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg A) (by linarith)
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.2 aux_sym_6653
  calc A * Real.sqrt d ≤ |A| * Real.sqrt d := mul_le_mul_of_nonneg_right (le_abs_self A) hs0.le
    _ < Real.sqrt d * Real.sqrt d := mul_lt_mul_of_pos_right hs hs0
    _ = d := Real.mul_self_sqrt aux_sym_6653.le

theorem sqrt_lem_3 (c κ e d : ℝ) (_hc : 0 ≤ c) (hκ : 0 < κ) (he : 0 ≤ e) (hd : 0 ≤ d) :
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

theorem aux_le_lem_7470 {c κ e : ℝ} (hc : 1 ≤ c) (hκ : 0 < κ) (he : 1 ≤ e) (D : ℝ) :
    ∃ B : ℕ, ∀ d : ℝ, 0 ≤ d → (B : ℝ) < c * (e * d) ^ (2 * κ) → D < d := by
  refine ⟨⌈c * (e * max D 0) ^ (2 * κ)⌉₊, fun d hd h => ?_⟩
  have h1 : c * (e * max D 0) ^ (2 * κ) < c * (e * d) ^ (2 * κ) := lt_of_le_of_lt (Nat.le_ceil _) h
  have h2 : (e * max D 0) ^ (2 * κ) < (e * d) ^ (2 * κ) := lt_of_mul_lt_mul_left h1 (by linarith)
  have h3 : e * max D 0 < e * d :=
    (Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by linarith)).1 h2
  have h4 : max D 0 < d := lt_of_mul_lt_mul_left h3 (by linarith)
  exact lt_of_le_of_lt (le_max_left _ _) h4

end

end aux_sym_2662.Z.IntermediateFieldMvpolyNs33

namespace aux_sym_2662.Z.IntermediateFieldMvpolyNs33

noncomputable section

theorem matrix_alg_hom_eq_of_intermediate_field_lem {n : ℕ} (K0 : IntermediateField ℚ ℂ) (aux_sym_4881 : Finset (MvPolynomial (Fin n) K0))
    (T aux_sym_1951 : Finset (Fin n)) (a : Fin n → Fin n) (ε h_step_3797 : ℝ)
    (h_step_25 : ∀ T' : ℝ, 1 ≤ T' → ∀ (N : Fin n → ℕ) (aux_sym_4990 : Finset (Fin n → ℂ)),
      (∀ z ∈ aux_sym_4990, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
          (∀ i, (g i).det = N i) ∧ aux_sym_2662.mvpolyMatrixDetDef_2 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 g z) →
      h_step_3797 * T' ^ ε < (aux_sym_4990.card : ℝ) →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          auxDef_9398 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 g z ∧ z 0 ∈ aux_sym_4990)
    (aux_sym_3129 : Fin n → ℂ) (hfd : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range aux_sym_3129)))
    (h_step_45126 : AuxNs38 T aux_sym_1951 a aux_sym_3129) (h_step_22058 : ∀ F ∈ aux_sym_4881, MvPolynomial.aeval aux_sym_3129 F = 0)
    (aux_sym_4774 : Fin n → ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hrel : ∀ i, aux_sym_1422.complexDef_349 (aux_sym_4774 i) (aux_sym_3129 (a i)) (aux_sym_3129 i)) (h_step_11499 : ∀ i ∈ aux_sym_1951, 2 ≤ aux_sym_4774 i)
    (hNX : ∀ i, (aux_sym_4774 i : ℝ) ≤ X)
    (hineq : h_step_3797 * (10 * X ^ 2) ^ ε <
      (Module.finrank K0 (IntermediateField.adjoin K0 (Set.range aux_sym_3129)) : ℝ)) :
    ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (aux_sym_3129 i)) ∧
      ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
        auxDef_9398 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 g z ∧ aux_sym_2662.aux_sym_3524 (z 0) = y := by
  classical
  set L := IntermediateField.adjoin K0 (Set.range aux_sym_3129) with h_step_47527
  have h_step_48323 : ∀ i, aux_sym_3129 i ∈ L := fun i => IntermediateField.subset_adjoin K0 _ ⟨i, rfl⟩
  let aux_sym_7116 : (L →ₐ[K0] ℂ) → Fin n → ℂ := fun ι i => ι ⟨aux_sym_3129 i, h_step_48323 i⟩
  have aux_sym_9549 : ∀ ι : L →ₐ[K0] ℂ, ∃ σ : ℂ →ₐ[K0] ℂ, aux_sym_7116 ι = fun i => σ (aux_sym_3129 i) := by
    intro ι
    have : Algebra.IsAlgebraic K0 L := Algebra.IsAlgebraic.of_finite K0 L
    obtain ⟨σ, hσ⟩ := aux_sym_1422.C.aux_lem_21909.1 K0 L (L.val) ι
    exact ⟨σ, funext fun i => (congrArg (fun f : L →ₐ[K0] ℂ => f ⟨aux_sym_3129 i, h_step_48323 i⟩) hσ).symm⟩
  have hlift := fun (w : ℂ) => complex_norm_le_lem_40 w
  choose aux_sym_10578 h_step_40801 h_step_53936 h_step_27771 h_step_25099 using hlift
  let aux_sym_4636 : (Fin n → ℂ) → (Fin n → ℂ) := fun y i => aux_sym_10578 (y i)
  have h_step_14654 : ∀ y, aux_sym_2662.aux_sym_3524 (aux_sym_4636 y) = y := fun y => funext fun i => h_step_25099 (y i)
  let aux_sym_4990 : Finset (Fin n → ℂ) := Finset.univ.image (fun ι => aux_sym_4636 (aux_sym_7116 ι))
  have hinj : Function.Injective (fun ι : L →ₐ[K0] ℂ => aux_sym_4636 (aux_sym_7116 ι)) := by
    intro ι ι' h
    have h1 : aux_sym_7116 ι = aux_sym_7116 ι' := by
      have h2 := congrArg aux_sym_2662.aux_sym_3524 h
      simp only [h_step_14654] at h2
      exact h2
    refine IntermediateField.algHom_ext_of_eq_adjoin (↥K0) h_step_47527 ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun h1 i
  have hcard : (aux_sym_4990.card : ℝ) = Module.finrank K0 L := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card]
  have h_step_22655 : ∀ z ∈ aux_sym_4990, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ 10 * X ^ 2) ∧
        (∀ i, (g i).det = aux_sym_4774 i) ∧ aux_sym_2662.mvpolyMatrixDetDef_2 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 g z := by
    intro z hz
    obtain ⟨ι, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨σ, hσ⟩ := aux_sym_9549 ι
    have h_step_30960 : ∀ i, aux_sym_1422.complexDef_349 (aux_sym_4774 i) (aux_sym_7116 ι (a i)) (aux_sym_7116 ι i) := by
      intro i
      rw [hσ]
      exact ((aux_sym_2662.Z.IntermediateFieldMvpolyNs15.aux_lem_29435 σ.toRingHom).1 _ _ _).2 (hrel i)
    have hg : ∀ i, ∃ g : Matrix (Fin 2) (Fin 2) ℤ, aux_sym_1422.J.AuxNs369 g ∧ g.det = (aux_sym_4774 i : ℤ) ∧
        aux_sym_1422.matrixDetComplexDef_46 g (aux_sym_4636 (aux_sym_7116 ι) (a i)) (aux_sym_4636 (aux_sym_7116 ι) i) := by
      intro i
      have h1 : aux_sym_1422.complexDef_349 (aux_sym_4774 i) (aux_sym_1422.aux_sym_5590 (aux_sym_4636 (aux_sym_7116 ι) (a i))) (aux_sym_1422.aux_sym_5590 (aux_sym_4636 (aux_sym_7116 ι) i)) := by
        rw [← eq_of_complex_lem_566 (h_step_40801 _), ← eq_of_complex_lem_566 (h_step_40801 _)]
        show aux_sym_1422.complexDef_349 (aux_sym_4774 i) (aux_sym_2662.aux_sym_5590 (aux_sym_10578 (aux_sym_7116 ι (a i)))) (aux_sym_2662.aux_sym_5590 (aux_sym_10578 (aux_sym_7116 ι i)))
        rw [h_step_25099, h_step_25099]
        exact h_step_30960 i
      exact aux_sym_1422.J.aux_lem_10723 (aux_sym_4774 i) _ _ (h_step_40801 _) (h_step_40801 _) h1
    choose h_step_857 h_step_12339 h_step_234 h_step_56129 using hg
    have h_step_16623 : ∀ i, ((h_step_857 i).map (Int.cast : ℤ → ℝ)).det = (aux_sym_4774 i : ℝ) := by
      intro i
      have h := h_step_234 i
      rw [Matrix.det_fin_two] at h ⊢
      simp only [Matrix.map_apply]
      have h' : (((h_step_857 i 0 0 * h_step_857 i 1 1 - h_step_857 i 0 1 * h_step_857 i 1 0 : ℤ)) : ℝ) = ((aux_sym_4774 i : ℤ) : ℝ) := by
        rw [h]
      push_cast at h'
      exact h'
    have heqR : ∀ i, ((((h_step_857 i).map (Int.cast : ℤ → ℝ)) 0 0 : ℝ) : ℂ) * aux_sym_4636 (aux_sym_7116 ι) (a i) +
        ((((h_step_857 i).map (Int.cast : ℤ → ℝ)) 0 1 : ℝ) : ℂ) =
        aux_sym_4636 (aux_sym_7116 ι) i * (((((h_step_857 i).map (Int.cast : ℤ → ℝ)) 1 0 : ℝ) : ℂ) * aux_sym_4636 (aux_sym_7116 ι) (a i) +
          ((((h_step_857 i).map (Int.cast : ℤ → ℝ)) 1 1 : ℝ) : ℂ)) := by
      intro i
      have h := (h_step_56129 i).2
      simp only [Matrix.map_apply, Complex.ofReal_intCast]
      exact h
    refine ⟨fun i => (h_step_857 i).map (Int.cast : ℤ → ℝ), fun i r s => ⟨⟨h_step_857 i r s, rfl⟩, ?_⟩,
      h_step_16623, ?_, fun i => ⟨h_step_53936 _, h_step_27771 _, h_step_40801 _, ?_, heqR i, fun hi => ⟨h_step_45126.2.1 i hi, ?_⟩⟩⟩
    · have hb := det_le_of_matrix_complex_lem ((h_step_857 i).map (Int.cast : ℤ → ℝ)) (aux_sym_4636 (aux_sym_7116 ι) (a i)) (aux_sym_4636 (aux_sym_7116 ι) i)
        (fun r s => ⟨h_step_857 i r s, rfl⟩) (by rw [h_step_16623]; exact_mod_cast (by
          have := (h_step_56129 i).1; rw [h_step_234 i] at this; exact_mod_cast this))
        (h_step_53936 _) (sqrt_le_of_complex_norm_lem (h_step_40801 _) (h_step_53936 _) (h_step_27771 _)) (h_step_53936 _)
        (sqrt_le_of_complex_norm_lem (h_step_40801 _) (h_step_53936 _) (h_step_27771 _)) (heqR i) r s
      rw [h_step_16623] at hb
      have aux_sym_6804 : (0 : ℝ) ≤ aux_sym_4774 i := Nat.cast_nonneg _
      have hsq : (aux_sym_4774 i : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ aux_sym_6804 (hNX i) 2
      linarith
    · exact mem_of_intermediate_field_mvpoly_lem_3 aux_sym_4881 _ (by
        rw [h_step_14654, hσ]
        intro F hF
        rw [aeval_eq_lem_3, h_step_22058 F hF, map_zero])
    · rw [h_step_16623]
      have := (h_step_56129 i).1
      rw [h_step_234 i] at this
      exact_mod_cast this
    · have hai := h_step_45126.2.1 i hi
      have hM := h_step_56129 i
      rw [hai] at hM
      have h2 : (2 : ℤ) ≤ (h_step_857 i).det := by rw [h_step_234 i]; exact_mod_cast h_step_11499 i hi
      have := ne_zero_of_matrix_det_lem_14 (h_step_857 i) (aux_sym_4636 (aux_sym_7116 ι) i) (h_step_40801 _) (h_step_12339 i) hM h2
      simp only [Matrix.map_apply]
      exact_mod_cast this
  have aux_sym_9572 : (1 : ℝ) ≤ 10 * X ^ 2 := by nlinarith
  have hlt : h_step_3797 * (10 * X ^ 2) ^ ε < (aux_sym_4990.card : ℝ) := by rw [hcard]; exact hineq
  obtain ⟨g, z, h_step_38998, h_step_18726⟩ := h_step_25 _ aux_sym_9572 aux_sym_4774 aux_sym_4990 h_step_22655 hlt
  obtain ⟨ι, -, hι⟩ := Finset.mem_image.1 h_step_18726
  obtain ⟨σ, hσ⟩ := aux_sym_9549 ι
  refine ⟨aux_sym_7116 ι, ⟨σ, hσ⟩, g, z, h_step_38998, ?_⟩
  rw [← hι, h_step_14654]

end

end aux_sym_2662.Z.IntermediateFieldMvpolyNs33

namespace aux_sym_2662.Z.IntermediateFieldMvpolyNs33

noncomputable section

theorem aux_lem_23282 : aux_sym_2662.Z.aux_sym_3878 := by
  intro c κ hb h_step_42658 n K0 hK0 x r hrn h_step_20283 halg
  classical
  have hκ : 1 ≤ κ := hb.1
  have hc : 1 ≤ c := hb.2.1
  have hL := aux_lem_14527 c κ hb
  obtain ⟨aux_sym_638, t, ht, e, he1, aux_sym_8921⟩ := aux_le_lem_382 K0 hK0
  obtain ⟨aux_sym_4881, h_step_22058⟩ := aux_lem_5915 K0 x
  have h_step_42769 : ∀ᶠ m in hyp, ∀ F ∈ aux_sym_4881, MvPolynomial.aeval (x m) F = 0 :=
    (Filter.eventually_all_finset aux_sym_4881).2 fun F hF => (h_step_22058 F).2 (Ideal.subset_span hF)
  have h_step_31340 : ∀ᶠ m in hyp, ∃ p : Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n),
      p.1.card ≤ r ∧ AuxNs38 p.1 p.2.1 p.2.2 (x m) := by
    filter_upwards [h_step_20283.1] with m hm
    exact finset_card_le_of_complex_lem (x m) r hm.1
  obtain ⟨⟨T, aux_sym_1951, a⟩, h_step_11025⟩ := eventually_exists_lem_4 _ h_step_31340
  obtain ⟨m0, hm0⟩ := h_step_11025.exists
  have h_step_19766 : T.card ≤ r := hm0.1
  obtain ⟨aux_sym_9233, h_step_42415⟩ := eq_of_complex_finset_lem_9 hm0.2
  let aux_sym_3558 : ℕ → ℕ := fun m => Module.finrank K0 (IntermediateField.adjoin K0 (Set.range (x m)))
  let aux_sym_10389 : ℕ → ℕ := fun m => e * aux_sym_3558 m
  have h_step_7030 : ∀ᶠ m in hyp,
      FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range (x m))) := by
    filter_upwards [halg] with m hm
    refine IntermediateField.finiteDimensional_adjoin (fun y hy => ?_)
    obtain ⟨i, rfl⟩ := hy
    exact (hm i).isIntegral
  have h_step_872 : ∀ᶠ m in hyp, ∀ i, ∃ N : ℕ, aux_sym_1422.complexDef_349 N (x m (a i)) (x m i) ∧
      (i ∈ aux_sym_1951 → 2 ≤ N) ∧ (N : ℝ) ≤ c * (aux_sym_10389 m : ℝ) ^ (2 * κ) := by
    filter_upwards [h_step_7030, h_step_11025] with m hfd h_step_45126
    obtain ⟨-, h_step_11133, h_step_17808, -, hoff⟩ := h_step_45126
    intro i
    have hd := fun j => aux_sym_8921 _ hfd (x m j) (IntermediateField.subset_adjoin K0 _ ⟨j, rfl⟩)
    by_cases hi : i ∈ aux_sym_1951
    · have hai : a i = i := h_step_17808 i hi
      obtain ⟨N, hN2, h_step_16038, h_step_10881⟩ :=
        (hL aux_sym_638 t ht (aux_sym_10389 m)).2 (x m i) (hd i).1 (hd i).2 ((h_step_11133 i).1 hi)
      exact ⟨N, by rw [hai]; exact h_step_10881, fun _ => hN2, h_step_16038⟩
    · obtain ⟨-, hac, N, hN⟩ := hoff i hi
      have h_step_36138 : ¬ aux_sym_1422.complexDef_637 (x m (a i)) := fun h => hac ((h_step_11133 (a i)).2 h)
      exact ⟨N, hN, fun h => absurd h hi,
        (hL aux_sym_638 t ht (aux_sym_10389 m)).1 _ _ N (hd (a i)).1 (hd i).1 (hd (a i)).2 (hd i).2 h_step_36138 hN⟩
  obtain ⟨i0, -, aux_sym_8999⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), i ∉ T :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have h_step_20646 : ∀ B : ℕ, ∀ᶠ m in hyp, (B : ℝ) < c * (aux_sym_10389 m : ℝ) ^ (2 * κ) := by
    intro B
    by_contra hB
    have hB' : ∀ᶠ m in hyp, c * (aux_sym_10389 m : ℝ) ^ (2 * κ) ≤ B := by
      have h1 := (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 hB
      filter_upwards [h1] with m hm
      exact not_lt.1 hm
    have hfix : ∀ᶠ m in hyp, ∃ N : Fin (B + 1),
        aux_sym_1422.complexDef_349 (N : ℕ) (x m (a i0)) (x m i0) ∧ (i0 ∈ aux_sym_1951 → 2 ≤ (N : ℕ)) := by
      filter_upwards [h_step_872, hB'] with m hN hb'
      obtain ⟨N, h1, h2, h3⟩ := hN i0
      have h4 : (N : ℝ) ≤ B := h3.trans hb'
      have h5 : N ≤ B := by exact_mod_cast h4
      exact ⟨⟨N, by omega⟩, h1, h2⟩
    obtain ⟨N, hN⟩ := eventually_exists_lem_4 _ hfix
    have h_step_49023 : a i0 ≠ i0 ∨ 2 ≤ (N : ℕ) := by
      by_cases hi : i0 ∈ aux_sym_1951
      · obtain ⟨m1, hm1⟩ := hN.exists
        exact Or.inr (hm1.2 hi)
      · left
        intro h
        have h1 : a i0 ∈ T := (hm0.2.2.2.2 i0 hi).1
        rw [h] at h1
        exact aux_sym_8999 h1
    have hno := h_step_20283.2 (N : ℕ) (a i0) i0 h_step_49023
    obtain ⟨m1, hm1, aux_sym_3668⟩ := (hN.and hno).exists
    exact aux_sym_3668 hm1.1
  have h_step_18868 : 0 < κ := by linarith
  obtain ⟨h_step_3797, h_step_42007⟩ := h_step_42658 n (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 aux_sym_9233 h_step_42415 (1 / (8 * κ)) (by positivity)
  obtain ⟨D, hD⟩ := sqrt_lt_lem_2 (h_step_3797 * ((10 * c ^ 2) ^ (1 / (8 * κ)) * Real.sqrt e))
  obtain ⟨B, hB⟩ := aux_le_lem_7470 hc h_step_18868 (show (1 : ℝ) ≤ e by exact_mod_cast he1) D
  have h_step_5336 : ∀ᶠ m in hyp,
      h_step_3797 * (10 * (c * (aux_sym_10389 m : ℝ) ^ (2 * κ)) ^ 2) ^ (1 / (8 * κ)) < (aux_sym_3558 m : ℝ) := by
    filter_upwards [h_step_20646 B] with m hm
    have h_step_24035 : (aux_sym_10389 m : ℝ) = (e : ℝ) * (aux_sym_3558 m : ℝ) := by
      show ((e * aux_sym_3558 m : ℕ) : ℝ) = _
      push_cast
      ring
    rw [h_step_24035] at hm ⊢
    have h_step_16601 := hB (aux_sym_3558 m) (Nat.cast_nonneg _) hm
    rw [sqrt_lem_3 c κ e (aux_sym_3558 m) (by linarith) h_step_18868 (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_assoc]
    exact hD _ h_step_16601
  have hP : ∀ᶠ m in hyp, ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (x m i)) ∧
      ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
        auxDef_9398 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 g z ∧ aux_sym_2662.aux_sym_3524 (z 0) = y := by
    filter_upwards [h_step_7030, h_step_11025, h_step_42769, h_step_872, h_step_5336] with m hfd h_step_45126 hgs hN aux_sym_7472
    choose aux_sym_4774 h_step_44371 h_step_49817 h_step_26513 using hN
    have hX : (1 : ℝ) ≤ c * (aux_sym_10389 m : ℝ) ^ (2 * κ) := by
      have aux_sym_1538 : 0 < aux_sym_3558 m := Module.finrank_pos
      have h_step_47676 : 0 < aux_sym_10389 m := Nat.mul_pos (by omega) aux_sym_1538
      have hM1 : (1 : ℝ) ≤ (aux_sym_10389 m : ℝ) := by exact_mod_cast h_step_47676
      have h1 := Real.one_le_rpow hM1 (by linarith : (0 : ℝ) ≤ 2 * κ)
      nlinarith
    exact matrix_alg_hom_eq_of_intermediate_field_lem K0 aux_sym_4881 T aux_sym_1951 a (1 / (8 * κ)) h_step_3797 h_step_42007 (x m) hfd h_step_45126.2 hgs aux_sym_4774 _ hX h_step_44371
      (fun i hi => h_step_49817 i hi) h_step_26513 aux_sym_7472
  have hex : ∀ m, ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (x m i)) ∧
      ((∃ y' : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y' = fun i => σ (x m i)) ∧
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          auxDef_9398 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 g z ∧ aux_sym_2662.aux_sym_3524 (z 0) = y') →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          auxDef_9398 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 g z ∧ aux_sym_2662.aux_sym_3524 (z 0) = y) := by
    intro m
    by_cases h : ∃ y' : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y' = fun i => σ (x m i)) ∧
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          auxDef_9398 (intermediateFieldMvpolyAlgHomDef_8 aux_sym_4881) a aux_sym_1951 g z ∧ aux_sym_2662.aux_sym_3524 (z 0) = y'
    · obtain ⟨y', h_step_37457, hy'⟩ := h
      exact ⟨y', h_step_37457, fun _ => hy'⟩
    · exact ⟨x m, ⟨AlgHom.id K0 ℂ, rfl⟩, fun h' => absurd h' h⟩
  choose x' h_step_41548 h_step_53328 using hex
  choose σ hσ using h_step_41548
  have h_step_2136 : x' = fun m i => σ m (x m i) := funext fun m => hσ m
  refine ⟨x', T, aux_sym_1951, a, aux_sym_4881, fun m => ⟨σ m, hσ m⟩, ?_, ?_, h_step_19766, ?_, ?_⟩
  · rw [h_step_2136]
    exact (aux_sym_2662.Z.IntermediateFieldMvpolyNs15.aux_lem_14543 n K0 x r 0 σ).1 h_step_20283
  · rw [h_step_2136]
    exact eq_of_intermediate_field_alg_hom_lem_8 K0 σ x
  · intro F
    rw [h_step_2136, (aux_sym_2662.Z.IntermediateFieldMvpolyNs15.aux_lem_14543 n K0 x r 0 σ).2]
    exact h_step_22058 F
  · filter_upwards [hP, h_step_11025] with m hg h_step_45126
    obtain ⟨g, z, h_step_38998, hz⟩ := h_step_53328 m hg
    refine ⟨?_, g, z, h_step_38998, hz⟩
    rw [hσ m]
    exact of_ring_hom_lem_163 (σ m).toRingHom h_step_45126.2

theorem aux_lem_9893 : aux_sym_2662.Z.AuxNs452 := aux_sym_2662.Z.aux_lem_28139 aux_sym_1422.G.aux_lem_11093 aux_lem_23282

end

end aux_sym_2662.Z.IntermediateFieldMvpolyNs33
