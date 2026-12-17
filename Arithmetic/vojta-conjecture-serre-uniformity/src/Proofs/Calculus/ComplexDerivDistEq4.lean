module
public import Proofs.Norm.ComplexNormExp3
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

open scoped ComplexConjugate

private theorem complex_eq_lem_207 (z : ℍ) (w : ℂ) :
    aux_sym_2820 z w = (z.re : ℂ) + (z.im : ℂ) * (Complex.I * (1 + w) / (1 - w)) :=
  rfl

private theorem complex_eq_lem_481 (z : ℍ) : (z : ℂ) = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

private theorem complex_eq_lem_696 (z : ℍ) : conj (z : ℂ) = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

private theorem ne_zero_of_complex_norm_lem_4 {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  simp [← h] at hw

private theorem complex_eq_lem_677 (z : ℍ) {w : ℂ} (hw : 1 - w ≠ 0) :
    aux_sym_2820 z w - z = (z.im : ℂ) * Complex.I * (2 * w) / (1 - w) := by
  rw [complex_eq_lem_207, complex_eq_lem_481]
  field_simp
  ring

private theorem complex_eq_lem_180 (z : ℍ) {w : ℂ} (hw : 1 - w ≠ 0) :
    aux_sym_2820 z w - conj (z : ℂ) = (z.im : ℂ) * Complex.I * 2 / (1 - w) := by
  rw [complex_eq_lem_207, complex_eq_lem_696]
  field_simp
  ring

theorem aux_eq_lem_5134 (z : ℍ) : aux_sym_2820 z 0 = z := by
  rw [complex_eq_lem_207, complex_eq_lem_481]
  simp

theorem norm_eq_of_complex_lem_27 (z : ℍ) {w : ℂ} (hw : ‖w‖ < 1) :
    (aux_sym_2820 z w).im = z.im * (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  have h1 : Complex.normSq (1 - w) ≠ 0 :=
    (Complex.normSq_pos.mpr (ne_zero_of_complex_norm_lem_4 hw)).ne'
  rw [complex_eq_lem_207, mul_div_assoc, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.div_re, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im, Complex.normSq_apply] at h1 ⊢
  field_simp
  ring

theorem aux_sym_946 (z : ℍ) {w : ℂ} (hw : ‖w‖ < 1) : 0 < (aux_sym_2820 z w).im := by
  rw [norm_eq_of_complex_lem_27 z hw]
  have h1 : 0 < ‖1 - w‖ := norm_pos_iff.mpr (ne_zero_of_complex_norm_lem_4 hw)
  have h2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have := z.im_pos
  positivity

theorem complex_dist_lem_5 (z : ℍ) : AnalyticOnNhd ℂ (aux_sym_2820 z) (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro w hw
  have h1 : 1 - w ≠ 0 := ne_zero_of_complex_norm_lem_4 (by simpa using hw)
  rw [show aux_sym_2820 z = fun w ↦ (z.re : ℂ) + (z.im : ℂ) * (Complex.I * (1 + w) / (1 - w)) from
    funext (complex_eq_lem_207 z)]
  fun_prop (disch := exact h1)

theorem dist_lem_15 (z : ℍ) : Set.InjOn (aux_sym_2820 z) (Metric.ball 0 1) := by
  intro w₁ hw₁ w₂ hw₂ h
  have h₁ : 1 - w₁ ≠ 0 := ne_zero_of_complex_norm_lem_4 (by simpa using hw₁)
  have h₂ : 1 - w₂ ≠ 0 := ne_zero_of_complex_norm_lem_4 (by simpa using hw₂)
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  simp only [complex_eq_lem_207, add_right_inj] at h
  field_simp at h
  linear_combination h / 2

theorem dist_norm_eq_of_complex_lem (z : ℍ) {w : ℂ} (hw : ‖w‖ < 1) :
    dist z (ofComplex (aux_sym_2820 z w)) = 2 * Real.artanh ‖w‖ := by
  have h1 := ne_zero_of_complex_norm_lem_4 hw
  have h_step_48525 : 0 < ‖1 - w‖ := norm_pos_iff.mpr h1
  have hy := z.im_pos
  have hζ : ((ofComplex (aux_sym_2820 z w) : ℍ) : ℂ) = aux_sym_2820 z w := by
    rw [ofComplex_apply_of_im_pos (aux_sym_946 z hw)]
  have e1 : ‖(z : ℂ) - aux_sym_2820 z w‖ = 2 * z.im * ‖w‖ / ‖1 - w‖ := by
    rw [norm_sub_rev, complex_eq_lem_677 z h1]
    simp [abs_of_pos hy]
    ring
  have e2 : ‖(z : ℂ) - conj (aux_sym_2820 z w)‖ = 2 * z.im / ‖1 - w‖ := by
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj, norm_sub_rev, complex_eq_lem_180 z h1]
    simp [abs_of_pos hy]
    ring
  have ht := tanh_half_dist z (ofComplex (aux_sym_2820 z w))
  rw [hζ, Complex.dist_eq, Complex.dist_eq, e1, e2] at ht
  have ht' : Real.tanh (dist z (ofComplex (aux_sym_2820 z w)) / 2) = ‖w‖ := by
    rw [ht]
    field_simp
  rw [← ht', Real.artanh_tanh]
  ring

theorem dist_eq_lem_93 (z : ℍ) (ρ : ℝ) :
    aux_sym_2820 z '' Metric.ball 0 (Real.tanh (ρ / 2)) = (↑) '' Metric.ball z ρ := by
  ext ζ
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ball_zero_iff] at hw
    have hw1 : ‖w‖ < 1 := hw.trans (Real.tanh_lt_one _)
    refine ⟨ofComplex (aux_sym_2820 z w), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_comm, dist_norm_eq_of_complex_lem z hw1]
      have := Real.artanh_lt_artanh (by linarith [norm_nonneg w]) (Real.tanh_lt_one _) hw
      rw [Real.artanh_tanh] at this
      linarith
    · rw [ofComplex_apply_of_im_pos (aux_sym_946 z hw1)]
  · rintro ⟨ζ, hζ, rfl⟩
    rw [Metric.mem_ball] at hζ
    have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
    have hq : (ζ : ℂ) - conj (z : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith [ζ.im_pos, z.im_pos]
    have hn : ‖((ζ : ℂ) - z) / ((ζ : ℂ) - conj (z : ℂ))‖ = Real.tanh (dist z ζ / 2) := by
      rw [tanh_half_dist, Complex.dist_eq, Complex.dist_eq, norm_div, norm_sub_rev (ζ : ℂ),
        ← Complex.norm_conj ((z : ℂ) - conj (ζ : ℂ)), map_sub, Complex.conj_conj,
        norm_sub_rev (conj (z : ℂ))]
    refine ⟨((ζ : ℂ) - z) / ((ζ : ℂ) - conj (z : ℂ)), ?_, ?_⟩
    · rw [mem_ball_zero_iff, hn]
      have hd : dist z ζ / 2 < ρ / 2 := by rw [dist_comm]; linarith
      have := Real.neg_one_lt_tanh (dist z ζ / 2)
      have := Real.tanh_lt_one (dist z ζ / 2)
      rwa [← Real.artanh_lt_artanh_iff ⟨by assumption, by assumption⟩
        ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩, Real.artanh_tanh, Real.artanh_tanh]
    · rw [complex_eq_lem_207]
      rw [complex_eq_lem_696] at hq ⊢
      rw [complex_eq_lem_481 z]
      generalize (ζ : ℂ) = a at hq ⊢
      generalize (z.re : ℂ) = x at hq ⊢
      generalize (z.im : ℂ) = y at hy hq ⊢
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      rw [one_add_div hq, one_sub_div hq]
      have hd : a - (x - y * Complex.I) - (a - (x + y * Complex.I)) = 2 * y * Complex.I := by ring
      rw [hd]
      field_simp
      ring

end UpperHalfPlane
