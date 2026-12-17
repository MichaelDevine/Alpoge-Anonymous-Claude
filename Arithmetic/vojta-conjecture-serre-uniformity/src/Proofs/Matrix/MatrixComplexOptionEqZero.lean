module
public import Proofs.MvPolynomial.MvpolyMatrixSubring3

@[expose] public section
namespace AuxNs3019

open UpperHalfPlane
open scoped MatrixGroups

private theorem eq_zero_of_complex_lem_24 {c d : ℤ} {τ : ℍ} (h : (c : ℂ) * τ + d = 0) : c = 0 ∧ d = 0 := by
  have aux_sym_6739 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at aux_sym_6739
  have hc : c = 0 := by
    rcases mul_eq_zero.1 aux_sym_6739 with hc | hc
    · exact_mod_cast hc
    · exact absurd hc τ.im_ne_zero
  subst hc
  refine ⟨rfl, ?_⟩
  simpa using h

private theorem complex_ne_zero_lem_10 (g : SL(2, ℤ)) (τ : ℍ) :
    ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
  intro h
  obtain ⟨h0, h1⟩ := eq_zero_of_complex_lem_24 h
  have aux_sym_6395 := g.2
  rw [Matrix.det_fin_two] at aux_sym_6395
  simp [h0, h1] at aux_sym_6395

private theorem ne_zero_of_option_lem_9 (l : ℕ) (hl : 0 < l) (B : Option (Fin l)) :
    aux_sym_9933 l B 1 0 = 0 ∧ aux_sym_9933 l B 1 1 ≠ 0 := by
  cases B <;> simp [aux_sym_9933, hl.ne']

private theorem complex_of_option_lem_4 {l : ℕ} (hl : 0 < l) (B : Option (Fin l)) (τ : ℍ) :
    ((aux_sym_10341 l B τ : ℍ) : ℂ) =
      (((aux_sym_9933 l B 0 0 : ℤ) : ℂ) * τ + ((aux_sym_9933 l B 0 1 : ℤ) : ℂ)) /
        (((aux_sym_9933 l B 1 0 : ℤ) : ℂ) * τ + ((aux_sym_9933 l B 1 1 : ℤ) : ℂ)) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  cases B with
  | none =>
    have aux_sym_6739 : 0 < ((l : ℂ) * τ).im := by
      simpa using mul_pos hl' τ.im_pos
    simp only [aux_sym_10341, aux_sym_9933]
    rw [ofComplex_apply_of_im_pos aux_sym_6739]
    simp
  | some k =>
    have aux_sym_6739 : 0 < (((τ : ℂ) + k.val) / l).im := by
      simpa using div_pos τ.im_pos hl'
    simp only [aux_sym_10341, aux_sym_9933]
    rw [ofComplex_apply_of_im_pos aux_sym_6739]
    simp

private theorem complex_of_matrix_lem_41 (M N : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ)
    (hN : ((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ) ≠ 0) :
    (((M 0 0 : ℤ) : ℂ) * ((((N 0 0 : ℤ) : ℂ) * z + ((N 0 1 : ℤ) : ℂ)) /
        (((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ))) + ((M 0 1 : ℤ) : ℂ)) /
      (((M 1 0 : ℤ) : ℂ) * ((((N 0 0 : ℤ) : ℂ) * z + ((N 0 1 : ℤ) : ℂ)) /
        (((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ))) + ((M 1 1 : ℤ) : ℂ)) =
    ((((M * N) 0 0 : ℤ) : ℂ) * z + (((M * N) 0 1 : ℤ) : ℂ)) /
      ((((M * N) 1 0 : ℤ) : ℂ) * z + (((M * N) 1 1 : ℤ) : ℂ)) := by
  set D := ((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ) with hD
  have e : ∀ i : Fin 2, ((M i 0 : ℤ) : ℂ) * ((((N 0 0 : ℤ) : ℂ) * z + ((N 0 1 : ℤ) : ℂ)) / D) +
      ((M i 1 : ℤ) : ℂ) = ((((M * N) i 0 : ℤ) : ℂ) * z + (((M * N) i 1 : ℤ) : ℂ)) / D := by
    intro i
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    field_simp
    ring
  rw [e 0, e 1, div_div_div_cancel_right₀ hN]

theorem eq_of_option_lem_72 {l : ℕ} (hl : 0 < l) {B B' : Option (Fin l)} {g γ : SL(2, ℤ)}
    (h : aux_sym_9933 l B * g.1 = γ.1 * aux_sym_9933 l B') (τ : ℍ) :
    aux_sym_10341 l B (g • τ) = γ • aux_sym_10341 l B' τ := by
  have hB' : ((aux_sym_9933 l B' 1 0 : ℤ) : ℂ) * τ + ((aux_sym_9933 l B' 1 1 : ℤ) : ℂ) ≠ 0 := by
    obtain ⟨h0, h1⟩ := ne_zero_of_option_lem_9 l hl B'
    simpa [h0] using h1
  apply UpperHalfPlane.ext
  rw [complex_of_option_lem_4 hl, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply,
    complex_of_option_lem_4 hl]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [complex_of_matrix_lem_41 _ _ _ (complex_ne_zero_lem_10 g τ), complex_of_matrix_lem_41 _ _ _ hB', h]

end AuxNs3019
