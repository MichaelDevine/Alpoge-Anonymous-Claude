module
public import Proofs.PolynomialRings.CorollariesCoreArithmeticNs1940Part2

@[expose] public section
namespace Corollaries

open UpperHalfPlane
open scoped MatrixGroups

private theorem matrix_linear_eq_zero_lem_244 {c d : ℤ} {τ : ℍ} (h : (c : ℂ) * τ + d = 0) : c = 0 ∧ d = 0 := by
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at core_arithmetic_eq_of_has_deriv_lem
  have hc : c = 0 := by
    rcases mul_eq_zero.1 core_arithmetic_eq_of_has_deriv_lem with hc | hc
    · exact_mod_cast hc
    · exact absurd hc τ.im_ne_zero
  subst hc
  refine ⟨rfl, ?_⟩
  simpa using h

private theorem matrix_linear_ne_zero_lem_108 (g : SL(2, ℤ)) (τ : ℍ) :
    ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
  intro h
  obtain ⟨h0, h1⟩ := matrix_linear_eq_zero_lem_244 h
  have diff_det_eq_of_matrix_lem_6 := g.2
  rw [Matrix.det_fin_two] at diff_det_eq_of_matrix_lem_6
  simp [h0, h1] at diff_det_eq_of_matrix_lem_6

private theorem matrix_linear_ne_zero_lem_832 (l : ℕ) (hl : 0 < l) (B : Option (Fin l)) :
    matrixAbsDef_12 l B 1 0 = 0 ∧ matrixAbsDef_12 l B 1 1 ≠ 0 := by
  cases B <;> simp [matrixAbsDef_12, hl.ne']

private theorem matrix_linear_eq_lem_14104 {l : ℕ} (hl : 0 < l) (B : Option (Fin l)) (τ : ℍ) :
    ((mvpolyPolyAbsDef_84 l B τ : ℍ) : ℂ) =
      (((matrixAbsDef_12 l B 0 0 : ℤ) : ℂ) * τ + ((matrixAbsDef_12 l B 0 1 : ℤ) : ℂ)) /
        (((matrixAbsDef_12 l B 1 0 : ℤ) : ℂ) * τ + ((matrixAbsDef_12 l B 1 1 : ℤ) : ℂ)) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  cases B with
  | none =>
    have core_arithmetic_eq_of_has_deriv_lem : 0 < ((l : ℂ) * τ).im := by
      simpa using mul_pos hl' τ.im_pos
    simp only [mvpolyPolyAbsDef_84, matrixAbsDef_12]
    rw [ofComplex_apply_of_im_pos core_arithmetic_eq_of_has_deriv_lem]
    simp
  | some k =>
    have core_arithmetic_eq_of_has_deriv_lem : 0 < (((τ : ℂ) + k.val) / l).im := by
      simpa using div_pos τ.im_pos hl'
    simp only [mvpolyPolyAbsDef_84, matrixAbsDef_12]
    rw [ofComplex_apply_of_im_pos core_arithmetic_eq_of_has_deriv_lem]
    simp

private theorem matrix_linear_eq_of_matrix_lem_698 (M N : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ)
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

theorem matrix_linear_eq_lem_10536 {l : ℕ} (hl : 0 < l) {B B' : Option (Fin l)} {g γ : SL(2, ℤ)}
    (h : matrixAbsDef_12 l B * g.1 = γ.1 * matrixAbsDef_12 l B') (τ : ℍ) :
    mvpolyPolyAbsDef_84 l B (g • τ) = γ • mvpolyPolyAbsDef_84 l B' τ := by
  have hB' : ((matrixAbsDef_12 l B' 1 0 : ℤ) : ℂ) * τ + ((matrixAbsDef_12 l B' 1 1 : ℤ) : ℂ) ≠ 0 := by
    obtain ⟨h0, h1⟩ := matrix_linear_ne_zero_lem_832 l hl B'
    simpa [h0] using h1
  apply UpperHalfPlane.ext
  rw [matrix_linear_eq_lem_14104 hl, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply,
    matrix_linear_eq_lem_14104 hl]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [matrix_linear_eq_of_matrix_lem_698 _ _ _ (matrix_linear_ne_zero_lem_108 g τ), matrix_linear_eq_of_matrix_lem_698 _ _ _ hB', h]

end Corollaries
