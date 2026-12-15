import Mathlib
import Proofs.MatrixLinear.IMatrixLinear730
import Proofs.CoreArithmetic.CoreArithmeticNs3272DiscrDiffOn

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.I

open scoped MatrixGroups

namespace MatrixLinearNs1636

noncomputable section

def matrixLinearDef_564 (g : SL(2, ℤ)) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![p 0 * (g 0 0 : ℂ) ^ 2 - p 1 * (g 0 0 : ℂ) * (g 0 1 : ℂ) + p 2 * (g 0 1 : ℂ) ^ 2,
    -2 * p 0 * (g 0 0 : ℂ) * (g 1 0 : ℂ) + p 1 * ((g 0 0 : ℂ) * (g 1 1 : ℂ) + (g 0 1 : ℂ) * (g 1 0 : ℂ))
      - 2 * p 2 * (g 0 1 : ℂ) * (g 1 1 : ℂ),
    p 0 * (g 1 0 : ℂ) ^ 2 - p 1 * (g 1 0 : ℂ) * (g 1 1 : ℂ) + p 2 * (g 1 1 : ℂ) ^ 2]

def matrixLinearDef_310 (q : Fin 3 → ℚ) : Fin 3 → ℂ := fun j => (q j : ℂ)

theorem sum_eq_lem_1494 (p : Fin 3 → ℂ) :
    p = p 0 • matrixLinearDef_310 ![1, 0, 0] + p 1 • matrixLinearDef_310 ![0, 1, 0] + p 2 • matrixLinearDef_310 ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [matrixLinearDef_310]

theorem matrix_linear_lt_lem_278 (g : SL(2, ℤ)) (q : Fin 3 → ℚ) : matrixLinearDef_564 g (matrixLinearDef_310 q) = matrixLinearDef_310 (push g q) := by
  ext j; fin_cases j <;> simp [matrixLinearDef_564, push, matrixLinearDef_310]

theorem matrix_linear_lt_lem_68 (g : SL(2, ℤ)) (p q : Fin 3 → ℂ) : matrixLinearDef_564 g (p + q) = matrixLinearDef_564 g p + matrixLinearDef_564 g q := by
  ext j; fin_cases j <;> simp [matrixLinearDef_564] <;> ring

theorem matrix_linear_lt_lem_330 (g : SL(2, ℤ)) (c : ℂ) (p : Fin 3 → ℂ) : matrixLinearDef_564 g (c • p) = c • matrixLinearDef_564 g p := by
  ext j; fin_cases j <;> simp [matrixLinearDef_564] <;> ring

theorem matrix_linear_eq_lem_11872 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (p q : Fin 3 → ℂ) :
    sumDef_468 θ (p + q) = sumDef_468 θ p + sumDef_468 θ q := by
  ext j; simp [sumDef_468, Fin.sum_univ_three]; ring

theorem matrix_linear_eq_lem_3534 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (c : ℂ) (p : Fin 3 → ℂ) :
    sumDef_468 θ (c • p) = c • sumDef_468 θ p := by
  ext j; simp [sumDef_468, Fin.sum_univ_three]; ring

theorem matrix_linear_eq_lem_11156 (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (q : Fin 3 → ℚ) :
    sumDef_468 θ (matrixLinearDef_310 q) = matrixLinearDef_310 (θ q) := by
  have hq : q = q 0 • Pi.single 0 1 + q 1 • Pi.single 1 1 + q 2 • Pi.single 2 1 := by
    ext j; fin_cases j <;> simp
  have hθ : θ q = q 0 • θ (Pi.single 0 1) + q 1 • θ (Pi.single 1 1) + q 2 • θ (Pi.single 2 1) := by
    conv_lhs => rw [hq]
    simp only [map_add, map_smul]
  ext j
  rw [hθ]
  simp [sumDef_468, matrixLinearDef_310, Fin.sum_univ_three]

theorem matrix_linear_eq_lem_2354 (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ))
    (hyp : ∀ p, θ (push g p) = push h (θ p)) (p : Fin 3 → ℂ) :
    sumDef_468 θ (matrixLinearDef_564 g p) = matrixLinearDef_564 h (sumDef_468 θ p) := by
  rw [sum_eq_lem_1494 p]
  simp only [matrix_linear_lt_lem_68, matrix_linear_lt_lem_330, matrix_linear_eq_lem_11872, matrix_linear_eq_lem_3534, matrix_linear_lt_lem_278, matrix_linear_eq_lem_11156, hyp]

theorem matrix_linear_eq_lem_6726 (c : ℂ) (p : Fin 3 → ℂ) (w : ℂ) : matrixLinearDef_212 (c • p) w = c * matrixLinearDef_212 p w := by
  simp [matrixLinearDef_212]; ring

theorem matrix_linear_eq_lem_4494 (g : SL(2, ℤ)) : (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  have h' : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ℂ) = 1 := by rw [h]; simp
  push_cast at h'
  exact h'

theorem matrix_linear_ne_zero_lem_562 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ MatrixLinearNs4) : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h
  have hz' : 0 < z.im := hz
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at core_arithmetic_eq_of_has_deriv_lem
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
    sub_zero, Complex.zero_re] at core_arithmetic_eq_of_has_deriv_lem_2
  have hc : (g 1 0 : ℝ) = 0 := by
    rcases mul_eq_zero.mp core_arithmetic_eq_of_has_deriv_lem with h1 | h1
    · exact h1
    · linarith
  rw [hc, zero_mul, zero_add] at core_arithmetic_eq_of_has_deriv_lem_2
  have diff_det_eq_of_matrix_lem_6 := g.det_coe
  rw [Matrix.det_fin_two] at diff_det_eq_of_matrix_lem_6
  have hc' : g 1 0 = 0 := by exact_mod_cast hc
  have hd' : g 1 1 = 0 := by exact_mod_cast core_arithmetic_eq_of_has_deriv_lem_2
  rw [hc', hd'] at diff_det_eq_of_matrix_lem_6
  simp at diff_det_eq_of_matrix_lem_6

theorem matrix_linear_eq_lem_8008 (g : SL(2, ℤ)) {z : ℂ} (hz : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0) :
    (![artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z ^ 2, -2 * artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z, 1] : Fin 3 → ℂ) =
      (((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2)⁻¹ • matrixLinearDef_564 g ![z ^ 2, -2 * z, 1] := by
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (g 1 0 : ℂ) * z + (g 1 1 : ℂ) := ⟨_, rfl⟩
  have hm : artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z = ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / D := by rw [hD]; rfl
  rw [← hD] at hz ⊢
  rw [hm]
  ext j; fin_cases j
  · simp only [matrixLinearDef_564, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta]
    field_simp
    ring
  · simp only [matrixLinearDef_564, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.mk_one]
    field_simp
    rw [hD]
    ring
  · simp only [matrixLinearDef_564, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk]
    field_simp
    rw [hD]
    ring

theorem matrix_linear_eq_lem_8328 (h : SL(2, ℤ)) (p : Fin 3 → ℂ) {w : ℂ}
    (hw : (h 1 0 : ℂ) * w + (h 1 1 : ℂ) ≠ 0) :
    matrixLinearDef_212 (matrixLinearDef_564 h p) (artin_galois_eq_zero_of_mvpoly_poly_lem_20 h w) * ((h 1 0 : ℂ) * w + (h 1 1 : ℂ)) ^ 2 = matrixLinearDef_212 p w := by
  have hd := matrix_linear_eq_lem_4494 h
  have e0 : ∀ Z : ℂ, matrixLinearDef_212 (matrixLinearDef_564 h p) Z =
      p 0 * ((h 0 0 : ℂ) - (h 1 0 : ℂ) * Z) ^ 2 +
        p 1 * ((h 1 1 : ℂ) * Z - (h 0 1 : ℂ)) * ((h 0 0 : ℂ) - (h 1 0 : ℂ) * Z) +
          p 2 * ((h 1 1 : ℂ) * Z - (h 0 1 : ℂ)) ^ 2 := by
    intro Z; simp [matrixLinearDef_212, matrixLinearDef_564]; ring
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (h 1 0 : ℂ) * w + (h 1 1 : ℂ) := ⟨_, rfl⟩
  have hm : artin_galois_eq_zero_of_mvpoly_poly_lem_20 h w = ((h 0 0 : ℂ) * w + (h 0 1 : ℂ)) / D := by rw [hD]; rfl
  rw [← hD] at hw ⊢
  have e1 : (h 0 0 : ℂ) - (h 1 0 : ℂ) * artin_galois_eq_zero_of_mvpoly_poly_lem_20 h w = 1 / D := by
    rw [hm, eq_div_iff hw, sub_mul, mul_assoc, div_mul_cancel₀ _ hw, hD]
    linear_combination hd
  have e2 : (h 1 1 : ℂ) * artin_galois_eq_zero_of_mvpoly_poly_lem_20 h w - (h 0 1 : ℂ) = w / D := by
    rw [hm, eq_div_iff hw, sub_mul, mul_assoc, div_mul_cancel₀ _ hw, hD]
    linear_combination w * hd
  rw [e0, e1, e2]
  simp only [matrixLinearDef_212]
  field_simp

theorem matrix_linear_eq_lem_11572 (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ))
    (hyp : ∀ p, θ (push g p) = push h (θ p)) {z w : ℂ}
    (hz : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0) (hw : (h 1 0 : ℂ) * w + (h 1 1 : ℂ) ≠ 0) :
    ArtinGaloisNs2456 θ (artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z) (artin_galois_eq_zero_of_mvpoly_poly_lem_20 h w) * (((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2 *
      ((h 1 0 : ℂ) * w + (h 1 1 : ℂ)) ^ 2) = ArtinGaloisNs2456 θ z w := by
  unfold ArtinGaloisNs2456
  rw [matrix_linear_eq_lem_8008 g hz, matrix_linear_eq_lem_3534, matrix_linear_eq_lem_2354 θ g h hyp, matrix_linear_eq_lem_6726, ← matrix_linear_eq_lem_8328 h _ hw]
  field_simp

theorem matrix_linear_eq_lem_1634 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ MatrixLinearNs4) :
    discrDef_18 (artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z) = ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 12 * discrDef_18 z := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have hτ : (τ : ℂ) = z := rfl
  have h1 := PolynomialRingsNs360.I.core_arithmetic_mem_lem_692 g τ
  have h2 := (PolynomialRingsNs360.J.CoreArithmeticNs3272.discr_matrix_eq_lem g τ).2
  rw [hτ] at h1 h2
  unfold discrDef_18
  rw [h1, UpperHalfPlane.ofComplex_apply, ← hτ, UpperHalfPlane.ofComplex_apply, h2, hτ]

theorem matrix_linear_eq_lem_4542 : IsMatrixLinearMemPred26 := by
  intro θ g h hyp z hz w hw
  have h_ne_zero_hyp_186 := matrix_linear_ne_zero_lem_562 g hz
  have h_weighted_homog_hyp_4 := matrix_linear_ne_zero_lem_562 h hw
  have hP := matrix_linear_eq_lem_11572 θ g h hyp h_ne_zero_hyp_186 h_weighted_homog_hyp_4
  unfold MatrixLinearNs1182
  rw [matrix_linear_eq_lem_1634 g hz, matrix_linear_eq_lem_1634 h hw, ← hP]
  ring

end

end MatrixLinearNs1636

theorem matrix_linear_eq_lem_9692 : IsMatrixLinearMemPred26 := MatrixLinearNs1636.matrix_linear_eq_lem_4542

end PolynomialRingsNs360.I
