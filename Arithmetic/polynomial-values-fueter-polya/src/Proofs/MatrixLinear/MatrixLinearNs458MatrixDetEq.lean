module

public import Proofs.CoreArithmetic.MatrixLinearNs458CoreArithmeticNs3616

@[expose] public section

open scoped UpperHalfPlane

namespace MatrixLinearNs458

theorem matrix_det_eq_lem_74 {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℤ} (diff_det_eq_of_matrix_lem_6 : A₁.det = A₂.det)
    (matrix_linear_mem_lem_1702 : A₁.trace = A₂.trace) {τ₁ τ₂ : ℍ}
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : (A₁ 1 0 : ℂ) * τ₁ + A₁ 1 1 = A₂ 1 0 * τ₂ + A₂ 1 1) (hc : A₁ 1 0 ≠ 0) :
    ∃ Y : Matrix (Fin 2) (Fin 2) ℤ, Y * A₁ = A₂ * Y ∧ CoreArithmeticNs3616 Y τ₁ τ₂ ∧
      Y.det = A₁ 1 0 * A₂ 1 0 := by
  have ht : A₁ 0 0 + A₁ 1 1 = A₂ 0 0 + A₂ 1 1 := by simpa [Matrix.trace_fin_two] using matrix_linear_mem_lem_1702
  have hd : A₁ 0 0 * A₁ 1 1 - A₁ 0 1 * A₁ 1 0 = A₂ 0 0 * A₂ 1 1 - A₂ 0 1 * A₂ 1 0 := by
    simpa [Matrix.det_fin_two] using diff_det_eq_of_matrix_lem_6
  have h_step_hyp_48720 : (A₁ 0 0 : ℂ) + A₁ 1 1 = A₂ 0 0 + A₂ 1 1 := by exact_mod_cast ht
  have core_arithmetic_eq_of_has_deriv_lem : (A₁ 1 0 : ℝ) * τ₁.im = A₂ 1 0 * τ₂.im := by simpa using congrArg Complex.im matrix_linear_eq_of_mvpoly_poly_lem_12
  have hc' : (A₁ 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
  have hsq : 0 < (A₁ 1 0 : ℝ) ^ 2 * τ₁.im := mul_pos (by positivity) τ₁.im_pos
  have key : (A₁ 1 0 * A₂ 1 0 : ℝ) * τ₂.im = (A₁ 1 0 : ℝ) ^ 2 * τ₁.im := by
    linear_combination -(A₁ 1 0 : ℝ) * core_arithmetic_eq_of_has_deriv_lem
  have hpos : (0 : ℝ) < A₁ 1 0 * A₂ 1 0 :=
    (pos_iff_pos_of_mul_pos (key ▸ hsq)).mpr τ₂.im_pos
  refine ⟨!![A₁ 1 0, A₂ 0 0 - A₁ 0 0; 0, A₂ 1 0], ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.eta_fin_two A₁, Matrix.eta_fin_two A₂]
    simp only [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · ring
    · linear_combination -hd + A₂ 0 0 * ht
    · linear_combination A₂ 1 0 * ht
  · simp only [Matrix.det_fin_two_of]
    exact_mod_cast (by linarith : (0 : ℝ) < A₁ 1 0 * A₂ 1 0 - (A₂ 0 0 - A₁ 0 0) * 0)
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    linear_combination matrix_linear_eq_of_mvpoly_poly_lem_12 - h_step_hyp_48720
  · simp [Matrix.det_fin_two_of]

end MatrixLinearNs458
