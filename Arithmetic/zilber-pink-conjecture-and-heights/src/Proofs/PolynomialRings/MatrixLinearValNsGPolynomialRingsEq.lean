import Mathlib
import Proofs.PolynomialRings.MPolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs1122MatrixLinearEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.M.MatrixLinearValNs

open MvPolynomial AbelianHeightsNs446 AbelianHeightsNs446.M AbelianHeightsNs446.M.MatrixLinearNs1122

open MvPolynomial AbelianHeightsNs446 AbelianHeightsNs446.M AbelianHeightsNs446.M.MatrixLinearNs1122

theorem polynomial_rings_eq_zero_lem_22 (p r c : Fin 3) : V ℚ p (matrixDef_280 ℚ r c) = 0 := by
  have hl : ∀ q : Fin 3, V ℚ q (X 0) = 0 := by
    intro q; fin_cases q <;> simp [V, matrix_linear_eq_lem_7378, deriv_lt_lem_14, deriv_lt_lem_8]
  have ha : ∀ q : Fin 3, V ℚ q (X 1) = 0 := by
    intro q; fin_cases q <;> simp [V, matrix_linear_eq_lem_7378, deriv_lt_lem_14, deriv_lt_lem_8]
  have h2 : V ℚ p (2 : LinearRecurrenceStruct16 ℚ) = 0 := deriv_eq_lem_18 ℚ _
  fin_cases r <;> fin_cases c <;>
    simp [matrixDef_280, matrixDef_336, abelianHeightsDef_244, abelianHeightsDef_204, abelianHeightsDef_498, Derivation.leibniz, hl, ha, h2]

theorem matrix_abs_eq_zero_lem_2 (j : ℕ) : ∀ (p m c : Fin 3), V ℚ p (matrixMatrixAbsDef_2 j m c) = 0 := by
  induction j with
  | zero =>
    intro p m c
    by_cases matrix_eq_lem_588 : m = c
    · subst matrix_eq_lem_588; simp [matrixMatrixAbsDef_2]
    · simp [matrixMatrixAbsDef_2, matrix_eq_lem_588]
  | succ j ih =>
    intro p m c
    simp only [matrixMatrixAbsDef_2, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, map_add, map_sum,
      Derivation.leibniz, matrix_linear_prop_of_sum_lem_66, ih, polynomial_rings_eq_zero_lem_22, smul_zero, add_zero, Finset.sum_const_zero,
      map_zero, mul_zero]


theorem polynomial_rings_eq_lem_4496 (b : LinearRecurrenceStruct16 ℚ) (j : ℕ) :
    ((j.factorial : ℚ)⁻¹) • (D ℚ)^[j + 1] b =
      ((j : LinearRecurrenceStruct16 ℚ) + 1) * (((j + 1).factorial : ℚ)⁻¹ • (D ℚ)^[j + 1] b) := by
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
  congr 1
  rw [show ((j : LinearRecurrenceStruct16 ℚ) + 1) = algebraMap ℚ (LinearRecurrenceStruct16 ℚ) ((j + 1 : ℕ) : ℚ) by simp, ← map_mul]
  congr 1
  rw [Nat.factorial_succ]
  have h1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : ((j.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

open MvPolynomial AbelianHeightsNs446 AbelianHeightsNs446.M

section G
variable {ackermannBound K : Type} [Field ackermannBound] [Field K] [Algebra ackermannBound K]

theorem polynomial_rings_eq_of_matrix_lem_96 (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (A B : Matrix (Fin 3) (Fin 3) K) :
    (A * B).map mvpoly_poly_det_exists_lem_2 = A.map mvpoly_poly_det_exists_lem_2 * B + A * B.map mvpoly_poly_det_exists_lem_2 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem polynomial_rings_eq_of_matrix_lem_28 (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l : K) (n : Fin 3 → K) (CoreArithmeticNs3798 : Matrix (Fin 3) (Fin 3) K)
    (h2 : ∀ i, (matrixDef_324 mvpoly_poly_det_exists_lem_2 l n * CoreArithmeticNs3798) i 2 = matrixDef_160 mvpoly_poly_det_exists_lem_2 l (matrixDef_160 mvpoly_poly_det_exists_lem_2 l (matrixDef_160 mvpoly_poly_det_exists_lem_2 l n)) i)
    (h0 : ∀ r, CoreArithmeticNs3798 r 0 = ![0, 1, 0] r) (h1 : ∀ r, CoreArithmeticNs3798 r 1 = ![0, 0, 1] r) :
    (matrixDef_324 mvpoly_poly_det_exists_lem_2 l n).map mvpoly_poly_det_exists_lem_2 - mvpoly_poly_det_exists_lem_2 l • (matrixDef_876 l * matrixDef_324 mvpoly_poly_det_exists_lem_2 l n) = matrixDef_324 mvpoly_poly_det_exists_lem_2 l n * CoreArithmeticNs3798 := by
  ext i j
  fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_three, h0, matrixDef_324, matrixDef_160, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, h1, matrixDef_324, matrixDef_160, Matrix.mulVec, dotProduct]
  · show _ = (matrixDef_324 mvpoly_poly_det_exists_lem_2 l n * CoreArithmeticNs3798) i 2
    rw [h2 i]
    simp [Matrix.mul_apply, Fin.sum_univ_three, matrixDef_324, matrixDef_160, Matrix.mulVec, dotProduct]

end G


end AbelianHeightsNs446.M.MatrixLinearValNs

namespace AbelianHeightsNs446.M

open MvPolynomial AbelianHeightsNs446.M.MatrixLinearValNs

theorem polynomial_rings_eq_lem_2896 : IsPolynomialRingsEqZeroPred16 := by
  intro k j
  ext m c
  simp [AbelianHeightsNs446.M.MatrixLinearValNs.matrix_abs_eq_zero_lem_2]

theorem deriv_coeff_eq_lem_24 : IsDerivEqPred6 := by
  intro b
  refine ⟨PowerSeries.ext fun j => ?_, PowerSeries.ext fun j => ?_⟩
  · simp only [coeffDef_10, matrixAbsDef_14, PowerSeries.coeff_mk, PowerSeries.coeff_derivative, Derivation.map_smul,
      ← Function.iterate_succ_apply' (D ℚ)]
    rw [polynomial_rings_eq_lem_4496 b j, mul_comm]
  · simp only [matrixAbsDef_14, PowerSeries.coeff_mk, PowerSeries.coeff_derivative,
      ← Function.iterate_succ_apply (D ℚ)]
    rw [polynomial_rings_eq_lem_4496 b j, mul_comm]

theorem polynomial_rings_eq_lem_3782 : IsDetNeZeroPred6 := by
  intro ackermannBound K _ _ _ mvpoly_poly_det_exists_lem_2 l l' n n' diff_det_eq_of_matrix_lem_6 hyp
  set MatrixLinearNs1586 := matrixDef_324 mvpoly_poly_det_exists_lem_2 l n with h_eq_hyp_1912
  set h_eq_hyp_6148 := matrixDef_324 mvpoly_poly_det_exists_lem_2 l' n' with h_step_hyp_18102
  set v := matrixDef_160 mvpoly_poly_det_exists_lem_2 l (matrixDef_160 mvpoly_poly_det_exists_lem_2 l (matrixDef_160 mvpoly_poly_det_exists_lem_2 l n))
  have hU : IsUnit MatrixLinearNs1586.det := isUnit_iff_ne_zero.mpr diff_det_eq_of_matrix_lem_6
  let CoreArithmeticNs3798 : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r j => (![![0, 1, 0] r, ![0, 0, 1] r, (MatrixLinearNs1586⁻¹.mulVec v) r] : Fin 3 → K) j
  have hS0 : ∀ r, CoreArithmeticNs3798 r 0 = ![0, 1, 0] r := fun r => rfl
  have hS1 : ∀ r, CoreArithmeticNs3798 r 1 = ![0, 0, 1] r := fun r => rfl
  have hcol : ∀ (A : Matrix (Fin 3) (Fin 3) K) i, (A * CoreArithmeticNs3798) i 2 = (A.mulVec (MatrixLinearNs1586⁻¹.mulVec v)) i := by
    intro A i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, CoreArithmeticNs3798]
  have hT : MatrixLinearNs1586.map mvpoly_poly_det_exists_lem_2 - mvpoly_poly_det_exists_lem_2 l • (matrixDef_876 l * MatrixLinearNs1586) = MatrixLinearNs1586 * CoreArithmeticNs3798 := by
    apply polynomial_rings_eq_of_matrix_lem_28 mvpoly_poly_det_exists_lem_2 l n CoreArithmeticNs3798 _ hS0 hS1
    intro i
    rw [hcol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have hT' : h_eq_hyp_6148.map mvpoly_poly_det_exists_lem_2 - mvpoly_poly_det_exists_lem_2 l' • (matrixDef_876 l' * h_eq_hyp_6148) = h_eq_hyp_6148 * CoreArithmeticNs3798 := by
    apply polynomial_rings_eq_of_matrix_lem_28 mvpoly_poly_det_exists_lem_2 l' n' CoreArithmeticNs3798 _ hS0 hS1
    intro i
    rw [hcol, Matrix.inv_def, Matrix.smul_mulVec, Matrix.mulVec_smul, ← hyp, smul_smul,
      Ring.inverse_mul_cancel _ hU, one_smul]
  set Ps := h_eq_hyp_6148 * MatrixLinearNs1586⁻¹
  have hPN : Ps * MatrixLinearNs1586 = h_eq_hyp_6148 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.mul_one]
  have key : Ps.map mvpoly_poly_det_exists_lem_2 * MatrixLinearNs1586 = (mvpoly_poly_det_exists_lem_2 l' • (matrixDef_876 l' * Ps) - mvpoly_poly_det_exists_lem_2 l • (Ps * matrixDef_876 l)) * MatrixLinearNs1586 := by
    have e1 := polynomial_rings_eq_of_matrix_lem_96 mvpoly_poly_det_exists_lem_2 Ps MatrixLinearNs1586
    rw [hPN] at e1
    have e2 : h_eq_hyp_6148.map mvpoly_poly_det_exists_lem_2 = mvpoly_poly_det_exists_lem_2 l' • (matrixDef_876 l' * h_eq_hyp_6148) + h_eq_hyp_6148 * CoreArithmeticNs3798 := by rw [← hT']; abel
    have matrix_linear_eq_lem_9940 : MatrixLinearNs1586.map mvpoly_poly_det_exists_lem_2 = mvpoly_poly_det_exists_lem_2 l • (matrixDef_876 l * MatrixLinearNs1586) + MatrixLinearNs1586 * CoreArithmeticNs3798 := by rw [← hT]; abel
    rw [matrix_linear_eq_lem_9940, e2, Matrix.mul_add, ← Matrix.mul_assoc Ps MatrixLinearNs1586 CoreArithmeticNs3798, hPN, Matrix.mul_smul] at e1
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (matrixDef_876 l') Ps MatrixLinearNs1586, hPN,
      Matrix.mul_assoc Ps (matrixDef_876 l) MatrixLinearNs1586]
    rw [← sub_eq_zero] at e1 ⊢
    rw [← neg_eq_zero, ← e1]
    abel
  have := congrArg (· * MatrixLinearNs1586⁻¹) key
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU] using this

end AbelianHeightsNs446.M
