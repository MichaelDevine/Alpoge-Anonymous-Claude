module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs1810CombinatoricsGraphEq
public import Proofs.MatrixLinear.ConvexMeasureNs2026ConvexMeasure1094
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEq2208

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

namespace CoreArithmeticNs3950

variable {A : MatrixLinearNs110} {k : ℕ} (node : Fin k → ℤ)

namespace PolynomialRingsNs4

def core_arithmetic_prop_of_matrix_lem (b : ℕ) (v : Fin k) : Matrix (Fin (2 * b)) (Fin (2 * b)) ℤ :=
  matrixCoeffDef_6 (Polynomial.taylor (node v) (polyMatrixProdDef node v ^ (2 * b))) (2 * b) (2 * b)

theorem poly_eq_of_matrix_lem_4 (b : ℕ) : IsPolynomialRingsExistsPred124 node b * PolynomialRingsNs1260 node b = Matrix.blockDiagonal (core_arithmetic_prop_of_matrix_lem node b) := by
  rw [poly_eq_of_matrix_lem_6]
  ext ⟨m, v⟩ ⟨m', v'⟩
  simp [Matrix.blockDiagonal_apply, core_arithmetic_prop_of_matrix_lem]

theorem poly_coeff_eq_zero_lem (b : ℕ) (v : Fin k) (i j : Fin (2 * b)) (h : i < j) : core_arithmetic_prop_of_matrix_lem node b v i j = 0 := by
  simp only [core_arithmetic_prop_of_matrix_lem, matrixCoeffDef_6]
  rw [Polynomial.coeff_mul_X_pow', if_neg (not_le.mpr (show (i : ℕ) < j from h))]

theorem matrix_linear_eq_lem_11886 (b : ℕ) (v : Fin k) (i : Fin (2 * b)) :
    core_arithmetic_prop_of_matrix_lem node b v i i = (polyMatrixProdDef node v).eval (node v) ^ (2 * b) := by
  simp only [core_arithmetic_prop_of_matrix_lem, matrixCoeffDef_6]
  rw [Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, Polynomial.taylor_coeff_zero,
    Polynomial.eval_pow]

theorem det_inj_ne_zero_lem (hinj : Function.Injective node) (v : Fin k) : (polyMatrixProdDef node v).eval (node v) ≠ 0 := by
  simp only [polyMatrixProdDef, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_
  exact (Finset.mem_erase.mp hw).1 (hinj h).symm

theorem matrix_linear_ne_zero_of_inj_lem_4 (hinj : Function.Injective node) (b : ℕ) (v : Fin k) (i : Fin (2 * b)) :
    matrixMatrixDef_262 ℚ (core_arithmetic_prop_of_matrix_lem node b v) i i ≠ 0 := by
  simp only [matrixMatrixDef_262, Matrix.map_apply, matrix_linear_eq_lem_11886]
  exact_mod_cast pow_ne_zero _ (det_inj_ne_zero_lem node hinj v)

theorem matrix_linear_eq_zero_lem_540 (b : ℕ) (v : Fin k) (i j : Fin (2 * b)) (h : i < j) :
    matrixMatrixDef_262 ℚ (core_arithmetic_prop_of_matrix_lem node b v) i j = 0 := by
  simp [matrixMatrixDef_262, Matrix.map_apply, poly_coeff_eq_zero_lem node b v i j h]

theorem matrix_eq_lem_1706 (b : ℕ) :
    matrixMatrixDef_262 ℚ (IsPolynomialRingsExistsPred124 node b) * matrixMatrixDef_262 ℚ (PolynomialRingsNs1260 node b) = Matrix.blockDiagonal fun v => matrixMatrixDef_262 ℚ (core_arithmetic_prop_of_matrix_lem node b v) := by
  have h : matrixMatrixDef_262 ℚ (IsPolynomialRingsExistsPred124 node b * PolynomialRingsNs1260 node b) = matrixMatrixDef_262 ℚ (IsPolynomialRingsExistsPred124 node b) * matrixMatrixDef_262 ℚ (PolynomialRingsNs1260 node b) :=
    Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [← h, poly_eq_of_matrix_lem_4]
  exact Matrix.blockDiagonal_map _ _ Int.cast_zero

theorem det_prop_of_matrix_zmod_lem (hinj : Function.Injective node) (b : ℕ) :
    IsUnit (matrixMatrixDef_262 ℚ (IsPolynomialRingsExistsPred124 node b) * matrixMatrixDef_262 ℚ (PolynomialRingsNs1260 node b)).det := by
  rw [matrix_eq_lem_1706, Matrix.det_blockDiagonal, isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  rw [Matrix.det_of_isLowerTriangular _ fun i j h => matrix_linear_eq_zero_lem_540 node b v i j (OrderDual.toDual_lt_toDual.mp h)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => matrix_linear_ne_zero_of_inj_lem_4 node hinj b v i

theorem matrix_linear_eq_of_inj_mono_lem (hinj : Function.Injective node) (b : ℕ) {U : Fin k → Fin (2 * b) → A.M.Sub Unit}
    (hU : ∀ v, Monotone (U v)) :
    (coreArithmeticDef_1480 U).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (IsPolynomialRingsExistsPred124 node b) * matrixMatrixDef_262 ℚ (PolynomialRingsNs1260 node b)) = coreArithmeticDef_1480 U := by
  rw [matrix_eq_lem_1706]
  unfold coreArithmeticDef_1480
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_2900]
  congr 1
  funext v
  exact matrix_linear_eq_of_mono_lem_6 (hU v) (matrix_linear_eq_zero_lem_540 node b v) (matrix_linear_ne_zero_of_inj_lem_4 node hinj b v)

end PolynomialRingsNs4

theorem matrix_linear_eq_of_inj_mono_lem_2 (hinj : Function.Injective node) (b : ℕ) {U : Fin k → Fin (2 * b) → A.M.Sub Unit}
    (hU : ∀ v, Monotone (U v)) :
    ((coreArithmeticDef_1480 U).map (matrixMatrixDef_262 ℚ (PolynomialRingsNs1260 node b)) : A.M.Sub (Fin (2 * b) × Fin k)) = pull node b (coreArithmeticDef_1480 U) ∧
      ((pull node b (coreArithmeticDef_1480 U)).map (matrixMatrixDef_262 ℚ (IsPolynomialRingsExistsPred124 node b)) : A.M.Sub (Fin (2 * b) × Fin k)) = coreArithmeticDef_1480 U := by
  have hD := PolynomialRingsNs4.det_prop_of_matrix_zmod_lem node hinj b
  rw [Matrix.det_mul] at hD
  have hT : IsUnit (matrixMatrixDef_262 ℚ (IsPolynomialRingsExistsPred124 node b)).det := isUnit_of_mul_isUnit_left hD
  have hP : IsUnit (matrixMatrixDef_262 ℚ (PolynomialRingsNs1260 node b)).det := isUnit_of_mul_isUnit_right hD
  have hV := PolynomialRingsNs4.matrix_linear_eq_of_inj_mono_lem (A := A) node hinj b hU
  unfold pull
  constructor
  · rw [CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (Matrix.mul_nonsing_inv _ hP) (Matrix.nonsing_inv_mul _ hP)]
    have h_step_hyp_45116 : matrixMatrixDef_262 ℚ (IsPolynomialRingsExistsPred124 node b) =
        (matrixMatrixDef_262 ℚ (IsPolynomialRingsExistsPred124 node b) * matrixMatrixDef_262 ℚ (PolynomialRingsNs1260 node b)) * (matrixMatrixDef_262 ℚ (PolynomialRingsNs1260 node b))⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
    rw [h_step_hyp_45116, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, hV]
  · rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (Matrix.mul_nonsing_inv _ hT) (Matrix.nonsing_inv_mul _ hT),
      CoreArithmeticNs170.Sub.matrix_mem_lem, top_inf_eq]

end CoreArithmeticNs3950

end ArtinDedekindLSeries.CoreArithmeticNs1810
