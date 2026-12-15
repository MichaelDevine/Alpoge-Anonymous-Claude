module
public import Proofs.MatrixLinear.MatrixLinearNs326MvpolyPolySubmodule

@[expose] public section

noncomputable section

namespace Arithmetic2.AmpleCotangent.MatrixLinearNs326

open MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

theorem matrix_linear_eq_of_mvpoly_poly_lem_284 (G H : Matrix (Fin n) (Fin n) K) (q : MvPolynomial (Fin n) K) :
    subst (G * H) q = subst H (subst G q) := by
  unfold subst
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [aeval_X, AlgHom.comp_apply, map_sum, map_mul, aeval_C, algebraMap_eq, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc]

theorem matrix_sum_eq_of_mvpoly_poly_lem_4 (q : MvPolynomial (Fin n) K) : subst 1 q = q := by
  unfold subst
  have h : (fun i => ∑ j, C ((1 : Matrix (Fin n) (Fin n) K) i j) * X j) = X := by
    funext i
    simp [Matrix.one_apply]
  rw [h, aeval_X_left_apply]

abbrev matrixDetMatrixDef_4 (G : Matrix (Fin n) (Fin n) K) (N : ℕ) : K := LinearMap.det (mvpolyPolyDef_306 G N)

private theorem finrank_submodule_det_eq_lem (G H : Matrix (Fin n) (Fin n) K) (N : ℕ) :
    matrixDetMatrixDef_4 (G * H) N = matrixDetMatrixDef_4 G N * matrixDetMatrixDef_4 H N := by
  have h : mvpolyPolyDef_306 (G * H) N = (mvpolyPolyDef_306 H N).comp (mvpolyPolyDef_306 G N) := by
    ext q
    simp [mvpolyPolyDef_306, matrix_linear_eq_of_mvpoly_poly_lem_284]
  rw [matrixDetMatrixDef_4, h, LinearMap.det_comp, mul_comm]

theorem matrix_eq_lem_1042 (N : ℕ) : matrixDetMatrixDef_4 (1 : Matrix (Fin n) (Fin n) K) N = 1 := by
  have h : mvpolyPolyDef_306 (1 : Matrix (Fin n) (Fin n) K) N = LinearMap.id := by
    ext q
    simp [mvpolyPolyDef_306, matrix_sum_eq_of_mvpoly_poly_lem_4]
  rw [matrixDetMatrixDef_4, h, LinearMap.det_id]

theorem matrix_eq_lem_2678 [CharZero K] {i j : Fin n} (hij : i ≠ j) (c : K) :
    Matrix.diagonal (Function.update 1 i 2) * Matrix.transvection i j c *
        Matrix.diagonal (Function.update 1 i 2⁻¹) = Matrix.transvection i j (c + c) := by
  ext a b
  simp only [Matrix.transvection, Matrix.mul_add, Matrix.mul_one, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.add_apply, Matrix.single_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases ha : a = i <;> by_cases hb : b = i <;> subst_vars <;> simp_all [hij.symm] <;>
    split_ifs <;> simp_all [two_mul]

theorem matrix_linear_eq_lem_7346 : MatrixDetStruct40 := by
  intro K _ _ n N i j c hij
  set x := matrixDetMatrixDef_4 (Matrix.transvection i j c) N with hx
  have hsq : x * x = x := by
    have h1 : matrixDetMatrixDef_4 (Matrix.transvection i j (c + c)) N = x * x := by
      rw [← Matrix.transvection_mul_transvection_same (h := hij), finrank_submodule_det_eq_lem]
    have h2 : matrixDetMatrixDef_4 (Matrix.transvection i j (c + c)) N = x := by
      rw [← matrix_eq_lem_2678 hij, finrank_submodule_det_eq_lem, finrank_submodule_det_eq_lem, mul_right_comm,
        ← finrank_submodule_det_eq_lem, Matrix.diagonal_mul_diagonal]
      have hd : (fun a => Function.update (1 : Fin n → K) i 2 a * Function.update (1 : Fin n → K) i 2⁻¹ a) = 1 := by
        funext a
        by_cases ha : a = i
        · subst ha
          simp
        · simp [Function.update_of_ne ha]
      rw [hd, show Matrix.diagonal (1 : Fin n → K) = 1 from Matrix.diagonal_one, matrix_eq_lem_1042, one_mul]
    rw [← h1, h2]
  have coeff_ne_zero_of_val_lem : x ≠ 0 := by
    intro h0
    have h := finrank_submodule_det_eq_lem (Matrix.transvection i j c) (Matrix.transvection i j (-c)) N
    rw [Matrix.transvection_mul_transvection_same (h := hij), add_neg_cancel, Matrix.transvection_zero, matrix_eq_lem_1042,
      ← hx, h0, zero_mul] at h
    exact one_ne_zero h
  exact mul_left_cancel₀ coeff_ne_zero_of_val_lem (by rw [hsq, mul_one])

end Arithmetic2.AmpleCotangent.MatrixLinearNs326
