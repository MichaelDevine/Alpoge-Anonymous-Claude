module
public import Proofs.MvPolynomial.MvpolyMatrixDet161

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs3151.AuxNs963

open MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

theorem eq_of_mvpoly_matrix_lem_13 (G H : Matrix (Fin n) (Fin n) K) (q : MvPolynomial (Fin n) K) :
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

theorem eq_of_mvpoly_lem_69 (q : MvPolynomial (Fin n) K) : subst 1 q = q := by
  unfold subst
  have h : (fun i => ∑ j, C ((1 : Matrix (Fin n) (Fin n) K) i j) * X j) = X := by
    funext i
    simp [Matrix.one_apply]
  rw [h, aeval_X_left_apply]

abbrev matrixDetLinearMapDef_3 (G : Matrix (Fin n) (Fin n) K) (N : ℕ) : K := LinearMap.det (auxDef_2944 G N)

private theorem of_matrix_lem_140 (G H : Matrix (Fin n) (Fin n) K) (N : ℕ) :
    matrixDetLinearMapDef_3 (G * H) N = matrixDetLinearMapDef_3 G N * matrixDetLinearMapDef_3 H N := by
  have h : auxDef_2944 (G * H) N = (auxDef_2944 H N).comp (auxDef_2944 G N) := by
    ext q
    simp [auxDef_2944, eq_of_mvpoly_matrix_lem_13]
  rw [matrixDetLinearMapDef_3, h, LinearMap.det_comp, mul_comm]

theorem matrix_eq_lem_119 (N : ℕ) : matrixDetLinearMapDef_3 (1 : Matrix (Fin n) (Fin n) K) N = 1 := by
  have h : auxDef_2944 (1 : Matrix (Fin n) (Fin n) K) N = LinearMap.id := by
    ext q
    simp [auxDef_2944, eq_of_mvpoly_lem_69]
  rw [matrixDetLinearMapDef_3, h, LinearMap.det_id]

theorem matrix_lem_128 [CharZero K] {i j : Fin n} (hij : i ≠ j) (c : K) :
    Matrix.diagonal (Function.update 1 i 2) * Matrix.transvection i j c *
        Matrix.diagonal (Function.update 1 i 2⁻¹) = Matrix.transvection i j (c + c) := by
  ext a b
  simp only [Matrix.transvection, Matrix.mul_add, Matrix.mul_one, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.add_apply, Matrix.single_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases ha : a = i <;> by_cases hb : b = i <;> subst_vars <;> simp_all [hij.symm] <;>
    split_ifs <;> simp_all [two_mul]

theorem aux_lem_17239 : matrixDetLinearMapDef_7 := by
  intro K _ _ n N i j c hij
  set x := matrixDetLinearMapDef_3 (Matrix.transvection i j c) N with hx
  have hsq : x * x = x := by
    have h1 : matrixDetLinearMapDef_3 (Matrix.transvection i j (c + c)) N = x * x := by
      rw [← Matrix.transvection_mul_transvection_same (h := hij), of_matrix_lem_140]
    have h2 : matrixDetLinearMapDef_3 (Matrix.transvection i j (c + c)) N = x := by
      rw [← matrix_lem_128 hij, of_matrix_lem_140, of_matrix_lem_140, mul_right_comm,
        ← of_matrix_lem_140, Matrix.diagonal_mul_diagonal]
      have hd : (fun a => Function.update (1 : Fin n → K) i 2 a * Function.update (1 : Fin n → K) i 2⁻¹ a) = 1 := by
        funext a
        by_cases ha : a = i
        · subst ha
          simp
        · simp [Function.update_of_ne ha]
      rw [hd, show Matrix.diagonal (1 : Fin n → K) = 1 from Matrix.diagonal_one, matrix_eq_lem_119, one_mul]
    rw [← h1, h2]
  have aux_sym_8036 : x ≠ 0 := by
    intro h0
    have h := of_matrix_lem_140 (Matrix.transvection i j c) (Matrix.transvection i j (-c)) N
    rw [Matrix.transvection_mul_transvection_same (h := hij), add_neg_cancel, Matrix.transvection_zero, matrix_eq_lem_119,
      ← hx, h0, zero_mul] at h
    exact one_ne_zero h
  exact mul_left_cancel₀ aux_sym_8036 (by rw [hsq, mul_one])

end aux_sym_5167.AuxNs3151.AuxNs963
