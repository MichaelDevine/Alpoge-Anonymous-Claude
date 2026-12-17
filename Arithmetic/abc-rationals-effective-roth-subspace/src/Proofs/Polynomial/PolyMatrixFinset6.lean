import Proofs.MvPolynomial.MvpolyPolyPowerSeries16

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs4048
open Polynomial

variable {R : Type} [CommRing R]

private def auxDef_393 {n : ℕ} (a : Fin n → R) (i : ℕ) : R := if h : i < n then a ⟨i, h⟩ else 0

private def polyFinsetProdDef_6 {n : ℕ} (a : Fin n → R) (k : ℕ) : R[X] :=
  ∏ i ∈ Finset.range k, (X - C (auxDef_393 a i))

private theorem aux_eq_lem_1213 {n : ℕ} (a : Fin n → R) (k : ℕ) :
    polyFinsetProdDef_6 a (k + 1) = polyFinsetProdDef_6 a k * (X - C (auxDef_393 a k)) :=
  Finset.prod_range_succ _ _

private theorem poly_lem_37 {n : ℕ} (a : Fin n → R) (k : ℕ) : (polyFinsetProdDef_6 a k).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private theorem poly_eq_lem_7 [Nontrivial R] {n : ℕ} (a : Fin n → R) (k : ℕ) :
    (polyFinsetProdDef_6 a k).natDegree = k := by
  rw [polyFinsetProdDef_6, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

private theorem prod_eq_lem_14 {n : ℕ} (a : Fin n → R) : polyFinsetProdDef_6 a n = ∏ i,
    (X - C (a i)) := by
  rw [polyFinsetProdDef_6, ← Fin.prod_univ_eq_prod_range]
  simp [auxDef_393]

private def matrixCoeffDef {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k => (polyFinsetProdDef_6 a k).coeff i

private def matrixDef_151 {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k => if j = k then a k else if (j : ℕ) = k + 1 then 1 else 0

private theorem aux_lem_30162 [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    IsUnit (matrixCoeffDef a) := by
  have ht := Matrix.matrixOfPolynomials_isUpperTriangular (fun k : Fin n => polyFinsetProdDef_6 a k)
    fun k => (poly_eq_lem_7 a k).le
  rw [Matrix.isUnit_iff_isUnit_det, matrixCoeffDef, Matrix.det_of_isUpperTriangular ht]
  have hd : ∀ k : Fin n, (polyFinsetProdDef_6 a k).coeff k = 1 := fun k => by
    have := (poly_lem_37 a k).coeff_natDegree
    rwa [poly_eq_lem_7] at this
  simp [hd]

private theorem coeff_sum_eq_of_poly_lem_10 {n : ℕ} (g p : R[X]) (i : Fin n) :
    ∑ j, aux_decl_775 n g i j * p.coeff j = (X * p).coeff i - g.coeff i * p.coeff (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [Fin.sum_univ_castSucc]
  simp only [aux_decl_775, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, add_tsub_cancel_right]
  have aux_sym_8036 : ∀ j : Fin m, ¬ (j : ℕ) + 1 = m + 1 := fun j => by have := j.isLt; omega
  simp only [aux_sym_8036, ite_false, ite_true, ite_mul, one_mul, zero_mul]
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Finset.sum_eq_single i]
    · simp [coeff_X_mul]; ring
    · intro j _ hj
      have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
      simp [this]
    · simp

private theorem prod_eq_lem_148 [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    aux_decl_775 n (∏ i, (X - C (a i))) * matrixCoeffDef a = matrixCoeffDef a * matrixDef_151 a := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [matrixCoeffDef, Matrix.of_apply]
  rw [coeff_sum_eq_of_poly_lem_10]
  have hsplit : ∀ j : Fin n, (polyFinsetProdDef_6 a j).coeff i * matrixDef_151 a j k =
      (if j = k then (polyFinsetProdDef_6 a k).coeff i * a k else 0) +
        (if (j : ℕ) = k + 1 then (polyFinsetProdDef_6 a j).coeff i else 0) := fun j => by
    simp only [matrixDef_151, Matrix.of_apply]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hk : auxDef_393 a k = a k := by simp [auxDef_393]
  have hsucc := congrArg (fun p => p.coeff (i : ℕ)) (aux_eq_lem_1213 a k)
  simp only [hk, mul_sub, coeff_sub, coeff_mul_C] at hsucc
  rw [← prod_eq_lem_14, mul_comm (polyFinsetProdDef_6 a k) X] at *
  by_cases hlt : (k : ℕ) + 1 < n
  · rw [Finset.sum_eq_single ⟨k + 1, hlt⟩]
    · have h0 : (polyFinsetProdDef_6 a k).coeff (n - 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [poly_eq_lem_7]; omega)
      simp only [ite_true, h0, mul_zero, sub_zero]
      rw [hsucc]; ring
    · intro j _ hj
      have : ¬ (j : ℕ) = k + 1 := fun h => hj (Fin.ext h)
      simp [this]
    · simp
  · have hn : n = (k : ℕ) + 1 := by have := k.isLt; omega
    have h1 : (polyFinsetProdDef_6 a k).coeff    (n - 1) = 1 := by
      have := (poly_lem_37 a k).coeff_natDegree
      rw [poly_eq_lem_7] at this
      rwa [show n - 1 = (k : ℕ) by omega]
    have hz : ∀ j : Fin n, ¬ (j : ℕ) = k + 1 := fun j => by have := j.isLt; omega
    simp only [hz, ite_false, Finset.sum_const_zero, add_zero, h1, mul_one]
    rw [congrArg (polyFinsetProdDef_6 a) hn, hsucc]; ring

private theorem eq_of_matrix_lem_495 {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hB (show OrderDual.toDual i < OrderDual.toDual j from h), mul_zero]
    · rw [hA (show OrderDual.toDual j < OrderDual.toDual i from h), zero_mul]
  · simp

private theorem aeval_eval_eq_of_poly_lem_7 {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (h : R[X]) : (aeval A h).IsLowerTriangular ∧ ∀ i, aeval A h i i = h.eval (A i i) := by
  induction h using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, Matrix.algebraMap_eq_diagonal]
    exact ⟨Matrix.blockTriangular_diagonal _, fun i => by simp⟩
  | add p q hp hq =>
    rw [map_add]
    exact ⟨hp.1.add hq.1, fun i => by simp [hp.2, hq.2]⟩
  | monomial k c ih =>
    have he : aeval A (C c * X ^ (k + 1)) = aeval A (C c * X ^ k) * A := by
      simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he]
    exact ⟨ih.1.mul hA, fun i => by
      rw [eq_of_matrix_lem_495 ih.1 hA, ih.2]; simp [pow_succ, mul_assoc]⟩

private theorem aeval_eq_of_poly_matrix_lem_3 {n : ℕ} {M P L : Matrix (Fin n) (Fin n) R} (hML : M * P = P * L)
    (h : R[X]) : aeval M h * P = P * aeval L h := by
  induction h using Polynomial.induction_on with
  | C c => simp [Algebra.commutes]
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k c ih =>
    have he : ∀ A : Matrix (Fin n) (Fin n) R, aeval A (C c * X ^ (k + 1)) =
        aeval A (C c * X ^ k) * A := by
      intro A; simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he, he, mul_assoc, hML, ← mul_assoc, ih, mul_assoc]

theorem aux_lem_24694 : polyAevalEvalDef := by
  intro R _ _ _ n a h
  obtain ⟨U, hU⟩ := aux_lem_30162 a
  have hL : (matrixDef_151 a).IsLowerTriangular :=
      fun j k (hjk : OrderDual.toDual k < OrderDual.toDual j) => by
    have h_step_10954 : j < k := hjk
    have h1 : j ≠ k := h_step_10954.ne
    have h2 : ¬ (j : ℕ) = k + 1 := by have : (j : ℕ) < k := h_step_10954; omega
    simp [matrixDef_151, h1, h2]
  have hconj : aeval (aux_decl_775 n (∏ i, (X - C (a i)))) h =
      (U : Matrix (Fin n) (Fin n) R) * aeval (matrixDef_151 a) h * (U : Matrix (Fin n) (Fin n) R)⁻¹ := by
    rw [hU, ← aeval_eq_of_poly_matrix_lem_3 (prod_eq_lem_148 a) h, ← hU, ← Matrix.coe_units_inv,
      mul_assoc, Units.mul_inv, mul_one]
  rw [hconj, Matrix.charpoly_units_conj, ← Matrix.charpoly_transpose]
  have hT : (aeval (matrixDef_151 a) h).transpose.IsUpperTriangular := fun i j (hij : j < i) =>
    (aeval_eval_eq_of_poly_lem_7 hL h).1 (show OrderDual.toDual i < OrderDual.toDual j from hij)
  refine (Matrix.charpoly_of_isUpperTriangular _ hT).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [Matrix.transpose_apply, (aeval_eval_eq_of_poly_lem_7 hL h).2]
  simp [matrixDef_151]

end aux_sym_4781.aux_sym_9190.AuxNs4048
