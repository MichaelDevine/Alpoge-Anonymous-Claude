import Proofs.LinearRecurrence.AbelianHeightsNs338SymbolsPolyMatrixCoeff

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
open Polynomial

variable {R : Type} [CommRing R]

private def IsLinearRecurrenceLtPred {n : ℕ} (a : Fin n → R) (i : ℕ) : R := if h : i < n then a ⟨i, h⟩ else 0

private def prodDef_74 {n : ℕ} (a : Fin n → R) (k : ℕ) : R[X] :=
  ∏ i ∈ Finset.range k, (X - C (IsLinearRecurrenceLtPred a i))

private theorem linear_recurrence_eq_lem_66 {n : ℕ} (a : Fin n → R) (k : ℕ) :
    prodDef_74 a (k + 1) = prodDef_74 a k * (X - C (IsLinearRecurrenceLtPred a k)) :=
  Finset.prod_range_succ _ _

private theorem nat_deg_eq_lem_48 {n : ℕ} (a : Fin n → R) (k : ℕ) : (prodDef_74 a k).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private theorem nat_deg_eq_lem_4 [Nontrivial R] {n : ℕ} (a : Fin n → R) (k : ℕ) :
    (prodDef_74 a k).natDegree = k := by
  rw [prodDef_74, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

private theorem matrix_prod_eq_lem_4 {n : ℕ} (a : Fin n → R) : prodDef_74 a n = ∏ i,
    (X - C (a i)) := by
  rw [prodDef_74, ← Fin.prod_univ_eq_prod_range]
  simp [IsLinearRecurrenceLtPred]

private def matrixCoeffDef_2 {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k => (prodDef_74 a k).coeff i

private def matrixDef_404 {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k => if j = k then a k else if (j : ℕ) = k + 1 then 1 else 0

private theorem linear_recurrence_eq_lem_914 [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    IsUnit (matrixCoeffDef_2 a) := by
  have ht := Matrix.matrixOfPolynomials_isUpperTriangular (fun k : Fin n => prodDef_74 a k)
    fun k => (nat_deg_eq_lem_4 a k).le
  rw [Matrix.isUnit_iff_isUnit_det, matrixCoeffDef_2, Matrix.det_of_isUpperTriangular ht]
  have hd : ∀ k : Fin n, (prodDef_74 a k).coeff k = 1 := fun k => by
    have := (nat_deg_eq_lem_48 a k).coeff_natDegree
    rwa [nat_deg_eq_lem_4] at this
  simp [hd]

private theorem coeff_sum_eq_lem_14 {n : ℕ} (g p : R[X]) (i : Fin n) :
    ∑ j, polyMatrixCoeffDef_2 n g i j * p.coeff j = (X * p).coeff i - g.coeff i * p.coeff (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [Fin.sum_univ_castSucc]
  simp only [polyMatrixCoeffDef_2, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, add_tsub_cancel_right]
  have coeff_ne_zero_of_val_lem : ∀ j : Fin m, ¬ (j : ℕ) + 1 = m + 1 := fun j => by have := j.isLt; omega
  simp only [coeff_ne_zero_of_val_lem, ite_false, ite_true, ite_mul, one_mul, zero_mul]
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Finset.sum_eq_single i]
    · simp [coeff_X_mul]; ring
    · intro j _ hj
      have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
      simp [this]
    · simp

private theorem prod_eq_lem_508 [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    polyMatrixCoeffDef_2 n (∏ i, (X - C (a i))) * matrixCoeffDef_2 a = matrixCoeffDef_2 a * matrixDef_404 a := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [matrixCoeffDef_2, Matrix.of_apply]
  rw [coeff_sum_eq_lem_14]
  have hsplit : ∀ j : Fin n, (prodDef_74 a j).coeff i * matrixDef_404 a j k =
      (if j = k then (prodDef_74 a k).coeff i * a k else 0) +
        (if (j : ℕ) = k + 1 then (prodDef_74 a j).coeff i else 0) := fun j => by
    simp only [matrixDef_404, Matrix.of_apply]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hk : IsLinearRecurrenceLtPred a k = a k := by simp [IsLinearRecurrenceLtPred]
  have hsucc := congrArg (fun p => p.coeff (i : ℕ)) (linear_recurrence_eq_lem_66 a k)
  simp only [hk, mul_sub, coeff_sub, coeff_mul_C] at hsucc
  rw [← matrix_prod_eq_lem_4, mul_comm (prodDef_74 a k) X] at *
  by_cases hlt : (k : ℕ) + 1 < n
  · rw [Finset.sum_eq_single ⟨k + 1, hlt⟩]
    · have h0 : (prodDef_74 a k).coeff (n - 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [nat_deg_eq_lem_4]; omega)
      simp only [ite_true, h0, mul_zero, sub_zero]
      rw [hsucc]; ring
    · intro j _ hj
      have : ¬ (j : ℕ) = k + 1 := fun h => hj (Fin.ext h)
      simp [this]
    · simp
  · have hn : n = (k : ℕ) + 1 := by have := k.isLt; omega
    have h1 : (prodDef_74 a k).coeff    (n - 1) = 1 := by
      have := (nat_deg_eq_lem_48 a k).coeff_natDegree
      rw [nat_deg_eq_lem_4] at this
      rwa [show n - 1 = (k : ℕ) by omega]
    have hz : ∀ j : Fin n, ¬ (j : ℕ) = k + 1 := fun j => by have := j.isLt; omega
    simp only [hz, ite_false, Finset.sum_const_zero, add_zero, h1, mul_one]
    rw [congrArg (prodDef_74 a) hn, hsucc]; ring

private theorem linear_recurrence_eq_of_matrix_lem_14 {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hB (show OrderDual.toDual i < OrderDual.toDual j from h), mul_zero]
    · rw [hA (show OrderDual.toDual j < OrderDual.toDual i from h), zero_mul]
  · simp

private theorem linear_recurrence_eq_of_matrix_lem_6 {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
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
      rw [linear_recurrence_eq_of_matrix_lem_14 ih.1 hA, ih.2]; simp [pow_succ, mul_assoc]⟩

private theorem linear_recurrence_eq_of_matrix_lem_12 {n : ℕ} {M P L : Matrix (Fin n) (Fin n) R} (hML : M * P = P * L)
    (h : R[X]) : aeval M h * P = P * aeval L h := by
  induction h using Polynomial.induction_on with
  | C c => simp [Algebra.commutes]
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k c ih =>
    have he : ∀ A : Matrix (Fin n) (Fin n) R, aeval A (C c * X ^ (k + 1)) =
        aeval A (C c * X ^ k) * A := by
      intro A; simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he, he, mul_assoc, hML, ← mul_assoc, ih, mul_assoc]

theorem linear_recurrence_eq_lem_752 : ProdStruct6 := by
  intro R _ _ _ n a h
  obtain ⟨U, hU⟩ := linear_recurrence_eq_lem_914 a
  have hL : (matrixDef_404 a).IsLowerTriangular :=
      fun j k (hjk : OrderDual.toDual k < OrderDual.toDual j) => by
    have h_lt_hyp_428 : j < k := hjk
    have h1 : j ≠ k := h_lt_hyp_428.ne
    have h2 : ¬ (j : ℕ) = k + 1 := by have : (j : ℕ) < k := h_lt_hyp_428; omega
    simp [matrixDef_404, h1, h2]
  have hconj : aeval (polyMatrixCoeffDef_2 n (∏ i, (X - C (a i)))) h =
      (U : Matrix (Fin n) (Fin n) R) * aeval (matrixDef_404 a) h * (U : Matrix (Fin n) (Fin n) R)⁻¹ := by
    rw [hU, ← linear_recurrence_eq_of_matrix_lem_12 (prod_eq_lem_508 a) h, ← hU, ← Matrix.coe_units_inv,
      mul_assoc, Units.mul_inv, mul_one]
  rw [hconj, Matrix.charpoly_units_conj, ← Matrix.charpoly_transpose]
  have hT : (aeval (matrixDef_404 a) h).transpose.IsUpperTriangular := fun i j (hij : j < i) =>
    (linear_recurrence_eq_of_matrix_lem_6 hL h).1 (show OrderDual.toDual i < OrderDual.toDual j from hij)
  refine (Matrix.charpoly_of_isUpperTriangular _ hT).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [Matrix.transpose_apply, (linear_recurrence_eq_of_matrix_lem_6 hL h).2]
  simp [matrixDef_404]

end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
