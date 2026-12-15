module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearNs62
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1042

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace MatrixLinearNs110
namespace MatrixLinearNs1942
variable {A : MatrixLinearNs110} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

abbrev matrixMatrixDef_22 (n : ℕ) (t : Matrix κ ι ℤ) : Matrix (κ × Fin n) (ι × Fin n) ℤ := Matrix.blockDiagonal fun _ => t

omit [Fintype κ] in
theorem combinatorics_graph_eq_of_matrix_lem_114 (n : ℕ) (t : Matrix κ ι ℤ) (x : ι × Fin n → A.M.W) (k : κ) (j : Fin n) :
    arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixMatrixDef_22 n t)) x (k, j) = arithmeticAction A.M.W (matrixMatrixDef_262 ℚ t) (fun i => x (i, j)) k := by
  simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, apply_ite (Int.cast (R := ℚ))]

theorem matrix_inj_eq_lem_50 (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : IsAbsExistsPred156 (matrixMatrixDef_22 n t) (card_eq_lem_300 n S) = card_eq_lem_300 n (IsAbsExistsPred156 t S) :=
  submodule_matrix_sum_eq_lem fun x => by
    simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_6]
    constructor
    · rintro ⟨y, hy, rfl⟩ j
      exact ⟨_, hy j, funext fun k => (combinatorics_graph_eq_of_matrix_lem_114 n t y k j).symm⟩
    · intro h
      choose y hy hx using h
      refine ⟨fun p => y p.2 p.1, hy, funext fun ⟨k, j⟩ => ?_⟩
      rw [combinatorics_graph_eq_of_matrix_lem_114]
      exact congrFun (hx j) k

omit [Fintype κ] in
theorem inj_prop_of_matrix_lem_34 (n : ℕ) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    Function.Injective (matrixMatrixDef_22 n t).mulVec := by
  intro x y h
  ext ⟨i, j⟩
  refine congrFun (ht (a₁ := fun i => x (i, j)) (a₂ := fun i => y (i, j)) (funext fun k => ?_)) i
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply] using congrFun h (k, j)

omit [Fintype ι] [Fintype κ] in
theorem log_abs_le_of_matrix_lem_4 (n : ℕ) {t : Matrix κ ι ℤ} {r : ℝ} (ht : ∀ k i, t k i ≠ 0 → Real.log |(t k i : ℝ)| ≤ r) (p q)
    (h : matrixMatrixDef_22 n t p q ≠ 0) : Real.log |(matrixMatrixDef_22 n t p q : ℝ)| ≤ r := by
  simp only [Matrix.blockDiagonal_apply] at h ⊢
  split_ifs at h ⊢
  · exact ht _ _ h
  · exact absurd rfl h

theorem card_ne_zero_of_matrix_lem_2 (n : ℕ) (t : Matrix κ ι ℤ) : matrixLogPrimeDef (matrixMatrixDef_22 n t) = n * matrixLogPrimeDef t := by
  classical
  have h (k : κ) (j : Fin n) : (Finset.univ.filter fun p => matrixMatrixDef_22 n t (k, j) p ≠ 0).card =
      (Finset.univ.filter fun i => t k i ≠ 0).card := by
    symm
    refine Finset.card_bij (fun i _ => (i, j)) ?_ ?_ ?_
    · simp [Matrix.blockDiagonal_apply]
    · simp
    · rintro ⟨i, j'⟩
      simp +contextual [Matrix.blockDiagonal_apply]
  unfold matrixLogPrimeDef
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun j _ => by rw [Finset.filter_congr_decidable, h k j]]
  simp

theorem combinatorics_graph_eq_of_matrix_lem_68 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') {t : Matrix κ ι ℤ}
    {t' : Matrix κ' ι' ℤ} (h : ∀ k i, t' (f k) (e i) = t k i) (S : A.M.Sub ι) :
    A.logPrimeSumDef_10 t' (combinatoricsGraphDef_24 e S) = A.logPrimeSumDef_10 t S := by
  have : t' = t.submatrix f.symm e.symm := by
    ext k i
    simp [← h]
  simp only [this, logPrimeSumDef_10, witt_subspace_eq_of_matrix_lem_4]

theorem matrix_eq_lem_1292 (t : Matrix κ ι ℤ) (t' : Matrix ν μ ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    A.logPrimeSumDef_10 (Matrix.fromBlocks t 0 0 t') (matrix_linear_prop_lem_1388 S S') = A.logPrimeSumDef_10 t S + A.logPrimeSumDef_10 t' S' := by
  simp only [logPrimeSumDef_10, matrix_eq_lem_1186, mul_add, ENNReal.tsum_add]

theorem combinatorics_graph_eq_of_matrix_lem_62 (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.logPrimeSumDef_10 (matrixMatrixDef_22 n t) (card_eq_lem_300 n S) = n * A.logPrimeSumDef_10 t S := by
  induction n with
  | zero =>
    have h (ℓ : Nat.Primes) : A.matrixMatrixPrimeDef ℓ (matrixMatrixDef_22 0 t) (card_eq_lem_300 0 S) = 0 :=
      witt_subspace_eq_zero_of_matrix_lem_4 ℓ (s := 0) (Subsingleton.elim _ _) _
    simp [logPrimeSumDef_10, h]
  | succ n ih =>
    have h := combinatorics_graph_eq_of_matrix_lem_68 (matrixLinearDef_662 ι n) (matrixLinearDef_662 κ n) (t := Matrix.fromBlocks t 0 0 (matrixMatrixDef_22 n t))
      (t' := matrixMatrixDef_22 (n + 1) t) ?_ (matrix_linear_prop_lem_1388 S (card_eq_lem_300 n S))
    · rw [matrix_linear_eq_lem_13848 fun _ => S, matrix_eq_lem_1292, ih] at h
      rw [h]
      push_cast
      ring
    · rintro (k | ⟨k, j⟩) (i | ⟨i, j'⟩) <;>
        simp [matrixLinearDef_662, Matrix.blockDiagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem combinatorics_graph_eq_lem_3834 (n : ℕ) {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) : A.ConvexMeasureNs104 (card_eq_lem_300 n S) := convex_measure_prop_lem_1702 fun _ => h

theorem MatrixLinearNs62.combinatorics_graph_prop_lem_670 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : MatrixLinearNs62 S S') {α s : ℝ} (hs : A.ConvexMeasureNs1416 S α s) :
    A.ConvexMeasureNs1416 S' α s := by
  obtain ⟨e, rfl⟩ := h
  exact hs.combinatoricsGraphDef_24 e

theorem combinatorics_graph_prop_of_matrix_log_lem {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (hS : A.ConvexMeasureNs104 S) {r : ℝ}
    (hr : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r) (n : ℕ) {α s : ℝ}
    (h : A.ConvexMeasureNs1416 (card_eq_lem_300 n (IsAbsExistsPred156 g S)) (α - r) s) :
    A.ConvexMeasureNs1416 (card_eq_lem_300 n S) α (s + n * A.tau_2 g S - n * matrixLogPrimeDef g) := by
  rw [← matrix_inj_eq_lem_50] at h
  have := ConvexMeasureNs1416.core_arithmetic_prop_of_matrix_log_lem (α := α) (inj_prop_of_matrix_lem_34 n hg) (fun p q hpq => (log_abs_le_of_matrix_lem_4 n hr p q hpq).trans (by simp)) h
  rwa [combinatorics_graph_eq_of_matrix_lem_62, card_ne_zero_of_matrix_lem_2, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← matrix_log_prime_ne_lem (matrix_linear_ne_of_matrix_lem g hS)] at this

def combinatoricsGraphDef_594 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub (ι × Fin n ⊕ κ × Fin n) :=
  combinatoricsGraphDef_24 (Equiv.sumProdDistrib ι κ (Fin n)) (card_eq_lem_300 n S)

theorem combinatorics_graph_eq_lem_418 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : MatrixLinearNs62 (card_eq_lem_300 n S) (combinatoricsGraphDef_594 n S) := ⟨_, rfl⟩

theorem combinatorics_graph_iff_lem_214 (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.ConvexMeasureNs104 S) : A.ConvexMeasureNs104 (combinatoricsGraphDef_594 n S) :=
  matrix_eq_lem_2464 _ (combinatorics_graph_eq_lem_3834 n h)

theorem combinatorics_graph_iff_lem_362 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) (x : ι × Fin n → A.M.W) (z : κ × Fin n → A.M.W) :
    Sum.elim x z ∈ (combinatoricsGraphDef_594 n S).1 ↔ ∀ j, Sum.elim (fun i => x (i, j)) (fun k => z (k, j)) ∈ S.1 := by
  rw [combinatoricsGraphDef_594, matrix_linear_iff_lem_1054, matrix_linear_iff_lem_6]
  refine forall_congr' fun j => iff_of_eq ?_
  congr 1
  ext (i | k) <;> rfl

theorem combinatorics_graph_eq_lem_3078 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : flat (combinatoricsGraphDef_594 n S) = card_eq_lem_300 n (flat S) :=
  submodule_matrix_sum_eq_lem fun x => by simp only [matrix_linear_iff_lem_1040, combinatorics_graph_iff_lem_362, matrix_linear_iff_lem_6]

theorem combinatorics_graph_eq_lem_3250 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : core_arithmetic_eq_lem_20108 (combinatoricsGraphDef_594 n S) = card_eq_lem_300 n (core_arithmetic_eq_lem_20108 S) :=
  submodule_matrix_sum_eq_lem fun x => by
    simp only [abs_iff_lem_30, combinatorics_graph_iff_lem_362, matrix_linear_iff_lem_6]
    constructor
    · rintro ⟨z, hz⟩ j
      exact ⟨_, hz j⟩
    · intro h
      choose z hz using h
      exact ⟨fun p => z p.2 p.1, hz⟩

theorem combinatorics_graph_eq_lem_4464 (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.ConvexMeasureNs104 S) :
    A.tau_2 (matrixDef_212 _ _) (combinatoricsGraphDef_594 n S) = n * A.tau_2 (matrixDef_212 ι κ) S := by
  rw [matrix_log_prime_ne_lem (matrix_linear_ne_of_matrix_lem _ (combinatorics_graph_iff_lem_214 n h)), matrix_log_prime_ne_lem (matrix_linear_ne_of_matrix_lem _ h), combinatoricsGraphDef_594,
    combinatorics_graph_eq_of_matrix_lem_68 _ (.refl _) (t := matrixMatrixDef_22 n (matrixDef_212 ι κ)), combinatorics_graph_eq_of_matrix_lem_62, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rintro ⟨k, j⟩ ⟨i | i, j'⟩
  · by_cases hj : j' = j <;> by_cases hi : i = k <;> simp [matrixDef_212, Matrix.blockDiagonal_apply, hi, hj, Ne.symm]
  · simp [matrixDef_212, Matrix.blockDiagonal_apply]

end MatrixLinearNs1942
end MatrixLinearNs110
end PlacedTensorLiouville
