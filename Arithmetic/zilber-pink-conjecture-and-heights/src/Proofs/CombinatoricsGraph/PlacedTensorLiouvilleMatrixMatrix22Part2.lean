module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearNs62
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1042Part2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace MatrixLinearNs110
namespace MatrixLinearNs1942
variable {A : MatrixLinearNs110} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

abbrev matrixMatrixDef_22 (n : ℕ) (t : Matrix κ ι ℤ) : Matrix (κ × Fin n) (ι × Fin n) ℤ :=
  Matrix.blockDiagonal fun _ => t

omit [Fintype κ] in
theorem combinatorics_graph_eq_of_matrix_lem_114 (n : ℕ) (t : Matrix κ ι ℤ) (x : ι × Fin n → A.M.W) (k : κ) (j : Fin n) :
    arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixMatrixDef_22 n t)) x (k, j) = arithmeticAction A.M.W (matrixMatrixDef_262 ℚ t) (fun i => x (i, j)) k := by
  simp [PlacedTensorLiouville.matrix_sum_iff_lem_12, matrixMatrixDef_22, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]

theorem matrix_inj_eq_lem_50 (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    IsAbsExistsPred156 (matrixMatrixDef_22 n t) (card_eq_lem_300 n S) = card_eq_lem_300 n (IsAbsExistsPred156 t S) := by
  refine CoreArithmeticNs170.Sub.ext fun y => ?_
  simp only [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, funext fun k => (combinatorics_graph_eq_of_matrix_lem_114 ..).symm⟩
  · intro h
    choose x hx hy using h
    exact ⟨fun p => x p.2 p.1, hx, funext fun p => (combinatorics_graph_eq_of_matrix_lem_114 ..).trans (congrFun (hy p.2) p.1)⟩

omit [Fintype κ] in
theorem inj_prop_of_matrix_lem_34 (n : ℕ) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    Function.Injective (matrixMatrixDef_22 n t).mulVec := by
  intro v w h
  funext ⟨i, j⟩
  exact congrFun (ht (funext fun k => by
    simpa [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
      using congrFun h (k, j))) i

omit [Fintype ι] [Fintype κ] in
theorem log_abs_le_of_matrix_lem_4 (n : ℕ) {t : Matrix κ ι ℤ} {r : ℝ}
    (ht : ∀ k i, t k i ≠ 0 → Real.log |(t k i : ℝ)| ≤ r) (p q) (h : matrixMatrixDef_22 n t p q ≠ 0) :
    Real.log |(matrixMatrixDef_22 n t p q : ℝ)| ≤ r := by
  simp only [matrixMatrixDef_22, Matrix.blockDiagonal_apply] at h ⊢
  split_ifs at h ⊢ <;> simp_all

theorem card_ne_zero_of_matrix_lem_2 (n : ℕ) (t : Matrix κ ι ℤ) : matrixLogPrimeDef (matrixMatrixDef_22 n t) = n * matrixLogPrimeDef t := by
  rw [matrixLogPrimeDef, matrixLogPrimeDef, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Finset.card_filter, Fintype.sum_prod_type, matrixMatrixDef_22, Matrix.blockDiagonal_apply, ite_and]

theorem combinatorics_graph_eq_of_matrix_lem_68 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ')
    {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ k i, t' (f k) (e i) = t k i) (S : A.M.Sub ι) :
    A.logPrimeSumDef_10 t' (combinatoricsGraphDef_24 e S) = A.logPrimeSumDef_10 t S := by
  obtain rfl : t' = t.submatrix f.symm e.symm := by
    ext k i
    simpa using h (f.symm k) (e.symm i)
  simp [MatrixLinearNs110.logPrimeSumDef_10, MatrixLinearNs110.witt_subspace_eq_of_matrix_lem_4]

theorem matrix_eq_lem_1292 (t : Matrix κ ι ℤ) (t' : Matrix ν μ ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    A.logPrimeSumDef_10 (Matrix.fromBlocks t 0 0 t') (matrix_linear_prop_lem_1388 S S') = A.logPrimeSumDef_10 t S + A.logPrimeSumDef_10 t' S' := by
  simp [MatrixLinearNs110.logPrimeSumDef_10, MatrixLinearNs110.matrix_eq_lem_1186, mul_add, ENNReal.tsum_add]

theorem combinatorics_graph_eq_of_matrix_lem_62 (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.logPrimeSumDef_10 (matrixMatrixDef_22 n t) (card_eq_lem_300 n S) = n * A.logPrimeSumDef_10 t S := by
  induction n with
  | zero =>
    classical
    have h0 : (0 : Matrix (ι × Fin 0) (κ × Fin 0) ℤ) * matrixMatrixDef_22 0 t = 1 := Subsingleton.elim _ _
    simp [MatrixLinearNs110.logPrimeSumDef_10, MatrixLinearNs110.witt_subspace_eq_zero_of_matrix_lem_4 _ h0]
  | succ n ih =>
    let E := fun μ : Type => (⟨Sum.elim (·, 0) fun p => (p.1, p.2.succ),
      fun p => p.2.cases (.inl p.1) fun j => .inr (p.1, j), by rintro (_ | _) <;> rfl,
      fun ⟨_, j⟩ => j.cases rfl fun _ => rfl⟩ : μ ⊕ μ × Fin n ≃ μ × Fin (n + 1))
    have hE : combinatoricsGraphDef_24 (E ι) (matrix_linear_prop_lem_1388 S (card_eq_lem_300 n S)) = card_eq_lem_300 (n + 1) S := CoreArithmeticNs170.Sub.ext fun x => by
      simp only [MatrixLinearNs1942.matrix_linear_iff_lem_1054, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, MatrixLinearNs1942.matrix_linear_iff_lem_6, Fin.forall_fin_succ]
      rfl
    rw [← hE, combinatorics_graph_eq_of_matrix_lem_68 (E ι) (E κ) (t := Matrix.fromBlocks t 0 0 (matrixMatrixDef_22 n t)) ?_, matrix_eq_lem_1292, ih]
    · push_cast
      ring
    · rintro (k | ⟨k, j⟩) (i | ⟨i, j'⟩) <;>
        simp [E, matrixMatrixDef_22, Matrix.blockDiagonal_apply, (Fin.succ_ne_zero _).symm]

theorem combinatorics_graph_eq_lem_3834 (n : ℕ) {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) : A.ConvexMeasureNs104 (card_eq_lem_300 n S) :=
  MatrixLinearNs110.convex_measure_prop_lem_1702 fun _ => h

theorem MatrixLinearNs62.combinatorics_graph_prop_lem_670 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : MatrixLinearNs62 S S') {α s : ℝ}
    (hs : A.ConvexMeasureNs1416 S α s) : A.ConvexMeasureNs1416 S' α s := by
  obtain ⟨e, rfl⟩ := h
  exact hs.combinatoricsGraphDef_24 e

theorem combinatorics_graph_prop_of_matrix_log_lem {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    (hS : A.ConvexMeasureNs104 S) {r : ℝ} (hr : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r) (n : ℕ) {α s : ℝ}
    (h : A.ConvexMeasureNs1416 (card_eq_lem_300 n (IsAbsExistsPred156 g S)) (α - r) s) :
    A.ConvexMeasureNs1416 (card_eq_lem_300 n S) α (s + n * A.tau_2 g S - n * matrixLogPrimeDef g) := by
  rw [← matrix_inj_eq_lem_50] at h
  have := ConvexMeasureNs1416.core_arithmetic_prop_of_matrix_log_lem (α := α) (inj_prop_of_matrix_lem_34 n hg) (by simpa using log_abs_le_of_matrix_lem_4 n hr) h
  rwa [combinatorics_graph_eq_of_matrix_lem_62, card_ne_zero_of_matrix_lem_2, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← MatrixLinearNs110.matrix_log_prime_ne_lem (MatrixLinearNs110.matrix_linear_ne_of_matrix_lem g hS)] at this

def combinatoricsGraphDef_594 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub (ι × Fin n ⊕ κ × Fin n) :=
  combinatoricsGraphDef_24 (Equiv.sumProdDistrib ι κ (Fin n)) (card_eq_lem_300 n S)

theorem combinatorics_graph_eq_lem_418 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : MatrixLinearNs62 (card_eq_lem_300 n S) (combinatoricsGraphDef_594 n S) :=
  ⟨_, rfl⟩

theorem combinatorics_graph_iff_lem_214 (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.ConvexMeasureNs104 S) : A.ConvexMeasureNs104 (combinatoricsGraphDef_594 n S) :=
  MatrixLinearNs110.matrix_eq_lem_2464 _ (combinatorics_graph_eq_lem_3834 n h)

theorem combinatorics_graph_iff_lem_362 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) (x : ι × Fin n → A.M.W)
    (z : κ × Fin n → A.M.W) : Sum.elim x z ∈ (combinatoricsGraphDef_594 n S).1 ↔
      ∀ j, Sum.elim (fun i => x (i, j)) (fun k => z (k, j)) ∈ S.1 := by
  simp only [combinatoricsGraphDef_594, MatrixLinearNs1942.matrix_linear_iff_lem_1054, MatrixLinearNs1942.matrix_linear_iff_lem_6]
  congr! 2
  ext (_ | _) <;> rfl

theorem combinatorics_graph_eq_lem_3078 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : flat (combinatoricsGraphDef_594 n S) = card_eq_lem_300 n (flat S) :=
  CoreArithmeticNs170.Sub.ext fun x => by
    simp only [MatrixLinearNs1942.matrix_linear_iff_lem_1040, combinatorics_graph_iff_lem_362, MatrixLinearNs1942.matrix_linear_iff_lem_6]

theorem combinatorics_graph_eq_lem_3250 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) :
    core_arithmetic_eq_lem_20108 (combinatoricsGraphDef_594 n S) = card_eq_lem_300 n (core_arithmetic_eq_lem_20108 S) :=
  CoreArithmeticNs170.Sub.ext fun x => by
    rw [MatrixLinearNs1942.polynomial_rings_iff_lem_6]
    simp only [combinatoricsGraphDef_594, MatrixLinearNs1942.matrix_linear_iff_lem_1054, MatrixLinearNs1942.matrix_linear_iff_lem_6]
    simp only [MatrixLinearNs1942.polynomial_rings_iff_lem_6, MatrixLinearNs1942.matrix_linear_eq_lem_9434]
    refine ⟨fun ⟨y, hy, hx⟩ j => ⟨_, hy j, hx ▸ rfl⟩, fun h => ?_⟩
    choose w hw hx using h
    exact ⟨Sum.elim (fun p => w p.2 (.inl p.1)) fun p => w p.2 (.inr p.1),
      fun j => by convert hw j using 1; ext (_ | _) <;> rfl, funext fun p => congrFun (hx p.2) p.1⟩

theorem combinatorics_graph_eq_lem_4464 (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.ConvexMeasureNs104 S) :
    A.tau_2 (matrixDef_212 _ _) (combinatoricsGraphDef_594 n S) = n * A.tau_2 (matrixDef_212 ι κ) S := by
  rw [MatrixLinearNs110.matrix_log_prime_ne_lem (MatrixLinearNs110.matrix_linear_ne_of_matrix_lem _ (combinatorics_graph_iff_lem_214 n h)), combinatoricsGraphDef_594,
    combinatorics_graph_eq_of_matrix_lem_68 (Equiv.sumProdDistrib _ _ _) (.refl _) (t := matrixMatrixDef_22 n (matrixDef_212 ι κ)) ?_, combinatorics_graph_eq_of_matrix_lem_62]
  · simp [MatrixLinearNs110.matrix_log_prime_ne_lem (MatrixLinearNs110.matrix_linear_ne_of_matrix_lem _ h)]
  rintro ⟨a, j⟩ ⟨b | b, j'⟩ <;> simp only [matrixDef_212, matrixMatrixDef_22, Matrix.blockDiagonal_apply] <;>
    split_ifs <;> simp_all [Equiv.sumProdDistrib]

end MatrixLinearNs1942
end MatrixLinearNs110
end PlacedTensorLiouville
