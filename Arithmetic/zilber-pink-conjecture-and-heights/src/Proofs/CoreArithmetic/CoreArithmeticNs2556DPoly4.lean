import Proofs.CoreArithmetic.CoreArithmeticNs2556CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.LT.CoreArithmeticNs2556
open Matrix Complex MatrixLinearNs2372

section D
variable {R : Type} {m₁ m₂ n₁ n₂ : ℕ}
def polyDef_4 [Zero R] (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)

variable [Zero R] (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
@[simp] theorem core_arithmetic_eq_zero_lem_430 (i : Fin m₁) (j : Fin n₁) : polyDef_4 A B (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = A i j := by
  simp [polyDef_4]
@[simp] theorem core_arithmetic_eq_zero_lem_906 (i : Fin m₁) (j : Fin n₂) : polyDef_4 A B (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = 0 := by
  simp [polyDef_4]
@[simp] theorem core_arithmetic_eq_zero_lem_16 (i : Fin m₂) (j : Fin n₁) : polyDef_4 A B (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = 0 := by
  simp [polyDef_4]
@[simp] theorem matrix_eq_lem_2632 (i : Fin m₂) (j : Fin n₂) : polyDef_4 A B (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = B i j := by
  simp [polyDef_4]
end D

section h_step_hyp_36398
variable {R : Type} [CommRing R] {m₁ m₂ n₁ n₂ p₁ p₂ : ℕ}
theorem core_arithmetic_eq_of_matrix_lem_678 {M N : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) R}
    (h1 : ∀ i j, M (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = N (Fin.castAdd m₂ i) (Fin.castAdd n₂ j))
    (h2 : ∀ i j, M (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = N (Fin.castAdd m₂ i) (Fin.natAdd n₁ j))
    (h3 : ∀ i j, M (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = N (Fin.natAdd m₁ i) (Fin.castAdd n₂ j))
    (h4 : ∀ i j, M (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = N (Fin.natAdd m₁ i) (Fin.natAdd n₁ j)) : M = N := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  exacts [h1 i j, h2 i j, h3 i j, h4 i j]

theorem core_arithmetic_eq_of_matrix_lem_216 (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (A' : Matrix (Fin n₁) (Fin p₁) R) (B' : Matrix (Fin n₂) (Fin p₂) R) :
    polyDef_4 A B * polyDef_4 A' B' = polyDef_4 (A * A') (B * B') := by
  apply core_arithmetic_eq_of_matrix_lem_678 <;> intro i j <;> simp [Matrix.mul_apply, Fin.sum_univ_add]
theorem core_arithmetic_eq_of_matrix_lem_576 (A A' : Matrix (Fin m₁) (Fin n₁) R) (B B' : Matrix (Fin m₂) (Fin n₂) R) :
    polyDef_4 A B - polyDef_4 A' B' = polyDef_4 (A - A') (B - B') := by
  apply core_arithmetic_eq_of_matrix_lem_678 <;> intro i j <;> simp
theorem core_arithmetic_eq_of_matrix_lem_442 (A A' : Matrix (Fin m₁) (Fin n₁) R) (B B' : Matrix (Fin m₂) (Fin n₂) R) :
    polyDef_4 A B + polyDef_4 A' B' = polyDef_4 (A + A') (B + B') := by
  apply core_arithmetic_eq_of_matrix_lem_678 <;> intro i j <;> simp
theorem core_arithmetic_eq_of_matrix_lem_886 (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    -polyDef_4 A B = polyDef_4 (-A) (-B) := by
  apply core_arithmetic_eq_of_matrix_lem_678 <;> intro i j <;> simp
theorem core_arithmetic_eq_of_matrix_lem_708 (c : R) (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    c • polyDef_4 A B = polyDef_4 (c • A) (c • B) := by
  apply core_arithmetic_eq_of_matrix_lem_678 <;> intro i j <;> simp
theorem core_arithmetic_eq_of_matrix_lem_46 (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    (polyDef_4 A B)ᵀ = polyDef_4 Aᵀ Bᵀ := by
  apply core_arithmetic_eq_of_matrix_lem_678 <;> intro i j <;> simp
theorem matrix_eq_zero_lem_190 : (polyDef_4 (1 : Matrix (Fin m₁) (Fin m₁) R) (1 : Matrix (Fin m₂) (Fin m₂) R)) = 1 := by
  simp [polyDef_4, fromBlocks_one]
theorem core_arithmetic_eq_of_matrix_lem_342 {S : Type} [CommRing S] (f : R → S) (hf : f 0 = 0) (A : Matrix (Fin m₁) (Fin n₁) R)
    (B : Matrix (Fin m₂) (Fin n₂) R) : (polyDef_4 A B).map f = polyDef_4 (A.map f) (B.map f) := by
  apply core_arithmetic_eq_of_matrix_lem_678 <;> intro i j <;> simp [hf]
end h_step_hyp_36398

section h_step_hyp_14662
variable {K : Type} [Field K] {m₁ m₂ : ℕ}
theorem core_arithmetic_eq_of_matrix_det_lem_40 (A : Matrix (Fin m₁) (Fin m₁) K) (B : Matrix (Fin m₂) (Fin m₂) K) (hA : IsUnit A.det)
    (hB : IsUnit B.det) : (polyDef_4 A B)⁻¹ = polyDef_4 A⁻¹ B⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [core_arithmetic_eq_of_matrix_lem_216, Matrix.nonsing_inv_mul _ hA, Matrix.nonsing_inv_mul _ hB, matrix_eq_zero_lem_190]
end h_step_hyp_14662

end OptimalSubvarieties.LT.CoreArithmeticNs2556
