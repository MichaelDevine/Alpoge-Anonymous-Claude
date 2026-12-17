import Proofs.Matrix.MatrixComplexEq11

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.LT.AuxNs4376
open Matrix Complex aux_sym_9078

section D
variable {R : Type} {m₁ m₂ n₁ n₂ : ℕ}
def aux_sym_687 [Zero R] (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)

variable [Zero R] (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
@[simp] theorem aux_eq_lem_6502 (i : Fin m₁) (j : Fin n₁) : aux_sym_687 A B (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = A i j := by
  simp [aux_sym_687]
@[simp] theorem aux_eq_zero_lem_1843 (i : Fin m₁) (j : Fin n₂) : aux_sym_687 A B (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = 0 := by
  simp [aux_sym_687]
@[simp] theorem aux_eq_zero_lem_25 (i : Fin m₂) (j : Fin n₁) : aux_sym_687 A B (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = 0 := by
  simp [aux_sym_687]
@[simp] theorem aux_eq_lem_14375 (i : Fin m₂) (j : Fin n₂) : aux_sym_687 A B (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = B i j := by
  simp [aux_sym_687]
end D

section h_step_32117
variable {R : Type} [CommRing R] {m₁ m₂ n₁ n₂ p₁ p₂ : ℕ}
theorem eq_of_matrix_lem_719 {M N : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) R}
    (h1 : ∀ i j, M (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = N (Fin.castAdd m₂ i) (Fin.castAdd n₂ j))
    (h2 : ∀ i j, M (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = N (Fin.castAdd m₂ i) (Fin.natAdd n₁ j))
    (h3 : ∀ i j, M (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = N (Fin.natAdd m₁ i) (Fin.castAdd n₂ j))
    (h4 : ∀ i j, M (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = N (Fin.natAdd m₁ i) (Fin.natAdd n₁ j)) : M = N := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  exacts [h1 i j, h2 i j, h3 i j, h4 i j]

theorem eq_of_matrix_lem_216 (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (A' : Matrix (Fin n₁) (Fin p₁) R) (B' : Matrix (Fin n₂) (Fin p₂) R) :
    aux_sym_687 A B * aux_sym_687 A' B' = aux_sym_687 (A * A') (B * B') := by
  apply eq_of_matrix_lem_719 <;> intro i j <;> simp [Matrix.mul_apply, Fin.sum_univ_add]
theorem eq_of_matrix_lem_602 (A A' : Matrix (Fin m₁) (Fin n₁) R) (B B' : Matrix (Fin m₂) (Fin n₂) R) :
    aux_sym_687 A B - aux_sym_687 A' B' = aux_sym_687 (A - A') (B - B') := by
  apply eq_of_matrix_lem_719 <;> intro i j <;> simp
theorem eq_of_matrix_lem_441 (A A' : Matrix (Fin m₁) (Fin n₁) R) (B B' : Matrix (Fin m₂) (Fin n₂) R) :
    aux_sym_687 A B + aux_sym_687 A' B' = aux_sym_687 (A + A') (B + B') := by
  apply eq_of_matrix_lem_719 <;> intro i j <;> simp
theorem eq_of_matrix_lem_946 (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    -aux_sym_687 A B = aux_sym_687 (-A) (-B) := by
  apply eq_of_matrix_lem_719 <;> intro i j <;> simp
theorem eq_of_matrix_lem_741 (c : R) (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    c • aux_sym_687 A B = aux_sym_687 (c • A) (c • B) := by
  apply eq_of_matrix_lem_719 <;> intro i j <;> simp
theorem eq_of_matrix_lem_48 (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    (aux_sym_687 A B)ᵀ = aux_sym_687 Aᵀ Bᵀ := by
  apply eq_of_matrix_lem_719 <;> intro i j <;> simp
theorem matrix_eq_lem_209 : (aux_sym_687 (1 : Matrix (Fin m₁) (Fin m₁) R) (1 : Matrix (Fin m₂) (Fin m₂) R)) = 1 := by
  simp [aux_sym_687, fromBlocks_one]
theorem eq_of_matrix_lem_333 {S : Type} [CommRing S] (f : R → S) (hf : f 0 = 0) (A : Matrix (Fin m₁) (Fin n₁) R)
    (B : Matrix (Fin m₂) (Fin n₂) R) : (aux_sym_687 A B).map f = aux_sym_687 (A.map f) (B.map f) := by
  apply eq_of_matrix_lem_719 <;> intro i j <;> simp [hf]
end h_step_32117

section h_step_12918
variable {K : Type} [Field K] {m₁ m₂ : ℕ}
theorem eq_of_matrix_det_lem_85 (A : Matrix (Fin m₁) (Fin m₁) K) (B : Matrix (Fin m₂) (Fin m₂) K) (hA : IsUnit A.det)
    (hB : IsUnit B.det) : (aux_sym_687 A B)⁻¹ = aux_sym_687 A⁻¹ B⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [eq_of_matrix_lem_216, Matrix.nonsing_inv_mul _ hA, Matrix.nonsing_inv_mul _ hB, matrix_eq_lem_209]
end h_step_12918

end aux_sym_2832.LT.AuxNs4376
