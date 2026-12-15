module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370Part2

@[expose] public section

namespace PlacedTensorLiouville.ConvexMeasureNs2026
variable {A : Type} [CommRing A]

theorem core_arithmetic_eq_of_matrix_lem_266 {κ : Type} (α β : A) {e : ℕ} (t : Matrix κ (Fin (e + 1)) A) (j : κ)
    (i : Fin e) :
    (t * matrixDef_328 α β e) j i = t j i.succ * α + t j i.castSucc * β := by
  have (k : Fin (e + 1)) : (k : ℕ) = i ↔ k = i.castSucc := by simp [Fin.ext_iff]
  simp [Matrix.mul_apply, matrixDef_328, mul_add, Finset.sum_add_distrib, ← Fin.val_succ, Fin.val_inj,
    this]

def IsMatrixLtPred16 (α β : A) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) A := fun j m =>
  if (j : ℕ) < m then (-β) ^ (m - j - 1 : ℕ) * α ^ (e - (m - j) : ℕ) else 0

def IsMatrixLePred20 (α β : A) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) A := fun j m =>
  if (m : ℕ) ≤ j then (-α) ^ (j - m : ℕ) * β ^ (e - 1 - (j - m) : ℕ) else 0

theorem matrix_abs_exists_lem_28 (α β : A) (e : ℕ) : IsMatrixLtPred16 α β e * matrixDef_328 α β e = α ^ e • 1 := by
  ext j i
  simp only [core_arithmetic_eq_of_matrix_lem_266, Matrix.smul_apply, Matrix.one_apply, IsMatrixLtPred16, Fin.val_succ,
    Fin.val_castSucc, smul_eq_mul, Fin.ext_iff]
  have := i.2
  generalize (j : ℕ) = a, (i : ℕ) = b at *
  rcases lt_trichotomy a b with h | rfl | h
  · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right h.ne,
      show b + 1 - a - 1 = b - a - 1 + 1 by omega,
      show e - (b - a) = e - (b + 1 - a) + 1 by omega]
    ring
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt this
    simp [pow_succ]
  · simp [show ¬a < b + 1 by omega, h.ne', h.le.not_gt]

theorem matrix_abs_exists_lem (α β : A) (e : ℕ) : IsMatrixLePred20 α β e * matrixDef_328 α β e = β ^ e • 1 := by
  ext j i
  simp only [core_arithmetic_eq_of_matrix_lem_266, Matrix.smul_apply, Matrix.one_apply, IsMatrixLePred20, Fin.val_succ,
    Fin.val_castSucc, smul_eq_mul, Fin.ext_iff]
  have := j.2
  generalize (j : ℕ) = a, (i : ℕ) = b at *
  rcases lt_trichotomy a b with h | rfl | h
  · simp [show ¬b + 1 ≤ a by omega, h.ne, h.not_ge]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt this
    simp [pow_succ]
  · rw [ite_eq_left (show b + 1 ≤ a from h), ite_eq_left h.le, ite_eq_right h.ne',
      show a - b = a - (b + 1) + 1 by omega,
      show e - 1 - (a - (b + 1)) = e - 1 - (a - (b + 1) + 1) + 1 by omega]
    ring

theorem matrix_eq_of_coprime_lem_2 {α β : A} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) A, s * matrixDef_328 α β e = 1 := by
  obtain ⟨u, v, huv⟩ := h.pow (m := e) (n := e)
  refine ⟨u • IsMatrixLtPred16 α β e + v • IsMatrixLePred20 α β e, ?_⟩
  simp [Matrix.add_mul, matrix_abs_exists_lem_28, matrix_abs_exists_lem, smul_smul, ← add_smul, huv]

end PlacedTensorLiouville.ConvexMeasureNs2026
