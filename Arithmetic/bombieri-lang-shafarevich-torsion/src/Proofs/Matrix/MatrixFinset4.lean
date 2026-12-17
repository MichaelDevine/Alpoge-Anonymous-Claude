import Proofs.NumberField.NumberFieldMatrixFinrank3

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249

namespace AuxNs3661

def matrixDef_253 {R : Type} [CommRing R] (s Q : R) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) R :=
  fun i j => if (i : ℕ) < j then s ^ ((j : ℕ) - i - 1) * Q ^ (e - 1 - ((j : ℕ) - i - 1)) else 0

theorem eq_of_matrix_lem_275 {R : Type} [CommRing R] {m e : ℕ} (r : Matrix (Fin m) (Fin (e + 1)) R)
    (α β : R) (i : Fin m) (k : Fin e) :
    (r * aux_sym_10033.auxDef_4167 α β e) i k = r i k.succ * α + r i k.castSucc * β := by
  have h₁ : ∀ j : Fin (e + 1), ((j : ℕ) = k + 1) ↔ j = k.succ := fun j => by simp [Fin.ext_iff]
  have h₂ : ∀ j : Fin (e + 1), ((j : ℕ) = k) ↔ j = k.castSucc := fun j => by simp [Fin.ext_iff]
  simp only [Matrix.mul_apply, aux_sym_10033.auxDef_4167, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, h₁, h₂,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end AuxNs3661

open AuxNs3661 in
theorem aux_lem_20439 : AuxNs3661 := by
  intro R _ s Q e
  refine ⟨matrixDef_253 s Q e, ?_, ?_⟩
  · ext i k
    rw [eq_of_matrix_lem_275]
    simp only [matrixDef_253, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rcases lt_trichotomy (i : ℕ) k with h | h | h
    · have aux_sym_8036 : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      obtain ⟨c, hc⟩ : ∃ c, (k : ℕ) = i + c + 1 := ⟨k - i - 1, by omega⟩
      have hk := k.isLt
      have h₁ : (k : ℕ) + 1 - i - 1 = c + 1 := by omega
      have h₂ : (k : ℕ) - i - 1 = c := by omega
      have h₃ : e - 1 - c = (e - 1 - (c + 1)) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right aux_sym_8036, h₁, h₂, h₃]
      ring
    · have hik : i = k := Fin.ext h
      have hk := k.isLt
      have h₃ : e = (e - 1) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hik]
      simp only [h, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, mul_one]
      conv_rhs => rw [h₃]
      ring
    · have aux_sym_8036 : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right aux_sym_8036]
      ring
  · intro i j
    by_cases h : (i : ℕ) < j
    · have hj := j.isLt
      exact Or.inr ⟨(j : ℕ) - i - 1, by omega, by simp only [matrixDef_253, ite_eq_left h]⟩
    · exact Or.inl (by simp only [matrixDef_253, ite_eq_right h])

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
