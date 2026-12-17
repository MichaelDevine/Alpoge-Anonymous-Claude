import Proofs.NumberField.NumberFieldPlaceMatrix2

noncomputable section
namespace aux_sym_5167.AuxNs1036
open Matrix

namespace AuxNs6600

variable {L ι : Type} {n : ℕ}

theorem eq_of_matrix_lem_698 (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (r : Fin n) (l : ι) :
    (M.submatrix τ id).updateRow r (M l) = M.submatrix (Function.update τ r l) id := by
  ext i k
  by_cases h : i = r
  · subst h; simp
  · simp [updateRow_apply, h]

theorem det_eq_of_matrix_lem_39 [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (l : ι) (r : Fin n) :
    cramer (M.submatrix τ id)ᵀ (M l) r = (M.submatrix (Function.update τ r l) id).det := by
  rw [cramer_apply, updateCol_transpose, det_transpose, eq_of_matrix_lem_698]

theorem det_sum_eq_of_matrix_lem_8 [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (h : (M.submatrix τ id).det ≠ 0)
    (l : ι) (k : Fin n) :
    M l k = ∑ r, (M.submatrix (Function.update τ r l) id).det / (M.submatrix τ id).det *
      M (τ r) k := by
  have key := congrFun (mulVec_cramer (M.submatrix τ id)ᵀ (M l)) k
  rw [det_transpose] at key
  simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, id, Pi.smul_apply,
    smul_eq_mul, det_eq_of_matrix_lem_39] at key
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff h]
  rw [mul_comm, ← key]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

end AuxNs6600

theorem aux_lem_24620 : AuxNs6600 := by
  intro L ι _ _ _ w n M ⟨τ₀, h_step_13602⟩
  have : Nonempty (Fin n → ι) := ⟨τ₀⟩
  obtain ⟨τ, hτ⟩ := Finite.exists_max fun τ : Fin n → ι => w (M.submatrix τ id).det
  have aux_sym_6395 : (M.submatrix τ id).det ≠ 0 := by
    intro h
    have h₀ := hτ τ₀
    rw [h, map_zero] at h₀
    exact h_step_13602 (w.eq_zero.mp (le_antisymm h₀ (w.nonneg _)))
  refine ⟨τ, aux_sym_6395, hτ, fun l => ⟨fun r => (M.submatrix (Function.update τ r l) id).det /
    (M.submatrix τ id).det, fun r => ?_, AuxNs6600.det_sum_eq_of_matrix_lem_8 M τ aux_sym_6395 l⟩⟩
  rw [map_div₀]
  exact (div_le_one (w.pos aux_sym_6395)).mpr (hτ _)

end aux_sym_5167.AuxNs1036
