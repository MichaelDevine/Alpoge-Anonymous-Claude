import Mathlib.LinearAlgebra.Matrix.Adjugate

section

namespace aux_sym_4781.AuxNs4590

open Matrix

variable {K : Type} {s : ℕ}

private def matrixDef_14 (M N : Matrix (Fin s) (Fin s) K) (π : Equiv.Perm (Fin s))
    (k : ℕ) : Matrix (Fin s) (Fin s) K :=
  of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i

private theorem det_ne_zero_of_matrix_lem_9 [Field K] {A M : Matrix (Fin s) (Fin s) K}
    (hA : A.det ≠ 0) (hM : M.det ≠ 0) (k : Fin s) :
    ∃ j, (A.updateCol k fun a => M a j).det ≠ 0 := by
  by_contra! h
  have aux_sym_10077 : ∀ j, (A.adjugate * M) k j = 0 := fun j => by
    rw [← h j, ← cramer_apply, cramer_eq_adjugate_mulVec]
    simp [mul_apply, mulVec, dotProduct]
  have := det_eq_zero_of_row_eq_zero k aux_sym_10077
  rw [det_mul, det_adjugate] at this
  exact mul_ne_zero (pow_ne_zero _ hA) hM this

private theorem det_ne_zero_of_matrix_lem_7 [Field K] {M N : Matrix (Fin s) (Fin s) K}
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    ∀ k ≤ s, ∃ π : Equiv.Perm (Fin s), ∀ k' ≤ k, (matrixDef_14 M N π k').det ≠ 0 := by
  intro k
  induction k with
  | zero =>
    refine fun _ => ⟨1, fun k' hk' => ?_⟩
    obtain rfl := Nat.le_zero.mp hk'
    convert hN using 2
    ext a i
    simp [matrixDef_14]
  | succ k ih =>
    intro hk
    obtain ⟨π, hπ⟩ := ih (by omega)
    obtain ⟨c, hc⟩ : ∃ c : Fin s, (c : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨j, hj⟩ := det_ne_zero_of_matrix_lem_9 (hπ k le_rfl) hM c
    obtain ⟨m, rfl⟩ : ∃ m, π m = j := ⟨π.symm j, π.apply_symm_apply j⟩
    have aux_sym_1068 : k ≤ (m : ℕ) := by
      by_contra! hlt
      have aux_sym_2239 : m ≠ c := fun h => by omega
      refine hj (det_zero_of_column_eq aux_sym_2239 fun a => ?_)
      simp [matrixDef_14, updateCol_ne aux_sym_2239, hlt]
    have h_step_44515 : ∀ i : Fin s, (i : ℕ) < k → (π * Equiv.swap c m) i = π i := fun i hi => by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    refine ⟨π * Equiv.swap c m, fun k' hk' => ?_⟩
    rcases Nat.lt_or_eq_of_le hk' with hlt | rfl
    · convert hπ k' (by omega) using 2
      ext a i
      simp only [matrixDef_14, of_apply]
      split_ifs with h
      · rw [h_step_44515 i (by omega)]
      · rfl
    · convert hj using 2
      ext a i
      rcases eq_or_ne i c with rfl | hi
      · simp [matrixDef_14, hc]
      · have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext (h.trans hc.symm))
        by_cases hlt : (i : ℕ) < k
        · simp [matrixDef_14, updateCol_ne hi, hlt, hlt.le,
            Equiv.swap_apply_of_ne_of_ne hi (show i ≠ m by omega)]
        · simp [matrixDef_14, updateCol_ne hi, hlt, show ¬ (i : ℕ) ≤ k by omega]

theorem matrix_det_ne_zero_lem_14 {K : Type} [Field K] {s : ℕ}
    (M N : Matrix (Fin s) (Fin s) K)
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) : ∃ π : Equiv.Perm (Fin s), ∀ k : ℕ,
      (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0 := by
  obtain ⟨π, hπ⟩ := det_ne_zero_of_matrix_lem_7 hM hN s le_rfl
  refine ⟨π, fun k => ?_⟩
  rcases le_or_gt k s with hk | hk
  · exact hπ k hk
  · convert hπ s le_rfl using 2
    ext a i
    simp [matrixDef_14, lt_trans i.isLt hk]

end aux_sym_4781.AuxNs4590
