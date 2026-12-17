module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly63

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs6735

open Matrix

def matrixDef_14 {K : Type} {s : ℕ} (M N : Matrix (Fin s) (Fin s) K) (π : Equiv.Perm (Fin s)) (k : ℕ) :
    Matrix (Fin s) (Fin s) K :=
  Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i

theorem det_ne_zero_of_matrix_lem_9 {K : Type} [Field K] {s : ℕ} (A M : Matrix (Fin s) (Fin s) K)
    (hA : A.det ≠ 0) (hM : M.det ≠ 0) (k : Fin s) : ∃ j, (A.updateCol k fun a => M a j).det ≠ 0 := by
  by_contra aux_sym_8036
  have h : ∀ j, (A.updateCol k fun a => M a j).det = 0 := fun j => by
    by_contra hj
    exact aux_sym_8036 ⟨j, hj⟩
  have aux_sym_10077 : ∀ j, (A.adjugate * M) k j = 0 := by
    intro j
    rw [← h j, ← cramer_apply, cramer_eq_adjugate_mulVec]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have aux_sym_6647 := det_eq_zero_of_row_eq_zero k aux_sym_10077
  rw [det_mul, det_adjugate] at aux_sym_6647
  exact mul_ne_zero (pow_ne_zero _ hA) hM aux_sym_6647

theorem det_eq_zero_of_matrix_lem_5 {K : Type} [CommRing K] {s : ℕ} (A : Matrix (Fin s) (Fin s) K) (k i : Fin s)
    (hik : i ≠ k) (v : Fin s → K) (aux_sym_6589 : ∀ a, A a i = v a) : (A.updateCol k v).det = 0 :=
  det_zero_of_column_eq hik fun a => by rw [updateCol_ne hik, updateCol_self, aux_sym_6589]

theorem det_ne_zero_of_matrix_lem_7 {K : Type} [Field K] {s : ℕ} (M N : Matrix (Fin s) (Fin s) K)
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    ∀ k ≤ s, ∃ π : Equiv.Perm (Fin s), ∀ k' ≤ k, (matrixDef_14 M N π k').det ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨1, fun k' hk' => ?_⟩
    obtain rfl := Nat.le_zero.mp hk'
    have hN' : matrixDef_14 M N 1 0 = N := by
      ext a i
      simp [matrixDef_14]
    rw [hN']
    exact hN
  | succ k ih =>
    intro hk
    obtain ⟨π, hπ⟩ := ih (Nat.le_of_succ_le hk)
    let aux_sym_2730 : Fin s := ⟨k, Nat.lt_of_succ_le hk⟩
    have h_step_3248 : (aux_sym_2730 : ℕ) = k := rfl
    obtain ⟨j, hj⟩ := det_ne_zero_of_matrix_lem_9 (matrixDef_14 M N π k) M (hπ k le_rfl) hM aux_sym_2730
    obtain ⟨m, hm⟩ : ∃ m, π m = j := ⟨π.symm j, π.apply_symm_apply j⟩
    have aux_sym_1068 : k ≤ (m : ℕ) := by
      by_contra hle
      have hlt : (m : ℕ) < k := by omega
      apply hj
      refine det_eq_zero_of_matrix_lem_5 _ aux_sym_2730 m (fun h => ?_) _ fun a => ?_
      · have := congrArg Fin.val h
        omega
      · simp [matrixDef_14, hlt, hm]
    have h_step_44515 : ∀ i : Fin s, (i : ℕ) < k → (π * Equiv.swap aux_sym_2730 m) i = π i := by
      intro i hi
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
      · intro h
        have := congrArg Fin.val h
        omega
      · intro h
        have := congrArg Fin.val h
        omega
    refine ⟨π * Equiv.swap aux_sym_2730 m, fun k' hk' => ?_⟩
    rcases Nat.lt_or_eq_of_le hk' with hlt | rfl
    · have heq : matrixDef_14 M N (π * Equiv.swap aux_sym_2730 m) k' = matrixDef_14 M N π k' := by
        ext a i
        simp only [matrixDef_14, of_apply]
        split_ifs with h
        · rw [h_step_44515 i (by omega)]
        · rfl
      rw [heq]
      exact hπ k' (by omega)
    · have heq : matrixDef_14 M N (π * Equiv.swap aux_sym_2730 m) (k + 1) =
          (matrixDef_14 M N π k).updateCol aux_sym_2730 fun a => M a j := by
        ext a i
        by_cases hi : i = aux_sym_2730
        · subst hi
          simp [matrixDef_14, h_step_3248, hm]
        · rw [updateCol_ne hi]
          simp only [matrixDef_14, of_apply]
          have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
          by_cases hlt : (i : ℕ) < k
          · simp [hlt, show (i : ℕ) < k + 1 by omega, h_step_44515 i hlt]
          · simp [hlt, show ¬ (i : ℕ) < k + 1 by omega]
      rw [heq]
      exact hj

theorem aux_lem_13244 : matrixDetDef_24 := by
  intro K _ s M N hM hN
  obtain ⟨π, hπ⟩ := det_ne_zero_of_matrix_lem_7 M N hM hN s le_rfl
  refine ⟨π, fun k => ?_⟩
  change (matrixDef_14 M N π k).det ≠ 0
  rcases le_or_gt k s with hk | hk
  · exact hπ k hk
  · have heq : matrixDef_14 M N π k = matrixDef_14 M N π s := by
      ext a i
      simp [matrixDef_14, lt_trans i.isLt hk]
    rw [heq]
    exact hπ s le_rfl

end aux_sym_5167.V.AuxNs6735
