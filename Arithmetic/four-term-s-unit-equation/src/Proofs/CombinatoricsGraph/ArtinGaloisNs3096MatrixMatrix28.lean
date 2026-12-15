module
public import Proofs.ArtinGalois.ArtinGaloisNs3096PrimePrime

@[expose] public section

noncomputable section
namespace Arithmetic2.V.ArtinGaloisNs3096

open Matrix

def matrixMatrixDef_28 {K : Type} {s : ℕ} (M N : Matrix (Fin s) (Fin s) K) (π : Equiv.Perm (Fin s)) (k : ℕ) :
    Matrix (Fin s) (Fin s) K :=
  Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i

theorem det_exists_of_matrix_lem {K : Type} [Field K] {s : ℕ} (A M : Matrix (Fin s) (Fin s) K)
    (hA : A.det ≠ 0) (hM : M.det ≠ 0) (k : Fin s) : ∃ j, (A.updateCol k fun a => M a j).det ≠ 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have h : ∀ j, (A.updateCol k fun a => M a j).det = 0 := fun j => by
    by_contra hj
    exact coeff_ne_zero_of_val_lem ⟨j, hj⟩
  have artin_galois_le_lem_3434 : ∀ j, (A.adjugate * M) k j = 0 := by
    intro j
    rw [← h j, ← cramer_apply, cramer_eq_adjugate_mulVec]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have witt_subspace_eq_zero_lem_174 := det_eq_zero_of_row_eq_zero k artin_galois_le_lem_3434
  rw [det_mul, det_adjugate] at witt_subspace_eq_zero_lem_174
  exact mul_ne_zero (pow_ne_zero _ hA) hM witt_subspace_eq_zero_lem_174

theorem det_eq_zero_of_matrix_lem_12 {K : Type} [CommRing K] {s : ℕ} (A : Matrix (Fin s) (Fin s) K) (k i : Fin s)
    (hik : i ≠ k) (v : Fin s → K) (core_arithmetic_eq_lem_15176 : ∀ a, A a i = v a) : (A.updateCol k v).det = 0 :=
  det_zero_of_column_eq hik fun a => by rw [updateCol_ne hik, updateCol_self, core_arithmetic_eq_lem_15176]

theorem det_ne_zero_of_matrix_lem_10 {K : Type} [Field K] {s : ℕ} (M N : Matrix (Fin s) (Fin s) K)
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    ∀ k ≤ s, ∃ π : Equiv.Perm (Fin s), ∀ k' ≤ k, (matrixMatrixDef_28 M N π k').det ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨1, fun k' hk' => ?_⟩
    obtain rfl := Nat.le_zero.mp hk'
    have hN' : matrixMatrixDef_28 M N 1 0 = N := by
      ext a i
      simp [matrixMatrixDef_28]
    rw [hN']
    exact hN
  | succ k ih =>
    intro hk
    obtain ⟨π, hπ⟩ := ih (Nat.le_of_succ_le hk)
    let IsCoreArithmeticLePred110 : Fin s := ⟨k, Nat.lt_of_succ_le hk⟩
    have h_le_hyp_916 : (IsCoreArithmeticLePred110 : ℕ) = k := rfl
    obtain ⟨j, hj⟩ := det_exists_of_matrix_lem (matrixMatrixDef_28 M N π k) M (hπ k le_rfl) hM IsCoreArithmeticLePred110
    obtain ⟨m, hm⟩ : ∃ m, π m = j := ⟨π.symm j, π.apply_symm_apply j⟩
    have artin_galois_eq_lem_782 : k ≤ (m : ℕ) := by
      by_contra hle
      have hlt : (m : ℕ) < k := by omega
      apply hj
      refine det_eq_zero_of_matrix_lem_12 _ IsCoreArithmeticLePred110 m (fun h => ?_) _ fun a => ?_
      · have := congrArg Fin.val h
        omega
      · simp [matrixMatrixDef_28, hlt, hm]
    have h_step_hyp_50286 : ∀ i : Fin s, (i : ℕ) < k → (π * Equiv.swap IsCoreArithmeticLePred110 m) i = π i := by
      intro i hi
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
      · intro h
        have := congrArg Fin.val h
        omega
      · intro h
        have := congrArg Fin.val h
        omega
    refine ⟨π * Equiv.swap IsCoreArithmeticLePred110 m, fun k' hk' => ?_⟩
    rcases Nat.lt_or_eq_of_le hk' with hlt | rfl
    · have heq : matrixMatrixDef_28 M N (π * Equiv.swap IsCoreArithmeticLePred110 m) k' = matrixMatrixDef_28 M N π k' := by
        ext a i
        simp only [matrixMatrixDef_28, of_apply]
        split_ifs with h
        · rw [h_step_hyp_50286 i (by omega)]
        · rfl
      rw [heq]
      exact hπ k' (by omega)
    · have heq : matrixMatrixDef_28 M N (π * Equiv.swap IsCoreArithmeticLePred110 m) (k + 1) =
          (matrixMatrixDef_28 M N π k).updateCol IsCoreArithmeticLePred110 fun a => M a j := by
        ext a i
        by_cases hi : i = IsCoreArithmeticLePred110
        · subst hi
          simp [matrixMatrixDef_28, h_le_hyp_916, hm]
        · rw [updateCol_ne hi]
          simp only [matrixMatrixDef_28, of_apply]
          have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
          by_cases hlt : (i : ℕ) < k
          · simp [hlt, show (i : ℕ) < k + 1 by omega, h_step_hyp_50286 i hlt]
          · simp [hlt, show ¬ (i : ℕ) < k + 1 by omega]
      rw [heq]
      exact hj

theorem combinatorics_graph_eq_lem_2408 : MatrixDetStruct20 := by
  intro K _ s M N hM hN
  obtain ⟨π, hπ⟩ := det_ne_zero_of_matrix_lem_10 M N hM hN s le_rfl
  refine ⟨π, fun k => ?_⟩
  change (matrixMatrixDef_28 M N π k).det ≠ 0
  rcases le_or_gt k s with hk | hk
  · exact hπ k hk
  · have heq : matrixMatrixDef_28 M N π k = matrixMatrixDef_28 M N π s := by
      ext a i
      simp [matrixMatrixDef_28, lt_trans i.isLt hk]
    rw [heq]
    exact hπ s le_rfl

end Arithmetic2.V.ArtinGaloisNs3096
