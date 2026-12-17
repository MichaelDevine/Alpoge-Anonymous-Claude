import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56

namespace aux_sym_5167.AuxNs436

open Matrix

namespace AuxNs226

variable {F : Type} [Field F] {m s : ℕ}

lemma aux_ne_lem_234 (b : Fin s) (i : Fin m) : Fin.natAdd m b ≠ Fin.castAdd s i := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h'
  have := i.isLt
  omega

def aux_decl_325 (k : Fin m) (c : Fin s → F) : Fin (m + s) → F :=
  Fin.addCases (fun i => if i = k then 1 else 0) c

lemma sum_eq_of_matrix_lem_11 (k : Fin m) (c : Fin s → F) (M : Matrix (Fin (m + s)) (Fin (m + s)) F) :
    ∑ j, aux_decl_325 k c j • M j = M (Fin.castAdd s k) + ∑ a, c a • M (Fin.natAdd m a) := by
  rw [Fin.sum_univ_add]
  simp [aux_decl_325, ite_smul, Finset.sum_ite_eq']

lemma aux_eq_lem_8065 (k : Fin m) (c : Fin s → F) : aux_decl_325 k c (Fin.castAdd s k) = 1 := by
  simp [aux_decl_325]

lemma det_sum_eq_of_matrix_lem (k : Fin m) (c : Fin s → F) (M : Matrix (Fin (m + s)) (Fin (m + s)) F) :
    (M.updateRow (Fin.castAdd s k) (M (Fin.castAdd s k) + ∑ a, c a • M (Fin.natAdd m a))).det = M.det := by
  rw [← sum_eq_of_matrix_lem_11, det_updateRow_sum, aux_eq_lem_8065, one_smul]

lemma det_eq_of_matrix_lem_21 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n F) (i : n)
    (h : ∀ j, j ≠ i → M i j = 0) : M.det = M i i * (M.updateCol i (Pi.single i 1)).det := by
  set v : n → F := fun r => if r = i then 0 else M r i
  have hM : M.det = (M.updateCol i (Pi.single i (M i i) + v)).det := by
    congr 1
    ext r j
    by_cases hj : j = i
    · subst hj
      by_cases hr : r = j
      · subst hr; simp [v]
      · simp [v, hr, Pi.single_apply]
    · simp [updateCol_ne hj]
  have h0 : (M.updateCol i v).det = 0 := by
    refine det_eq_zero_of_row_eq_zero i fun j => ?_
    by_cases hj : j = i
    · subst hj; simp [v]
    · simp [updateCol_ne hj, h j hj]
  have hs : Pi.single i (M i i) = M i i • (Pi.single i 1 : n → F) := by
    ext r; by_cases hr : r = i <;> simp [Pi.single_apply, hr]
  rw [hM, det_updateCol_add, h0, add_zero, hs, det_updateCol_smul]

end AuxNs226

open AuxNs226 in
theorem aux_lem_18825 : AuxNs226 := by
  intro F _ m s k d M c hd aux_sym_10077
  set aux_sym_3549 := Fin.castAdd s k
  set M' := M.updateRow aux_sym_3549 (M aux_sym_3549 + ∑ a, c a • M (Fin.natAdd m a))
  have hcol : ∀ i ≠ k, ∀ r, M' r (Fin.castAdd s i) = if r = Fin.castAdd s i then d i else 0 := by
    intro i hi r
    by_cases hr : r = aux_sym_3549
    · subst hr
      have aux_sym_8036 : aux_sym_3549 ≠ Fin.castAdd s i := fun h => hi (Fin.castAdd_injective _ _ h).symm
      simp only [M', updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hd i hi, aux_sym_8036,
        if_false]
      simp [aux_ne_lem_234]
    · simp [M', updateRow_ne hr, hd i hi]
  have h_step_39262 : ∀ j, j ≠ aux_sym_3549 → M' aux_sym_3549 j = 0 := by
    intro j hj
    refine Fin.addCases (fun i hi => ?_) (fun b _ => ?_) j hj
    · have hik : i ≠ k := fun h => hi (by rw [h])
      rw [hcol i hik, if_neg hi.symm]
    · simpa [M', Finset.sum_apply] using aux_sym_10077 b
  have h_step_3248 : M' aux_sym_3549 aux_sym_3549 = M aux_sym_3549 aux_sym_3549 + ∑ a, c a * M (Fin.natAdd m a) aux_sym_3549 := by
    simp [M', Finset.sum_apply]
  rw [← det_sum_eq_of_matrix_lem k c M, det_eq_of_matrix_lem_21 M' aux_sym_3549 h_step_39262, h_step_3248]
  set M'' := M'.updateCol aux_sym_3549 (Pi.single aux_sym_3549 1)
  rw [← det_submatrix_equiv_self finSumFinEquiv M'', ← fromBlocks_toBlocks (M''.submatrix _ _)]
  have h21 : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ = 0 := by
    ext b i
    by_cases hi : i = k
    · subst hi; simp [M'', toBlocks₂₁, aux_sym_3549, Pi.single_apply, aux_ne_lem_234]
    · have aux_sym_8036 : Fin.castAdd s i ≠ aux_sym_3549 := fun h => hi (Fin.castAdd_injective _ _ h)
      simp [M'', toBlocks₂₁, updateCol_ne aux_sym_8036, hcol i hi, aux_ne_lem_234]
  have h_step_11541 : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁ =
      diagonal fun i => if i = k then 1 else d i := by
    ext r i
    by_cases hi : i = k
    · subst hi; by_cases hr : r = i <;> simp [M'', toBlocks₁₁, aux_sym_3549, Pi.single_apply, hr, diagonal_apply]
    · have aux_sym_8036 : Fin.castAdd s i ≠ aux_sym_3549 := fun h => hi (Fin.castAdd_injective _ _ h)
      by_cases hr : r = i
      · subst hr; simp [M'', toBlocks₁₁, updateCol_ne aux_sym_8036, hcol r hi, diagonal_apply, hi]
      · simp [M'', toBlocks₁₁, updateCol_ne aux_sym_8036, hcol i hi, diagonal_apply, hr]
  have h_step_11716 : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ = M.submatrix (Fin.natAdd m) (Fin.natAdd m) := by
    ext a b
    have hb : Fin.natAdd m b ≠ aux_sym_3549 := aux_ne_lem_234 _ _
    have ha : Fin.natAdd m a ≠ aux_sym_3549 := aux_ne_lem_234 _ _
    simp [M'', M', toBlocks₂₂, updateCol_ne hb, updateRow_ne ha]
  rw [h21, det_fromBlocks_zero₂₁, h_step_11541, h_step_11716, det_diagonal,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), if_pos rfl, one_mul,
    Finset.prod_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)]
  ring

end aux_sym_5167.AuxNs436
