import Proofs.PolynomialRings.MatrixLinearNs136ArtinGalois50

namespace Arithmetic2.MatrixLinearNs136

open Matrix

namespace CoreArithmeticNs110

variable {F : Type} [Field F] {m s : ℕ}

lemma core_arithmetic_ne_lem_218 (b : Fin s) (i : Fin m) : Fin.natAdd m b ≠ Fin.castAdd s i := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h'
  have := i.isLt
  omega

def coeffDef_2 (k : Fin m) (c : Fin s → F) : Fin (m + s) → F :=
  Fin.addCases (fun i => if i = k then 1 else 0) c

lemma sum_eq_of_matrix_lem_56 (k : Fin m) (c : Fin s → F) (M : Matrix (Fin (m + s)) (Fin (m + s)) F) :
    ∑ j, coeffDef_2 k c j • M j = M (Fin.castAdd s k) + ∑ a, c a • M (Fin.natAdd m a) := by
  rw [Fin.sum_univ_add]
  simp [coeffDef_2, ite_smul, Finset.sum_ite_eq']

lemma matrix_det_sum_eq_lem_16 (k : Fin m) (c : Fin s → F) : coeffDef_2 k c (Fin.castAdd s k) = 1 := by
  simp [coeffDef_2]

lemma det_sum_eq_of_matrix_lem_2 (k : Fin m) (c : Fin s → F) (M : Matrix (Fin (m + s)) (Fin (m + s)) F) :
    (M.updateRow (Fin.castAdd s k) (M (Fin.castAdd s k) + ∑ a, c a • M (Fin.natAdd m a))).det = M.det := by
  rw [← sum_eq_of_matrix_lem_56, det_updateRow_sum, matrix_det_sum_eq_lem_16, one_smul]

lemma det_eq_of_matrix_lem_138 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n F) (i : n)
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

end CoreArithmeticNs110

open CoreArithmeticNs110 in
theorem core_arithmetic_eq_lem_14544 : CoreArithmeticNs110 := by
  intro F _ m s k d M c hd artin_galois_le_lem_3434
  set coreArithmeticDef_926 := Fin.castAdd s k
  set M' := M.updateRow coreArithmeticDef_926 (M coreArithmeticDef_926 + ∑ a, c a • M (Fin.natAdd m a))
  have hcol : ∀ i ≠ k, ∀ r, M' r (Fin.castAdd s i) = if r = Fin.castAdd s i then d i else 0 := by
    intro i hi r
    by_cases hr : r = coreArithmeticDef_926
    · subst hr
      have coeff_ne_zero_of_val_lem : coreArithmeticDef_926 ≠ Fin.castAdd s i := fun h => hi (Fin.castAdd_injective _ _ h).symm
      simp only [M', updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hd i hi, coeff_ne_zero_of_val_lem,
        if_false]
      simp [core_arithmetic_ne_lem_218]
    · simp [M', updateRow_ne hr, hd i hi]
  have h_ne_hyp_320 : ∀ j, j ≠ coreArithmeticDef_926 → M' coreArithmeticDef_926 j = 0 := by
    intro j hj
    refine Fin.addCases (fun i hi => ?_) (fun b _ => ?_) j hj
    · have hik : i ≠ k := fun h => hi (by rw [h])
      rw [hcol i hik, if_neg hi.symm]
    · simpa [M', Finset.sum_apply] using artin_galois_le_lem_3434 b
  have h_le_hyp_916 : M' coreArithmeticDef_926 coreArithmeticDef_926 = M coreArithmeticDef_926 coreArithmeticDef_926 + ∑ a, c a * M (Fin.natAdd m a) coreArithmeticDef_926 := by
    simp [M', Finset.sum_apply]
  rw [← det_sum_eq_of_matrix_lem_2 k c M, det_eq_of_matrix_lem_138 M' coreArithmeticDef_926 h_ne_hyp_320, h_le_hyp_916]
  set M'' := M'.updateCol coreArithmeticDef_926 (Pi.single coreArithmeticDef_926 1)
  rw [← det_submatrix_equiv_self finSumFinEquiv M'', ← fromBlocks_toBlocks (M''.submatrix _ _)]
  have h21 : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ = 0 := by
    ext b i
    by_cases hi : i = k
    · subst hi; simp [M'', toBlocks₂₁, coreArithmeticDef_926, Pi.single_apply, core_arithmetic_ne_lem_218]
    · have coeff_ne_zero_of_val_lem : Fin.castAdd s i ≠ coreArithmeticDef_926 := fun h => hi (Fin.castAdd_injective _ _ h)
      simp [M'', toBlocks₂₁, updateCol_ne coeff_ne_zero_of_val_lem, hcol i hi, core_arithmetic_ne_lem_218]
  have h_step_hyp_13094 : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁ =
      diagonal fun i => if i = k then 1 else d i := by
    ext r i
    by_cases hi : i = k
    · subst hi; by_cases hr : r = i <;> simp [M'', toBlocks₁₁, coreArithmeticDef_926, Pi.single_apply, hr, diagonal_apply]
    · have coeff_ne_zero_of_val_lem : Fin.castAdd s i ≠ coreArithmeticDef_926 := fun h => hi (Fin.castAdd_injective _ _ h)
      by_cases hr : r = i
      · subst hr; simp [M'', toBlocks₁₁, updateCol_ne coeff_ne_zero_of_val_lem, hcol r hi, diagonal_apply, hi]
      · simp [M'', toBlocks₁₁, updateCol_ne coeff_ne_zero_of_val_lem, hcol i hi, diagonal_apply, hr]
  have h_step_hyp_13280 : (M''.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ = M.submatrix (Fin.natAdd m) (Fin.natAdd m) := by
    ext a b
    have hb : Fin.natAdd m b ≠ coreArithmeticDef_926 := core_arithmetic_ne_lem_218 _ _
    have ha : Fin.natAdd m a ≠ coreArithmeticDef_926 := core_arithmetic_ne_lem_218 _ _
    simp [M'', M', toBlocks₂₂, updateCol_ne hb, updateRow_ne ha]
  rw [h21, det_fromBlocks_zero₂₁, h_step_hyp_13094, h_step_hyp_13280, det_diagonal,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), if_pos rfl, one_mul,
    Finset.prod_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)]
  ring

end Arithmetic2.MatrixLinearNs136
