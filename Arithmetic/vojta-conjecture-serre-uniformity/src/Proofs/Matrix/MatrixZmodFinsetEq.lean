module
public import Proofs.Matrix.MatrixDetZmod4

@[expose] public section

namespace AuxNs6028

private lemma aux_eq_lem_6163 {p : ℕ} (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    (M * N).map (Int.cast : ℤ → ZMod p) = M.map Int.cast * N.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma matrix_zmod_eq_lem_3 {p : ℕ} :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod p) = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma matrix_zmod_eq_lem_16 {p : ℕ} :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) *
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma matrix_eq_lem_176 :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; -1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma matrix_eq_lem_322 :
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, -1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem eq_of_matrix_zmod_lem_33 (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (T : ℕ) :
    aux_decl_297 p (g * !![0, -1; 1, 0]) T = aux_decl_297 p g T := by
  classical
  unfold aux_decl_297
  refine Finset.card_nbij' (fun M => Matrix.of.symm (Matrix.of M * !![0, 1; -1, 0]))
    (fun M => Matrix.of.symm (Matrix.of M * !![0, -1; 1, 0])) ?_ ?_ ?_ ?_
  · intro M hM
    simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq] at hM ⊢
    obtain ⟨hb, aux_sym_6395, aux_sym_5060⟩ := hM
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hb i 0, hb i 1, neg_le, le_neg]
    · simp [Matrix.det_mul, aux_sym_6395]
    · simp only [Equiv.apply_symm_apply, aux_eq_lem_6163, aux_sym_5060, mul_assoc, matrix_zmod_eq_lem_16]
      exact mul_one g
  · intro M hM
    simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq] at hM ⊢
    obtain ⟨hb, aux_sym_6395, aux_sym_5060⟩ := hM
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hb i 0, hb i 1, neg_le, le_neg]
    · simp [Matrix.det_mul, aux_sym_6395]
    · simp only [Equiv.apply_symm_apply, aux_eq_lem_6163, aux_sym_5060, matrix_zmod_eq_lem_3]
  · intro M _
    simp only [Equiv.apply_symm_apply, Matrix.mul_assoc, matrix_eq_lem_322, Matrix.mul_one,
      Equiv.symm_apply_apply]
  · intro M _
    simp only [Equiv.apply_symm_apply, Matrix.mul_assoc, matrix_eq_lem_176, Matrix.mul_one,
      Equiv.symm_apply_apply]

end AuxNs6028
