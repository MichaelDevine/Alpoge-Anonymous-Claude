module
public import Proofs.CoreArithmetic.CoreArithmeticNs3522Count2

@[expose] public section

namespace CoreArithmeticNs3522

private lemma matrix_linear_eq_of_matrix_lem_536 {p : ℕ} (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    (M * N).map (Int.cast : ℤ → ZMod p) = M.map Int.cast * N.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma matrix_zmod_eq_lem_2 {p : ℕ} :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod p) = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma matrix_zmod_eq_lem_38 {p : ℕ} :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) *
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma matrix_eq_lem_1582 :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; -1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma matrix_eq_lem_2826 :
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, -1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem matrix_linear_eq_of_matrix_zmod_lem_14 (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (T : ℕ) :
    count_2 p (g * !![0, -1; 1, 0]) T = count_2 p g T := by
  classical
  unfold count_2
  refine Finset.card_nbij' (fun M => Matrix.of.symm (Matrix.of M * !![0, 1; -1, 0]))
    (fun M => Matrix.of.symm (Matrix.of M * !![0, -1; 1, 0])) ?_ ?_ ?_ ?_
  · intro M hM
    simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq] at hM ⊢
    obtain ⟨hb, diff_det_eq_of_matrix_lem_6, mvpoly_poly_coeff_eq_lem_106⟩ := hM
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hb i 0, hb i 1, neg_le, le_neg]
    · simp [Matrix.det_mul, diff_det_eq_of_matrix_lem_6]
    · simp only [Equiv.apply_symm_apply, matrix_linear_eq_of_matrix_lem_536, mvpoly_poly_coeff_eq_lem_106, mul_assoc, matrix_zmod_eq_lem_38]
      exact mul_one g
  · intro M hM
    simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq] at hM ⊢
    obtain ⟨hb, diff_det_eq_of_matrix_lem_6, mvpoly_poly_coeff_eq_lem_106⟩ := hM
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hb i 0, hb i 1, neg_le, le_neg]
    · simp [Matrix.det_mul, diff_det_eq_of_matrix_lem_6]
    · simp only [Equiv.apply_symm_apply, matrix_linear_eq_of_matrix_lem_536, mvpoly_poly_coeff_eq_lem_106, matrix_zmod_eq_lem_2]
  · intro M _
    simp only [Equiv.apply_symm_apply, Matrix.mul_assoc, matrix_eq_lem_2826, Matrix.mul_one,
      Equiv.symm_apply_apply]
  · intro M _
    simp only [Equiv.apply_symm_apply, Matrix.mul_assoc, matrix_eq_lem_1582, Matrix.mul_one,
      Equiv.symm_apply_apply]

end CoreArithmeticNs3522
