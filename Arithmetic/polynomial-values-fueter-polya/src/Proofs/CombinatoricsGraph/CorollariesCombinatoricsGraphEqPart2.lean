module
public import Proofs.CoreArithmetic.CorollariesMatrixZmodMatrixPart3

@[expose] public section

namespace Corollaries

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem combinatorics_graph_eq_of_matrix_zmod_lem_16 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodMatrixDef_16 X Y = X 0 0 * Y 1 1 - X 0 1 * Y 1 0 - X 1 0 * Y 0 1 + X 1 1 * Y 0 0 := by
  unfold matrixZmodMatrixDef_16
  rw [Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem matrix_zmod_eq_lem_26 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrixZmodMatrixDef_16 X Y = matrixZmodMatrixDef_16 Y X := by
  rw [combinatorics_graph_eq_of_matrix_zmod_lem_16, combinatorics_graph_eq_of_matrix_zmod_lem_16]
  ring

theorem matrix_linear_eq_lem_2062 (X X' Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodMatrixDef_16 (X + X') Y = matrixZmodMatrixDef_16 X Y + matrixZmodMatrixDef_16 X' Y := by
  simp only [combinatorics_graph_eq_of_matrix_zmod_lem_16, Matrix.add_apply]
  ring

theorem combinatorics_graph_eq_of_matrix_zmod_lem_12 (X Y Y' : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodMatrixDef_16 X (Y + Y') = matrixZmodMatrixDef_16 X Y + matrixZmodMatrixDef_16 X Y' := by
  simp only [combinatorics_graph_eq_of_matrix_zmod_lem_16, Matrix.add_apply]
  ring

theorem combinatorics_graph_eq_of_matrix_zmod_lem_32 (c : ZMod p) (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodMatrixDef_16 X (c • Y) = c * matrixZmodMatrixDef_16 X Y := by
  simp only [combinatorics_graph_eq_of_matrix_zmod_lem_16, Matrix.smul_apply, smul_eq_mul]
  ring

theorem matrix_zmod_exists_lem_4 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrixZmodMatrixDef_16 X 0 = 0 := by
  simp [combinatorics_graph_eq_of_matrix_zmod_lem_16]

theorem combinatorics_graph_exists_of_matrix_zmod_lem {W : Matrix (Fin 2) (Fin 2) (ZMod p)} (hW : W ≠ 0) :
    ∃ Y, matrixZmodMatrixDef_16 Y W ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  apply hW
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [combinatorics_graph_eq_of_matrix_zmod_lem_16] using h !![0, 0; 0, 1]
  · simpa [combinatorics_graph_eq_of_matrix_zmod_lem_16] using h !![0, 0; 1, 0]
  · simpa [combinatorics_graph_eq_of_matrix_zmod_lem_16] using h !![0, 1; 0, 0]
  · simpa [combinatorics_graph_eq_of_matrix_zmod_lem_16] using h !![1, 0; 0, 0]

theorem zmod_eq_zero_of_sum_lem_16 (W : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ Y, ZMod.stdAddChar (matrixZmodMatrixDef_16 Y W) = if W = 0 then (p : ℂ) ^ 4 else 0 := by
  split_ifs with hW
  · subst hW
    simp only [matrix_zmod_exists_lem_4, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    change ((Fintype.card (Fin 2 → Fin 2 → ZMod p) : ℕ) : ℂ) = _
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  · have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    obtain ⟨Y₀, h_mem_hyp_3916⟩ := combinatorics_graph_exists_of_matrix_zmod_lem hW
    let f : Matrix (Fin 2) (Fin 2) (ZMod p) →+ ZMod p :=
      { toFun := fun Y => matrixZmodMatrixDef_16 Y W
        map_zero' := by rw [matrix_zmod_eq_lem_26, matrix_zmod_exists_lem_4]
        map_add' := fun Y Y' => matrix_linear_eq_lem_2062 Y Y' W }
    have hψ : ZMod.stdAddChar.compAddMonoidHom f ≠ 1 := by
      intro h
      have h1 := congrArg (fun ψ : AddChar _ ℂ => ψ Y₀) h
      simp only [AddChar.compAddMonoidHom_apply, AddChar.one_apply] at h1
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h1
      exact h_mem_hyp_3916 (ZMod.injective_stdAddChar h1)
    exact AddChar.sum_eq_zero_of_ne_one hψ

end Corollaries
