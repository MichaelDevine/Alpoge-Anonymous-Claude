module
public import Proofs.PowerSeries.PowerSeriesMatrixDet3

@[expose] public section

namespace AuxNs3019

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_matrix_zmod_lem_48 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixTraceZmodDef_2 X Y = X 0 0 * Y 1 1 - X 0 1 * Y 1 0 - X 1 0 * Y 0 1 + X 1 1 * Y 0 0 := by
  unfold matrixTraceZmodDef_2
  rw [Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem eq_of_matrix_zmod_lem_42 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrixTraceZmodDef_2 X Y = matrixTraceZmodDef_2 Y X := by
  rw [eq_of_matrix_zmod_lem_48, eq_of_matrix_zmod_lem_48]
  ring

theorem aux_eq_lem_2566 (X X' Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixTraceZmodDef_2 (X + X') Y = matrixTraceZmodDef_2 X Y + matrixTraceZmodDef_2 X' Y := by
  simp only [eq_of_matrix_zmod_lem_48, Matrix.add_apply]
  ring

theorem eq_of_matrix_zmod_lem_32 (X Y Y' : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixTraceZmodDef_2 X (Y + Y') = matrixTraceZmodDef_2 X Y + matrixTraceZmodDef_2 X Y' := by
  simp only [eq_of_matrix_zmod_lem_48, Matrix.add_apply]
  ring

theorem eq_of_matrix_zmod_lem_69 (c : ZMod p) (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixTraceZmodDef_2 X (c • Y) = c * matrixTraceZmodDef_2 X Y := by
  simp only [eq_of_matrix_zmod_lem_48, Matrix.smul_apply, smul_eq_mul]
  ring

theorem eq_zero_of_matrix_zmod_lem_4 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrixTraceZmodDef_2 X 0 = 0 := by
  simp [eq_of_matrix_zmod_lem_48]

theorem ne_zero_of_matrix_zmod_lem_4 {W : Matrix (Fin 2) (Fin 2) (ZMod p)} (hW : W ≠ 0) :
    ∃ Y, matrixTraceZmodDef_2 Y W ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  apply hW
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [eq_of_matrix_zmod_lem_48] using h !![0, 0; 0, 1]
  · simpa [eq_of_matrix_zmod_lem_48] using h !![0, 0; 1, 0]
  · simpa [eq_of_matrix_zmod_lem_48] using h !![0, 1; 0, 0]
  · simpa [eq_of_matrix_zmod_lem_48] using h !![1, 0; 0, 0]

theorem zmod_complex_eq_zero_lem_7 (W : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ Y, ZMod.stdAddChar (matrixTraceZmodDef_2 Y W) = if W = 0 then (p : ℂ) ^ 4 else 0 := by
  split_ifs with hW
  · subst hW
    simp only [eq_zero_of_matrix_zmod_lem_4, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    change ((Fintype.card (Fin 2 → Fin 2 → ZMod p) : ℕ) : ℂ) = _
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  · have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    obtain ⟨Y₀, h_step_50514⟩ := ne_zero_of_matrix_zmod_lem_4 hW
    let f : Matrix (Fin 2) (Fin 2) (ZMod p) →+ ZMod p :=
      { toFun := fun Y => matrixTraceZmodDef_2 Y W
        map_zero' := by rw [eq_of_matrix_zmod_lem_42, eq_zero_of_matrix_zmod_lem_4]
        map_add' := fun Y Y' => aux_eq_lem_2566 Y Y' W }
    have hψ : ZMod.stdAddChar.compAddMonoidHom f ≠ 1 := by
      intro h
      have h1 := congrArg (fun ψ : AddChar _ ℂ => ψ Y₀) h
      simp only [AddChar.compAddMonoidHom_apply, AddChar.one_apply] at h1
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h1
      exact h_step_50514 (ZMod.injective_stdAddChar h1)
    exact AddChar.sum_eq_zero_of_ne_one hψ

end AuxNs3019
