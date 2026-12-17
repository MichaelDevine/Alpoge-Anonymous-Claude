module

public import Proofs.Measure.MeasureMatrixDetLe7
public import Proofs.Measure.MeasureMatrixEventuallyMem2
public import Proofs.Matrix.MatrixFilterLogEq
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq6
public import Proofs.Measure.MeasureMatrixSubmoduleIff2

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.MatrixLogNs

open aux_sym_4249 aux_sym_4249.aux_sym_279 Matrix

variable {A : aux_sym_279} (d : AuxNs273 A) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem matrix_log_eq_lem {U : ι → A.M.Sub Unit} (hU : ∀ i, A.AuxNs457 (U i)) (w : ι → ℚ)
    (hw : ∀ i, w i ≠ 0) :
    d.matrixLogDef_4 (aux_sym_10033.aux_sym_3244 U) (Matrix.diagonal w) = ∑ i, aux_sym_3844.aux_sym_6360 (M := A.M) (U i) * Real.log |(w i : ℝ)| := by
  classical
  set e : Unit × ι ≃ ι := Equiv.uniqueProd ι Unit with he
  set t : ι → Matrix Unit Unit ℚ := fun j => w j • (1 : Matrix Unit Unit ℚ) with ht
  have hdiag : Matrix.diagonal w = (Matrix.blockDiagonal t).submatrix e.symm e.symm := by
    ext i i'
    by_cases h : i = i'
    · subst h
      simp [he, ht, Matrix.blockDiagonal_apply]
    · simp [he, ht, Matrix.blockDiagonal_apply, Matrix.diagonal_apply_ne _ h, h]
  rw [aux_sym_279.AuxNs4840.aux_eq_lem_5026, hdiag, d.eq_of_matrix_lem_158 e e (aux_sym_279.aux_lem_31152 hU) (Matrix.blockDiagonal t),
    AuxNs2728.matrix_sum_eq_lem_9 d hU t]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ht, d.log_eq_of_matrix_lem_2 (hU j) 1 (hw j), d.matrix_eq_zero_lem_4 (hU j), AuxStruct26.Sub.aux_lem_78, zero_add]

end aux_sym_10207.aux_sym_4778.MatrixLogNs
