module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart19
public import Proofs.MatrixLinear.PlacedTensorLiouvilleSubmoduleMatrixSumPart3
public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs876

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 Matrix

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem matrix_sum_eq_lem_28 {U : ι → A.M.Sub Unit} (hU : ∀ i, A.ConvexMeasureNs104 (U i)) (w : ι → ℚ)
    (hw : ∀ i, w i ≠ 0) :
    d.matrixDef_868 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) (Matrix.diagonal w) = ∑ i, ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (U i) * Real.log |(w i : ℝ)| := by
  classical
  set e : Unit × ι ≃ ι := Equiv.uniqueProd ι Unit with he
  set t : ι → Matrix Unit Unit ℚ := fun j => w j • (1 : Matrix Unit Unit ℚ) with ht
  have hdiag : Matrix.diagonal w = (Matrix.blockDiagonal t).submatrix e.symm e.symm := by
    ext i i'
    by_cases h : i = i'
    · subst h
      simp [he, ht, Matrix.blockDiagonal_apply]
    · simp [he, ht, Matrix.blockDiagonal_apply, Matrix.diagonal_apply_ne _ h, h]
  rw [MatrixLinearNs110.MatrixLinearNs1942.matrix_linear_eq_lem_4232, hdiag, d.matrix_linear_eq_of_matrix_lem_244 e e (MatrixLinearNs110.convex_measure_prop_lem_1702 hU) (Matrix.blockDiagonal t),
    CoreArithmeticNs1568.sum_eq_of_matrix_lem_102 d hU t]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ht, d.matrix_linear_eq_of_matrix_lem_562 (hU j) 1 (hw j), d.matrix_eq_zero_lem_36 (hU j), CoreArithmeticNs170.Sub.matrix_eq_lem, zero_add]

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs876
