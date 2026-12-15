module
public import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticStruct330
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field.CoreArithmeticNs2854
open PlacedTensorLiouville

variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem core_arithmetic_eq_of_matrix_lem_782 (t : Matrix κ ι ℤ) {X Y : T.Sub ι} (h : Y ≤ X) :
    T.rel X Y = T.rel (X.map t) (Y.map t) +
      T.rel (X ⊓ (⊥ : T.Sub κ).tensorLiouvilleDef_10 t) (Y ⊓ (⊥ : T.Sub κ).tensorLiouvilleDef_10 t) := by
  rw [T.toCoreArithmeticNs3730.core_arithmetic_eq_of_matrix_lem_782 t h]
  congr 1
  refine T.toCoreArithmeticNs3730.matrix_linear_le_lem_34 ?_
  exact le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
    (le_inf inf_le_left (inf_le_right.trans inf_le_left))

theorem core_arithmetic_eq_of_matrix_lem_112 [DecidableEq ι] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : s * t = 1) (X Y : T.Sub ι) :
    T.rel (X.map t) (Y.map t) = T.rel X Y :=
  T.toCoreArithmeticNs3730.core_arithmetic_eq_of_matrix_lem_112 h X Y

end AnalyticZeroFree.Field.CoreArithmeticNs2854
