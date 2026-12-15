module
public import Proofs.AbelianHeights.MvpolyPoly1396
public import Proofs.MatrixLinear.AbelianHeightsCardEq
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart10
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart24

@[expose] public section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_eq_lem_13570 : IsMatrixLinearExistsPred362 := core_arithmetic_eq_lem_24528 core_arithmetic_eq_lem_23646

theorem core_arithmetic_eq_lem_7654 : IsAbelianHeightsExistsPred138 :=
  abelian_heights_exists_lem_108 (matrix_linear_eq_lem_3612 core_arithmetic_eq_lem_23646)
    (matrix_linear_eq_lem_3252 core_arithmetic_eq_lem_13570)

end Arithmetic2.AbelianHeights
