import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart10
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart57
import Proofs.CoreArithmetic.AbelianHeightsAbsEq1532
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart11
import Proofs.CoreArithmetic.AbelianHeightsSumEq28
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart51
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart33
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart6
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart55
import Proofs.CoreArithmetic.AbelianHeightsSumExpAbs
import Proofs.CoreArithmetic.AbelianHeightsCardLe422
import Proofs.CoreArithmetic.AbelianHeightsExpLe6
import Proofs.MatrixLinear.AbelianHeightsZmodIffMatrixPart2
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticMatrix
import Proofs.CoreArithmetic.AbelianHeightsAbsLe970
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart4
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart6
import Proofs.CoreArithmetic.AbelianHeightsAbsLe140
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart2
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticDvd


namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_eq_lem_2198 : IsCoreArithmeticLePred136 :=
  core_arithmetic_prop_lem_732 core_arithmetic_lt_lem_146

theorem core_arithmetic_lt_lem_748 : IsCoreArithmeticLePred230 :=
  core_arithmetic_prop_lem_2938 core_arithmetic_exists_lem_1156
    core_arithmetic_prop_lem_3726

theorem core_arithmetic_lt_lem_668 :
    ∀ g : ℕ, 0 < 4 ∧ CoreArithmeticNs3868.IsContMatrixAbsExistsPred g 2 4 :=
  core_arithmetic_lt_lem_504 core_arithmetic_exists_lem_1156
    core_arithmetic_prop_lem_3726

theorem core_arithmetic_prop_lem_1100 (hInj : IsMatrixExistsPred188)
    (hnz : IsMatrixNeZeroPred4) : IsCoreArithmeticEqPred1154 :=
  core_arithmetic_prop_lem_2174 core_arithmetic_le_lem_1176 matrix_det_eq_lem_76
    core_arithmetic_eq_lem_1152 core_arithmetic_eq_lem_354 hInj hnz

theorem core_arithmetic_lt_lem_12 (hInj : IsMatrixExistsPred188)
    (hnz : IsMatrixNeZeroPred4) :
    ∀ g : ℕ, 0 < 12 ∧ CoreArithmeticNs3868.IsMatrixDetLtPred4 g 12 :=
  core_arithmetic_lt_lem_250 core_arithmetic_le_lem_1176 matrix_det_eq_lem_76
    core_arithmetic_eq_lem_1152 core_arithmetic_eq_lem_354 hInj hnz

theorem core_arithmetic_eq_lem_18994 : IsCoreArithmeticLePred86 :=
  core_arithmetic_prop_lem_3736 core_arithmetic_le_lem_1940 abs_eq_lem_1532 exp_abs_eq_lem_14
    core_arithmetic_le_lem_2190 core_arithmetic_eq_lem_6360 abs_eq_lem_1362
    core_arithmetic_le_lem_3678 core_arithmetic_eq_lem_22166 core_arithmetic_lt_lem_682
    core_arithmetic_eq_lem_9114 core_arithmetic_lt_lem_92 core_arithmetic_le_lem_4186

end Arithmetic2.AbelianHeights

