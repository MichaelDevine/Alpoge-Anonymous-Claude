import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLePart5
import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLePart3
import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLePart6
import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLePart8
import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLePart2
import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLePart10
import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLePart12
import Proofs.CoreArithmetic.PolynomialRingsNs232ConvexMeasureLe
import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLePart11
import Proofs.CoreArithmetic.PolynomialRingsNs232AbsLe1172
import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLePart9
import Proofs.CoreArithmetic.CoreArithmeticNs156CoreArithmetic1692
import Proofs.CoreArithmetic.TowerConstantsCoreArithmeticEq

namespace Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82

theorem core_arithmetic_le_lem_4178 {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    coreArithmeticDef_1474 wittSubspaceDef_410 E.constantZero blockSize (CoreArithmeticNs156.wittSubspaceDef_768 q) (CoreArithmeticNs156.wittSubspaceDef_748 q) (CoreArithmeticNs156.mvpolyPolyDef_960 q) d q t ≤
      AbcStatement.tower 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) :=
  core_arithmetic_le_lem_1358 core_arithmetic_le_lem_6300 core_arithmetic_le_lem_454 core_arithmetic_eq_lem_19278 core_arithmetic_le_lem_2232 core_arithmetic_eq_lem_9928 hq d t

theorem core_arithmetic_prop_lem_2486 {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    MvpolyPolyFinrankStruct38 d q (1 / (t + 1)) (AbcStatement.tower 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) : ℕ) :=
  core_arithmetic_prop_lem_282 core_arithmetic_le_lem_6300 core_arithmetic_le_lem_454 core_arithmetic_eq_lem_19278 core_arithmetic_le_lem_2232 core_arithmetic_eq_lem_9928 coeff_eq_lem_794 hq d t (CoreArithmeticNs156.core_arithmetic_prop_lem_1692 hq d t)

theorem core_arithmetic_prop_lem_3198 {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    MvpolyPolyFinrankStruct38 d q (1 / (t + 1)) (AbcStatement.tower 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) : ℕ) :=
  core_arithmetic_prop_lem_3066 core_arithmetic_le_lem_6300 core_arithmetic_le_lem_454 core_arithmetic_eq_lem_19278 core_arithmetic_eq_lem_9928 coeff_eq_lem_794 abs_eq_lem_856 core_arithmetic_eq_lem_8576 core_arithmetic_le_lem_6678
    (TowerConstants.core_arithmetic_le_lem_4150 ConstantTuple.Sized2.core_arithmetic_eq_lem_6700 TowerConstants.polynomial_rings_eq_lem_1614 TowerConstants.matrixLinearDef_1236) hq d t

end Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
