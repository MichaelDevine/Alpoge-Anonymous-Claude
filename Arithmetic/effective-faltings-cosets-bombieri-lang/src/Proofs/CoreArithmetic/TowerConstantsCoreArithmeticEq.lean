import Proofs.CoreArithmetic.TowerConstantsCoreArithmeticEqPart2
import Proofs.PolynomialRings.TowerConstantsCardLe770
import Proofs.CoreArithmetic.TowerConstantsMatrixLinear1236
import Proofs.CoreArithmetic.TowerConstantsCoreArithmeticLt
import Proofs.CoreArithmetic.TowerConstantsCoreArithmeticLe
import Proofs.CoreArithmetic.TowerConstantsCoreArithmeticLePart2
import Proofs.CoreArithmetic.Sized2CoreArithmeticEqPart2

namespace Arithmetic2.TowerConstants
open AbcStatement

theorem core_arithmetic_eq_lem_9162 (d t : ℕ) : ArtinGaloisNs1958 d (1 / (t + 1)) (coreArithmeticDef_1928 d t) ∧
    coreArithmeticDef_1928 d t < tower 3 (10 ^ 5 * 2 ^ d * (t + 2)) :=
  core_arithmetic_lt_lem_100 ConstantTuple.Sized2.core_arithmetic_eq_lem_6700 polynomial_rings_eq_lem_1614 matrixLinearDef_1236 (core_arithmetic_prop_lem_2096 core_arithmetic_eq_lem_648) d t

theorem core_arithmetic_eq_lem_14688 (d t : ℕ) : ArtinGaloisNs1958 d (1 / (t + 1)) (tower 3 (10 ^ 5 * 2 ^ d * (t + 2)) : ℕ) :=
  fun F _ _ hF x h0 h1 => ((core_arithmetic_eq_lem_9162 d t).1 F hF x h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (core_arithmetic_eq_lem_9162 d t).2.le) (zero_le_one.trans (WittSubspaceNs70.discr_abs_le_lem_18 F))))

theorem core_arithmetic_le_lem_3326 (n : ℕ) : NaturalInequalityAt (1 / (n + 1)) (tower 4 (2 * 10 ^ 5 * (n + 2)) : ℕ) :=
  core_arithmetic_prop_lem_2388 ConstantTuple.Sized2.core_arithmetic_eq_lem_6700 polynomial_rings_eq_lem_1614 matrixLinearDef_1236 (core_arithmetic_prop_lem_2096 core_arithmetic_eq_lem_648) core_arithmetic_eq_lem_19978 n

end Arithmetic2.TowerConstants
