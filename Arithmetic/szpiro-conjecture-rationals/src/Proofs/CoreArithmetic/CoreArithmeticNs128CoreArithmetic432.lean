import Proofs.CoreArithmetic.CoreArithmeticNs128CoreArithmeticLePart2
import Proofs.CoreArithmetic.PolynomialRingsNs1992CoreArithmetic22Part2
import Proofs.CoreArithmetic.AbcStatementCoreArithmeticEq

namespace Arithmetic2.CoreArithmeticNs128
open E PolynomialRingsNs1992

theorem core_arithmetic_prop_lem_432 (hL : CoreArithmeticNs4020.IsLogLePred72) (d t : ℕ) :
    AbcStatement.ArtinGaloisNs1958 d (1 / (t + 1)) (coreArithmeticDef_922 coreArithmeticDef_2280 d t) :=
  core_arithmetic_prop_lem_1098 core_arithmetic_eq_lem_14550 hL core_arithmetic_eq_lem_16144 d t

theorem core_arithmetic_prop_lem_1378 (hL : CoreArithmeticNs4020.IsLogLePred72) (n : ℕ) :
    AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (10 ^ 6 * (n + 2)) : ℕ) :=
  core_arithmetic_eq_lem_24154 core_arithmetic_eq_lem_14550 hL core_arithmetic_eq_lem_16144 n

theorem core_arithmetic_eq_lem_20998 (hL : CoreArithmeticNs4020.IsLogLePred72) : AbcStatement.IsCoreArithmeticEqPred500 ∧ AbcStatement.IsCoreArithmeticEqPred2102 :=
  ⟨core_arithmetic_prop_lem_1378 hL, fun d t F _ _ hF x h0 h1 => (core_arithmetic_prop_lem_432 hL d t F hF x h0 h1).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((core_arithmetic_eq_lem_20278 d t).le.trans
      (E.CoreArithmeticNs3956.core_arithmetic_le_lem_5722 2 (Nat.sub_le _ 1)))) (zero_le_one.trans (WittSubspaceNs70.discr_abs_le_lem_18 F))))⟩

end Arithmetic2.CoreArithmeticNs128
