import Proofs.CoreArithmetic.CoreArithmeticNs128MatrixLinear1236
import Proofs.CoreArithmetic.CoreArithmeticNs128CoreArithmeticEq
import Proofs.PolynomialRings.CoreArithmeticNs128CoreArithmeticLt
import Proofs.CoreArithmetic.CoreArithmeticNs128CoreArithmeticLe
import Proofs.CoreArithmetic.PolynomialRingsNs1018PrimeAbsLt
import Proofs.CoreArithmetic.PolynomialRingsNs1018CoreArithmeticLt
import Proofs.PolynomialRings.TowerConstantsCardLe770

namespace Arithmetic2.CoreArithmeticNs128
open E PolynomialRingsNs1992

section
variable (hS : IsMvpolyPolyPrimeLePred4 abelianHeightsDef_770) (hL : CoreArithmeticNs4020.IsLogLePred72)
include hS hL

theorem core_arithmetic_le_lem_4150 : TowerConstants.IsCoreArithmeticPropPred82 PolynomialRingsNs32 coreArithmeticDef_2280 :=
  TowerConstants.polynomial_rings_eq_lem_1614 _ (ConstantTuple.PolynomialRingsNs1018.core_arithmetic_eq_lem_18608 ConstantTuple.PolynomialRingsNs1018.core_arithmetic_eq_lem_18774 hS _ (witt_subspace_le_lem_1042 (coreArithmeticDef_2498 hL)))

variable (hC : IsMvpolyPolyCardExistsPred34 CoreArithmeticNs156.coreArithmeticDef_32 CoreArithmeticNs156.coreArithmeticDef_260 mvpolyPolyDef_960)
include hC

theorem core_arithmetic_prop_lem_1098 (d t : ℕ) : AbcStatement.ArtinGaloisNs1958 d (1 / (t + 1)) (coreArithmeticDef_922 coreArithmeticDef_2280 d t) :=
  matrixLinearDef_1236 hC _ (core_arithmetic_le_lem_4150 hS hL) d t

theorem core_arithmetic_eq_lem_24154 (n : ℕ) : AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (10 ^ 6 * (n + 2)) : ℕ) := by
  have e : 5 * 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1 = 10 ^ 6 * (n + 2) := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    ring
  have h := core_arithmetic_eq_lem_19978 n _ _ (core_arithmetic_eq_lem_20278 1 n) (core_arithmetic_prop_lem_1098 hS hL hC 1 n)
  rwa [e] at h
end

end Arithmetic2.CoreArithmeticNs128
