import Proofs.PolynomialRings.TowerConstantsCardLePred94
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmetic2590
import Proofs.CoreArithmetic.EAbsLe2044

namespace Arithmetic2.TowerConstants

theorem core_arithmetic_eq_lem_21126 : IsCardLePred94 E.CoreArithmeticNs3364.polynomialRingsDef_366 :=
  fun _ _ hT hτ hι hn => E.CoreArithmeticNs3364.polynomial_rings_prop_of_card_lem_6 E.CoreArithmeticNs3364.core_arithmetic_prop_lem_2590 hT hτ hι hn

section
variable (hL : IsCoreArithmeticEqPred126) (hH : IsCoreArithmeticEqPred642) (hF : IsCoreArithmeticEqPred1418) (hT : CoreArithmeticNs3956)
include hL hH hF

theorem core_arithmetic_le_lem_4150 : IsCoreArithmeticPropPred82 PolynomialRingsNs32 coreArithmeticDef_2280 := hH _ (hL _ core_arithmetic_eq_lem_21126)

theorem core_arithmetic_lt_lem_110 (d t : ℕ) : AbcStatement.ArtinGaloisNs1958 d (1 / (t + 1)) (coreArithmeticDef_1928 d t) :=
  hF _ (core_arithmetic_le_lem_4150 hL hH hF) d t

include hT

theorem core_arithmetic_lt_lem_100 (d t : ℕ) : AbcStatement.ArtinGaloisNs1958 d (1 / (t + 1)) (coreArithmeticDef_1928 d t) ∧
    coreArithmeticDef_1928 d t < AbcStatement.tower 3 (10 ^ 5 * 2 ^ d * (t + 2)) :=
  ⟨core_arithmetic_lt_lem_110 hL hH hF d t, (hT d t).trans_le (E.CoreArithmeticNs3956.core_arithmetic_le_lem_5722 3 (Nat.sub_le _ _))⟩

theorem core_arithmetic_prop_lem_2388 (hN : IsCoreArithmeticLtPred10) (n : ℕ) :
    AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 4 (2 * 10 ^ 5 * (n + 2)) : ℕ) := by
  have e : 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1 = 2 * 10 ^ 5 * (n + 2) := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    ring
  have h := hN n _ _ (hT 1 n) (core_arithmetic_lt_lem_110 hL hH hF 1 n)
  rwa [e] at h

end

end Arithmetic2.TowerConstants
