import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticNs2616

namespace Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 Arithmetic2.E.CoreArithmeticNs3956 Arithmetic2.TowerConstants

theorem core_arithmetic_le_lem_2326 (hD : IsCoreArithmeticLePred172) (hK : IsSchemesCurvesPropPred32) (hS : CoreArithmeticNs3996) (hB : CoreArithmeticNs2136)
    (hA : CoreArithmeticNs3262) (hT : CoreArithmeticNs3044) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    coreArithmeticDef_658 coreArithmeticDef_2280 d q t ≤ AbcStatement.tower 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) := by
  have h := hD d q t hq
  refine (hT d q t hq h (hA d q t hq h) (hS d q t hq h (hK d q t hq h))).trans (core_arithmetic_le_lem_5722 3 ?_)
  have := hB d q t
  omega

theorem core_arithmetic_prop_lem_3066 (hD : IsCoreArithmeticLePred172) (hK : IsSchemesCurvesPropPred32) (hS : CoreArithmeticNs3996) (hB : CoreArithmeticNs2136) (hM : CoreArithmeticNs1762)
    (hF : CoreArithmeticNs2616) (hA : CoreArithmeticNs3262) (hT : CoreArithmeticNs3044) (hC : IsCoreArithmeticPropPred82 PolynomialRingsNs32 coreArithmeticDef_2280) {q : ℕ}
    (hq : 3 ≤ q) (d t : ℕ) :
    MvpolyPolyFinrankStruct38 d q (1 / (t + 1)) (AbcStatement.tower 3 (4 * (d + 50 * (q + 6) ^ 2 * (t + 2))) : ℕ) :=
  hM _ _ _ _ _ (Nat.cast_le.2 (core_arithmetic_le_lem_2326 hD hK hS hB hA hT hq d t)) (hF _ hC d q t hq)

end Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
