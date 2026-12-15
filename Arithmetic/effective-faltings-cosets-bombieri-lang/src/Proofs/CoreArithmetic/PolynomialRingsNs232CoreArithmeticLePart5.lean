import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLePart7

namespace Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 Arithmetic2.E.CoreArithmeticNs3956

theorem core_arithmetic_le_lem_1358 (hD : IsCoreArithmeticLePred172) (hK : IsSchemesCurvesPropPred32) (hS : CoreArithmeticNs3996) (hT : IsCoreArithmeticLePred240)
    (hB : CoreArithmeticNs2136) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ) :
    coreArithmeticDef_2246 d q t ≤ AbcStatement.tower 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) := by
  have h := hD d q t hq
  exact (hT d q t hq (hS d q t hq h (hK d q t hq h))).trans (core_arithmetic_le_lem_5722 9 (hB d q t))

theorem core_arithmetic_prop_lem_282 (hD : IsCoreArithmeticLePred172) (hK : IsSchemesCurvesPropPred32) (hS : CoreArithmeticNs3996) (hT : IsCoreArithmeticLePred240)
    (hB : CoreArithmeticNs2136) (hM : CoreArithmeticNs1762) {q : ℕ} (hq : 3 ≤ q) (d t : ℕ)
    (hF : MvpolyPolyFinrankStruct38 d q (1 / (t + 1)) (coreArithmeticDef_2246 d q t)) :
    MvpolyPolyFinrankStruct38 d q (1 / (t + 1)) (AbcStatement.tower 9 (d + 50 * (q + 6) ^ 2 * (t + 2)) : ℕ) :=
  hM _ _ _ _ _ (Nat.cast_le.2 (core_arithmetic_le_lem_1358 hD hK hS hT hB hq d t)) hF

end Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
