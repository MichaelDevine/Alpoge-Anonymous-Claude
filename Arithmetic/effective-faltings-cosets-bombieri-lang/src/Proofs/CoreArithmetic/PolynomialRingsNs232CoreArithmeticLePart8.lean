import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLePart7

namespace Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 Arithmetic2.E.CoreArithmeticNs3956

private theorem core_arithmetic_le_lem_5388 (q t : ℕ) (hq : 3 ≤ q) : 20 ≤ coreArithmeticDef_1816 q t := by
  unfold coreArithmeticDef_1816 wittSubspaceDef_312
  calc (20 : ℕ) ≤ 6 * 1 * 4 * 1 := by norm_num
    _ ≤ 6 * (t + 1) * (q + 1) * (CoreArithmeticNs156.wittSubspaceDef_768 q + 1) := by gcongr <;> omega

theorem core_arithmetic_le_lem_454 : IsSchemesCurvesPropPred32 := by
  intro d q t hq hm
  have hl : coreArithmeticDef_1816 q t ≤ coreArithmeticDef_1282 d q t := by unfold coreArithmeticDef_1282; omega
  have hq' : q ≤ coreArithmeticDef_1282 d q t := by unfold coreArithmeticDef_1282; omega
  have hy : 20 ≤ coreArithmeticDef_1282 d q t := (core_arithmetic_le_lem_5388 q t hq).trans hl
  have n := @core_arithmetic_eq_lem_1576 0 (coreArithmeticDef_1282 d q t) hy
  have L : Below 0 (coreArithmeticDef_1282 d q t) 0 (coreArithmeticDef_1816 q t) := core_arithmetic_le_lem_2822 (hl.trans Nat.lt_two_pow_self.le)
  have Q : Below 0 (coreArithmeticDef_1282 d q t) 0 q := core_arithmetic_le_lem_2822 (hq'.trans Nat.lt_two_pow_self.le)
  have A : Below 0 (coreArithmeticDef_1282 d q t) 4 (CoreArithmeticNs156.wittSubspaceDef_688 q + 2) :=
    (((n 7).mul Q).add (n 39)).core_arithmetic_le_lem_78 (by unfold CoreArithmeticNs156.wittSubspaceDef_688 CoreArithmeticNs156.wittSubspaceDef_62 CoreArithmeticNs156.wittSubspaceDef_584; omega)
  have M : Below 0 (coreArithmeticDef_1282 d q t) 6 (coreArithmeticDef_2128 q t) := core_arithmetic_le_lem_2822 (by omega)
  have S : Below 0 (coreArithmeticDef_1282 d q t) 6 (2 ^ (2 * coreArithmeticDef_2128 q t)) := Nat.pow_le_pow_right two_pos hm
  have T := (n 8).mul ((M.add (n 1)).pow 2)
  exact (((((n 2).mul (T.mul (L.add A))).add (n 1)).up.core_arithmetic_eq_lem_310 S).core_arithmetic_le_lem_78
    (abs_le_lem_1944 (2 * coreArithmeticDef_2128 q t) (2 * (8 * (coreArithmeticDef_2128 q t + 1) ^ 2 * (coreArithmeticDef_1816 q t + (CoreArithmeticNs156.wittSubspaceDef_688 q + 2)))))).mono
    (by decide)

end Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
