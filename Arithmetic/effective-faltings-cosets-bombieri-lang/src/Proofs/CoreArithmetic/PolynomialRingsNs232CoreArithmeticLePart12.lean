import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLePart7

namespace Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82

namespace CoreArithmeticNs2136

theorem core_arithmetic_le_lem_612 (q t : ℕ) : coreArithmeticDef_1816 q t = 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
  simp only [coreArithmeticDef_1816, wittSubspaceDef_312, CoreArithmeticNs156.wittSubspaceDef_768, CoreArithmeticNs156.wittSubspaceDef_688, CoreArithmeticNs156.wittSubspaceDef_62, CoreArithmeticNs156.wittSubspaceDef_584]
  ring

theorem core_arithmetic_le_lem_5416 (q : ℕ) : 6 * (q + 1) * (7 * q + 41) ≤ 50 * (q + 6) ^ 2 := by
  nlinarith [Nat.zero_le q]

end CoreArithmeticNs2136

theorem core_arithmetic_eq_lem_9928 : CoreArithmeticNs2136 := by
  intro d q t
  have h1 := CoreArithmeticNs2136.core_arithmetic_le_lem_5416 q
  have h2 : (t + 1) * (6 * (q + 1) * (7 * q + 41)) ≤ (t + 1) * (50 * (q + 6) ^ 2) :=
    Nat.mul_le_mul_left _ h1
  have h3 : q + 300 ≤ 50 * (q + 6) ^ 2 := by nlinarith [Nat.zero_le q]
  rw [coreArithmeticDef_1282, CoreArithmeticNs2136.core_arithmetic_le_lem_612]
  nlinarith [h2, h3]

end Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
