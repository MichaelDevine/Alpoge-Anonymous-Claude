import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLePart7

namespace Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232

private theorem core_arithmetic_le_lem_6320 {k n : ℕ} (h : 2 * k ≤ n) :
    2 * (4 ^ k - 1) ≤ 2 ^ (n + 1) := by
  have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  have hle : 2 ^ (2 * k) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
  rw [pow_succ]
  omega

theorem core_arithmetic_le_lem_6300 : IsCoreArithmeticLePred172 := by
  intro d q t _
  unfold coreArithmeticDef_2128 coreArithmeticDef_1282 WittSubspaceNs82.CoreArithmeticNs156.wittSubspaceDef_748 WittSubspaceNs82.CoreArithmeticNs156.wittSubspaceDef_62
  calc 2 * (4 ^ ((coreArithmeticDef_1816 q t + (q + 4) + 1) / 2) - 1)
      ≤ 2 ^ (coreArithmeticDef_1816 q t + q + 5 + 1) := core_arithmetic_le_lem_6320 (by omega)
    _ ≤ 2 ^ (d + q + coreArithmeticDef_1816 q t + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)

end Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
