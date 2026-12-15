module
public import Proofs.CoreArithmetic.CoreArithmeticNs156CoreArithmeticNs1556

@[expose] public section

namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

namespace CoreArithmeticNs1556

theorem core_arithmetic_le_lem_244 (q : ℕ) : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self

end CoreArithmeticNs1556

theorem core_arithmetic_eq_lem_13274 : CoreArithmeticNs1556 := by
  intro q
  have h := CoreArithmeticNs1556.core_arithmetic_le_lem_244 q
  unfold wittSubspaceDef_62 wittSubspaceDef_584
  constructor
  · calc 8 * (q + 1) * 2 = 16 * (q + 1) := by ring
      _ ≤ 16 * 2 ^ q := Nat.mul_le_mul_left 16 h
      _ = 2 ^ (q + 4) := by ring
  · calc 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((q + 4 + 1) * 2) = (q + 1) * 2 ^ (2 * q + 16) := by ring
      _ ≤ 2 ^ q * 2 ^ (2 * q + 16) := Nat.mul_le_mul_right _ h
      _ = 2 ^ (3 * q + 16) := by ring

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
