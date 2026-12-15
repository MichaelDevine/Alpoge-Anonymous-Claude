import Proofs.CoreArithmetic.CoreArithmeticNs128CoreArithmetic1198
import Proofs.CoreArithmetic.TowerConstantsCoreArithmeticLt

namespace Arithmetic2.CoreArithmeticNs128
open AbcStatement

theorem core_arithmetic_eq_lem_19978 : IsCoreArithmeticLtPred10 := by
  intro n A x hA h
  refine TowerConstants.core_arithmetic_lt_lem_902 ?_ (E.CoreArithmeticNs190.core_arithmetic_eq_lem_15312 n A h)
  have h₁ : tower 1 x + 1 ≤ tower 1 (x + 1) := E.CoreArithmeticNs3956.abs_le_lem_2044 1 x 1
  have h₂ : 2 * tower 2 x ≤ tower 2 (x + 1) :=
    calc 2 * tower 2 x = 2 ^ (tower 1 x + 1) := by rw [pow_succ, mul_comm]; rfl
      _ ≤ 2 ^ tower 1 (x + 1) := Nat.pow_le_pow_right two_pos h₁
  have h₃ : 3 ^ A ≤ tower 3 (x + 1) :=
    calc 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by norm_num) A
      _ = 2 ^ (2 * A) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ tower 2 (x + 1) := Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left 2 hA.le).trans h₂)
  exact_mod_cast h₃

end Arithmetic2.CoreArithmeticNs128
