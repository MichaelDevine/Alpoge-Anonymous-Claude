import Proofs.PolynomialRings.TowerConstantsCardLePred94
import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart8
import Proofs.CoreArithmetic.EAbsLe2044

namespace Arithmetic2.TowerConstants
open AbcStatement

theorem core_arithmetic_lt_lem_902 {ε K K' : ℝ} (hK : K ≤ K') (h : NaturalInequalityAt ε K) : NaturalInequalityAt ε K' := by
  intro a b c ha hb hab habc
  refine (h a b c ha hb hab habc).trans ?_
  exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem core_arithmetic_le_lem_5284 (x : ℕ) : 2 * tower 3 x ≤ tower 3 (x + 1) := by
  have h : tower 2 x + 1 ≤ tower 2 (x + 1) := E.CoreArithmeticNs3956.abs_le_lem_2044 2 x 1
  calc 2 * tower 3 x = 2 ^ (tower 2 x + 1) := by
        rw [pow_succ, mul_comm]; rfl
    _ ≤ 2 ^ tower 2 (x + 1) := Nat.pow_le_pow_right two_pos h
    _ = tower 3 (x + 1) := rfl

theorem core_arithmetic_le_lem_2484 {A x : ℕ} (hA : A < tower 3 x) : 3 ^ A ≤ tower 4 (x + 1) := by
  calc 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by norm_num) A
    _ = 2 ^ (2 * A) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ tower 3 (x + 1) :=
        Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left 2 hA.le).trans (core_arithmetic_le_lem_5284 x))
    _ = tower 4 (x + 1) := rfl

theorem core_arithmetic_eq_lem_19978 : IsCoreArithmeticLtPred10 := by
  intro n A x hA h
  refine core_arithmetic_lt_lem_902 ?_ (E.CoreArithmeticNs190.core_arithmetic_eq_lem_15312 n A h)
  exact_mod_cast core_arithmetic_le_lem_2484 hA

end Arithmetic2.TowerConstants
