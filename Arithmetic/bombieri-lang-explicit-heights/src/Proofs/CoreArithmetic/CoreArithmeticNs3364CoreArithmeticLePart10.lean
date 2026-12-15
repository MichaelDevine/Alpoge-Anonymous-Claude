import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2
import Proofs.CoreArithmetic.CombinatoricsGraphNs232CoreArithmeticExists

namespace Arithmetic2.E.CoreArithmeticNs3364
open Arithmetic2.E

theorem core_arithmetic_le_lem_792 (m : ℕ) : 100 * m ^ 3 ≤ 2 ^ (3 * m + 7) := by
  have hm : m ^ 3 ≤ (2 ^ m) ^ 3 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := m)).le 3
  calc 100 * m ^ 3 ≤ 2 ^ 7 * (2 ^ m) ^ 3 := Nat.mul_le_mul (by norm_num) hm
    _ = 2 ^ (3 * m + 7) := by rw [← pow_mul, ← pow_add, Nat.mul_comm m 3, Nat.add_comm]

theorem core_arithmetic_le_lem_2970 (m k : ℕ) : (100 * m ^ 3) ^ k ≤ 2 ^ ((3 * m + 7) * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (core_arithmetic_le_lem_792 m) k

theorem core_arithmetic_le_lem_1806 (m : ℕ) :
    2 * (100 * m ^ 3) ^ 200 ≤ 2 ^ (100000 * m + 100000) :=
  calc 2 * (100 * m ^ 3) ^ 200 ≤ 2 * 2 ^ ((3 * m + 7) * 200) :=
        Nat.mul_le_mul_left 2 (core_arithmetic_le_lem_2970 m 200)
    _ = 2 ^ ((3 * m + 7) * 200 + 1) := (pow_succ' 2 _).symm
    _ ≤ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem log_eq_lem_10 (m : ℕ) : Real.log (auxiliaryConstant m : ℝ) = (2 : ℝ) ^ (100000 * m + 100000) * Real.log 2 := by
  simp only [auxiliaryConstant, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

theorem core_arithmetic_lt_lem_836 : IsLogLePred4 := by
  intro n m J hnm matrix_eq_zero_lem_168
  have hP : (0 : ℝ) < (auxiliaryConstant m : ℝ) := by
    have : 0 < auxiliaryConstant m := by unfold auxiliaryConstant; exact Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)
    exact_mod_cast this
  refine ⟨((Nat.cast_le (α := ℝ)).2 (Arithmetic2.E.CombinatoricsGraphNs232.core_arithmetic_le_lem_652 n m hnm)).trans matrix_eq_zero_lem_168, ?_, ?_⟩
  · have diff_on_diff_exists_lem_8 : Real.log (auxiliaryConstant m : ℝ) ≤ Real.log J := Real.log_le_log hP matrix_eq_zero_lem_168
    rw [log_eq_lem_10] at diff_on_diff_exists_lem_8
    have hR : (2 : ℝ) * ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ (2 : ℝ) ^ (100000 * m + 100000) := by
      exact_mod_cast core_arithmetic_le_lem_1806 m
    have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ (2 : ℝ) ^ (100000 * m + 100000) := pow_nonneg zero_le_two _
    have h_step_hyp_61424 : (0 : ℝ) ≤ ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 := pow_nonneg (Nat.cast_nonneg _) _
    generalize (2 : ℝ) ^ (100000 * m + 100000) = A at hR h_ne_zero_hyp_1368 diff_on_diff_exists_lem_8
    generalize ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 = X at hR h_step_hyp_61424 ⊢
    calc X ≤ A * (1 / 2) := by linarith
      _ ≤ A * Real.log 2 := mul_le_mul_of_nonneg_left hl h_ne_zero_hyp_1368
      _ ≤ Real.log J := diff_on_diff_exists_lem_8
  · have hE : (3 * m + 7) * 12 ≤ 2 ^ (100000 * m + 100000) := by
      have := Nat.lt_two_pow_self (n := 100000 * m + 100000)
      omega
    unfold auxiliaryConstant
    exact (core_arithmetic_le_lem_2970 m 12).trans (Nat.pow_le_pow_right (by norm_num) hE)

theorem core_arithmetic_eq_lem_16764 : IsCoreArithmeticEqPred2068 := fun _ => core_arithmetic_lt_lem_836

end Arithmetic2.E.CoreArithmeticNs3364
