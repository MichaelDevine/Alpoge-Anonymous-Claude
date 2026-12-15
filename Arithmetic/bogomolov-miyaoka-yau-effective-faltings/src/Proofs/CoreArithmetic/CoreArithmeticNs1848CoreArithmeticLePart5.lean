import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEqPart2

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

private theorem core_arithmetic_le_lem_1956 (n : ℕ) : n * n ≤ 2 ^ (2 * n) := by
  have h : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
  calc n * n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul h h
    _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]

private theorem core_arithmetic_le_lem_2668 (n : ℕ) : n ^ n ≤ 2 ^ (2 ^ (2 * n)) := by
  calc n ^ n ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
    _ = 2 ^ (n * n) := by rw [← pow_mul]
    _ ≤ 2 ^ (2 ^ (2 * n)) := Nat.pow_le_pow_right (by norm_num) (core_arithmetic_le_lem_1956 n)

private theorem core_arithmetic_le_lem_3868 (x : ℕ) : 2 ^ x ≤ ack 3 x := by
  have h := combinatorics_graph_le_lem_2290 (le_refl 3) x
  omega

private theorem core_arithmetic_le_lem_1998 (x : ℕ) : 2 ^ (2 ^ x) ≤ ack 4 (x + 1) := by
  calc 2 ^ (2 ^ x) ≤ ack 3 (2 ^ x) := core_arithmetic_le_lem_3868 _
    _ ≤ ack 3 (ack 3 x) := ack_mono_right 3 (core_arithmetic_le_lem_3868 x)
    _ ≤ ack 3 (ack 4 x) := ack_mono_right 3 (ack_mono_left x (by norm_num))
    _ = ack 4 (x + 1) := (ack_succ_succ 3 x).symm

theorem core_arithmetic_le_lem_1982 : IsCoreArithmeticEqPred892 := by
  refine ⟨fun a b h => ack_mono_right 13 (Nat.add_le_add_right h 5), fun b => ?_⟩
  show (b + 2) ^ (b + 2) ≤ ack 13 (b + 5)
  have h2 : ack 2 (b + 4) ≤ ack 13 (b + 4) := ack_mono_left (b + 4) (by norm_num)
  have h1 : 2 * (b + 2) + 1 ≤ ack 2 (b + 4) := by rw [ack_two]; omega
  calc (b + 2) ^ (b + 2) ≤ 2 ^ (2 ^ (2 * (b + 2))) := core_arithmetic_le_lem_2668 _
    _ ≤ ack 4 (2 * (b + 2) + 1) := core_arithmetic_le_lem_1998 _
    _ ≤ ack 12 (ack 13 (b + 4)) := ack_le_ack (by norm_num) (h1.trans h2)
    _ = ack 13 (b + 5) := (ack_succ_succ 12 (b + 4)).symm

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
