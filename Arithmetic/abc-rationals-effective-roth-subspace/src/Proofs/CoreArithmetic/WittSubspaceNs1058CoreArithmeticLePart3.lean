import Proofs.CoreArithmetic.WittSubspaceNs1058Part2

namespace ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
open Arithmetic2

private lemma core_arithmetic_le_lem_1506 (j : ℕ) (hj : 2 ≤ j) : 4 ≤ coreArithmeticDef_376 j ∧ 86 * j + 11 ≤ 11 *
    (2 * coreArithmeticDef_376 j + 5) := by
  unfold coreArithmeticDef_376
  omega

private lemma core_arithmetic_le_lem_4306 (j : ℕ) (hj : 2 ≤ j) : 16 ≤ depth j :=
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ coreArithmeticDef_376 j := Nat.pow_le_pow_right (by norm_num) (core_arithmetic_le_lem_1506 j hj).1

private lemma core_arithmetic_le_lem_4292 (j : ℕ) : (coreArithmeticDef_80 j + 2) ^ 3 * (coreArithmeticDef_1962 j + 1) ≤ size j := by
  unfold size submodulePrimeDef
  omega

theorem core_arithmetic_eq_lem_288 : IsCoreArithmeticLePred478 := by
  intro j hj
  have hL := (core_arithmetic_le_lem_1506 j hj).2
  have hm := core_arithmetic_le_lem_4306 j hj
  have log_height_finrank_log_le_lem_8 := core_arithmetic_le_lem_4292 j
  have hs : 289 ≤ (depth j + 1) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold HeightGap coreArithmeticDef_1962 coreArithmeticDef_630 tensor_liouville_prop_lem_2 coreArithmeticDef_80
    generalize (depth j + 1) ^ 2 = s at hs ⊢
    generalize 2 * coreArithmeticDef_376 j + 5 = t at hL ⊢
    have key : j * (3092 * s + 1) ≤ 396 * s * t := by nlinarith
    nlinarith [key]
  · unfold tensor_liouville_prop_lem_2
    omega
  · have hr : 3 * coreArithmeticDef_80 j + 5 ≤ (coreArithmeticDef_80 j + 2) ^ 3 := by
      generalize coreArithmeticDef_80 j = r
      have h4 : 2 ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      calc 3 * r + 5 ≤ 2 ^ 2 * (r + 2) := by norm_num; omega
        _ ≤ (r + 2) ^ 2 * (r + 2) := Nat.mul_le_mul_right _ h4
        _ = (r + 2) ^ 3 := by ring
    have : (coreArithmeticDef_80 j + 2) ^ 3 ≤ (coreArithmeticDef_80 j + 2) ^ 3 * (coreArithmeticDef_1962 j + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have hN : depth j + 1 ≤ coreArithmeticDef_1962 j + 1 := by
      unfold coreArithmeticDef_1962 tensor_liouville_prop_lem_2
      nlinarith
    have : coreArithmeticDef_1962 j + 1 ≤ (coreArithmeticDef_80 j + 2) ^ 3 * (coreArithmeticDef_1962 j + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega

end ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
