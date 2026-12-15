import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart7

namespace Arithmetic2.AbelianHeights

private theorem core_arithmetic_le_lem_6256 (n : ℕ) : 2 * ack 5 n ≤ ack 7 n := by
  have h : ack 2 (ack 5 n) < ack (max 2 5 + 2) n := ack_ack_lt_ack_max_add_two 2 5 n
  rw [ack_two] at h
  have : max 2 5 + 2 = 7 := rfl
  rw [this] at h
  omega

theorem core_arithmetic_le_lem_2098 : IsCoreArithmeticLePred54 := by
  intro g
  have h_eq_hyp_4572 : CoreArithmeticNs2522.coreArithmeticDef_1608 g ≤ ack 5 (g + 5) := (CoreArithmeticNs2522.core_arithmetic_le_lem_782 le_rfl).1 g
  change 2 * CoreArithmeticNs2522.coreArithmeticDef_1608 g ≤ ack 10 (g + 5)
  calc 2 * CoreArithmeticNs2522.coreArithmeticDef_1608 g ≤ 2 * ack 5 (g + 5) := Nat.mul_le_mul_left 2 h_eq_hyp_4572
    _ ≤ ack 7 (g + 5) := core_arithmetic_le_lem_6256 _
    _ ≤ ack 10 (g + 5) := ack_mono_left _ (by decide)

end Arithmetic2.AbelianHeights
