import Proofs.PolynomialRings.WittSubspaceNs908CardStruct148

namespace Arithmetic2.E.WittSubspaceNs908

theorem core_arithmetic_le_lem_4802 : CardStruct148 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk
  have hk : 1 ≤ k := by omega
  have h_eq_hyp_7938 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left k hk
  have h_card_le_hyp_416 : s * Fintype.card φ ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hsk hφ
  simp only [polynomialRingsDef_150, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith

end Arithmetic2.E.WittSubspaceNs908
