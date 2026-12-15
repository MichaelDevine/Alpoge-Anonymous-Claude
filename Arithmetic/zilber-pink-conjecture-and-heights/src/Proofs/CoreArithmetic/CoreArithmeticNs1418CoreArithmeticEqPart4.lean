import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
set_option autoImplicit false
namespace CoreArithmeticNs1418
variable {j R g : ℕ}
theorem CoreArithmeticNs580.core_arithmetic_eq_lem_126 {x : ℝ} (h : |x| ≤ 65536) : CoreArithmeticNs580 j R x := CoreArithmeticNs580.abelian_heights_le_lem_14 h
theorem Le.card_eq_lem_358 (h : Le j R g) : Le (j + 2) R (Fintype.card (MatrixLinearNs2372.artinGaloisDef_1040 g × MatrixLinearNs2372.artinGaloisDef_1040 g)) := by
  simpa using (h.add h).mul (h.add h)
theorem Le.card_exists_lem_14 (h : Le j R g) : Le (j + 3) R (Fintype.card ((MatrixLinearNs2372.artinGaloisDef_1040 g × MatrixLinearNs2372.artinGaloisDef_1040 g) × (MatrixLinearNs2372.artinGaloisDef_1040 g × MatrixLinearNs2372.artinGaloisDef_1040 g))) := by
  rw [Fintype.card_prod]; exact h.card_eq_lem_358.mul h.card_eq_lem_358
theorem core_arithmetic_le_lem_288 (C : ℝ) (k : ℕ) : ∃ c : ℕ, c = ⌈C⌉₊ + k ∧ ∀ B : ℝ, 2 ≤ B → C * B ^ k ≤ B ^ c := by
  refine ⟨_, rfl, fun B hB => ?_⟩
  have h : C ≤ 2 ^ ⌈C⌉₊ := (Nat.le_ceil C).trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (h.trans (pow_le_pow_left₀ (by norm_num) hB _)) (by positivity)
end CoreArithmeticNs1418
