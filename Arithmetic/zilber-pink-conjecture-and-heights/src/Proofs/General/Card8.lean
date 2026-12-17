import Proofs.Finset.ExpFinsetCardEq2
set_option autoImplicit false
namespace aux_sym_3620
variable {j R g : ℕ}
theorem AuxNs1116.aux_lem_283 {x : ℝ} (h : |x| ≤ 65536) : AuxNs1116 j R x := AuxNs1116.aux_sym_373 h
theorem Le.card_lem_84 (h : Le j R g) : Le (j + 2) R (Fintype.card (aux_sym_9078.aux_sym_6975 g × aux_sym_9078.aux_sym_6975 g)) := by
  simpa using (h.add h).mul (h.add h)
theorem Le.card_lem_21 (h : Le j R g) : Le (j + 3) R (Fintype.card ((aux_sym_9078.aux_sym_6975 g × aux_sym_9078.aux_sym_6975 g) × (aux_sym_9078.aux_sym_6975 g × aux_sym_9078.aux_sym_6975 g))) := by
  rw [Fintype.card_prod]; exact h.card_lem_84.mul h.card_lem_84
theorem aux_le_lem_373 (C : ℝ) (k : ℕ) : ∃ c : ℕ, c = ⌈C⌉₊ + k ∧ ∀ B : ℝ, 2 ≤ B → C * B ^ k ≤ B ^ c := by
  refine ⟨_, rfl, fun B hB => ?_⟩
  have h : C ≤ 2 ^ ⌈C⌉₊ := (Nat.le_ceil C).trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (h.trans (pow_le_pow_left₀ (by norm_num) hB _)) (by positivity)
end aux_sym_3620
