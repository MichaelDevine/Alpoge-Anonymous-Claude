module
public import Proofs.Finset.FinsetSum30

@[expose] public section

noncomputable section
namespace aux_sym_9833
namespace AuxNs4418

theorem aux_le_lem_4792 (A α : ℕ) (x : ℝ) : aux_decl_55 A α x ≤ 1 := min_le_left _ _

theorem aux_eq_zero_lem_1044 (A α : ℕ) : aux_decl_55 A α 0 = 0 := by
  unfold aux_decl_55
  rw [mul_zero, zero_sub, max_eq_right (by have : (0 : ℝ) ≤ α := Nat.cast_nonneg α; linarith), min_eq_right zero_le_one]

theorem measurable_lem_123 (A α : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) : Measurable fun μ => aux_decl_55 A α (φ μ) := by
  unfold aux_decl_55
  exact measurable_const.min (((measurable_const.mul hφ).sub measurable_const).max measurable_const)

end AuxNs4418
end aux_sym_9833
