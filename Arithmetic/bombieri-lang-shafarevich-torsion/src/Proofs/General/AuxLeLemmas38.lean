import Proofs.General.AuxLemmas283

namespace aux_sym_5167.aux_sym_6953

private theorem aux_le_lem_9822 (n : ℕ) : 2 * ack 5 n ≤ ack 7 n := by
  have h : ack 2 (ack 5 n) < ack (max 2 5 + 2) n := ack_ack_lt_ack_max_add_two 2 5 n
  rw [ack_two] at h
  have : max 2 5 + 2 = 7 := rfl
  rw [this] at h
  omega

theorem aux_lem_10070 : auxDef_2011 := by
  intro g
  have h_step_26491 : AuxNs4304.auxDef_7617 g ≤ ack 5 (g + 5) := (AuxNs4304.aux_le_lem_1092 le_rfl).1 g
  change 2 * AuxNs4304.auxDef_7617 g ≤ ack 10 (g + 5)
  calc 2 * AuxNs4304.auxDef_7617 g ≤ 2 * ack 5 (g + 5) := Nat.mul_le_mul_left 2 h_step_26491
    _ ≤ ack 7 (g + 5) := aux_le_lem_9822 _
    _ ≤ ack 10 (g + 5) := ack_mono_left _ (by decide)

end aux_sym_5167.aux_sym_6953
