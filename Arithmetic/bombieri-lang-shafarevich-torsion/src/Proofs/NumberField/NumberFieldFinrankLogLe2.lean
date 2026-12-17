import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace15

namespace aux_sym_5167.aux_sym_10058.aux_sym_5681
open NumberField Module

private theorem aux_le_lem_9731 (F : Type) [Field F] [NumberField F] : 0 ≤ numberFieldFinrankLogDef_102 F := by
  unfold numberFieldFinrankLogDef_102
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem finrank_log_le_of_number_field_lem_10 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith

theorem aux_lem_21760 : numberFieldDef_42 := by
  intro F _ _
  have hd := finrank_log_le_of_number_field_lem_10 F
  have hD : 1 ≤ 1 + numberFieldFinrankLogDef_102 F := by linarith [aux_le_lem_9731 F]
  refine ⟨by simp [numberFieldFinrankLogDef_10, aux_sym_7889], fun B => ⟨?_, ?_, fun B' hB => ?_⟩⟩
  · unfold numberFieldFinrankLogDef_10
    linarith [one_le_pow₀ (n := B) hd]
  · unfold auxDef_26 numberFieldFinrankLogDef_10
    ring
  · unfold numberFieldFinrankLogDef_10
    exact add_le_add (pow_le_pow_right₀ hd hB) le_rfl

end aux_sym_5167.aux_sym_10058.aux_sym_5681
