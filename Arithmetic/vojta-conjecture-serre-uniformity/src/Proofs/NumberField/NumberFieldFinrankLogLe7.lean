import Proofs.NumberField.NumberFieldMvpolyFinrank39

namespace aux_sym_5167.aux_sym_10058
open NumberField Module

theorem aux_le_lem_9731 (F : Type) [Field F] [NumberField F] : 0 ≤ numberFieldFinrankLogDef_102 F := by
  unfold numberFieldFinrankLogDef_102
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem finrank_log_le_of_number_field_lem_10 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith

theorem aux_lem_28781 : numberFieldFinrankLogDef_28 := by
  intro F _ _
  have h1 := finrank_log_le_of_number_field_lem_10 F
  have h0 := aux_le_lem_9731 F
  unfold auxDef_26
  refine ⟨h0, fun B B' h => by gcongr, fun B => ?_, fun B c hc => by gcongr, fun B c => ?_⟩
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [one_le_pow₀ (n := B) h1])
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · have := Nat.le_mul_of_pos_left B hc
      rw [Nat.cast_mul, mul_assoc]
      gcongr

end aux_sym_5167.aux_sym_10058
