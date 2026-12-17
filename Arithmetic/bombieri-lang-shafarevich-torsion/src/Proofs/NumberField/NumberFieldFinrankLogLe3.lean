import Proofs.NumberField.NumberFieldFinrankLog12

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108
open aux_sym_4157 (ht finrankIdealLogDef_6)

private theorem log_le_lem_384 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem aux_lem_25356 : numberFieldFinrankLogDef_11 := by
  intro F _ _ n x₀ Y h_step_33655 aux_sym_6589
  have hS : 0 ≤ finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F :=
    add_nonneg (le_of_number_field_lem_37 x₀) (div_nonneg (log_le_lem_384 F) (Nat.cast_nonneg _))
  have hP : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    positivity
  refine ⟨?_, by linarith⟩
  have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
  have h1 : (n + 2) / (n + 1) * (finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) ≤ ht x₀ := by
    rw [← e]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
  unfold aux_sym_5624 numberFieldFinrankLogDef_102
  rw [div_le_iff₀ (by positivity)]
  nlinarith [ht x₀]

end aux_sym_5167.AuxNs1036
