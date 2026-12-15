import Proofs.CoreArithmetic.FixedDegreeCoreArithmetic2110

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.AllDegreesForm Arithmetic2.RelativeForm
open AbcStatement (ht logarithmicRadical)

private theorem discr_abs_le_lem_22 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem discr_finrank_log_le_lem_16 : DiscrFinrankLogStruct2 := by
  intro F _ _ n x₀ Y h_mem_hyp_2608 core_arithmetic_eq_lem_15176
  have hS : 0 ≤ logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F :=
    add_nonneg (log_le_lem_490 x₀) (div_nonneg (discr_abs_le_lem_22 F) (Nat.cast_nonneg _))
  have hP : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    positivity
  refine ⟨?_, by linarith⟩
  have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
  have h1 : (n + 2) / (n + 1) * (logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) ≤ ht x₀ := by
    rw [← e]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
  unfold matrixLinearDef_792 discrFinrankLogDef_4
  rw [div_le_iff₀ (by positivity)]
  nlinarith [ht x₀]

end Arithmetic2.FixedDegree
