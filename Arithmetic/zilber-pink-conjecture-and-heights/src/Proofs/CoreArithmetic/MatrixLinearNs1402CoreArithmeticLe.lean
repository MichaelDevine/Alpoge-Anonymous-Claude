module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart61
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)

theorem core_arithmetic_le_lem_2636 {x F : FilteredRingGrading 𝔏} (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (hF : F.integrable_integral_eq_of_tendsto_lem = 0) {ρ : ℝ≥0} (hρ : 0 < ρ) (a : ℝ≥0) :
    v.b (x ⊞₂ ρ • F) (v.nu_2 (a • F)) ≤
      a * (ρ * norm_integral_eq_of_measurable_lem F ^ 2 + tensorLiouvilleDef_126 x F + norm_integral_eq_of_measurable_lem x ^ 2 / (2 * ρ)) := by
  have hm := v.convex_measure_eq_lem_1214
  have h_le_hyp_10960 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have h_step_hyp_10622 : (x ⊞₂ ρ • F).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, hx, hF]; simp
  have haM : (a • F).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hF]; simp
  have hb := (le_abs_self _).trans (v.abs_le_lem_1136 (x ⊞₂ ρ • F) (v.nu_2 (a • F)))
  rw [v.abs_eq_zero_lem_38] at hb
  set Y := norm_integral_eq_of_measurable_lem (x ⊞₂ ρ • F).matrix_linear_eq_lem_3254 with h_step_hyp_54166
  set N := norm_integral_eq_of_measurable_lem (a • F).matrix_linear_eq_lem_3254 with h_step_hyp_57466
  have h_mem_hyp_2608 : 0 ≤ Y := convex_measure_eq_zero_lem_728 _
  have val_fld_4070 : 0 ≤ N := convex_measure_eq_zero_lem_728 _
  have hF0 : 0 ≤ norm_integral_eq_of_measurable_lem F := convex_measure_eq_zero_lem_728 _
  have h_mem_hyp_2592 : Y ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + (ρ : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem F ^ 2 + 2 * ρ * tensorLiouvilleDef_126 x F := by
    rw [h_step_hyp_54166, FilteredRingGrading.convex_measure_eq_lem_4926 hm, h_step_hyp_10622, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064]; ring
  have hN2 : N ^ 2 = ((a : ℝ) * norm_integral_eq_of_measurable_lem F) ^ 2 := by
    rw [h_step_hyp_57466, FilteredRingGrading.convex_measure_eq_lem_4926 hm, haM, convex_measure_eq_lem_6884]; ring
  have haF : 0 ≤ (a : ℝ) * norm_integral_eq_of_measurable_lem F := mul_nonneg a.2 hF0
  have hN : N = a * norm_integral_eq_of_measurable_lem F := by
    nlinarith [sq_nonneg (N - a * norm_integral_eq_of_measurable_lem F), sq_nonneg (N + a * norm_integral_eq_of_measurable_lem F)]
  have key : Y * norm_integral_eq_of_measurable_lem F ≤ Y ^ 2 / (2 * ρ) + ρ * norm_integral_eq_of_measurable_lem F ^ 2 / 2 := by
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Y - ρ * norm_integral_eq_of_measurable_lem F), h_le_hyp_10960]
  have heq : Y ^ 2 / (2 * ρ) + ρ * norm_integral_eq_of_measurable_lem F ^ 2 / 2 = ρ * norm_integral_eq_of_measurable_lem F ^ 2 + tensorLiouvilleDef_126 x F + norm_integral_eq_of_measurable_lem x ^ 2 / (2 * ρ) := by
    rw [h_mem_hyp_2592]; field_simp; ring
  calc v.b (x ⊞₂ ρ • F) (v.nu_2 (a • F)) ≤ Y * N := hb
    _ = a * (Y * norm_integral_eq_of_measurable_lem F) := by rw [hN]; ring
    _ ≤ a * (Y ^ 2 / (2 * ρ) + ρ * norm_integral_eq_of_measurable_lem F ^ 2 / 2) := mul_le_mul_of_nonneg_left key a.2
    _ = _ := by rw [heq]

theorem core_arithmetic_le_lem_5424 {F : FilteredRingGrading 𝔏} (hF : F.integrable_integral_eq_of_tendsto_lem = 0) (ρ a : ℝ≥0) :
    a * ρ * norm_integral_eq_of_measurable_lem F ^ 2 ≤ v.b (ρ • F) (v.nu_2 (a • F)) := by
  have hm := v.convex_measure_eq_lem_1214
  have h := (v.convex_measure_eq_zero_lem_526 (ρ • F) (a • F)).1
  rw [FilteredRingGrading.convex_measure_eq_lem_3122 hm, convex_measure_le_lem_1476, convex_measure_eq_zero_lem_266, FilteredRingGrading.integral_le_lem_12, FilteredRingGrading.integral_le_lem_12, hF] at h
  nlinarith [h]

end AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
