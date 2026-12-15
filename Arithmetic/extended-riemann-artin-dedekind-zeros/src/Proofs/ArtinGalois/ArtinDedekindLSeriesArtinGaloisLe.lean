module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.CoreArithmetic.AnalyticZeroFreeDefect
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ConvexMeasureIncNs.artin_galois_le_lem_1574 {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L} (S : ConvexMeasureIncNs h c p) {F z p₂ y₂ : h.W.M.F}
    (t ρ : ℝ≥0) (hρ : 0 < ρ) (hF : F.integrable_integral_eq_of_tendsto_lem = 0) (hz : z.integrable_integral_eq_of_tendsto_lem = 0) (hp₂ : p₂.integrable_integral_eq_of_tendsto_lem = 0) (hy₂ : y₂.integrable_integral_eq_of_tendsto_lem = 0) :
    S.b p₂ (S.nu_2 (t • F)) - S.b y₂ (S.nu_2 (t • F)) ≤
      t * (tensorLiouvilleDef_126 z F + norm_integral_eq_of_measurable_lem z ^ 2 / (2 * ρ)) + t * norm_integral_eq_of_measurable_lem F * (dist p₂ (z ⊞₂ ρ • F) + dist y₂ (ρ • F)) := by
  have hn : S.convex_measure_eq_lem_7024 (S.nu_2 (t • F)) = 0 := (S.norm_iff_lem.abs_eq_zero_lem_218 (t • F) (t • F)).2.1
  have htF : (t • F).integrable_integral_eq_of_tendsto_lem = 0 := by rw [PlacedTensorLiouville.FilteredRingGrading.integral_le_lem_12, hF, mul_zero]
  have h_step_hyp_29670 : (ρ • F).integrable_integral_eq_of_tendsto_lem = 0 := by rw [PlacedTensorLiouville.FilteredRingGrading.integral_le_lem_12, hF, mul_zero]
  have h_step_hyp_12176 : (z ⊞₂ ρ • F).integrable_integral_eq_of_tendsto_lem = 0 := by rw [PlacedTensorLiouville.FilteredRingGrading.convex_measure_eq_lem_1062, hz, h_step_hyp_29670, add_zero]
  have hdn : dist (S.nu_2 (t • F)) Chain2.o = t * norm_integral_eq_of_measurable_lem F := by
    have h0 := S.norm_iff_lem.abs_eq_zero_lem_38 (t • F)
    rw [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 htF, convex_measure_eq_lem_6884] at h0
    exact h0
  have e1 : |S.b p₂ (S.nu_2 (t • F)) - S.b (z ⊞₂ ρ • F) (S.nu_2 (t • F))| ≤
      dist p₂ (z ⊞₂ ρ • F) * (t * norm_integral_eq_of_measurable_lem F) := by
    rw [← hdn]; exact AnalyticZeroFree.abs_le_lem_404 S.norm_iff_lem hp₂ h_step_hyp_12176 hn
  have e2 : |S.b y₂ (S.nu_2 (t • F)) - S.b (ρ • F) (S.nu_2 (t • F))| ≤ dist y₂ (ρ • F) * (t * norm_integral_eq_of_measurable_lem F) := by
    rw [← hdn]; exact AnalyticZeroFree.abs_le_lem_404 S.norm_iff_lem hy₂ h_step_hyp_29670 hn
  have matrix_linear_eq_lem_9940 : S.b (z ⊞₂ ρ • F) (S.nu_2 (t • F)) ≤ norm_integral_eq_of_measurable_lem (z ⊞₂ ρ • F) * (t * norm_integral_eq_of_measurable_lem F) := by
    have h0 := S.norm_iff_lem.abs_le_lem_1136 (z ⊞₂ ρ • F) (S.nu_2 (t • F))
    rw [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 h_step_hyp_12176] at h0
    rw [← hdn]
    exact (le_abs_self _).trans h0
  have matrix_linear_eq_lem_662 : (ρ : ℝ) * (t * norm_integral_eq_of_measurable_lem F ^ 2) ≤ S.b (ρ • F) (S.nu_2 (t • F)) := by
    have h0 := (S.norm_iff_lem.convex_measure_eq_zero_lem_526 (ρ • F) (t • F)).1
    rw [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 h_step_hyp_29670, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 htF, convex_measure_eq_lem_1146, convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266] at h0
    exact h0
  have matrix_linear_eq_lem_8308 : norm_integral_eq_of_measurable_lem (z ⊞₂ ρ • F) ^ 2 = norm_integral_eq_of_measurable_lem z ^ 2 + (ρ : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem F ^ 2 + 2 * ρ * tensorLiouvilleDef_126 z F := by
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064]
    ring
  have h_le_hyp_10960 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have core_arithmetic_eq_lem_18972 : norm_integral_eq_of_measurable_lem F * norm_integral_eq_of_measurable_lem (z ⊞₂ ρ • F) ≤ ρ * norm_integral_eq_of_measurable_lem F ^ 2 + tensorLiouvilleDef_126 z F + norm_integral_eq_of_measurable_lem z ^ 2 / (2 * ρ) := by
    have hsq := sq_nonneg ((ρ : ℝ) * norm_integral_eq_of_measurable_lem F - norm_integral_eq_of_measurable_lem (z ⊞₂ ρ • F))
    have hr : (ρ : ℝ) * (ρ * norm_integral_eq_of_measurable_lem F ^ 2 + tensorLiouvilleDef_126 z F + norm_integral_eq_of_measurable_lem z ^ 2 / (2 * ρ)) =
        ρ ^ 2 * norm_integral_eq_of_measurable_lem F ^ 2 + ρ * tensorLiouvilleDef_126 z F + norm_integral_eq_of_measurable_lem z ^ 2 / 2 := by
      field_simp
    have key : (ρ : ℝ) * (norm_integral_eq_of_measurable_lem F * norm_integral_eq_of_measurable_lem (z ⊞₂ ρ • F)) ≤
        (ρ : ℝ) * (ρ * norm_integral_eq_of_measurable_lem F ^ 2 + tensorLiouvilleDef_126 z F + norm_integral_eq_of_measurable_lem z ^ 2 / (2 * ρ)) := by
      rw [hr]
      nlinarith [hsq, matrix_linear_eq_lem_8308]
    exact le_of_mul_le_mul_left key h_le_hyp_10960
  have h_eq_hyp_5750 := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_18972 t.2
  rw [abs_le] at e1 e2
  nlinarith [e1.1, e1.2, e2.1, e2.2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, h_eq_hyp_5750]

end ArtinDedekindLSeries
