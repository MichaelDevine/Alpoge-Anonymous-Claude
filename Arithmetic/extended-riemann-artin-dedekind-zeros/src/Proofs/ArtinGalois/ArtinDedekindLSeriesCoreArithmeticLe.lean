module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeDefect
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2806

variable {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L}

theorem core_arithmetic_le_lem_1526 (S : ConvexMeasureIncNs h c p) (y y' : h.W.M.F) {n : S.X} (hn : S.convex_measure_eq_lem_7024 n = 0) :
    |S.b y n - S.b y' n| ≤ dist y y' * dist n Chain2.o := by
  have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (h.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact h.W.mass
  have key := (S.norm_iff_lem.abs_eq_zero_lem_218 y y').2.2.2.2 n Chain2.o hn S.norm_iff_lem.convex_measure_eq_zero_lem_570
  rw [S.norm_iff_lem.convex_measure_eq_zero_lem_268, S.norm_iff_lem.convex_measure_eq_zero_lem_268, sub_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (PlacedTensorLiouville.FilteredRingGrading.abs_le_lem_1176 h_sum_hyp_258 y y') dist_nonneg)

theorem artin_galois_eq_lem_2072 (S : ConvexMeasureIncNs h c p) (y : h.W.M.F) {n : S.X} (hn : S.convex_measure_eq_lem_7024 n = 0) : S.b y.matrix_linear_eq_lem_3254 n = S.b y n := by
  have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (h.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact h.W.mass
  have key := (S.norm_iff_lem.abs_eq_zero_lem_218 y.matrix_linear_eq_lem_3254 y).2.2.2.2 n Chain2.o hn S.norm_iff_lem.convex_measure_eq_zero_lem_570
  rw [S.norm_iff_lem.convex_measure_eq_zero_lem_268, S.norm_iff_lem.convex_measure_eq_zero_lem_268, sub_zero, sub_zero, PlacedTensorLiouville.FilteredRingGrading.convex_measure_eq_zero_lem_670 h_sum_hyp_258, dist_self, zero_mul] at key
  have := abs_nonpos_iff.mp key
  change S.norm_iff_lem.b y.matrix_linear_eq_lem_3254 n = S.norm_iff_lem.b y n
  linarith

theorem artin_galois_le_lem_860 (S : ConvexMeasureIncNs h c p) {yp yh mvpolyPolyDef_1426 fa p₁ : h.W.M.F} {n : S.X} (hn : S.convex_measure_eq_lem_7024 n = 0) :
    S.b yh n + S.b fa n - S.b (yh ⊞₂ fa) n -
        (2 * dist yp yh + 2 * dist mvpolyPolyDef_1426 fa + dist p₁ (yp ⊞₂ mvpolyPolyDef_1426)) * dist n Chain2.o ≤
      S.b yp n + S.b mvpolyPolyDef_1426 n - S.b p₁ n := by
  have e1 := core_arithmetic_le_lem_1526 S yp yh hn
  have e2 := core_arithmetic_le_lem_1526 S mvpolyPolyDef_1426 fa hn
  have matrix_linear_eq_lem_9940 := core_arithmetic_le_lem_1526 S p₁ (yh ⊞₂ fa) hn
  have hd : dist p₁ (yh ⊞₂ fa) ≤ dist p₁ (yp ⊞₂ mvpolyPolyDef_1426) + (dist yp yh + dist mvpolyPolyDef_1426 fa) := by
    have := dist_triangle p₁ (yp ⊞₂ mvpolyPolyDef_1426) (yh ⊞₂ fa)
    have := convex_measure_eq_lem_7224 yp mvpolyPolyDef_1426 yh fa
    linarith
  have core_arithmetic_le_lem_1142 : 0 ≤ dist n Chain2.o := dist_nonneg
  have hm := mul_le_mul_of_nonneg_right hd core_arithmetic_le_lem_1142
  rw [abs_le] at e1 e2 matrix_linear_eq_lem_9940
  nlinarith [e1.1, e1.2, e2.1, e2.2, matrix_linear_eq_lem_9940.1, matrix_linear_eq_lem_9940.2, hm]

theorem artin_galois_le_lem_32 (S : ConvexMeasureIncNs h c p) {yp yh mvpolyPolyDef_1426 fa F p₁ p₂ y₂ : h.W.M.F} (t ρ : ℝ≥0) (hρ : 0 < ρ)
    (h2 : yh.integrable_integral_eq_of_tendsto_lem = 0) (h4 : fa.integrable_integral_eq_of_tendsto_lem = 0) (hF : F.integrable_integral_eq_of_tendsto_lem = 0) (core_arithmetic_eq_lem_23628 : p₂.integrable_integral_eq_of_tendsto_lem = 0) :
    S.b yh (S.nu_2 (t • F)) + S.b fa (S.nu_2 (t • F)) -
        t * (tensorLiouvilleDef_126 (yh ⊞₂ fa) F + norm_integral_eq_of_measurable_lem (yh ⊞₂ fa) ^ 2 / (2 * ρ)) -
        (2 * dist yp yh + 2 * dist mvpolyPolyDef_1426 fa + dist p₁ (yp ⊞₂ mvpolyPolyDef_1426) + dist p₂ (p₁ ⊞₂ y₂) + 2 * dist y₂ (ρ • F)) *
          (t * norm_integral_eq_of_measurable_lem F) ≤
      S.b yp (S.nu_2 (t • F)) + S.b mvpolyPolyDef_1426 (S.nu_2 (t • F)) - (S.b p₂ (S.nu_2 (t • F)) - S.b y₂ (S.nu_2 (t • F))) := by
  have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (h.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact h.W.mass
  have hz : (yh ⊞₂ fa).integrable_integral_eq_of_tendsto_lem = 0 := by rw [PlacedTensorLiouville.FilteredRingGrading.convex_measure_eq_lem_1062, h2, h4, add_zero]
  have hn : S.convex_measure_eq_lem_7024 (S.nu_2 (t • F)) = 0 := (S.norm_iff_lem.abs_eq_zero_lem_218 (t • F) (t • F)).2.1
  have htF : (t • F).integrable_integral_eq_of_tendsto_lem = 0 := by rw [PlacedTensorLiouville.FilteredRingGrading.integral_le_lem_12, hF, mul_zero]
  have h_step_hyp_29670 : (ρ • F).integrable_integral_eq_of_tendsto_lem = 0 := by rw [PlacedTensorLiouville.FilteredRingGrading.integral_le_lem_12, hF, mul_zero]
  have hdn : dist (S.nu_2 (t • F)) Chain2.o = t * norm_integral_eq_of_measurable_lem F := by
    have h0 := S.norm_iff_lem.abs_eq_zero_lem_38 (t • F)
    rw [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 htF, convex_measure_eq_lem_6884] at h0
    exact h0
  have e1 : |S.b yp (S.nu_2 (t • F)) - S.b yh (S.nu_2 (t • F))| ≤ dist yp yh * (t * norm_integral_eq_of_measurable_lem F) := by
    rw [← hdn]; exact core_arithmetic_le_lem_1526 S yp yh hn
  have e2 : |S.b mvpolyPolyDef_1426 (S.nu_2 (t • F)) - S.b fa (S.nu_2 (t • F))| ≤ dist mvpolyPolyDef_1426 fa * (t * norm_integral_eq_of_measurable_lem F) := by
    rw [← hdn]; exact core_arithmetic_le_lem_1526 S mvpolyPolyDef_1426 fa hn
  have norm_le_lem_972 := ConvexMeasureIncNs.artin_galois_le_lem_1574 S t ρ hρ hF hz core_arithmetic_eq_lem_23628 (PlacedTensorLiouville.FilteredRingGrading.convex_measure_eq_zero_lem_532 h_sum_hyp_258 y₂)
  rw [artin_galois_eq_lem_2072 S y₂ hn] at norm_le_lem_972
  have hy₂ : dist y₂.matrix_linear_eq_lem_3254 (ρ • F) ≤ dist y₂ (ρ • F) := by
    have := PlacedTensorLiouville.FilteredRingGrading.abs_le_lem_1176 h_sum_hyp_258 y₂ (ρ • F)
    rwa [AnalyticZeroFree.core_arithmetic_eq_zero_lem_808 h_step_hyp_29670] at this
  have hd : dist p₂ ((yh ⊞₂ fa) ⊞₂ ρ • F) ≤
      dist p₂ (p₁ ⊞₂ y₂) + (dist p₁ (yp ⊞₂ mvpolyPolyDef_1426) + (dist yp yh + dist mvpolyPolyDef_1426 fa) + dist y₂ (ρ • F)) := by
    have := dist_triangle p₂ (p₁ ⊞₂ y₂) ((yh ⊞₂ fa) ⊞₂ ρ • F)
    have := convex_measure_eq_lem_7224 p₁ y₂ (yh ⊞₂ fa) (ρ • F)
    have := dist_triangle p₁ (yp ⊞₂ mvpolyPolyDef_1426) (yh ⊞₂ fa)
    have := convex_measure_eq_lem_7224 yp mvpolyPolyDef_1426 yh fa
    linarith
  have core_arithmetic_le_lem_1142 : 0 ≤ (t : ℝ) * norm_integral_eq_of_measurable_lem F := mul_nonneg t.2 (convex_measure_eq_zero_lem_728 _)
  have hm := mul_le_mul_of_nonneg_left hd core_arithmetic_le_lem_1142
  have matrix_linear_eq_zero_lem_508 := mul_le_mul_of_nonneg_left hy₂ core_arithmetic_le_lem_1142
  rw [abs_le] at e1 e2
  nlinarith [e1.1, e1.2, e2.1, e2.2, norm_le_lem_972, hm, matrix_linear_eq_zero_lem_508]

end ArtinGaloisNs2806

end ArtinDedekindLSeries
