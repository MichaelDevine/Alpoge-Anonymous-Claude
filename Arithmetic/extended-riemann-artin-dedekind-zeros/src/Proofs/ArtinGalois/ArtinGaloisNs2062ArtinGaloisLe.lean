module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.CoreArithmetic.ConvexMeasureIncNsCoreArithmeticLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeDefect
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2062
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_1304 (E : SchemesCurvesNs564 L) (k : ℕ) {w u v u' : E.w.W.M.F} (hw : w.integrable_integral_eq_of_tendsto_lem = 0) (hu : u.integrable_integral_eq_of_tendsto_lem = 0)
    (core_arithmetic_eq_lem_15176 : v.integrable_integral_eq_of_tendsto_lem = 0) (hu' : u'.integrable_integral_eq_of_tendsto_lem = 0) {ε : ℝ} (hwn : norm_integral_eq_of_measurable_lem w ≤ E.Z) (h_eq_hyp_8526 : norm_integral_eq_of_measurable_lem v ≤ E.Z)
    (h_step_hyp_26672 : tensorLiouvilleDef_126 (E.S.zmodZmodDef u) (E.S.zmodZmodDef v) ≤ (E.Z ^ (2 * k + 6))⁻¹) (huv : -ε ≤ tensorLiouvilleDef_126 u v) (hwv : -ε ≤ tensorLiouvilleDef_126 w v)
    (hdist : dist (u ⊞₂ v) u' ≤ ε) (hε : ε ≤ (E.Z ^ (2 * k + 6))⁻¹) (hβ : E.Z ^ (2 * k + 6) ≤ E.g.β) :
    E.S.b w (E.S.nu_2 (E.A • u)) ≤ E.S.b w (E.S.nu_2 (E.A • u')) + E.g.β * (E.Z ^ k)⁻¹ := by
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : 0 < E.Z := by linarith
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := by
    unfold SchemesCurvesNs564.A
    rw [Real.coe_toNNReal _ (by positivity)]
  have h_step_hyp_32508 : (E.A • u).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hu, mul_zero]
  have h_norm_le_hyp_160 : (E.A • v).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, core_arithmetic_eq_lem_15176, mul_zero]
  have h_step_hyp_29378 : (E.A • u').integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hu', mul_zero]
  have h_eq_zero_hyp_14 : (E.A • u ⊞₂ E.A • v).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, h_step_hyp_32508, h_norm_le_hyp_160, add_zero]
  have h1 := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_le_lem_4172 E.S.res hw h_step_hyp_32508 h_norm_le_hyp_160
  have h2 := AnalyticZeroFree.abs_le_lem_1186 E.S.norm_iff_lem hw hw h_eq_zero_hyp_14 h_step_hyp_29378
  rw [dist_self, zero_mul, add_zero, ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, CoreArithmeticNs3666.convex_measure_eq_zero_lem] at h2
  have h_le_hyp_10134 : (E.S.res.primeDef_126 (E.A • u)).matrix_linear_eq_lem_3254 = E.A • E.S.zmodZmodDef u := by
    rw [AnalyticZeroFree.Field.CoreArithmeticNs2216.convex_measure_eq_lem_6320, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808]
    rw [FilteredRingGrading.integral_le_lem_12, (AnalyticZeroFree.Field.CoreArithmeticNs2216.convex_measure_eq_lem_1674 _ u).1, hu, mul_zero]
  have hrv : (E.S.res.primeDef_126 (E.A • v)).matrix_linear_eq_lem_3254 = E.A • E.S.zmodZmodDef v := by
    rw [AnalyticZeroFree.Field.CoreArithmeticNs2216.convex_measure_eq_lem_6320, AnalyticZeroFree.core_arithmetic_eq_zero_lem_808]
    rw [FilteredRingGrading.integral_le_lem_12, (AnalyticZeroFree.Field.CoreArithmeticNs2216.convex_measure_eq_lem_1674 _ v).1, core_arithmetic_eq_lem_15176, mul_zero]
  rw [h_le_hyp_10134, hrv, CoreArithmeticNs3666.convex_measure_le_lem_1476, CoreArithmeticNs3666.convex_measure_le_lem_1476, CoreArithmeticNs3666.convex_measure_eq_lem_5064, CoreArithmeticNs3666.convex_measure_eq_lem_6884, hA] at h1
  rw [hA] at h2
  set a : ℝ := E.g.β * E.Z with ha
  set abs_mem_lem_412 : ℝ := E.Z ^ k with h_step_hyp_18192
  set zp : ℝ := E.Z ^ (2 * k + 6) with h_step_hyp_5060
  have h_le_hyp_11984 : 1 ≤ abs_mem_lem_412 := one_le_pow₀ (by linarith)
  have h_norm_lt_hyp_2 : zp = abs_mem_lem_412 ^ 2 * E.Z ^ 6 := by
    rw [h_step_hyp_5060, h_step_hyp_18192, ← pow_mul, ← pow_add]; ring_nf
  have hZ2 : (32 : ℝ) ≤ E.Z ^ 2 := by
    calc (32 : ℝ) ≤ 100 ^ 2 := by norm_num
      _ ≤ E.Z ^ 2 := pow_le_pow_left₀ (by norm_num) IsConvexMeasureExistsPred82 2
  have h_le_hyp_7052 : (4 : ℝ) ≤ E.Z ^ 4 := by
    calc (4 : ℝ) ≤ 100 ^ 4 := by norm_num
      _ ≤ E.Z ^ 4 := pow_le_pow_left₀ (by norm_num) IsConvexMeasureExistsPred82 4
  have h_le_hyp_2056 : (4 : ℝ) ≤ E.Z ^ 5 := by
    calc (4 : ℝ) ≤ 100 ^ 5 := by norm_num
      _ ≤ E.Z ^ 5 := pow_le_pow_left₀ (by norm_num) IsConvexMeasureExistsPred82 5
  have h_lt_hyp_1888 : 32 * E.Z ^ 4 ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left hZ2 (pow_pos h_diff_hyp 4).le
    calc 32 * E.Z ^ 4 = E.Z ^ 4 * 32 := by ring
      _ ≤ E.Z ^ 4 * E.Z ^ 2 := this
      _ = E.Z ^ 6 := by ring
  have h_step_hyp_1252 : 4 * E.Z ^ 2 ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left h_le_hyp_7052 (pow_pos h_diff_hyp 2).le
    calc 4 * E.Z ^ 2 = E.Z ^ 2 * 4 := by ring
      _ ≤ E.Z ^ 2 * E.Z ^ 4 := this
      _ = E.Z ^ 6 := by ring
  have val_fld_588 : 4 * E.Z ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left h_le_hyp_2056 h_diff_hyp.le
    calc 4 * E.Z = E.Z * 4 := by ring
      _ ≤ E.Z * E.Z ^ 5 := this
      _ = E.Z ^ 6 := by ring
  have h_eq_hyp_854 := mul_le_mul_of_nonneg_right h_le_hyp_11984 (pow_pos h_diff_hyp 6).le
  have h_ne_zero_hyp_390 : 0 < zp := by positivity
  have h_lt_hyp_2068 : 0 < zp⁻¹ := inv_pos.2 h_ne_zero_hyp_390
  have h_le_hyp_8310 : 1 ≤ E.g.β * zp⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ h_ne_zero_hyp_390]; linarith
  have hε0 : -ε ≤ ε := by
    have := dist_nonneg (x := u ⊞₂ v) (y := u'); linarith
  have h_le_hyp_9546 : 0 ≤ norm_integral_eq_of_measurable_lem w := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 w
  have h_le_hyp_9766 : 0 ≤ norm_integral_eq_of_measurable_lem v := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 v
  have ha0 : 0 < a := by positivity
  set D := 2 * (a * a * tensorLiouvilleDef_126 (E.S.zmodZmodDef u) (E.S.zmodZmodDef v) - a * a * tensorLiouvilleDef_126 u v + 2 * (a * norm_integral_eq_of_measurable_lem v)) with hD
  have hD1 : D ≤ 4 * (a * a) * zp⁻¹ + 4 * a * E.Z := by
    have e1 : a * a * tensorLiouvilleDef_126 (E.S.zmodZmodDef u) (E.S.zmodZmodDef v) ≤ a * a * zp⁻¹ := mul_le_mul_of_nonneg_left h_step_hyp_26672 (by positivity)
    have e2 : -(a * a * tensorLiouvilleDef_126 u v) ≤ a * a * zp⁻¹ := by
      have := mul_le_mul_of_nonneg_left huv (by positivity : (0 : ℝ) ≤ a * a)
      nlinarith [mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ a * a)]
    have matrix_linear_eq_lem_9940 : a * norm_integral_eq_of_measurable_lem v ≤ a * E.Z := mul_le_mul_of_nonneg_left h_eq_hyp_8526 ha0.le
    linarith
  have val_fld_5152 : E.Z ^ 2 * D ≤ 8 * E.g.β ^ 2 * E.Z ^ 4 * zp⁻¹ := by
    have matrix_linear_eq_lem_662 : 4 * a * E.Z ≤ 4 * (a * a) * zp⁻¹ := by
      have : a * E.Z ≤ a * E.Z * (E.g.β * zp⁻¹) := le_mul_of_one_le_right (by positivity) h_le_hyp_8310
      have matrix_linear_eq_lem_8308 : a * E.Z * (E.g.β * zp⁻¹) = a * a * zp⁻¹ := by rw [ha]; ring
      linarith
    have := mul_le_mul_of_nonneg_left (hD1.trans (by linarith : 4 * (a * a) * zp⁻¹ + 4 * a * E.Z ≤
      8 * (a * a) * zp⁻¹)) (sq_nonneg E.Z)
    calc E.Z ^ 2 * D ≤ E.Z ^ 2 * (8 * (a * a) * zp⁻¹) := this
      _ = 8 * E.g.β ^ 2 * E.Z ^ 4 * zp⁻¹ := by rw [ha]; ring
  have hsq : norm_integral_eq_of_measurable_lem w * Real.sqrt D ≤ E.g.β * abs_mem_lem_412⁻¹ / 2 := by
    have hY : 0 ≤ E.g.β * abs_mem_lem_412⁻¹ / 2 := by positivity
    have h_mem_hyp_2902 : norm_integral_eq_of_measurable_lem w * Real.sqrt D ≤ Real.sqrt (E.Z ^ 2 * D) := by
      rcases le_or_gt D 0 with hD0 | hD0
      · rw [Real.sqrt_eq_zero_of_nonpos hD0, mul_zero]; exact Real.sqrt_nonneg _
      · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h_diff_hyp.le]
        exact mul_le_mul_of_nonneg_right hwn (Real.sqrt_nonneg _)
    refine h_mem_hyp_2902.trans ?_
    rw [show E.g.β * abs_mem_lem_412⁻¹ / 2 = Real.sqrt ((E.g.β * abs_mem_lem_412⁻¹ / 2) ^ 2) from (Real.sqrt_sq hY).symm]
    refine Real.sqrt_le_sqrt (val_fld_5152.trans ?_)
    rw [h_norm_lt_hyp_2]
    have h_lt_hyp_674 : 0 < abs_mem_lem_412 := by linarith
    rw [div_pow, mul_pow, inv_pow, mul_inv]
    rw [show 8 * E.g.β ^ 2 * E.Z ^ 4 * ((abs_mem_lem_412 ^ 2)⁻¹ * (E.Z ^ 6)⁻¹) = E.g.β ^ 2 * (abs_mem_lem_412 ^ 2)⁻¹ * (8 * E.Z ^ 4 / E.Z ^ 6) by
      field_simp]
    rw [show E.g.β ^ 2 * (abs_mem_lem_412 ^ 2)⁻¹ / 2 ^ 2 = E.g.β ^ 2 * (abs_mem_lem_412 ^ 2)⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have val_fld_1682 : a * ε ≤ E.g.β * abs_mem_lem_412⁻¹ / 4 := by
    have : a * ε ≤ a * zp⁻¹ := mul_le_mul_of_nonneg_left hε ha0.le
    refine this.trans ?_
    rw [ha, h_norm_lt_hyp_2]
    have h_lt_hyp_674 : 0 < abs_mem_lem_412 := by linarith
    rw [show E.g.β * E.Z * (abs_mem_lem_412 ^ 2 * E.Z ^ 6)⁻¹ = E.g.β * abs_mem_lem_412⁻¹ * (E.Z / (abs_mem_lem_412 * E.Z ^ 6)) by field_simp]
    rw [show E.g.β * abs_mem_lem_412⁻¹ / 4 = E.g.β * abs_mem_lem_412⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : norm_integral_eq_of_measurable_lem w * (a * dist (u ⊞₂ v) u') ≤ E.g.β * abs_mem_lem_412⁻¹ / 4 := by
    have : norm_integral_eq_of_measurable_lem w * (a * dist (u ⊞₂ v) u') ≤ E.Z * (a * zp⁻¹) :=
      mul_le_mul hwn (mul_le_mul_of_nonneg_left (hdist.trans hε) ha0.le) (by positivity) h_diff_hyp.le
    refine this.trans ?_
    rw [ha, h_norm_lt_hyp_2]
    have h_lt_hyp_674 : 0 < abs_mem_lem_412 := by linarith
    rw [show E.Z * (E.g.β * E.Z * (abs_mem_lem_412 ^ 2 * E.Z ^ 6)⁻¹) = E.g.β * abs_mem_lem_412⁻¹ * (E.Z ^ 2 / (abs_mem_lem_412 * E.Z ^ 6)) by
      field_simp]
    rw [show E.g.β * abs_mem_lem_412⁻¹ / 4 = E.g.β * abs_mem_lem_412⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h_step_hyp_38444 : -(a * tensorLiouvilleDef_126 w v) ≤ a * ε := by
    have := mul_le_mul_of_nonneg_left hwv ha0.le
    linarith only [this]
  have h_eq_hyp_8490 : E.S.b w (E.S.nu_2 (E.A • u)) + a * tensorLiouvilleDef_126 w v - norm_integral_eq_of_measurable_lem w * Real.sqrt D ≤
      E.S.b w (E.S.nu_2 (E.A • (u ⊞₂ v))) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5054]; exact h1
  have h2' : E.S.b w (E.S.nu_2 (E.A • (u ⊞₂ v))) - E.S.b w (E.S.nu_2 (E.A • u')) ≤
      norm_integral_eq_of_measurable_lem w * (a * dist (u ⊞₂ v) u') := (abs_sub_le_iff.1 h2).1
  linarith only [h_eq_hyp_8490, h2', hsq, val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170, h_step_hyp_38444]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2062

end
