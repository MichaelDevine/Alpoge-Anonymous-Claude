module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs1632
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sqrt_prop_lem_14 (w : Quantitative.CombinatoricsGraphNs232 L) {Γ : Type} {Y : towerBound → Γ} (hY : Loc Y) {T : ℝ} (hT : 10 ^ 8 ≤ T)
    (hH : PlacedTensorLiouville.MatrixLinearNs370.H Y ≤ T ^ (1 / 4 : ℝ)) : PolynomialRingsNs1660 w.toExt (Real.sqrt T) (T ^ 3)⁻¹ (IsMvpolyPolyIdealEqZeroPred12 w.W Y) := by
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  let a : ℝ≥0 := ⟨Real.sqrt T, Real.sqrt_nonneg T⟩
  have ha0 : 0 < a := by
    change (0 : ℝ) < Real.sqrt T
    exact Real.sqrt_pos.mpr val_fld_2864
  have h_step_hyp_25766 : (a : ℝ) ^ 2 = T := Real.sq_sqrt val_fld_2864.le
  refine ⟨(IsMvpolyPolyIdealEqZeroPred12 w.W Y).convex_measure_le_lem_8 a, convex_measure_eq_lem_1712 a _, ?_⟩
  have hd := ConvexMeasureExactNs2.convex_measure_le_lem_1708 (convex_measure_eq_lem_3354 (W := w.W) hY) (le_refl (norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Y))) ha0 (k := 20) (by norm_num)
  have hn : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Y) ^ 2 = PlacedTensorLiouville.MatrixLinearNs370.H Y := convex_measure_eq_lem_5852 hY
  rw [h_step_hyp_25766, hn] at hd
  set u := T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos val_fld_2864 _
  have h_lt_hyp_562 : u ^ 4 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_le_hyp_13306 : (100 : ℝ) ≤ u := by
    have h4 : (100 : ℝ) ^ 4 ≤ u ^ 4 := by rw [h_lt_hyp_562]; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hu0.le (by norm_num)).mp h4
  set v := u⁻¹ with core_arithmetic_eq_lem_15176
  have abs_sum_le_lem_246 : 0 < v := inv_pos.mpr hu0
  have huv : u * v = 1 := mul_inv_cancel₀ hu0.ne'
  have h_le_hyp_11412 : v ≤ 1 / 100 := by
    rw [core_arithmetic_eq_lem_15176, one_div]
    exact inv_anti₀ (by norm_num) h_le_hyp_13306
  have h_ne_zero_hyp_280 : 0 ≤ PlacedTensorLiouville.MatrixLinearNs370.H Y := by rw [← hn]; positivity
  set q := 2 * ((20 : ℕ) : ℝ) * PlacedTensorLiouville.MatrixLinearNs370.H Y / T with hq
  have polynomial_rings_eq_lem_1442 : 0 ≤ q := by rw [hq]; positivity
  have hqv : q ≤ 40 * v ^ 3 := by
    rw [hq, ← h_lt_hyp_562, div_le_iff₀ (by positivity)]
    have : 40 * v ^ 3 * u ^ 4 = 40 * u * (u * v) ^ 3 := by ring
    rw [this, huv]
    push_cast
    nlinarith
  have h_ne_zero_hyp_226 : q ^ 20 ≤ (40 * v ^ 3) ^ 20 := pow_le_pow_left₀ polynomial_rings_eq_lem_1442 hqv 20
  have hsq : dist (IsMvpolyPolyIdealEqZeroPred12 w.W Y) ((IsMvpolyPolyIdealEqZeroPred12 w.W Y).convex_measure_le_lem_8 a) ^ 2 ≤ ((T ^ 3)⁻¹) ^ 2 := by
    have h_val_lt_hyp_40 : (T ^ 3)⁻¹ = v ^ 12 := by
      rw [← h_lt_hyp_562, core_arithmetic_eq_lem_15176]
      ring
    have h_eq_hyp_1326 : T * q ^ 20 ≤ v ^ 24 := by
      calc T * q ^ 20 ≤ u ^ 4 * (40 * v ^ 3) ^ 20 := by
              rw [← h_lt_hyp_562]; exact mul_le_mul_of_nonneg_left h_ne_zero_hyp_226 (by positivity)
        _ = (u * v) ^ 4 * (40 ^ 20 * v ^ 32) * v ^ 24 := by ring
        _ ≤ 1 * 1 * v ^ 24 := by
              rw [huv, one_pow]
              gcongr
              calc (40 : ℝ) ^ 20 * v ^ 32 ≤ 40 ^ 20 * (1 / 100) ^ 32 := by gcongr
                _ ≤ 1 := by norm_num
        _ = v ^ 24 := by ring
    rw [h_val_lt_hyp_40]
    calc dist (IsMvpolyPolyIdealEqZeroPred12 w.W Y) ((IsMvpolyPolyIdealEqZeroPred12 w.W Y).convex_measure_le_lem_8 a) ^ 2 ≤ T * q ^ 20 := hd
      _ ≤ v ^ 24 := h_eq_hyp_1326
      _ = (v ^ 12) ^ 2 := by ring
  have hpos : 0 ≤ (T ^ 3)⁻¹ := by positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hpos (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

end ArtinDedekindLSeries.ArtinGaloisNs1632

end
