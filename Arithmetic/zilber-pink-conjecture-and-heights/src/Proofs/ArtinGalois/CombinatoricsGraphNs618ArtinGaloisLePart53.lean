module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1034
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PrimeLeLog
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_of_exp_card_lem (w : CombinatoricsGraphNs232 L) {T MatrixLinearNs540 t : ℝ} (hT : 100 ≤ T) (prop_fld_806 : 100 ≤ MatrixLinearNs540) (prop_fld_2202 : w.artinGaloisDef_1328 ≤ T)
    (core_arithmetic_eq_lem_1284 : 1 ≤ t) (ht : t ≤ MatrixLinearNs540) {Θ : Type} [Fintype Θ] (Z : towerBound → Θ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) :
    ∃ y : w.W.M.F, w.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs836 y (IsLogCardNeZeroPred MatrixLinearNs540 T) ∧ w.height_2 y ≤ MatrixLinearNs540 ^ 2 * T ^ 2 ∧
      dist y (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 3 ∧
      (∀ P ∈ w.IsMultiplicativeSpectrumPoint, dist (w.zmodZmodDef P y) (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ≤ 3) ∧
      norm_integral_eq_of_measurable_lem y ^ 2 ≤ 10 * MatrixLinearNs540 ^ 2 * T := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_step_hyp_52250 : Loc Z := IsConvexMeasureExistsPred82.1
  have h_mem_hyp_2262 : PlacedTensorLiouville.MatrixLinearNs370.H Z ≤ 2 * T := by
    rw [MatrixLinearNs1134.H IsConvexMeasureExistsPred82]
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card Θ)).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; linarith
    · exact (Real.log_le_iff_le_exp h0).mpr hΘ
  have h_lt_hyp_1960 : PlacedTensorLiouville.MatrixLinearNs370.H Z ≤ T ^ 2 := by nlinarith
  have h_log_height_hyp_12 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos val_fld_2864).trans (by linarith)
  have h_log_hyp_156 : Real.log t ≤ MatrixLinearNs540 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have diff_on_diff_exists_lem_8 : Real.log (T * t) ≤ T + MatrixLinearNs540 := by
    rw [Real.log_mul (by linarith) (by linarith)]; linarith
  have hR₀ : t * 20 * T * (1 + Real.log (T * t)) + 3 ≤ (IsLogCardNeZeroPred MatrixLinearNs540 T : ℝ) := by
    have h1 : t * 20 * T * (1 + Real.log (T * t)) ≤ MatrixLinearNs540 * 20 * T * (1 + T + MatrixLinearNs540) := by
      have h_ne_zero_hyp_608 : 0 ≤ 1 + Real.log (T * t) := by
        have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ T * t); linarith
      calc t * 20 * T * (1 + Real.log (T * t)) ≤ MatrixLinearNs540 * 20 * T * (1 + Real.log (T * t)) := by
            apply mul_le_mul_of_nonneg_right _ h_ne_zero_hyp_608
            nlinarith
        _ ≤ MatrixLinearNs540 * 20 * T * (1 + T + MatrixLinearNs540) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    have h2 : MatrixLinearNs540 * 20 * T * (1 + T + MatrixLinearNs540) + 3 ≤ MatrixLinearNs540 ^ 2 * T ^ 2 := by
      have a1 : 20 * MatrixLinearNs540 * T ^ 2 ≤ MatrixLinearNs540 ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right prop_fld_806 (by positivity : (0:ℝ) ≤ MatrixLinearNs540 * T ^ 2)
        nlinarith [this]
      have a2 : 20 * MatrixLinearNs540 ^ 2 * T ≤ MatrixLinearNs540 ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right hT (by positivity : (0:ℝ) ≤ MatrixLinearNs540 ^ 2 * T)
        nlinarith [this]
      have a3 : 20 * MatrixLinearNs540 * T + 3 ≤ MatrixLinearNs540 ^ 2 * T ^ 2 / 5 := by
        have hbt : 10000 ≤ MatrixLinearNs540 * T := by nlinarith
        have := mul_le_mul_of_nonneg_right hbt (by positivity : (0:ℝ) ≤ MatrixLinearNs540 * T)
        nlinarith [this]
      nlinarith
    have h3 : MatrixLinearNs540 ^ 2 * T ^ 2 ≤ (IsLogCardNeZeroPred MatrixLinearNs540 T : ℝ) := Nat.le_ceil _
    linarith
  obtain ⟨y, hf, hint, hD, hd, -, hP⟩ := prime_le_of_log_lem_4 w h_step_hyp_52250 val_fld_5822 h_lt_hyp_1960 core_arithmetic_eq_lem_1284 hR₀
  refine ⟨y, hf, hint, ?_, hd, hP, ?_⟩
  · have hX : 0 ≤ t * T + t + 1 := by positivity
    have e1 : w.artinGaloisDef_1328 * (t * T + t + 1) ≤ T * (t * T + t + 1) := mul_le_mul_of_nonneg_right prop_fld_2202 hX
    have e2 : T * (t * T + t + 1) ≤ MatrixLinearNs540 ^ 2 * T ^ 2 := by
      have mvpoly_poly_eq_lem_1986 : t * T ≤ MatrixLinearNs540 * T := mul_le_mul_of_nonneg_right ht val_fld_2864.le
      have polynomial_rings_eq_lem_4406 : MatrixLinearNs540 * T + MatrixLinearNs540 + 1 ≤ MatrixLinearNs540 ^ 2 * T := by nlinarith
      nlinarith
    linarith
  · have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ^ 2 = PlacedTensorLiouville.MatrixLinearNs370.H Z := convex_measure_eq_lem_5852 h_step_hyp_52250
    have h_step_hyp_2256 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 2 * √T := by
      have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) := dist_nonneg
      have hs : (2 * √T) ^ 2 = 4 * T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      nlinarith [Real.sqrt_nonneg T]
    have hny : norm_integral_eq_of_measurable_lem y ≤ 3 + t * (2 * √T) := by
      have h1 : norm_integral_eq_of_measurable_lem y ≤ dist y (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W Z) + norm_integral_eq_of_measurable_lem (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W Z) :=
        dist_triangle _ _ _
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, Real.coe_toNNReal _ (by linarith)] at h1
      have : t * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ t * (2 * √T) := mul_le_mul_of_nonneg_left h_step_hyp_2256 (by linarith)
      linarith
    have hy0 : 0 ≤ norm_integral_eq_of_measurable_lem y := dist_nonneg
    have h_sum_hyp_338 : √T ^ 2 = T := Real.sq_sqrt (by linarith)
    have hb : t * (2 * √T) ≤ MatrixLinearNs540 * (2 * √T) := mul_le_mul_of_nonneg_right ht (by positivity)
    have hsq : (3 + MatrixLinearNs540 * (2 * √T)) ^ 2 ≤ 10 * MatrixLinearNs540 ^ 2 * T := by
      nlinarith [Real.sqrt_nonneg T, sq_nonneg (3 - MatrixLinearNs540 * (2 * √T)), Real.sqrt_le_sqrt (show (100:ℝ) ≤ T from hT)]
    nlinarith

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2156
