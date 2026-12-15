module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic1628
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeLeLog
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart24
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

theorem prime_le_lem_84 (w : CombinatoricsGraphNs232) {T MatrixLinearNs540 lo : ℝ} (hT : 100 ≤ T) (prop_fld_806 : 100 ≤ MatrixLinearNs540) (hlo : 1 ≤ lo)
    (h_le_hyp_6344 : lo ≤ MatrixLinearNs540) {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) (hH : H Z ≤ 4 * T) :
    ∃ x' : w.A.M.F, w.A.ConvexMeasureReductionNs2 x' ∧ ConvexMeasureNs836 x' (IsLogCardNeZeroPred MatrixLinearNs540 T) ∧ w.d.D x' ≤ 2000 * (lo * T + lo + 1) ∧
      dist x' (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ≤ 3 ∧
      (∀ P : Nat.Primes, dist (w.A.primeDef_126 P x') (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ≤ 3) ∧
      norm_integral_eq_of_measurable_lem x' ^ 2 ≤ 10 * MatrixLinearNs540 ^ 2 * T := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h_lt_hyp_1960 : H Z ≤ T ^ 2 := by nlinarith
  have h_log_height_hyp_12 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_step_hyp_39776 : Real.log lo ≤ MatrixLinearNs540 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have diff_on_diff_exists_lem_8 : Real.log (T * lo) ≤ T + MatrixLinearNs540 := by
    rw [Real.log_mul (by linarith) (by linarith)]; linarith
  have hR₀ : lo * 20 * T * (1 + Real.log (T * lo)) + 3 ≤ (IsLogCardNeZeroPred MatrixLinearNs540 T : ℝ) := by
    have h1 : lo * 20 * T * (1 + Real.log (T * lo)) ≤ MatrixLinearNs540 * 20 * T * (1 + T + MatrixLinearNs540) := by
      have h_ne_zero_hyp_608 : 0 ≤ 1 + Real.log (T * lo) := by
        have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ T * lo); linarith
      calc lo * 20 * T * (1 + Real.log (T * lo)) ≤ MatrixLinearNs540 * 20 * T * (1 + Real.log (T * lo)) := by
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
  obtain ⟨y, hf, hint, hD, hd, hP⟩ := prime_le_of_log_lem_4 w.witt_subspace_eq_of_mvpoly_poly_lem_350 IsConvexMeasureExistsPred82 val_fld_5822 h_lt_hyp_1960 hlo hR₀
  refine ⟨y, hf, hint, hD, hd, hP, ?_⟩
  have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ^ 2 = H Z := convex_measure_eq_lem_5852 IsConvexMeasureExistsPred82
  have h_step_hyp_2256 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ≤ 2 * √T := by
    have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) := dist_nonneg
    have hs : (2 * √T) ^ 2 = 4 * T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    nlinarith [Real.sqrt_nonneg T]
  have hny : norm_integral_eq_of_measurable_lem y ≤ 3 + lo * (2 * √T) := by
    have h1 : norm_integral_eq_of_measurable_lem y ≤ dist y (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) + norm_integral_eq_of_measurable_lem (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) :=
      dist_triangle _ _ _
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, Real.coe_toNNReal _ (by linarith)] at h1
    have : lo * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ≤ lo * (2 * √T) := mul_le_mul_of_nonneg_left h_step_hyp_2256 (by linarith)
    linarith
  have hy0 : 0 ≤ norm_integral_eq_of_measurable_lem y := dist_nonneg
  have h_sum_hyp_338 : √T ^ 2 = T := Real.sq_sqrt (by linarith)
  have hb : lo * (2 * √T) ≤ MatrixLinearNs540 * (2 * √T) := mul_le_mul_of_nonneg_right h_le_hyp_6344 (by positivity)
  have hsq : (3 + MatrixLinearNs540 * (2 * √T)) ^ 2 ≤ 10 * MatrixLinearNs540 ^ 2 * T := by
    nlinarith [Real.sqrt_nonneg T, sq_nonneg (3 - MatrixLinearNs540 * (2 * √T)), Real.sqrt_le_sqrt (show (100:ℝ) ≤ T from hT)]
  nlinarith

end AnalyticZeroFree
