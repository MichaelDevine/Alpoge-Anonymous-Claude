import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1722

open ComplexConjugate

private theorem convex_measure_eq_lem_7624 (D : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (x y : ℝ) :
    D (x • (1 : ℂ) + y • I) (x • (1 : ℂ) + y • I) =
      x ^ 2 * D 1 1 + x * y * (D 1 I + D I 1) + y ^ 2 * D I I := by
  simp only [map_add, map_smul, smul_eq_mul, add_apply, smul_apply]
  ring

theorem norm_eq_lem_418 {u : ℂ → ℝ} {z : ℂ} (c : ℂ) : derivDef_60 u z c = ‖c‖ ^ 2 * derivDef_60 u z 1 := by
  set D := fderiv ℝ (fderiv ℝ u) z
  have hc : c.re • (1 : ℂ) + c.im • I = c := by apply Complex.ext <;> simp
  have hIc : (-c.im) • (1 : ℂ) + c.re • I = I • c := by apply Complex.ext <;> simp
  have h0 : (1 : ℝ) • (1 : ℂ) + (0 : ℝ) • I = 1 := by simp
  have h1 : (0 : ℝ) • (1 : ℂ) + (1 : ℝ) • I = I • (1 : ℂ) := by simp
  have e1 := convex_measure_eq_lem_7624 D c.re c.im
  have e2 := convex_measure_eq_lem_7624 D (-c.im) c.re
  have matrix_linear_eq_lem_9940 := convex_measure_eq_lem_7624 D 1 0
  have matrix_linear_eq_lem_662 := convex_measure_eq_lem_7624 D 0 1
  rw [hc] at e1
  rw [hIc] at e2
  rw [h0] at matrix_linear_eq_lem_9940
  rw [h1] at matrix_linear_eq_lem_662
  simp only [derivDef_60]
  rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, Complex.sq_norm, Complex.normSq_apply]
  ring

private def IsNormNeZeroPred16 (a z : ℂ) : ℂ := (z + a) / (1 + conj a * z)

private theorem convex_measure_ne_zero_of_norm_lem {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 1 + conj a * z ≠ 0 := by
  intro h
  have h' : conj a * z = -1 := by linear_combination h
  have h'' := congrArg norm h'
  simp only [norm_mul, Complex.norm_conj, norm_neg, norm_one] at h''
  have : ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg a)
  linarith

private theorem norm_eq_lem_380 {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖IsNormNeZeroPred16 a z‖ ^ 2 - 1 = (‖z‖ ^ 2 - 1) * (1 - ‖a‖ ^ 2) / ‖1 + conj a * z‖ ^ 2 := by
  have hd := convex_measure_ne_zero_of_norm_lem ha hz
  have hd' : ‖1 + conj a * z‖ ^ 2 ≠ 0 := by positivity
  rw [IsNormNeZeroPred16, norm_div, div_pow, eq_div_iff hd', sub_mul, div_mul_cancel₀ _ hd']
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

private theorem norm_le_lem_172 {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : ‖IsNormNeZeroPred16 a z‖ ≤ 1 := by
  have h := norm_eq_lem_380 ha hz
  have hnum : (‖z‖ ^ 2 - 1) * (1 - ‖a‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg a])
  have : ‖IsNormNeZeroPred16 a z‖ ^ 2 - 1 ≤ 0 := h ▸ div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  nlinarith [norm_nonneg (IsNormNeZeroPred16 a z)]

private theorem norm_lt_lem_64 {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖IsNormNeZeroPred16 a z‖ < 1 := by
  have h := norm_eq_lem_380 ha hz.le
  have hd := convex_measure_ne_zero_of_norm_lem ha hz.le
  have hnum : (‖z‖ ^ 2 - 1) * (1 - ‖a‖ ^ 2) < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg a])
  have hpos : 0 < ‖1 + conj a * z‖ ^ 2 := by positivity
  have : ‖IsNormNeZeroPred16 a z‖ ^ 2 - 1 < 0 := h ▸ div_neg_of_neg_of_pos hnum hpos
  nlinarith [norm_nonneg (IsNormNeZeroPred16 a z)]

private theorem norm_eq_lem_396 {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) : ‖IsNormNeZeroPred16 a z‖ = 1 := by
  have h := norm_eq_lem_380 ha hz.le
  rw [hz] at h
  have h2 : ‖IsNormNeZeroPred16 a z‖ ^ 2 = 1 ^ 2 := by
    have : (1 ^ 2 - 1 : ℝ) * (1 - ‖a‖ ^ 2) / ‖1 + conj a * z‖ ^ 2 = 0 := by simp
    linarith
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h2

private theorem convex_measure_eq_of_norm_lem_14 {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ (IsNormNeZeroPred16 a) z := by
  have h1 : AnalyticAt ℂ (fun w : ℂ => w + a) z := analyticAt_id.add analyticAt_const
  have h2 : AnalyticAt ℂ (fun w : ℂ => 1 + conj a * w) z := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  exact h1.div h2 (convex_measure_ne_zero_of_norm_lem ha hz)

theorem convex_measure_le_lem_2356 (hL : IsMatrixExistsPred148) (hG : IsLogNormIntegralMemPred) {u : ℂ → ℝ} {M : ℝ}
    (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) (h_le_hyp_790 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ derivDef_60 u z 1)
    (hM : ∀ z ∈ sphere (0 : ℂ) 1, u z ≤ M) : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≤ M := by
  intro a matrix_linear_eq_lem_13314
  rw [mem_closedBall_zero_iff] at matrix_linear_eq_lem_13314
  rcases matrix_linear_eq_lem_13314.lt_or_eq with ha | ha
  swap
  · exact hM a (mem_sphere_zero_iff_norm.2 ha)
  set φ := IsNormNeZeroPred16 a with hφ
  have mvpoly_poly_coeff_eq_lem_106 : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 (norm_le_lem_172 ha (mem_closedBall_zero_iff.1 hz))
  have val_fld_1540 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (u ∘ φ) z := fun z hz =>
    (hu (φ z) (mvpoly_poly_coeff_eq_lem_106 z hz)).comp z
      ((convex_measure_eq_of_norm_lem_14 ha (mem_closedBall_zero_iff.1 hz)).contDiffAt.restrict_scalars ℝ)
  have h_eq_hyp_4182 := hG.1 (u ∘ φ) val_fld_1540
  have hint : 0 ≤ ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * derivDef_60 (u ∘ φ) z 1 := by
    refine setIntegral_nonneg measurableSet_ball fun z hz => ?_
    have hz' := mem_ball_zero_iff.1 hz
    have hzC : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have diff_on_diff_exists_lem_8 : 0 ≤ -Real.log ‖z‖ := neg_nonneg.2 (Real.log_nonpos (norm_nonneg z) hz'.le)
    have hcomp : derivDef_60 (u ∘ φ) z 1 = derivDef_60 u (φ z) (fderiv ℂ φ z 1) :=
      hL.2.1 ℂ ℂ u φ z 1 (hu (φ z) (mvpoly_poly_coeff_eq_lem_106 z hzC)) (convex_measure_eq_of_norm_lem_14 ha hz'.le)
    have h_step_hyp_24042 : 0 ≤ derivDef_60 (u ∘ φ) z 1 := by
      rw [hcomp, norm_eq_lem_418]
      exact mul_nonneg (by positivity)
        (h_le_hyp_790 (φ z) (mem_ball_zero_iff.2 (norm_lt_lem_64 ha hz')))
    have : 0 ≤ 2 / Real.pi := by positivity
    positivity
  have h_step_hyp_41202 : Real.circleAverage (u ∘ φ) 0 1 ≤ M := by
    refine Real.circleAverage_mono_on_of_le_circle ?_ ?_
    · exact ContinuousOn.circleIntegrable zero_le_one fun z hz =>
        (val_fld_1540 z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
    · intro z hz
      rw [abs_one] at hz
      exact hM (φ z) (mem_sphere_zero_iff_norm.2
        (norm_eq_lem_396 ha (mem_sphere_zero_iff_norm.1 hz)))
  have h0 : (u ∘ φ) 0 = u a := by simp [hφ, IsNormNeZeroPred16]
  linarith

end Arithmetic2.Hyperbolic.ConvexMeasureNs1722
