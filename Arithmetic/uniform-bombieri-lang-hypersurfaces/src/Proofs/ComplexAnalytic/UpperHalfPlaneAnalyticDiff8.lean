module
public import Proofs.ConvexMeasure.UpperHalfPlaneLogEq116
public import Proofs.ComplexAnalytic.UpperHalfPlaneAnalyticDiff

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

private theorem analytic_prop_of_diff_lem_8 {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (z : ℍ) : AnalyticOnNhd ℂ (fun w ↦ F (ofComplex (coreArithmeticDef_750 z w))) (Metric.ball 0 1) := by
  have h₁ : DifferentiableOn ℂ (F ∘ ofComplex) {w : ℂ | 0 < w.im} := mdifferentiable_iff.mp hF
  have h₂ : DifferentiableOn ℂ ((F ∘ ofComplex) ∘ coreArithmeticDef_750 z) (Metric.ball 0 1) :=
    h₁.comp (diff_on_diff_analytic_ne_zero_lem z).differentiableOn
      fun w hw ↦ norm_lt_lem_8 z (mem_ball_zero_iff.mp hw)
  exact h₂.analyticOnNhd Metric.isOpen_ball

private theorem abs_subset_lem_26 {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Metric.sphere (0 : ℂ) |r| ⊆ Metric.ball 0 1 := by
  intro w hw
  rw [mem_sphere_zero_iff_norm, abs_of_nonneg hr₀] at hw
  rw [mem_ball_zero_iff, hw]
  exact hr₁

private theorem log_norm_eq_lem_8 (F : ℍ → ℂ) (k : ℝ) (z : ℍ) {w : ℂ}
    (hw : ‖w‖ < 1) (hF : F (ofComplex (coreArithmeticDef_750 z w)) ≠ 0) :
    Real.log (mvpolyPolyExpDef k F (ofComplex (coreArithmeticDef_750 z w))) =
      Real.log ‖F (ofComplex (coreArithmeticDef_750 z w))‖ + k * Real.log (coreArithmeticDef_750 z w).im := by
  have core_arithmetic_eq_of_has_deriv_lem := norm_lt_lem_8 z hw
  have hcoe : (ofComplex (coreArithmeticDef_750 z w)).im = (coreArithmeticDef_750 z w).im := by
    rw [ofComplex_apply_of_im_pos core_arithmetic_eq_of_has_deriv_lem]
    rfl
  rw [mvpolyPolyExpDef, hcoe, Real.log_mul (norm_ne_zero_iff.mpr hF) (Real.rpow_pos_of_pos core_arithmetic_eq_of_has_deriv_lem k).ne',
    Real.log_rpow core_arithmetic_eq_of_has_deriv_lem]

private theorem integrable_log_prop_lem (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r < 1) : CircleIntegrable (fun w ↦ k * Real.log (coreArithmeticDef_750 z w).im) 0 r := by
  have hsub := abs_subset_lem_26 hr₀ hr₁
  refine ContinuousOn.circleIntegrable' (continuousOn_const.mul (ContinuousOn.log ?_ ?_))
  · exact Complex.continuous_im.comp_continuousOn
      ((diff_on_diff_analytic_ne_zero_lem z).continuousOn.mono hsub)
  · exact fun w hw ↦ (norm_lt_lem_8 z (mem_ball_zero_iff.mp (hsub hw))).ne'

private theorem discr_log_norm_eq_lem {F : ℍ → ℂ} (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r < 1)
    (coeff_ne_zero_of_val_lem : ∀ᶠ w in Filter.codiscreteWithin (Metric.ball (0 : ℂ) 1),
      F (ofComplex (coreArithmeticDef_750 z w)) ≠ 0) :
    (fun w ↦ Real.log (mvpolyPolyExpDef k F (ofComplex (coreArithmeticDef_750 z w)))) =ᶠ[
      Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |r|)]
      fun w ↦ Real.log ‖F (ofComplex (coreArithmeticDef_750 z w))‖ + k * Real.log (coreArithmeticDef_750 z w).im := by
  have hsub := abs_subset_lem_26 hr₀ hr₁
  filter_upwards [Filter.codiscreteWithin_mono hsub coeff_ne_zero_of_val_lem,
    Filter.self_mem_codiscreteWithin (Metric.sphere (0 : ℂ) |r|)] with w hw hws
  exact log_norm_eq_lem_8 F k z (mem_ball_zero_iff.mp (hsub hws)) hw

theorem integrable_log_prop_of_diff_lem_2 {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    CircleIntegrable (fun w ↦ Real.log (mvpolyPolyExpDef k F (ofComplex (coreArithmeticDef_750 z w)))) 0 r := by
  rcases (analytic_prop_of_diff_lem_8 hF z).eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_ball (0 : ℂ) 1).isPreconnected with h0 | coeff_ne_zero_of_val_lem
  · have hsub := abs_subset_lem_26 hr₀ hr₁
    refine (circleIntegrable_congr fun w hw ↦ ?_).mpr (circleIntegrable_const 0 0 r)
    have h := h0 (hsub hw)
    simp only [Pi.zero_apply] at h
    simp [mvpolyPolyExpDef, h]
  · exact ((integrable_log_prop_of_diff_lem hF z hr₀ hr₁).add
      (integrable_log_prop_lem k z hr₀ hr₁)).congr_codiscreteWithin
      (discr_log_norm_eq_lem k z hr₀ hr₁ coeff_ne_zero_of_val_lem).symm

theorem log_le_of_diff_lem {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (k : ℝ) {z : ℍ} (hz : F z ≠ 0) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Real.log (mvpolyPolyExpDef k F z) ≤
      Real.circleAverage (fun w ↦ Real.log (mvpolyPolyExpDef k F (ofComplex (coreArithmeticDef_750 z w)))) 0 r -
        k * Real.log (1 - r ^ 2) := by
  have zmodDef_48 : F (ofComplex (coreArithmeticDef_750 z 0)) = F z := by rw [norm_lt_lem_50, ofComplex_apply]
  rcases hr₀.eq_or_lt with rfl | hr
  · simp [norm_lt_lem_50, ofComplex_apply]
  have h_step_hyp_52076 : Real.log (mvpolyPolyExpDef k F z) = Real.log ‖F z‖ + k * Real.log z.im := by
    rw [mvpolyPolyExpDef, Real.log_mul (norm_ne_zero_iff.mpr hz) (Real.rpow_pos_of_pos z.im_pos k).ne',
      Real.log_rpow z.im_pos]
  rcases (analytic_prop_of_diff_lem_8 hF z).eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_ball (0 : ℂ) 1).isPreconnected with h0 | coeff_ne_zero_of_val_lem
  · have h := h0 (Metric.mem_ball_self one_pos)
    simp only [Pi.zero_apply, zmodDef_48] at h
    exact absurd h hz
  have matrix_linear_le_lem_250 : Real.circleAverage
      (fun w ↦ Real.log ‖F (ofComplex (coreArithmeticDef_750 z w))‖ + k * Real.log (coreArithmeticDef_750 z w).im) 0 r =
      Real.circleAverage (fun w ↦ Real.log ‖F (ofComplex (coreArithmeticDef_750 z w))‖) 0 r +
        Real.circleAverage (fun w ↦ k * Real.log (coreArithmeticDef_750 z w).im) 0 r :=
    Real.circleAverage_add (integrable_log_prop_of_diff_lem hF z hr₀ hr₁)
      (integrable_log_prop_lem k z hr₀ hr₁)
  have core_arithmetic_eq_of_has_deriv_lem : Real.circleAverage (fun w ↦ k * Real.log (coreArithmeticDef_750 z w).im) 0 r =
      k * (Real.log z.im + Real.log (1 - r ^ 2)) := by
    rw [← log_eq_lem_116 z hr₀ hr₁]
    exact Real.circleAverage_fun_smul (𝕜 := ℝ) (E := ℝ) (a := k)
  have matrix_eq_zero_lem_168 := log_norm_le_of_diff_lem hF hz hr₀ hr₁
  rw [Real.circleAverage_congr_codiscreteWithin (discr_log_norm_eq_lem k z hr₀ hr₁ coeff_ne_zero_of_val_lem)
    hr.ne', matrix_linear_le_lem_250, core_arithmetic_eq_of_has_deriv_lem, h_step_hyp_52076]
  linarith [mul_add k (Real.log z.im) (Real.log (1 - r ^ 2))]

end UpperHalfPlane
