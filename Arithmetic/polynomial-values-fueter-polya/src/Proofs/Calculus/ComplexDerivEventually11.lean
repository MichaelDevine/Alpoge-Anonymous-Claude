module
public import Proofs.Metric.ComplexDistNorm5
public import Proofs.Calculus.ComplexDerivDist8

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

private theorem aux_sym_9723 {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (z : ℍ) : AnalyticOnNhd ℂ (fun w ↦ F (ofComplex (aux_sym_2820 z w))) (Metric.ball 0 1) := by
  have h₁ : DifferentiableOn ℂ (F ∘ ofComplex) {w : ℂ | 0 < w.im} := mdifferentiable_iff.mp hF
  have h₂ : DifferentiableOn ℂ ((F ∘ ofComplex) ∘ aux_sym_2820 z) (Metric.ball 0 1) :=
    h₁.comp (complex_dist_lem_5 z).differentiableOn
      fun w hw ↦ aux_sym_946 z (mem_ball_zero_iff.mp hw)
  exact h₂.analyticOnNhd Metric.isOpen_ball

private theorem complex_dist_subset_lem {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Metric.sphere (0 : ℂ) |r| ⊆ Metric.ball 0 1 := by
  intro w hw
  rw [mem_sphere_zero_iff_norm, abs_of_nonneg hr₀] at hw
  rw [mem_ball_zero_iff, hw]
  exact hr₁

private theorem norm_log_of_complex_lem_4 (F : ℍ → ℂ) (k : ℝ) (z : ℍ) {w : ℂ}
    (hw : ‖w‖ < 1) (hF : F (ofComplex (aux_sym_2820 z w)) ≠ 0) :
    Real.log (aux_sym_6391 k F (ofComplex (aux_sym_2820 z w))) =
      Real.log ‖F (ofComplex (aux_sym_2820 z w))‖ + k * Real.log (aux_sym_2820 z w).im := by
  have aux_sym_6739 := aux_sym_946 z hw
  have hcoe : (ofComplex (aux_sym_2820 z w)).im = (aux_sym_2820 z w).im := by
    rw [ofComplex_apply_of_im_pos aux_sym_6739]
    rfl
  rw [aux_sym_6391, hcoe, Real.log_mul (norm_ne_zero_iff.mpr hF) (Real.rpow_pos_of_pos aux_sym_6739 k).ne',
    Real.log_rpow aux_sym_6739]

private theorem log_lem_10 (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r < 1) : CircleIntegrable (fun w ↦ k * Real.log (aux_sym_2820 z w).im) 0 r := by
  have hsub := complex_dist_subset_lem hr₀ hr₁
  refine ContinuousOn.circleIntegrable' (continuousOn_const.mul (ContinuousOn.log ?_ ?_))
  · exact Complex.continuous_im.comp_continuousOn
      ((complex_dist_lem_5 z).continuousOn.mono hsub)
  · exact fun w hw ↦ (aux_sym_946 z (mem_ball_zero_iff.mp (hsub hw))).ne'

private theorem complex_filter_of_eventually_lem {F : ℍ → ℂ} (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r < 1)
    (aux_sym_8036 : ∀ᶠ w in Filter.codiscreteWithin (Metric.ball (0 : ℂ) 1),
      F (ofComplex (aux_sym_2820 z w)) ≠ 0) :
    (fun w ↦ Real.log (aux_sym_6391 k F (ofComplex (aux_sym_2820 z w)))) =ᶠ[
      Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |r|)]
      fun w ↦ Real.log ‖F (ofComplex (aux_sym_2820 z w))‖ + k * Real.log (aux_sym_2820 z w).im := by
  have hsub := complex_dist_subset_lem hr₀ hr₁
  filter_upwards [Filter.codiscreteWithin_mono hsub aux_sym_8036,
    Filter.self_mem_codiscreteWithin (Metric.sphere (0 : ℂ) |r|)] with w hw hws
  exact norm_log_of_complex_lem_4 F k z (mem_ball_zero_iff.mp (hsub hws)) hw

theorem log_of_complex_lem {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    CircleIntegrable (fun w ↦ Real.log (aux_sym_6391 k F (ofComplex (aux_sym_2820 z w)))) 0 r := by
  rcases (aux_sym_9723 hF z).eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_ball (0 : ℂ) 1).isPreconnected with h0 | aux_sym_8036
  · have hsub := complex_dist_subset_lem hr₀ hr₁
    refine (circleIntegrable_congr fun w hw ↦ ?_).mpr (circleIntegrable_const 0 0 r)
    have h := h0 (hsub hw)
    simp only [Pi.zero_apply] at h
    simp [aux_sym_6391, h]
  · exact ((norm_log_of_complex_lem_3 hF z hr₀ hr₁).add
      (log_lem_10 k z hr₀ hr₁)).congr_codiscreteWithin
      (complex_filter_of_eventually_lem k z hr₀ hr₁ aux_sym_8036).symm

theorem log_le_of_complex_lem_2 {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (k : ℝ) {z : ℍ} (hz : F z ≠ 0) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Real.log (aux_sym_6391 k F z) ≤
      Real.circleAverage (fun w ↦ Real.log (aux_sym_6391 k F (ofComplex (aux_sym_2820 z w)))) 0 r -
        k * Real.log (1 - r ^ 2) := by
  have aux_sym_1515 : F (ofComplex (aux_sym_2820 z 0)) = F z := by rw [aux_eq_lem_5134, ofComplex_apply]
  rcases hr₀.eq_or_lt with rfl | hr
  · simp [aux_eq_lem_5134, ofComplex_apply]
  have h_step_46109 : Real.log (aux_sym_6391 k F z) = Real.log ‖F z‖ + k * Real.log z.im := by
    rw [aux_sym_6391, Real.log_mul (norm_ne_zero_iff.mpr hz) (Real.rpow_pos_of_pos z.im_pos k).ne',
      Real.log_rpow z.im_pos]
  rcases (aux_sym_9723 hF z).eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_ball (0 : ℂ) 1).isPreconnected with h0 | aux_sym_8036
  · have h := h0 (Metric.mem_ball_self one_pos)
    simp only [Pi.zero_apply, aux_sym_1515] at h
    exact absurd h hz
  have aux_sym_1264 : Real.circleAverage
      (fun w ↦ Real.log ‖F (ofComplex (aux_sym_2820 z w))‖ + k * Real.log (aux_sym_2820 z w).im) 0 r =
      Real.circleAverage (fun w ↦ Real.log ‖F (ofComplex (aux_sym_2820 z w))‖) 0 r +
        Real.circleAverage (fun w ↦ k * Real.log (aux_sym_2820 z w).im) 0 r :=
    Real.circleAverage_add (norm_log_of_complex_lem_3 hF z hr₀ hr₁)
      (log_lem_10 k z hr₀ hr₁)
  have aux_sym_6739 : Real.circleAverage (fun w ↦ k * Real.log (aux_sym_2820 z w).im) 0 r =
      k * (Real.log z.im + Real.log (1 - r ^ 2)) := by
    rw [← log_lem_38 z hr₀ hr₁]
    exact Real.circleAverage_fun_smul (𝕜 := ℝ) (E := ℝ) (a := k)
  have aux_sym_5952 := norm_log_le_of_complex_lem_12 hF hz hr₀ hr₁
  rw [Real.circleAverage_congr_codiscreteWithin (complex_filter_of_eventually_lem k z hr₀ hr₁ aux_sym_8036)
    hr.ne', aux_sym_1264, aux_sym_6739, h_step_46109]
  linarith [mul_add k (Real.log z.im) (Real.log (1 - r ^ 2))]

end UpperHalfPlane
