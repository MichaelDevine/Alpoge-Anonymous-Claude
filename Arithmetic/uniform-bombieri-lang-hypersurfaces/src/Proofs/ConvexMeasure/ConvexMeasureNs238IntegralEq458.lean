import Mathlib

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs2176.ConvexMeasureNs238

private lemma integral_eq_lem_458 (F : ℂ → ℝ≥0∞) (ρ θ : ℝ) :
    ∫⁻ z in ball (0 : ℂ) ρ, F (exp (θ * I) * z) = ∫⁻ z in ball (0 : ℂ) ρ, F z := by
  set e : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp θ)
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have h_eq_hyp_2418 : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  have he : ∀ z, e z = exp (θ * I) * z := fun z => by simp [e, rotation_apply, Circle.coe_exp]
  have hpre : e ⁻¹' ball (0 : ℂ) ρ = ball 0 ρ := by
    ext z
    simp only [mem_preimage, mem_ball_zero_iff, he, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have := hmp.setLIntegral_comp_preimage_emb h_eq_hyp_2418 F (ball 0 ρ)
  rw [hpre] at this
  simpa only [he] using this

private lemma norm_eq_lem_178 (c z : ℂ) (θ : ℝ) :
    c + exp (θ * I) * z = circleMap c ‖z‖ (θ + arg z) := by
  conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
  rw [circleMap]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

private lemma norm_integral_eq_of_cont_lem {f : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hf : ContinuousOn f (closedBall c ρ)) (h0 : ∀ z ∈ closedBall c ρ, 0 ≤ f z) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) ρ) :
    ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (f (c + exp (θ * I) * z)) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage f c ‖z‖) := by
  have hzρ : ‖z‖ < ρ := mem_ball_zero_iff.mp hz
  have hmaps : ∀ θ : ℝ, circleMap c ‖z‖ (θ + arg z) ∈ closedBall c ρ := by
    intro θ
    rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_norm]
    exact hzρ.le
  set g : ℝ → ℝ := fun θ => f (circleMap c ‖z‖ (θ + arg z)) with hg
  have matrix_linear_mem_lem_2216 : Continuous g :=
    hf.comp_continuous ((continuous_circleMap c ‖z‖).comp (continuous_id.add continuous_const)) hmaps
  have hg0 : ∀ θ, 0 ≤ g θ := fun θ => h0 _ (hmaps θ)
  have matrix_linear_exists_lem_288 : ∀ θ : ℝ, f (c + exp (θ * I) * z) = g θ := fun θ => by
    rw [hg, norm_eq_lem_178]
  simp_rw [matrix_linear_exists_lem_288]
  rw [← ofReal_integral_eq_lintegral_ofReal (matrix_linear_mem_lem_2216.integrableOn_Ioc)
    (Eventually.of_forall hg0), ← intervalIntegral.integral_of_le (by positivity),
    Real.circleAverage_eq_integral_add (arg z)]
  congr 1
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem norm_integral_eq_of_cont_lem_2 {f : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hf : ContinuousOn f (closedBall c ρ)) (h0 : ∀ z ∈ closedBall c ρ, 0 ≤ f z) :
    ∫⁻ z in ball (0 : ℂ) ρ, ENNReal.ofReal (f (c + z)) =
      ∫⁻ z in ball (0 : ℂ) ρ, ENNReal.ofReal (Real.circleAverage f c ‖z‖) := by
  classical
  set F : ℂ → ℝ≥0∞ := (closedBall (0 : ℂ) ρ).piecewise (fun z => ENNReal.ofReal (f (c + z))) 0
    with h_step_hyp_33128
  have hcont : ContinuousOn (fun z => ENNReal.ofReal (f (c + z))) (closedBall (0 : ℂ) ρ) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn (hf.comp (by fun_prop) ?_)
    intro z hz
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    simpa using hz
  have h_eq_hyp_1120 : Measurable F :=
    hcont.measurable_piecewise continuousOn_const measurableSet_closedBall
  have h_norm_lt_hyp_86 : ∀ z, ‖z‖ < ρ → F z = ENNReal.ofReal (f (c + z)) := fun z hz =>
    Set.piecewise_eq_of_mem _ _ _ (mem_closedBall_zero_iff.mpr hz.le)
  have hL : ∫⁻ z in ball (0 : ℂ) ρ, ENNReal.ofReal (f (c + z)) = ∫⁻ z in ball (0 : ℂ) ρ, F z :=
    setLIntegral_congr_fun measurableSet_ball fun z hz => (h_norm_lt_hyp_86 z (mem_ball_zero_iff.mp hz)).symm
  have h_step_hyp_53306 : ∀ θ : ℝ, ∫⁻ z in ball (0 : ℂ) ρ, F (exp (θ * I) * z) = ∫⁻ z in ball (0 : ℂ) ρ, F z :=
    integral_eq_lem_458 F ρ
  have hmeas : Measurable fun p : ℝ × ℂ => F (exp (p.1 * I) * p.2) :=
    h_eq_hyp_1120.comp (by fun_prop)
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Ioc 0 (2 * Real.pi)))
    (ν := volume.restrict (ball (0 : ℂ) ρ)) (f := fun θ z => F (exp (θ * I) * z))
    hmeas.aemeasurable
  simp_rw [h_step_hyp_53306] at hswap
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero] at hswap
  have core_arithmetic_prop_lem_2620 : ∀ z ∈ ball (0 : ℂ) ρ, ∫⁻ θ in Ioc 0 (2 * Real.pi), F (exp (θ * I) * z) =
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (Real.circleAverage f c ‖z‖) := by
    intro z hz
    have hz' : ‖z‖ < ρ := mem_ball_zero_iff.mp hz
    have : ∀ θ : ℝ, F (exp (θ * I) * z) = ENNReal.ofReal (f (c + exp (θ * I) * z)) := fun θ => by
      apply h_norm_lt_hyp_86
      rwa [norm_mul, norm_exp_ofReal_mul_I, one_mul]
    simp_rw [this]
    rw [norm_integral_eq_of_cont_lem hf h0 hz, ENNReal.ofReal_mul (by positivity)]
  rw [setLIntegral_congr_fun measurableSet_ball core_arithmetic_prop_lem_2620, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hswap
  rw [hL]
  have h2 : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by simp [Real.pi_pos]
  rw [mul_comm] at hswap
  exact (ENNReal.mul_right_inj h2 ENNReal.ofReal_ne_top).mp hswap

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs2176.ConvexMeasureNs238
