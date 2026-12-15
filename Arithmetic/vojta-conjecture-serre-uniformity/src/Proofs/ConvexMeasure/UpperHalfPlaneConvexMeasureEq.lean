module
public import Proofs.ComplexAnalytic.UpperHalfPlaneAnalyticDiff8
public import Proofs.ConvexMeasure.UpperHalfPlaneDeriv16
import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

open MeasureTheory Set

private lemma convex_measure_eq_lem_5422 (r θ : ℝ) :
    (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) = circleMap 0 r θ := by
  rw [circleMap_zero, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma integral_le_lem_22 (R : ℝ) (g : ℂ → ENNReal) :
    ∫⁻ w in Metric.ball (0 : ℂ) R, g w ≤
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * (Metric.ball (0 : ℂ) R).indicator g (circleMap 0 r θ) := by
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.lintegral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine (lintegral_prod_le _).trans_eq ?_
  simp only [Complex.polarCoord_symm_apply, convex_measure_eq_lem_5422, smul_eq_mul]

private lemma integral_eq_of_measurable_lem_22 (R : ℝ) {g : ℂ → ENNReal} (hg : Measurable g) :
    ∫⁻ w in Metric.ball (0 : ℂ) R, g w =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * (Metric.ball (0 : ℂ) R).indicator g (circleMap 0 r θ) := by
  have hc : Continuous fun p : ℝ × ℝ ↦
      (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) := by fun_prop
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.lintegral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
    Measure.volume_eq_prod, setLIntegral_prod]
  · simp only [Complex.polarCoord_symm_apply, convex_measure_eq_lem_5422, smul_eq_mul]
  · refine Measurable.aemeasurable ?_
    simp only [Complex.polarCoord_symm_apply, smul_eq_mul]
    exact measurable_fst.ennreal_ofReal.mul
      ((hg.indicator Metric.isOpen_ball.measurableSet).comp hc.measurable)

private lemma log_le_lem_1516 (k : ℝ) (F : ℍ → ℂ) (ζ : ℍ) : 0 ≤ mvpolyPolyExpDef k F ζ :=
  mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ζ.im_pos.le k)

private lemma log_le_lem_960 {ρ r : ℝ} (hr : 0 ≤ r) (h_eq_hyp_2206 : r < Real.tanh (ρ / 2)) :
    -Real.log (1 - r ^ 2) ≤ 2 * Real.log (Real.cosh (ρ / 2)) := by
  have h_log_hyp_450 := Real.cosh_pos (ρ / 2)
  have h1 : 1 - Real.tanh (ρ / 2) ^ 2 = (Real.cosh (ρ / 2))⁻¹ ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linarith [Real.cosh_sq (ρ / 2)]
  have h2 : (Real.cosh (ρ / 2))⁻¹ ^ 2 ≤ 1 - r ^ 2 := by
    rw [← h1]
    nlinarith [pow_le_pow_left₀ hr h_eq_hyp_2206.le 2]
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_inv] at h3
  push_cast at h3
  linarith

private lemma log_integral_le_of_diff_exp_lem {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) {k : ℝ} (hk : 0 ≤ k) {z : ℍ} (hz : F z ≠ 0) {ρ S : ℝ}
    (hρ : 0 < ρ) (hS0 : 0 ≤ S) (hS : ∀ ζ ∈ Metric.ball z ρ, mvpolyPolyExpDef k F ζ ≤ Real.exp S) :
    ∫⁻ ζ in Metric.ball z ρ, ENNReal.ofReal (S - Real.log (mvpolyPolyExpDef k F ζ)) ≤
      ENNReal.ofReal ((S - Real.log (mvpolyPolyExpDef k F z) + 2 * k * Real.log (Real.cosh (ρ / 2))) *
        (4 * Real.pi * Real.sinh (ρ / 2) ^ 2)) := by
  have h_le_hyp_2440 : Real.tanh (ρ / 2) < 1 := Real.tanh_lt_one _
  have hmem : ∀ w ∈ Metric.ball (0 : ℂ) (Real.tanh (ρ / 2)),
      ofComplex (coreArithmeticDef_750 z w) ∈ Metric.ball z ρ := by
    intro w hw
    have h := Set.mem_image_of_mem (coreArithmeticDef_750 z) hw
    rw [complex_analytic_eq_lem_638 z ρ] at h
    obtain ⟨ζ, hζ, he⟩ := h
    rw [← he, ofComplex_apply]
    exact hζ
  have h_step_hyp_50860 : ∀ ζ ∈ Metric.ball z ρ, Real.log (mvpolyPolyExpDef k F ζ) ≤ S := by
    intro ζ hζ
    rcases (log_le_lem_1516 k F ζ).eq_or_lt with h | h
    · rw [← h, Real.log_zero]
      exact hS0
    · exact (Real.log_le_log h (hS ζ hζ)).trans (Real.log_exp S).le
  have h_step_hyp_58438 : ∀ r θ : ℝ, 0 < r →
      (circleMap 0 r θ ∈ Metric.ball (0 : ℂ) (Real.tanh (ρ / 2)) ↔ r < Real.tanh (ρ / 2)) := by
    intro r θ hr
    rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr]
  have h_eq_hyp_5310 := h_step_hyp_50860 z (Metric.mem_ball_self hρ)
  have val_fld_5594 : 0 ≤ S - Real.log (mvpolyPolyExpDef k F z) + 2 * k * Real.log (Real.cosh (ρ / 2)) := by
    have := Real.log_nonneg (Real.one_le_cosh (ρ / 2))
    nlinarith
  have h_step_hyp_41202 : ∀ r, 0 < r → r < Real.tanh (ρ / 2) →
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal
          (S - Real.log (mvpolyPolyExpDef k F (ofComplex (coreArithmeticDef_750 z (circleMap 0 r θ))))) ≤
        ENNReal.ofReal (2 * Real.pi *
          (S - Real.log (mvpolyPolyExpDef k F z) + 2 * k * Real.log (Real.cosh (ρ / 2)))) := by
    intro r hr h_eq_hyp_2206
    have hr1 : r < 1 := h_eq_hyp_2206.trans h_le_hyp_2440
    have h_eq_hyp_4546 := integrable_log_prop_of_diff_lem_2 hF k z hr.le hr1
    have hper : Function.Periodic
        (fun θ ↦ S - Real.log (mvpolyPolyExpDef k F (ofComplex (coreArithmeticDef_750 z (circleMap 0 r θ)))))
        (2 * Real.pi) := fun θ ↦ by simp only [periodic_circleMap 0 r θ]
    have hint : IntervalIntegrable
        (fun θ ↦ S - Real.log (mvpolyPolyExpDef k F (ofComplex (coreArithmeticDef_750 z (circleMap 0 r θ)))))
        volume 0 (0 + 2 * Real.pi) := by
      rw [zero_add]
      exact intervalIntegrable_const.sub h_eq_hyp_4546
    have hint' := hper.intervalIntegrable Real.two_pi_pos.ne' hint (-Real.pi) Real.pi
    have hnn : ∀ θ : ℝ,
        0 ≤ S - Real.log (mvpolyPolyExpDef k F (ofComplex (coreArithmeticDef_750 z (circleMap 0 r θ)))) := by
      intro θ
      exact sub_nonneg.2 (h_step_hyp_50860 _ (hmem _ ((h_step_hyp_58438 r θ hr).2 h_eq_hyp_2206)))
    have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hpi).1 hint')
      (Filter.Eventually.of_forall hnn)]
    apply ENNReal.ofReal_le_ofReal
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi, hshift,
      intervalIntegral.integral_sub intervalIntegrable_const h_eq_hyp_4546, intervalIntegral.integral_const]
    have h_sum_hyp_46 := log_le_of_diff_lem hF k hz hr.le hr1
    rw [Real.circleAverage_def, smul_eq_mul] at h_sum_hyp_46
    have diff_on_diff_exists_lem_8 := log_le_lem_960 hr.le h_eq_hyp_2206
    have hpos := Real.two_pi_pos
    set J := ∫ θ in (0 : ℝ)..2 * Real.pi,
      Real.log (mvpolyPolyExpDef k F (ofComplex (coreArithmeticDef_750 z (circleMap 0 r θ))))
    have matrix_eq_zero_lem_168 : J = 2 * Real.pi * ((2 * Real.pi)⁻¹ * J) := by field_simp
    rw [smul_eq_mul, sub_zero, matrix_eq_zero_lem_168]
    nlinarith [mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hk]
  set C := S - Real.log (mvpolyPolyExpDef k F z) + 2 * k * Real.log (Real.cosh (ρ / 2)) with hC
  have hball := norm_integral_eq_lem_10 z ρ
    (fun ζ ↦ ENNReal.ofReal (S - Real.log (mvpolyPolyExpDef k F ζ)))
  have hvol := norm_integral_eq_lem_10 z ρ (fun _ ↦ 1)
  simp only [mul_one, setLIntegral_one, convex_measure_eq_lem_56 z hρ] at hball hvol
  rw [integral_eq_of_measurable_lem_22 _
    (by fun_prop : Measurable fun w : ℂ ↦ ENNReal.ofReal (4 / (1 - ‖w‖ ^ 2) ^ 2))] at hvol
  rw [hball, ENNReal.ofReal_mul val_fld_5594, hvol, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (integral_le_lem_22 _ _).trans
    (setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_)
  rw [mem_Ioi] at hr
  rcases lt_or_ge r (Real.tanh (ρ / 2)) with h_eq_hyp_2206 | h_eq_hyp_2206
  · have hind : ∀ (θ : ℝ) (f : ℂ → ENNReal),
        (Metric.ball (0 : ℂ) (Real.tanh (ρ / 2))).indicator f (circleMap 0 r θ) =
          f (circleMap 0 r θ) := fun θ f ↦ indicator_of_mem ((h_step_hyp_58438 r θ hr).2 h_eq_hyp_2206) f
    simp only [hind, norm_circleMap_zero, abs_of_pos hr, ← mul_assoc]
    rw [lintegral_const_mul' _ _ (by finiteness), setLIntegral_const, Real.volume_Ioo]
    calc _ ≤ ENNReal.ofReal r * ENNReal.ofReal (4 / (1 - r ^ 2) ^ 2) *
          ENNReal.ofReal (2 * Real.pi * C) := by
          gcongr
          exact h_step_hyp_41202 r hr h_eq_hyp_2206
      _ = _ := by
          rw [ENNReal.ofReal_mul Real.two_pi_pos.le, show Real.pi - -Real.pi = 2 * Real.pi by ring]
          ring
  · have hind : ∀ (θ : ℝ) (f : ℂ → ENNReal),
        (Metric.ball (0 : ℂ) (Real.tanh (ρ / 2))).indicator f (circleMap 0 r θ) = 0 :=
      fun θ f ↦ indicator_of_notMem (fun h ↦ (h_step_hyp_58438 r θ hr).1 h |>.not_ge h_eq_hyp_2206) f
    simp only [hind, mul_zero, lintegral_zero]
    exact zero_le

theorem log_integral_le_of_diff_exp_lem_2 {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) {k : ℝ} (hk : 0 ≤ k) {z : ℍ} (hz : F z ≠ 0) {ρ S : ℝ}
    (hρ : 0 < ρ) (hS : ∀ ζ ∈ Metric.ball z ρ, mvpolyPolyExpDef k F ζ ≤ Real.exp S) :
    ∫⁻ ζ in Metric.ball z ρ, ENNReal.ofReal (S - Real.log (mvpolyPolyExpDef k F ζ)) ≤
      ENNReal.ofReal ((S - Real.log (mvpolyPolyExpDef k F z) + 2 * k * Real.log (Real.cosh (ρ / 2))) *
        (4 * Real.pi * Real.sinh (ρ / 2) ^ 2)) := by
  rcases le_or_gt 0 S with hS0 | hS0
  · exact log_integral_le_of_diff_exp_lem hF hk hz hρ hS0 hS
  set c : ℂ := (Real.exp (-S) : ℂ) with hc
  have core_arithmetic_mem_lem_832 : ‖c‖ = Real.exp (-S) := by
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hw : ∀ ζ, mvpolyPolyExpDef k (c • F) ζ = Real.exp (-S) * mvpolyPolyExpDef k F ζ := by
    intro ζ
    simp only [mvpolyPolyExpDef, Pi.smul_apply, smul_eq_mul, norm_mul, core_arithmetic_mem_lem_832]
    ring
  have diff_on_diff_exists_lem_8 : ∀ ζ, mvpolyPolyExpDef k F ζ ≠ 0 →
      Real.log (mvpolyPolyExpDef k (c • F) ζ) = -S + Real.log (mvpolyPolyExpDef k F ζ) := by
    intro ζ hζ
    rw [hw, Real.log_mul (Real.exp_pos _).ne' hζ, Real.log_exp]
  have hwz : mvpolyPolyExpDef k F z ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.2 hz) (Real.rpow_pos_of_pos z.im_pos k).ne'
  have hS' : ∀ ζ ∈ Metric.ball z ρ, mvpolyPolyExpDef k (c • F) ζ ≤ Real.exp 0 := by
    intro ζ hζ
    rw [hw, Real.exp_zero]
    calc Real.exp (-S) * mvpolyPolyExpDef k F ζ ≤ Real.exp (-S) * Real.exp S := by
          gcongr
          exact hS ζ hζ
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have key := log_integral_le_of_diff_exp_lem (hF.const_smul c) hk
    (by simpa [Pi.smul_apply, smul_eq_mul, hc] using hz) hρ le_rfl hS'
  rw [diff_on_diff_exists_lem_8 z hwz, show (0 : ℝ) - (-S + Real.log (mvpolyPolyExpDef k F z)) =
    S - Real.log (mvpolyPolyExpDef k F z) by ring] at key
  refine le_trans (lintegral_mono fun ζ ↦ ?_) key
  rcases eq_or_ne (mvpolyPolyExpDef k F ζ) 0 with h0 | h0
  · rw [h0, Real.log_zero, sub_zero, ENNReal.ofReal_of_nonpos hS0.le]
    exact zero_le
  · rw [diff_on_diff_exists_lem_8 ζ h0]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end UpperHalfPlane
