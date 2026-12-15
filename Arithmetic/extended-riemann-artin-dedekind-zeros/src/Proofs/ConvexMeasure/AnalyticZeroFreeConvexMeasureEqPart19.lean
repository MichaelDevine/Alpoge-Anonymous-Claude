module
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure168

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Set

private theorem convex_measure_eq_lem_1788 {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    convexMeasureDef_168 y = 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
  have h : max (1 - y) 0 = 1 - y := max_eq_left (by linarith)
  rw [convexMeasureDef_168, h, div_eq_iff hy.ne']
  ring

private theorem has_deriv_eq_lem_36 {y : ℝ} (hy : 1 ≤ y) : convexMeasureDef_168 y = 1 / y := by
  have h : max (1 - y) 0 = 0 := max_eq_right (by linarith)
  rw [convexMeasureDef_168, h]
  norm_num

theorem convex_measure_le_lem_2996 {y : ℝ} (hy1 : y ≤ 1) : 1 ≤ 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
  have h : 0 ≤ (1 - y) * (3 - 3 * y + y ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg (y - 3 / 2)])
  nlinarith [h]

theorem core_arithmetic_le_lem_5242 {y : ℝ} (hy : 0 < y) : 0 ≤ convexMeasureDef_168 y := by
  rcases le_total y 1 with h | h
  · rw [convex_measure_eq_lem_1788 hy h]
    linarith [convex_measure_le_lem_2996 h]
  · rw [has_deriv_eq_lem_36 h]
    positivity

theorem mono_abs_le_lem_26 {y : ℝ} (hy : 0 < y) : convexMeasureDef_168 y ≤ 4 := by
  rcases le_total y 1 with h | h
  · rw [convex_measure_eq_lem_1788 hy h]
    have : 0 ≤ y * (6 - 4 * y + y ^ 2) := mul_nonneg hy.le (by nlinarith [sq_nonneg (y - 2)])
    nlinarith [this]
  · rw [has_deriv_eq_lem_36 h, div_le_iff₀ (by linarith)]
    linarith

theorem abs_le_lem_2224 {y : ℝ} (hy : 0 < y) : 4 - 6 * y ≤ convexMeasureDef_168 y := by
  rcases le_total y 1 with h | h
  · rw [convex_measure_eq_lem_1788 hy h]
    nlinarith [mul_nonneg (sq_nonneg y) (by linarith : (0 : ℝ) ≤ 4 - y)]
  · rw [has_deriv_eq_lem_36 h]
    have : (0 : ℝ) ≤ 1 / y := by positivity
    linarith

theorem abs_le_lem_794 {y : ℝ} (hy : 0 ≤ y) : 0 ≤ convexMeasureDef_168 y := by
  rcases hy.lt_or_eq with h | h
  · exact core_arithmetic_le_lem_5242 h
  · subst h
    simp [convexMeasureDef_168]

theorem measurable_abs_le_lem_14 {y : ℝ} (hy : 0 ≤ y) : convexMeasureDef_168 y ≤ 4 := by
  rcases hy.lt_or_eq with h | h
  · exact mono_abs_le_lem_26 h
  · subst h
    simp [convexMeasureDef_168]

theorem integrable_measurable_le_lem : Measurable convexMeasureDef_168 := by
  show Measurable fun y : ℝ => (1 - (max (1 - y) 0) ^ 4) / y
  exact (measurable_const.sub (((measurable_const.sub measurable_id).max measurable_const).pow_const 4)).div
    measurable_id

theorem integrable_prop_lem_16 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable convexMeasureDef_168 volume a b := by
  refine (intervalIntegrable_const (c := (4 : ℝ))).mono_fun' integrable_measurable_le_lem.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun x hx => ?_
  have hx0 : 0 ≤ x := le_trans (le_min ha hb) hx.1.le
  show ‖convexMeasureDef_168 x‖ ≤ 4
  rw [Real.norm_eq_abs, abs_of_nonneg (abs_le_lem_794 hx0)]
  exact measurable_abs_le_lem_14 hx0

private theorem convex_measure_eq_lem_1306 {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    integralDef_44 y = 4 * y - 3 * y ^ 2 + 4 / 3 * y ^ 3 - y ^ 4 / 4 := by
  have hc : ∫ u in (0 : ℝ)..y, convexMeasureDef_168 u = ∫ u in (0 : ℝ)..y, (4 - 6 * u + 4 * u ^ 2 - u ^ 3) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le hy] at hu
    exact convex_measure_eq_lem_1788 hu.1 (hu.2.trans hy1)
  rw [integralDef_44, hc]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) y, HasDerivAt (fun v : ℝ => 4 * v - 3 * v ^ 2 + 4 / 3 * v ^ 3 - v ^ 4 / 4)
      (4 - 6 * u + 4 * u ^ 2 - u ^ 3) u := by
    intro u _
    have h := ((((hasDerivAt_id u).const_mul 4).sub ((hasDerivAt_pow 2 u).const_mul 3)).add
      ((hasDerivAt_pow 3 u).const_mul (4 / 3))).sub ((hasDerivAt_pow 4 u).div_const 4)
    exact h.congr_deriv (by norm_num <;> ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

private theorem log_eq_lem_68 {y : ℝ} (hy : 1 ≤ y) :
    integralDef_44 y = 25 / 12 + log y := by
  have matrix_linear_le_lem_662 := integrable_prop_lem_16 (le_refl (0 : ℝ)) zero_le_one
  have h_step_hyp_28336 := integrable_prop_lem_16 zero_le_one (by linarith : (0 : ℝ) ≤ y)
  rw [integralDef_44, ← intervalIntegral.integral_add_adjacent_intervals matrix_linear_le_lem_662 h_step_hyp_28336]
  have e1 : ∫ u in (0 : ℝ)..1, convexMeasureDef_168 u = 25 / 12 := by
    have h := convex_measure_eq_lem_1306 (y := 1) zero_le_one le_rfl
    rw [integralDef_44] at h
    rw [h]
    norm_num
  have h_zmod_eq_hyp_14 : Set.EqOn convexMeasureDef_168 (fun u => 1 / u) (Set.uIcc 1 y) := fun u hu => by
    rw [Set.uIcc_of_le hy] at hu
    exact has_deriv_eq_lem_36 hu.1
  rw [e1, intervalIntegral.integral_congr h_zmod_eq_hyp_14, integral_one_div_of_pos zero_lt_one (by linarith), div_one]

theorem convex_measure_le_lem_1222 {y : ℝ} (hy : 0 ≤ y) : 0 ≤ integralDef_44 y :=
  intervalIntegral.integral_nonneg hy fun u hu => abs_le_lem_794 hu.1

theorem convex_measure_le_lem_2284 {y : ℝ} (hy : 0 ≤ y) : integralDef_44 y ≤ 4 * y := by
  have h := intervalIntegral.integral_mono_on hy (integrable_prop_lem_16 le_rfl hy)
    (intervalIntegrable_const (c := (4 : ℝ))) fun u hu => measurable_abs_le_lem_14 hu.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  rw [integralDef_44]
  linarith

theorem abs_le_lem_2258 {y : ℝ} (hy : 0 < y) : integralDef_44 y ≤ 4 + max (log y) 0 := by
  rcases le_total y 1 with h | h
  · rw [convex_measure_eq_lem_1306 hy.le h]
    have : 0 ≤ y ^ 2 * (3 - 4 / 3 * y + y ^ 2 / 4) := mul_nonneg (sq_nonneg y) (by nlinarith)
    nlinarith [le_max_right (log y) 0, this]
  · rw [log_eq_lem_68 h]
    linarith [le_max_left (log y) 0]

theorem has_deriv_prop_lem_24 {y : ℝ} (hy : 0 < y) :
    HasDerivAt integralDef_44 (convexMeasureDef_168 y) y := by
  have hc : ContinuousAt convexMeasureDef_168 y := by
    show ContinuousAt (fun y : ℝ => (1 - (max (1 - y) 0) ^ 4) / y) y
    exact ((continuous_const.sub (((continuous_const.sub continuous_id).max continuous_const).pow 4))).continuousAt.div
      continuousAt_id hy.ne'
  exact intervalIntegral.integral_hasDerivAt_right (integrable_prop_lem_16 le_rfl hy.le)
    integrable_measurable_le_lem.aestronglyMeasurable.stronglyMeasurableAtFilter hc

theorem abs_le_lem_888 {y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) :
    |integralDef_44 y₁ / y₁ - integralDef_44 y₀ / y₀| ≤ 8 * |log (y₁ / y₀)| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => integralDef_44 (exp s) * exp (-s))
      (convexMeasureDef_168 (exp t) - integralDef_44 (exp t) * exp (-t)) t := by
    intro t
    have h1 := (has_deriv_prop_lem_24 (exp_pos t)).comp t (hasDerivAt_exp t)
    have h2 := (hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have e : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
    have d : convexMeasureDef_168 (exp t) * exp t * exp (-t) + integralDef_44 (exp t) * (exp (-t) * -1) =
        convexMeasureDef_168 (exp t) - integralDef_44 (exp t) * exp (-t) := by
      linear_combination convexMeasureDef_168 (exp t) * e
    exact (h1.mul h2).congr_deriv d
  have hb : ∀ t : ℝ, ‖convexMeasureDef_168 (exp t) - integralDef_44 (exp t) * exp (-t)‖ ≤ 4 := by
    intro t
    have matrixLinearDef_936 := core_arithmetic_le_lem_5242 (exp_pos t)
    have artin_galois_eq_lem_10278 := mono_abs_le_lem_26 (exp_pos t)
    have linear_recurrence_eq_lem_476 : 0 ≤ integralDef_44 (exp t) * exp (-t) :=
      mul_nonneg (convex_measure_le_lem_1222 (exp_pos t).le) (exp_pos _).le
    have linear_recurrence_eq_lem_844 : integralDef_44 (exp t) * exp (-t) ≤ 4 := by
      have e : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
      calc integralDef_44 (exp t) * exp (-t) ≤ 4 * exp t * exp (-t) :=
            mul_le_mul_of_nonneg_right (convex_measure_le_lem_2284 (exp_pos t).le) (exp_pos _).le
        _ = 4 := by rw [mul_assoc, e, mul_one]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have key := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t) (Set.mem_univ (log y₀)) (Set.mem_univ (log y₁))
  simp only [exp_neg, exp_log hy₀, exp_log hy₁, Real.norm_eq_abs] at key
  rw [log_div hy₁.ne' hy₀.ne', div_eq_mul_inv, div_eq_mul_inv]
  linarith [abs_nonneg (log y₁ - log y₀)]

end AnalyticZeroFree
