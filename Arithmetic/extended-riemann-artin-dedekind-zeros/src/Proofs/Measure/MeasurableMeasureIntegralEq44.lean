module
public import Proofs.Measure.MeasureIntegralPrime4

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Set

private theorem aux_eq_lem_3822 {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    auxDef_2503 y = 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
  have h : max (1 - y) 0 = 1 - y := max_eq_left (by linarith)
  rw [auxDef_2503, h, div_eq_iff hy.ne']
  ring

private theorem aux_eq_lem_6049 {y : ℝ} (hy : 1 ≤ y) : auxDef_2503 y = 1 / y := by
  have h : max (1 - y) 0 = 0 := max_eq_right (by linarith)
  rw [auxDef_2503, h]
  norm_num

theorem aux_le_lem_7314 {y : ℝ} (hy1 : y ≤ 1) : 1 ≤ 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
  have h : 0 ≤ (1 - y) * (3 - 3 * y + y ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg (y - 3 / 2)])
  nlinarith [h]

theorem aux_le_lem_8137 {y : ℝ} (hy : 0 < y) : 0 ≤ auxDef_2503 y := by
  rcases le_total y 1 with h | h
  · rw [aux_eq_lem_3822 hy h]
    linarith [aux_le_lem_7314 h]
  · rw [aux_eq_lem_6049 h]
    positivity

theorem aux_le_lem_7961 {y : ℝ} (hy : 0 < y) : auxDef_2503 y ≤ 4 := by
  rcases le_total y 1 with h | h
  · rw [aux_eq_lem_3822 hy h]
    have : 0 ≤ y * (6 - 4 * y + y ^ 2) := mul_nonneg hy.le (by nlinarith [sq_nonneg (y - 2)])
    nlinarith [this]
  · rw [aux_eq_lem_6049 h, div_le_iff₀ (by linarith)]
    linarith

theorem aux_le_lem_9647 {y : ℝ} (hy : 0 < y) : 4 - 6 * y ≤ auxDef_2503 y := by
  rcases le_total y 1 with h | h
  · rw [aux_eq_lem_3822 hy h]
    nlinarith [mul_nonneg (sq_nonneg y) (by linarith : (0 : ℝ) ≤ 4 - y)]
  · rw [aux_eq_lem_6049 h]
    have : (0 : ℝ) ≤ 1 / y := by positivity
    linarith

theorem aux_le_lem_3576 {y : ℝ} (hy : 0 ≤ y) : 0 ≤ auxDef_2503 y := by
  rcases hy.lt_or_eq with h | h
  · exact aux_le_lem_8137 h
  · subst h
    simp [auxDef_2503]

theorem aux_le_lem_2110 {y : ℝ} (hy : 0 ≤ y) : auxDef_2503 y ≤ 4 := by
  rcases hy.lt_or_eq with h | h
  · exact aux_le_lem_7961 h
  · subst h
    simp [auxDef_2503]

theorem measurable_lem_109 : Measurable auxDef_2503 := by
  show Measurable fun y : ℝ => (1 - (max (1 - y) 0) ^ 4) / y
  exact (measurable_const.sub (((measurable_const.sub measurable_id).max measurable_const).pow_const 4)).div
    measurable_id

theorem measure_lem_18 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable auxDef_2503 volume a b := by
  refine (intervalIntegrable_const (c := (4 : ℝ))).mono_fun' measurable_lem_109.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun x hx => ?_
  have hx0 : 0 ≤ x := le_trans (le_min ha hb) hx.1.le
  show ‖auxDef_2503 x‖ ≤ 4
  rw [Real.norm_eq_abs, abs_of_nonneg (aux_le_lem_3576 hx0)]
  exact aux_le_lem_2110 hx0

private theorem aux_eq_lem_2892 {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    integralDef_11 y = 4 * y - 3 * y ^ 2 + 4 / 3 * y ^ 3 - y ^ 4 / 4 := by
  have hc : ∫ u in (0 : ℝ)..y, auxDef_2503 u = ∫ u in (0 : ℝ)..y, (4 - 6 * u + 4 * u ^ 2 - u ^ 3) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le hy] at hu
    exact aux_eq_lem_3822 hu.1 (hu.2.trans hy1)
  rw [integralDef_11, hc]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) y, HasDerivAt (fun v : ℝ => 4 * v - 3 * v ^ 2 + 4 / 3 * v ^ 3 - v ^ 4 / 4)
      (4 - 6 * u + 4 * u ^ 2 - u ^ 3) u := by
    intro u _
    have h := ((((hasDerivAt_id u).const_mul 4).sub ((hasDerivAt_pow 2 u).const_mul 3)).add
      ((hasDerivAt_pow 3 u).const_mul (4 / 3))).sub ((hasDerivAt_pow 4 u).div_const 4)
    exact h.congr_deriv (by norm_num <;> ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

private theorem log_eq_lem_36 {y : ℝ} (hy : 1 ≤ y) :
    integralDef_11 y = 25 / 12 + log y := by
  have aux_sym_3145 := measure_lem_18 (le_refl (0 : ℝ)) zero_le_one
  have h_step_25047 := measure_lem_18 zero_le_one (by linarith : (0 : ℝ) ≤ y)
  rw [integralDef_11, ← intervalIntegral.integral_add_adjacent_intervals aux_sym_3145 h_step_25047]
  have e1 : ∫ u in (0 : ℝ)..1, auxDef_2503 u = 25 / 12 := by
    have h := aux_eq_lem_2892 (y := 1) zero_le_one le_rfl
    rw [integralDef_11] at h
    rw [h]
    norm_num
  have h_step_12015 : Set.EqOn auxDef_2503 (fun u => 1 / u) (Set.uIcc 1 y) := fun u hu => by
    rw [Set.uIcc_of_le hy] at hu
    exact aux_eq_lem_6049 hu.1
  rw [e1, intervalIntegral.integral_congr h_step_12015, integral_one_div_of_pos zero_lt_one (by linarith), div_one]

theorem aux_le_lem_3000 {y : ℝ} (hy : 0 ≤ y) : 0 ≤ integralDef_11 y :=
  intervalIntegral.integral_nonneg hy fun u hu => aux_le_lem_3576 hu.1

theorem aux_le_lem_5664 {y : ℝ} (hy : 0 ≤ y) : integralDef_11 y ≤ 4 * y := by
  have h := intervalIntegral.integral_mono_on hy (measure_lem_18 le_rfl hy)
    (intervalIntegrable_const (c := (4 : ℝ))) fun u hu => aux_le_lem_2110 hu.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  rw [integralDef_11]
  linarith

theorem log_le_lem_809 {y : ℝ} (hy : 0 < y) : integralDef_11 y ≤ 4 + max (log y) 0 := by
  rcases le_total y 1 with h | h
  · rw [aux_eq_lem_2892 hy.le h]
    have : 0 ≤ y ^ 2 * (3 - 4 / 3 * y + y ^ 2 / 4) := mul_nonneg (sq_nonneg y) (by nlinarith)
    nlinarith [le_max_right (log y) 0, this]
  · rw [log_eq_lem_36 h]
    linarith [le_max_left (log y) 0]

theorem deriv_lem_21 {y : ℝ} (hy : 0 < y) :
    HasDerivAt integralDef_11 (auxDef_2503 y) y := by
  have hc : ContinuousAt auxDef_2503 y := by
    show ContinuousAt (fun y : ℝ => (1 - (max (1 - y) 0) ^ 4) / y) y
    exact ((continuous_const.sub (((continuous_const.sub continuous_id).max continuous_const).pow 4))).continuousAt.div
      continuousAt_id hy.ne'
  exact intervalIntegral.integral_hasDerivAt_right (measure_lem_18 le_rfl hy.le)
    measurable_lem_109.aestronglyMeasurable.stronglyMeasurableAtFilter hc

theorem log_le_lem_311 {y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) :
    |integralDef_11 y₁ / y₁ - integralDef_11 y₀ / y₀| ≤ 8 * |log (y₁ / y₀)| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => integralDef_11 (exp s) * exp (-s))
      (auxDef_2503 (exp t) - integralDef_11 (exp t) * exp (-t)) t := by
    intro t
    have h1 := (deriv_lem_21 (exp_pos t)).comp t (hasDerivAt_exp t)
    have h2 := (hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have e : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
    have d : auxDef_2503 (exp t) * exp t * exp (-t) + integralDef_11 (exp t) * (exp (-t) * -1) =
        auxDef_2503 (exp t) - integralDef_11 (exp t) * exp (-t) := by
      linear_combination auxDef_2503 (exp t) * e
    exact (h1.mul h2).congr_deriv d
  have hb : ∀ t : ℝ, ‖auxDef_2503 (exp t) - integralDef_11 (exp t) * exp (-t)‖ ≤ 4 := by
    intro t
    have aux_sym_6713 := aux_le_lem_8137 (exp_pos t)
    have aux_sym_10718 := aux_le_lem_7961 (exp_pos t)
    have aux_sym_5270 : 0 ≤ integralDef_11 (exp t) * exp (-t) :=
      mul_nonneg (aux_le_lem_3000 (exp_pos t).le) (exp_pos _).le
    have aux_sym_9236 : integralDef_11 (exp t) * exp (-t) ≤ 4 := by
      have e : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
      calc integralDef_11 (exp t) * exp (-t) ≤ 4 * exp t * exp (-t) :=
            mul_le_mul_of_nonneg_right (aux_le_lem_5664 (exp_pos t).le) (exp_pos _).le
        _ = 4 := by rw [mul_assoc, e, mul_one]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have key := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t) (Set.mem_univ (log y₀)) (Set.mem_univ (log y₁))
  simp only [exp_neg, exp_log hy₀, exp_log hy₁, Real.norm_eq_abs] at key
  rw [log_div hy₁.ne' hy₀.ne', div_eq_mul_inv, div_eq_mul_inv]
  linarith [abs_nonneg (log y₁ - log y₀)]

end aux_sym_9833
