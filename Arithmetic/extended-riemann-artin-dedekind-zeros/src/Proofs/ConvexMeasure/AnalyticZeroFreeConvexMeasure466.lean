module

public import Mathlib

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology Set

noncomputable def convexMeasureDef_466 (T v : ℝ) : ℝ :=
  4 * max (1 - rexp (T - v)) 0 ^ 3

noncomputable def hasDerivDef (T v : ℝ) : ℝ :=
  12 * max (1 - rexp (T - v)) 0 ^ 2 * rexp (T - v)

theorem has_deriv_eq_lem_68 (z : ℝ) :
    HasDerivAt (fun z : ℝ => max z 0 ^ 3) (3 * max z 0 ^ 2) z := by
  have coeff_ne_zero_of_val_lem : ∀ y ≠ (0 : ℝ), HasDerivAt (fun z : ℝ => max z 0 ^ 3) (3 * max y 0 ^ 2) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun z : ℝ => max z 0 ^ 3) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_lt_nhds h] with z hz
        simp [max_eq_right hz.le]
      rw [max_eq_right h.le]
      simpa using (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq matrix_linear_eq_of_mvpoly_poly_lem_12
    · have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun z : ℝ => max z 0 ^ 3) =ᶠ[𝓝 y] fun z => z ^ 3 := by
        filter_upwards [eventually_gt_nhds h] with z hz
        simp [max_eq_left hz.le]
      rw [max_eq_left h.le]
      convert (hasDerivAt_pow 3 y).congr_of_eventuallyEq matrix_linear_eq_of_mvpoly_poly_lem_12 using 1
  rcases eq_or_ne z 0 with rfl | hz
  · exact hasDerivAt_of_hasDerivAt_of_ne coeff_ne_zero_of_val_lem (by fun_prop) (by fun_prop)
  · exact coeff_ne_zero_of_val_lem z hz

theorem has_deriv_eq_lem_78 (T v : ℝ) : HasDerivAt (convexMeasureDef_466 T) (hasDerivDef T v) v := by
  have core_arithmetic_prop_lem_2620 : HasDerivAt (fun v => 1 - rexp (T - v)) (rexp (T - v)) v := by
    simpa using (((hasDerivAt_id v).const_sub T).exp).const_sub 1
  convert ((has_deriv_eq_lem_68 _).comp v core_arithmetic_prop_lem_2620).const_mul 4 using 1
  · ext w
    simp [convexMeasureDef_466, Function.comp]
  · simp only [hasDerivDef]
    ring

theorem cont_eq_lem_240 (T : ℝ) : Continuous (convexMeasureDef_466 T) := by
  unfold convexMeasureDef_466
  fun_prop

theorem cont_eq_zero_lem_10 (T : ℝ) : Continuous (hasDerivDef T) := by
  unfold hasDerivDef
  fun_prop

theorem convex_measure_eq_zero_lem_544 {T v : ℝ} (h : v ≤ T) : convexMeasureDef_466 T v = 0 := by
  have h1 : 1 - rexp (T - v) ≤ 0 := by
    have := Real.one_le_exp (sub_nonneg.2 h)
    linarith
  simp [convexMeasureDef_466, max_eq_right h1]

theorem convex_measure_eq_zero_lem_918 {T v : ℝ} (h : v ≤ T) : hasDerivDef T v = 0 := by
  have h1 : 1 - rexp (T - v) ≤ 0 := by
    have := Real.one_le_exp (sub_nonneg.2 h)
    linarith
  simp [hasDerivDef, max_eq_right h1]

theorem convex_measure_le_lem_3244 (T v : ℝ) :
    0 ≤ max (1 - rexp (T - v)) 0 ∧ max (1 - rexp (T - v)) 0 ≤ 1 :=
  ⟨le_max_right _ _, max_le (by linarith [Real.exp_pos (T - v)]) zero_le_one⟩

theorem convex_measure_le_lem_1660 (T v : ℝ) : 0 ≤ convexMeasureDef_466 T v ∧ convexMeasureDef_466 T v ≤ 4 := by
  obtain ⟨h0, h1⟩ := convex_measure_le_lem_3244 T v
  have h3 : max (1 - rexp (T - v)) 0 ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  exact ⟨by unfold convexMeasureDef_466; positivity, by unfold convexMeasureDef_466; linarith⟩

theorem convex_measure_le_lem_412 (T v : ℝ) :
    0 ≤ hasDerivDef T v ∧ hasDerivDef T v ≤ 12 * rexp (T - v) := by
  obtain ⟨h0, h1⟩ := convex_measure_le_lem_3244 T v
  have h2 : max (1 - rexp (T - v)) 0 ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have he := Real.exp_pos (T - v)
  refine ⟨by unfold hasDerivDef; positivity, ?_⟩
  unfold hasDerivDef
  nlinarith

theorem convex_measure_le_lem_324 {t t' : ℝ} (h : t ≤ t') (v : ℝ) :
    0 ≤ convexMeasureDef_466 t v - convexMeasureDef_466 t' v ∧ convexMeasureDef_466 t v - convexMeasureDef_466 t' v ≤ 12 * rexp (t' - v) := by
  set α := rexp (t - v)
  set β := rexp (t' - v)
  have hαβ : α ≤ β := Real.exp_le_exp.2 (by linarith)
  have hα : 0 < α := Real.exp_pos _
  set a := max (1 - α) 0
  set b := max (1 - β) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have polynomial_rings_eq_lem_496 : 0 ≤ b := le_max_right _ _
  have polynomial_rings_lt_lem_106 : a ≤ 1 := max_le (by linarith) zero_le_one
  have hba : b ≤ a := max_le_max (by linarith) le_rfl
  have hab : a - b ≤ β - α := by
    rcases le_or_gt 0 (1 - β) with h1 | h1
    · have : b = 1 - β := max_eq_left h1
      have : a = 1 - α := max_eq_left (by linarith)
      linarith
    · have : b = 0 := max_eq_right h1.le
      have : a ≤ max (β - α) 0 := max_le_max (by linarith) le_rfl
      have : max (β - α) 0 = β - α := max_eq_left (by linarith)
      linarith
  have hsq : a ^ 2 + a * b + b ^ 2 ≤ 3 := by nlinarith
  have h_step_hyp_36490 : a ^ 3 - b ^ 3 ≤ 3 * (a - b) := by
    have he : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hsq (sub_nonneg.2 hba)]
  have hmono : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ polynomial_rings_eq_lem_496 hba 3
  simp only [convexMeasureDef_466]
  constructor <;> nlinarith

theorem convex_measure_eq_lem_1396 (T u : ℝ) : convexMeasureDef_466 T (u + T) = convexMeasureDef_466 0 u := by
  simp only [convexMeasureDef_466]
  ring_nf

theorem convex_measure_eq_lem_5476 (T u : ℝ) : hasDerivDef T (u + T) = hasDerivDef 0 u := by
  simp only [hasDerivDef]
  ring_nf

end AnalyticZeroFree
