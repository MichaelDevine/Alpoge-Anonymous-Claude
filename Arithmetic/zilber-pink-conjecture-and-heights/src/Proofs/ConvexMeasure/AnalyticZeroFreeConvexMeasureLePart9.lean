module

public import Proofs.ConvexMeasure.AnalyticZeroFreeContLogLe

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology Set

theorem convex_measure_le_lem_2280 {t t' : ℝ} (h : t ≤ t') (v : ℝ) :
    convexMeasureDef_466 t v - convexMeasureDef_466 t' v ≤ 12 * (rexp (t' - v) - rexp (t - v)) := by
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
  simp only [convexMeasureDef_466]
  nlinarith

theorem log_integral_le_lem {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x')
    {g : ℝ → ℝ} (hg0 : ∀ v, 0 ≤ g v)
    (hg : ∀ v, g v ≤ Real.log 4 * rexp v) :
    ∫ v in Ioi (Real.log x), (convexMeasureDef_288 (Real.log x) v - convexMeasureDef_288 (Real.log x') v) * g v ≤
      12 * Real.log 4 * (x' - x) / x := by
  have hx0 : 0 < x := by linarith
  have h_log_height_le_hyp_4 : 0 < x' := by linarith
  have h_finrank_le_hyp_46 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have h_lt_hyp_74 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have matrix_linear_exists_lem_288 : ∀ v, (convexMeasureDef_288 (Real.log x) v - convexMeasureDef_288 (Real.log x') v) * g v ≤
      12 * Real.log 4 * (x' - x) * rexp (-v) := by
    intro v
    have hc := convex_measure_le_lem_2280 h_finrank_le_hyp_46 v
    have hd : convexMeasureDef_288 (Real.log x) v - convexMeasureDef_288 (Real.log x') v =
        (convexMeasureDef_466 (Real.log x) v - convexMeasureDef_466 (Real.log x') v) * rexp (-v) := by
      simp only [convexMeasureDef_288]
      ring
    have he1 : rexp (Real.log x' - v) = x' * rexp (-v) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log h_log_height_le_hyp_4]
    have matrix_linear_eq_lem_6442 : rexp (Real.log x - v) = x * rexp (-v) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hx0]
    rw [he1, matrix_linear_eq_lem_6442] at hc
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : rexp (-v) * rexp v = 1 := by rw [← Real.exp_add]; simp
    have hE := Real.exp_pos (-v)
    have h0 := (convex_measure_le_lem_4194 h_finrank_le_hyp_46 v).1
    rw [hd] at h0 ⊢
    have h_le_hyp_1804 : 0 ≤ convexMeasureDef_466 (Real.log x) v - convexMeasureDef_466 (Real.log x') v :=
      (convex_measure_le_lem_324 h_finrank_le_hyp_46 v).1
    calc (convexMeasureDef_466 (Real.log x) v - convexMeasureDef_466 (Real.log x') v) * rexp (-v) * g v
        ≤ (12 * (x' * rexp (-v) - x * rexp (-v)) * rexp (-v)) * (Real.log 4 * rexp v) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc hE.le) (hg v) (hg0 v) (by
            have : 0 ≤ x' * rexp (-v) - x * rexp (-v) := by nlinarith
            positivity)
      _ = 12 * Real.log 4 * (x' - x) * rexp (-v) := by
          linear_combination (12 * Real.log 4 * (x' - x) * rexp (-v)) * matrix_linear_eq_of_mvpoly_poly_lem_12
  have h_lt_hyp_2190 : IntegrableOn (fun v => 12 * Real.log 4 * (x' - x) * rexp (-v)) (Ioi (Real.log x)) := by
    have h := (exp_neg_integrableOn_Ioi (Real.log x) one_pos).const_mul (12 * Real.log 4 * (x' - x))
    simp only [neg_mul, one_mul] at h
    exact h
  calc ∫ v in Ioi (Real.log x), (convexMeasureDef_288 (Real.log x) v - convexMeasureDef_288 (Real.log x') v) * g v
      ≤ ∫ v in Ioi (Real.log x), 12 * Real.log 4 * (x' - x) * rexp (-v) :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun v => mul_nonneg (convex_measure_le_lem_4194 h_finrank_le_hyp_46 v).1 (hg0 v))
          h_lt_hyp_2190 (Eventually.of_forall matrix_linear_exists_lem_288)
    _ = 12 * Real.log 4 * (x' - x) / x := by
        rw [integral_const_mul, integral_exp_neg_Ioi, Real.exp_neg, Real.exp_log hx0,
          div_eq_mul_inv]

end AnalyticZeroFree
