module

public import Proofs.ConvexMeasure.AnalyticZeroFreeContLogLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeDeriv22

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology Set

theorem convex_measure_eq_lem_1546 {u : ℝ} (hu : 0 ≤ u) :
    hasDerivDef 0 u = 12 * rexp (-(1 * u)) - 24 * rexp (-(2 * u)) + 12 * rexp (-(3 * u)) := by
  have h1 : 0 ≤ 1 - rexp (-u) := by
    have := Real.exp_le_one_iff.2 (by linarith : -u ≤ 0)
    linarith
  have e1 : rexp (-(1 * u)) = rexp (-u) ^ 1 := by exact_mod_cast exp_le_lem_680 1 u
  have e2 : rexp (-(2 * u)) = rexp (-u) ^ 2 := by exact_mod_cast exp_le_lem_680 2 u
  have matrix_linear_eq_lem_9940 : rexp (-(3 * u)) = rexp (-u) ^ 3 := by exact_mod_cast exp_le_lem_680 3 u
  simp only [hasDerivDef, zero_sub, max_eq_left h1, e1, e2, matrix_linear_eq_lem_9940]
  ring

theorem sum_eq_lem_1218 {u : ℝ} (hu : 0 ≤ u) :
    (∑ k : Fin 3, (![12, -24, 12] : Fin 3 → ℝ) k * rexp (-(![1, 2, 3] : Fin 3 → ℝ) k * u)) =
      hasDerivDef 0 u := by
  rw [convex_measure_eq_lem_1546 hu, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, neg_mul]
  ring

theorem integrable_integral_lt_lem_2 : ∫ u in Ioi (0 : ℝ), hasDerivDef 0 u = 4 := by
  have hE : ∀ σ : ℝ, 0 < σ →
      Integrable (fun u : ℝ => rexp (-(σ * u))) (volume.restrict (Ioi 0)) :=
    fun σ hσ => integrable_eq_lem_212 hσ
  rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => convex_measure_eq_lem_1546 (le_of_lt hu),
    integral_add, integral_sub]
  · simp only [integral_const_mul, integral_eq_lem_402 (by norm_num : (0 : ℝ) < 1),
      integral_eq_lem_402 (by norm_num : (0 : ℝ) < 2),
      integral_eq_lem_402 (by norm_num : (0 : ℝ) < 3)]
    norm_num
  all_goals first
    | exact (hE _ (by norm_num)).const_mul _
    | exact ((hE _ (by norm_num)).const_mul _).sub ((hE _ (by norm_num)).const_mul _)

theorem integrable_eq_of_cont_abs_lem (T : ℝ) {t A B : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : Continuous f) (hfb : ∀ v, 0 ≤ v → |f v| ≤ A + B * v) :
    IntegrableOn (fun v => hasDerivDef T v * f v) (Ioi t) := by
  have hc := cont_eq_zero_lem_10 T
  refine IntegrableOn.mono_set ?_ (Set.Ioi_subset_Ioi ht)
  refine (((integrable_eq_lem_212 one_pos).const_mul (12 * rexp T * A)).add
    ((integrable_exp_eq_lem_4 one_pos).const_mul (12 * rexp T * B))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v core_arithmetic_eq_lem_15176
  have hv' : (0 : ℝ) < v := core_arithmetic_eq_lem_15176
  obtain ⟨d0, d1⟩ := convex_measure_le_lem_412 T v
  have hfv := hfb v hv'.le
  have hAB : 0 ≤ A + B * v := (abs_nonneg _).trans hfv
  have hex : rexp (T - v) = rexp T * rexp (-v) := by rw [sub_eq_add_neg, Real.exp_add]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg d0]
  simp only [Pi.add_apply, one_mul]
  calc hasDerivDef T v * |f v| ≤ (12 * rexp (T - v)) * (A + B * v) :=
        mul_le_mul d1 hfv (abs_nonneg _) (by positivity)
    _ = 12 * rexp T * A * rexp (-v) + 12 * rexp T * B * (v * rexp (-v)) := by rw [hex]; ring

theorem abs_le_lem_1744 {v : ℝ} (core_arithmetic_eq_lem_15176 : 0 ≤ v) :
    |v + integralDef_6 v| ≤ 0 + 2 * v := by
  have h := abs_le_lem_378 v
  rw [abs_of_nonneg core_arithmetic_eq_lem_15176] at h
  calc |v + integralDef_6 v| ≤ |v| + |integralDef_6 v| := abs_add_le _ _
    _ ≤ 0 + 2 * v := by rw [abs_of_nonneg core_arithmetic_eq_lem_15176]; linarith

end AnalyticZeroFree
