module

public import Proofs.ConvexMeasure.AnalyticZeroFreePrimeSum8

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology

def IsPadicValLogPrimeLtPred (N : ℕ) : Finset ℕ := (Finset.Ioc 0 N).filter Nat.Prime

theorem prime_sum_le_lem_12 {u : ℝ} {N : ℕ} (hN : exp u < N + 1) (w : ℕ → ℝ) :
    ∑ p ∈ Finset.Ioc 0 ⌊exp u⌋₊ with p.Prime, w p =
      ∑ p ∈ IsPadicValLogPrimeLtPred N, if log p ≤ u then w p else 0 := by
  rw [IsPadicValLogPrimeLtPred, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  have key : ∀ p : ℕ, 0 < p → (p ≤ ⌊exp u⌋₊ ↔ log p ≤ u) := fun p hp => by
    rw [Nat.le_floor_iff (exp_pos u).le, log_le_iff_le_exp (by exact_mod_cast hp)]
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hle⟩, hp⟩
    have hlt : (p : ℝ) < N + 1 := lt_of_le_of_lt ((Nat.le_floor_iff (exp_pos u).le).1 hle) hN
    exact ⟨⟨h0, Nat.lt_succ_iff.mp (by exact_mod_cast hlt)⟩, hp, (key p h0).1 hle⟩
  · rintro ⟨⟨h0, _⟩, hp, diff_on_diff_exists_lem_8⟩
    exact ⟨⟨h0, (key p h0).2 diff_on_diff_exists_lem_8⟩, hp⟩

theorem sum_mem_lem_432 {u : ℝ} {N : ℕ} (hN : exp u < N + 1) :
    primeSumDef_8 (exp u) = ∑ p ∈ IsPadicValLogPrimeLtPred N, log p * max (u - log p) 0 := by
  rw [primeSumDef_8, prime_sum_le_lem_12 hN]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : (0 : ℝ) < p := by
    simp only [IsPadicValLogPrimeLtPred, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact_mod_cast hp.1.1
  split_ifs with h
  · rw [log_div (exp_pos u).ne' hp0.ne', log_exp, max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith [not_le.mp h]), mul_zero]

theorem sum_le_lem_354 {u : ℝ} {N : ℕ} (hN : exp u < N + 1) :
    Chebyshev.theta (exp u) = ∑ p ∈ IsPadicValLogPrimeLtPred N, if log p ≤ u then log p else 0 :=
  prime_sum_le_lem_12 hN fun p => log p

theorem has_deriv_lt_lem_2 {a u : ℝ} (h : a ≠ u) :
    HasDerivAt (fun v => max (v - a) 0) (if a < u then 1 else 0) u := by
  rcases lt_or_gt_of_ne h with h | h
  · simp only [h, ↓reduceIte]
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun v => max (v - a) 0) =ᶠ[𝓝 u] fun v => v - a := by
      filter_upwards [eventually_gt_nhds h] with v core_arithmetic_eq_lem_15176
      exact max_eq_left (by linarith)
    exact ((hasDerivAt_id' u).sub_const a).congr_of_eventuallyEq matrix_linear_eq_of_mvpoly_poly_lem_12
  · simp only [not_lt.mpr h.le, ↓reduceIte]
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun v => max (v - a) 0) =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds h] with v core_arithmetic_eq_lem_15176
      exact max_eq_right (by linarith)
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq matrix_linear_eq_of_mvpoly_poly_lem_12

theorem sum_mem_lem_1358 (u : ℝ) : ∃ N : ℕ,
    (fun v => ∑ p ∈ IsPadicValLogPrimeLtPred N, log p * max (v - log p) 0) =ᶠ[𝓝 u]
      fun v => primeSumDef_8 (exp v) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  refine ⟨N, ?_⟩
  filter_upwards [continuous_exp.continuousAt.eventually_lt continuousAt_const hN] with v core_arithmetic_eq_lem_15176
  exact (sum_mem_lem_432 (by linarith)).symm

theorem convex_measure_eq_of_cont_lem_4 : Continuous fun u : ℝ => primeSumDef_8 (exp u) := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨N, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := sum_mem_lem_1358 u
  refine ContinuousAt.congr ?_ matrix_linear_eq_of_mvpoly_poly_lem_12
  exact (continuous_finsetSum _ fun p _ =>
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).continuousAt

theorem has_deriv_eq_lem_52 {u : ℝ} (hu : u ∉ Set.range fun n : ℕ => log (n : ℝ)) :
    HasDerivAt (fun v => primeSumDef_8 (exp v)) (Chebyshev.theta (exp u)) u := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun v => ∑ p ∈ IsPadicValLogPrimeLtPred N, log p * max (v - log p) 0) =ᶠ[𝓝 u]
      fun v => primeSumDef_8 (exp v) := by
    filter_upwards [continuous_exp.continuousAt.eventually_lt continuousAt_const hN] with v core_arithmetic_eq_lem_15176
    exact (sum_mem_lem_432 (by linarith)).symm
  have hθ : Chebyshev.theta (exp u) =
      ∑ p ∈ IsPadicValLogPrimeLtPred N, log p * (if log p < u then 1 else 0) := by
    rw [sum_le_lem_354 (by linarith)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have coeff_ne_zero_of_val_lem : log (p : ℝ) ≠ u := fun h => hu ⟨p, h⟩
    by_cases h : log (p : ℝ) < u
    · simp only [h.le, h, ↓reduceIte, mul_one]
    · have h' : ¬ log (p : ℝ) ≤ u := fun h' => h (lt_of_le_of_ne h' coeff_ne_zero_of_val_lem)
      simp only [h, h', ↓reduceIte, mul_zero]
  rw [hθ]
  refine HasDerivAt.congr_of_eventuallyEq ?_ matrix_linear_eq_of_mvpoly_poly_lem_12.symm
  exact HasDerivAt.fun_sum fun p _ => (has_deriv_lt_lem_2 fun h => hu ⟨p, h⟩).const_mul (log p)

theorem convex_measure_eq_zero_lem_530 {u : ℝ} (hu : u ≤ 0) : primeSumDef_8 (exp u) = 0 := by
  have h1 : exp u < ((1 : ℕ) : ℝ) + 1 := by
    have := exp_le_one_iff.mpr hu
    norm_num
    linarith
  rw [sum_mem_lem_432 h1]
  have h2 : IsPadicValLogPrimeLtPred 1 = ∅ := by decide
  rw [h2, Finset.sum_empty]

theorem convex_measure_le_lem_3380 (u : ℝ) : 0 ≤ primeSumDef_8 (exp u) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  rw [sum_mem_lem_432 (by linarith)]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (log_natCast_nonneg p) (le_max_right _ _)

theorem convex_measure_le_lem_554 (u : ℝ) : primeSumDef_8 (exp u) ≤ log 4 * exp u := by
  have h4 : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
  rcases le_or_gt u 0 with hu | hu
  · rw [convex_measure_eq_zero_lem_530 hu]
    positivity
  have hint : IntervalIntegrable (fun v => Chebyshev.theta (exp v)) volume 0 u :=
    (Chebyshev.theta_mono.comp exp_monotone).intervalIntegrable
  have h_finite_hyp_158 := integral_eq_of_hasDerivAt_off_countable_of_le (fun v => primeSumDef_8 (exp v))
    (fun v => Chebyshev.theta (exp v)) hu.le (Set.countable_range _)
    convex_measure_eq_of_cont_lem_4.continuousOn (fun x hx => has_deriv_eq_lem_52 hx.2) hint
  have hle : ∫ v in (0 : ℝ)..u, Chebyshev.theta (exp v) ≤ ∫ v in (0 : ℝ)..u, log 4 * exp v :=
    intervalIntegral.integral_mono_on hu.le hint
      ((by fun_prop : Continuous fun v => log 4 * exp v).intervalIntegrable 0 u)
      fun v _ => Chebyshev.theta_le_log4_mul_x (exp_pos v).le
  rw [h_finite_hyp_158, convex_measure_eq_zero_lem_530 le_rfl, intervalIntegral.integral_const_mul, integral_exp,
    exp_zero, sub_zero] at hle
  have : log 4 * (exp u - 1) ≤ log 4 * exp u := mul_le_mul_of_nonneg_left (by linarith) h4
  linarith

theorem abs_le_lem_944 (u : ℝ) : |primeSumDef_8 (exp u) * exp (-u) - 1| ≤ 1 := by
  have h1 := convex_measure_le_lem_3380 u
  have h2 := convex_measure_le_lem_554 u
  have he : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have hpos : 0 < exp (-u) := exp_pos _
  have h4 : log (4 : ℝ) < 2 := by
    have : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      norm_num
    linarith [log_two_lt_d9]
  have hA : 0 ≤ primeSumDef_8 (exp u) * exp (-u) := mul_nonneg h1 hpos.le
  have hB : primeSumDef_8 (exp u) * exp (-u) ≤ log 4 := by
    calc primeSumDef_8 (exp u) * exp (-u) ≤ log 4 * exp u * exp (-u) :=
          mul_le_mul_of_nonneg_right h2 hpos.le
      _ = log 4 := by rw [mul_assoc, he, mul_one]
  rw [abs_le]
  constructor <;> linarith

theorem convex_measure_eq_of_cont_lem_10 :
    Continuous fun u : ℝ => primeSumDef_8 (exp u) * exp (-u) - 1 :=
  (convex_measure_eq_of_cont_lem_4.mul (continuous_exp.comp continuous_neg)).sub continuous_const

end AnalyticZeroFree
