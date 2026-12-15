module

public import Proofs.ConvexMeasure.AnalyticZeroFreeIntegralEq80

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology Set

theorem log_sum_integral_le_lem_2 {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {N : ℕ}
    (hN : 1 ≤ N) :
    ∫ v in Ioi (Real.log x),
        (convexMeasureDef_288 (Real.log x) v - convexMeasureDef_288 (Real.log x') v) * primeSumDef_8 (rexp v) ≤
      ∑ p ∈ IsPadicValLogPrimeLtPred N, Real.log p *
          (integralDef_44 (x / p) / x - integralDef_44 (x' / p) / x') +
        12 * Real.log 4 * x' / N := by
  have hprime : ∀ p ∈ IsPadicValLogPrimeLtPred N, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hP := convex_measure_eq_of_cont_lem_4
  have hQ := cont_prime_le_lem (IsPadicValLogPrimeLtPred N)
  have h_mem_hyp_1032 : ∀ v, logSumIntegralDef (IsPadicValLogPrimeLtPred N) v ≤ Real.log 4 * rexp v := fun v =>
    (convex_measure_le_of_prime_lem_10 hprime v).trans (convex_measure_le_lem_554 v)
  have core_arithmetic_le_lem_4728 := integrable_log_eq_of_cont_lem_2 hx hxx hQ (cont_log_le_lem_2 _) h_mem_hyp_1032
  have hg0 : ∀ v, 0 ≤ primeSumDef_8 (rexp v) - logSumIntegralDef (IsPadicValLogPrimeLtPred N) v := fun v =>
    sub_nonneg.2 (convex_measure_le_of_prime_lem_10 hprime v)
  have h_step_hyp_3412 : ∀ v, primeSumDef_8 (rexp v) - logSumIntegralDef (IsPadicValLogPrimeLtPred N) v ≤ Real.log 4 * rexp v :=
    fun v => by linarith [convex_measure_le_lem_554 v, cont_log_le_lem_2 (IsPadicValLogPrimeLtPred N) v]
  have core_arithmetic_le_lem_2850 := integrable_log_eq_of_cont_lem_2 hx hxx
    (g := fun v => primeSumDef_8 (rexp v) - logSumIntegralDef (IsPadicValLogPrimeLtPred N) v) (hP.sub hQ) hg0 h_step_hyp_3412
  have h_lt_hyp_1028 : ∀ v, v ≤ Real.log N → primeSumDef_8 (rexp v) - logSumIntegralDef (IsPadicValLogPrimeLtPred N) v = 0 := by
    intro v core_arithmetic_eq_lem_15176
    have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast hN
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : rexp v < N + 1 := by
      have := (Real.exp_le_exp.2 core_arithmetic_eq_lem_15176).trans_eq (Real.exp_log val_fld_4070)
      linarith
    rw [sum_mem_lem_432 matrix_linear_eq_of_mvpoly_poly_lem_12, logSumIntegralDef, sub_self]
  have hsplit : ∫ v in Ioi (Real.log x),
      (convexMeasureDef_288 (Real.log x) v - convexMeasureDef_288 (Real.log x') v) * primeSumDef_8 (rexp v) =
      (∫ v in Ioi (Real.log x), (convexMeasureDef_288 (Real.log x) v - convexMeasureDef_288 (Real.log x') v) *
        logSumIntegralDef (IsPadicValLogPrimeLtPred N) v) +
      ∫ v in Ioi (Real.log x), (convexMeasureDef_288 (Real.log x) v - convexMeasureDef_288 (Real.log x') v) *
        (primeSumDef_8 (rexp v) - logSumIntegralDef (IsPadicValLogPrimeLtPred N) v) := by
    rw [← integral_add core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    ring
  rw [hsplit, log_sum_integral_mem_lem (fun p hp => (hprime p hp).pos) hx hxx]
  have htail := log_integral_le_lem_14 hx hxx (by exact_mod_cast hN) hg0 h_step_hyp_3412 h_lt_hyp_1028
  linarith

theorem convex_measure_eq_lem_6704 {δ : ℝ} (hδ : δ ≤ 1) (h : IsLogPrimeSumEventuallyPred2 δ) : ZetaLSeriesNs38 δ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C + 6 * Real.log 4, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with x hx hx1
  obtain ⟨x', hx', Z, IsConvexMeasureExistsPred82, hsum⟩ := hx
  refine ⟨x', hx', fun S hS => ?_⟩
  have hx0 : 0 < x := by linarith
  have hxx : x ≤ x' := by linarith
  have h_log_height_le_hyp_4 : 0 < x' := by linarith
  have val_fld_588 : 1 ≤ Z := by nlinarith
  have h_diff_hyp : 0 < Z := by linarith
  have h_log_le_hyp_508 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hnn : ∀ p : ℕ, p.Prime → 0 ≤ Real.log p *
      (integralDef_44 (x / p) / x - integralDef_44 (x' / p) / x') :=
    fun p hp => mul_nonneg (Real.log_natCast_nonneg p)
      (convex_measure_le_lem_234 hx1 hxx (by exact_mod_cast hp.pos))
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ ⌊Z⌋₊)]
  have hA : ∑ p ∈ S with p ≤ ⌊Z⌋₊, Real.log p *
      (integralDef_44 (x / p) / x - integralDef_44 (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (integralDef_44 (x / p) / x - integralDef_44 (x' / p) / x') := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
      (fun p hp _ => hnn p (Finset.mem_filter.1 hp).2)
    obtain ⟨hpS, h_step_hyp_57490⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨Finset.mem_Iic.2 h_step_hyp_57490, hS p hpS⟩
  have h_prime_mem_hyp_6 : ∀ p ∈ S.filter (fun p => ¬p ≤ ⌊Z⌋₊), p.Prime := fun p hp =>
    hS p (Finset.mem_filter.1 hp).1
  have hB : ∑ p ∈ S with ¬p ≤ ⌊Z⌋₊, Real.log p *
      (integralDef_44 (x / p) / x - integralDef_44 (x' / p) / x') ≤
      12 * Real.log 4 * x' / Z := by
    rw [log_sum_integral_mem_lem (fun p hp => (h_prime_mem_hyp_6 p hp).pos) hx1 hxx]
    refine log_integral_le_lem_14 hx1 hxx val_fld_588 (cont_log_le_lem_2 _)
      (fun v => (convex_measure_le_of_prime_lem_10 h_prime_mem_hyp_6 v).trans (convex_measure_le_lem_554 v)) (fun v core_arithmetic_eq_lem_15176 => ?_)
    refine Finset.sum_eq_zero fun p hp => ?_
    have h_step_hyp_57490 : Z < p := Nat.lt_of_floor_lt (not_le.1 (Finset.mem_filter.1 hp).2)
    have diff_on_diff_exists_lem_8 : Real.log Z < Real.log p := Real.log_lt_log h_diff_hyp h_step_hyp_57490
    rw [max_eq_right (by linarith), mul_zero]
  have val_fld_5610 : 12 * Real.log 4 * x' / Z ≤ 6 * Real.log 4 * x ^ (-δ) := by
    have e1 : x' / Z ≤ 1 / (2 * x) := by
      rw [div_le_div_iff₀ h_diff_hyp (by positivity)]
      nlinarith
    have e2 : x⁻¹ ≤ x ^ (-δ) := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (-1 : ℝ) ≤ -δ)
      rwa [Real.rpow_neg_one] at this
    calc 12 * Real.log 4 * x' / Z = 12 * Real.log 4 * (x' / Z) := by ring
      _ ≤ 12 * Real.log 4 * (1 / (2 * x)) := by gcongr
      _ = 6 * Real.log 4 * x⁻¹ := by field_simp; ring
      _ ≤ 6 * Real.log 4 * x ^ (-δ) := by gcongr
  nlinarith

theorem log_eventually_lem_14 {δ : ℝ} (h_le_hyp_13144 : δ ≤ 1) (h : ZetaLSeriesNs38 δ) :
    ∃ C : ℝ, ∀ᶠ t in atTop, ∃ t' ≥ t + Real.log 2,
      convexMeasureDef_586 t' - convexMeasureDef_586 t ≤ C * rexp (-δ * t) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually hC, eventually_ge_atTop 0] with t ht matrix_linear_exists_lem_1318
  obtain ⟨x', hx', hS⟩ := ht
  have hx1 : 1 ≤ rexp t := Real.one_le_exp matrix_linear_exists_lem_1318
  have hx0 : 0 < rexp t := Real.exp_pos t
  have hxx : rexp t ≤ x' := by linarith
  have h_log_height_le_hyp_4 : 0 < x' := by linarith
  refine ⟨Real.log x', ?_, ?_⟩
  · have h2 : Real.log (2 * rexp t) ≤ Real.log x' := Real.log_le_log (by positivity) hx'
    rw [Real.log_mul (by norm_num) hx0.ne', Real.log_exp] at h2
    linarith
  · have coreArithmeticDef_2274 := log_integral_eq_lem_2 hx1 hxx
    rw [Real.log_exp] at coreArithmeticDef_2274
    have hbound : ∀ N : ℕ, 1 ≤ N → 4 * (Real.log x' - t) +
        (convexMeasureDef_586 (Real.log x') - convexMeasureDef_586 t) ≤
        4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ) + 12 * Real.log 4 * x' / N := by
      intro N hN
      have h1 := log_sum_integral_le_lem_2 hx1 hxx hN
      rw [Real.log_exp, coreArithmeticDef_2274] at h1
      have h2 := hS (IsPadicValLogPrimeLtPred N) (fun p hp => (Finset.mem_filter.1 hp).2)
      linarith
    have hlim : Tendsto (fun N : ℕ => 4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ) +
        12 * Real.log 4 * x' / N) atTop (𝓝 (4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ))) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (12 * Real.log 4 * x'))
    have hle := ge_of_tendsto hlim ((eventually_ge_atTop 1).mono hbound)
    have h_log_le_hyp_836 : Real.log (x' / rexp t) = Real.log x' - t := by
      rw [Real.log_div h_log_height_le_hyp_4.ne' hx0.ne', Real.log_exp]
    have deriv_coeff_nat_deg_le_lem_6 : rexp t ^ (-δ) = rexp (-δ * t) := by
      rw [Real.rpow_def_of_pos hx0, Real.log_exp]
      ring_nf
    rw [h_log_le_hyp_836, deriv_coeff_nat_deg_le_lem_6] at hle
    linarith

end AnalyticZeroFree
