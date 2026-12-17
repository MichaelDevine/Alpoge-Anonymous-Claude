module

public import Proofs.Measure.MeasureIntegrableIntegral96

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology Set

theorem integral_log_le_lem_15 {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {N : ℕ}
    (hN : 1 ≤ N) :
    ∫ v in Ioi (Real.log x),
        (auxDef_4552 (Real.log x) v - auxDef_4552 (Real.log x') v) * primeLogFinsetDef_12 (rexp v) ≤
      ∑ p ∈ primeFinsetDef_19 N, Real.log p *
          (integralDef_11 (x / p) / x - integralDef_11 (x' / p) / x') +
        12 * Real.log 4 * x' / N := by
  have hprime : ∀ p ∈ primeFinsetDef_19 N, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hP := continuous_exp_lem_2
  have hQ := continuous_of_finset_lem (primeFinsetDef_19 N)
  have h_step_12739 : ∀ v, logFinsetSumDef_10 (primeFinsetDef_19 N) v ≤ Real.log 4 * rexp v := fun v =>
    (le_of_prime_finset_lem_2 hprime v).trans (exp_log_le_lem_16 v)
  have aux_sym_7635 := integrable_log_of_continuous_lem_2 hx hxx hQ (le_of_finset_lem_70 _) h_step_12739
  have hg0 : ∀ v, 0 ≤ primeLogFinsetDef_12 (rexp v) - logFinsetSumDef_10 (primeFinsetDef_19 N) v := fun v =>
    sub_nonneg.2 (le_of_prime_finset_lem_2 hprime v)
  have h_step_2978 : ∀ v, primeLogFinsetDef_12 (rexp v) - logFinsetSumDef_10 (primeFinsetDef_19 N) v ≤ Real.log 4 * rexp v :=
    fun v => by linarith [exp_log_le_lem_16 v, le_of_finset_lem_70 (primeFinsetDef_19 N) v]
  have aux_sym_4725 := integrable_log_of_continuous_lem_2 hx hxx
    (g := fun v => primeLogFinsetDef_12 (rexp v) - logFinsetSumDef_10 (primeFinsetDef_19 N) v) (hP.sub hQ) hg0 h_step_2978
  have h_step_25692 : ∀ v, v ≤ Real.log N → primeLogFinsetDef_12 (rexp v) - logFinsetSumDef_10 (primeFinsetDef_19 N) v = 0 := by
    intro v aux_sym_6589
    have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast hN
    have aux_sym_398 : rexp v < N + 1 := by
      have := (Real.exp_le_exp.2 aux_sym_6589).trans_eq (Real.exp_log aux_sym_6804)
      linarith
    rw [exp_log_eq_lem_5 aux_sym_398, logFinsetSumDef_10, sub_self]
  have hsplit : ∫ v in Ioi (Real.log x),
      (auxDef_4552 (Real.log x) v - auxDef_4552 (Real.log x') v) * primeLogFinsetDef_12 (rexp v) =
      (∫ v in Ioi (Real.log x), (auxDef_4552 (Real.log x) v - auxDef_4552 (Real.log x') v) *
        logFinsetSumDef_10 (primeFinsetDef_19 N) v) +
      ∫ v in Ioi (Real.log x), (auxDef_4552 (Real.log x) v - auxDef_4552 (Real.log x') v) *
        (primeLogFinsetDef_12 (rexp v) - logFinsetSumDef_10 (primeFinsetDef_19 N) v) := by
    rw [← integral_add aux_sym_7635 aux_sym_4725]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    ring
  rw [hsplit, integral_log_mem_of_finset_lem (fun p hp => (hprime p hp).pos) hx hxx]
  have htail := integral_log_le_lem_12 hx hxx (by exact_mod_cast hN) hg0 h_step_2978 h_step_25692
  linarith

theorem aux_lem_29090 {δ : ℝ} (hδ : δ ≤ 1) (h : primeEventuallyFilterDef_4 δ) : AuxNs4325 δ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C + 6 * Real.log 4, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with x hx hx1
  obtain ⟨x', hx', Z, aux_sym_5944, hsum⟩ := hx
  refine ⟨x', hx', fun S hS => ?_⟩
  have hx0 : 0 < x := by linarith
  have hxx : x ≤ x' := by linarith
  have h_step_13186 : 0 < x' := by linarith
  have aux_sym_1266 : 1 ≤ Z := by nlinarith
  have h_step_1054 : 0 < Z := by linarith
  have h_step_25706 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hnn : ∀ p : ℕ, p.Prime → 0 ≤ Real.log p *
      (integralDef_11 (x / p) / x - integralDef_11 (x' / p) / x') :=
    fun p hp => mul_nonneg (Real.log_natCast_nonneg p)
      (aux_le_lem_499 hx1 hxx (by exact_mod_cast hp.pos))
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ ⌊Z⌋₊)]
  have hA : ∑ p ∈ S with p ≤ ⌊Z⌋₊, Real.log p *
      (integralDef_11 (x / p) / x - integralDef_11 (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (integralDef_11 (x / p) / x - integralDef_11 (x' / p) / x') := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
      (fun p hp _ => hnn p (Finset.mem_filter.1 hp).2)
    obtain ⟨hpS, h_step_50881⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨Finset.mem_Iic.2 h_step_50881, hS p hpS⟩
  have h_step_18917 : ∀ p ∈ S.filter (fun p => ¬p ≤ ⌊Z⌋₊), p.Prime := fun p hp =>
    hS p (Finset.mem_filter.1 hp).1
  have hB : ∑ p ∈ S with ¬p ≤ ⌊Z⌋₊, Real.log p *
      (integralDef_11 (x / p) / x - integralDef_11 (x' / p) / x') ≤
      12 * Real.log 4 * x' / Z := by
    rw [integral_log_mem_of_finset_lem (fun p hp => (h_step_18917 p hp).pos) hx1 hxx]
    refine integral_log_le_lem_12 hx1 hxx aux_sym_1266 (le_of_finset_lem_70 _)
      (fun v => (le_of_prime_finset_lem_2 h_step_18917 v).trans (exp_log_le_lem_16 v)) (fun v aux_sym_6589 => ?_)
    refine Finset.sum_eq_zero fun p hp => ?_
    have h_step_50881 : Z < p := Nat.lt_of_floor_lt (not_le.1 (Finset.mem_filter.1 hp).2)
    have aux_sym_5417 : Real.log Z < Real.log p := Real.log_lt_log h_step_1054 h_step_50881
    rw [max_eq_right (by linarith), mul_zero]
  have aux_sym_9197 : 12 * Real.log 4 * x' / Z ≤ 6 * Real.log 4 * x ^ (-δ) := by
    have e1 : x' / Z ≤ 1 / (2 * x) := by
      rw [div_le_div_iff₀ h_step_1054 (by positivity)]
      nlinarith
    have e2 : x⁻¹ ≤ x ^ (-δ) := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (-1 : ℝ) ≤ -δ)
      rwa [Real.rpow_neg_one] at this
    calc 12 * Real.log 4 * x' / Z = 12 * Real.log 4 * (x' / Z) := by ring
      _ ≤ 12 * Real.log 4 * (1 / (2 * x)) := by gcongr
      _ = 6 * Real.log 4 * x⁻¹ := by field_simp; ring
      _ ≤ 6 * Real.log 4 * x ^ (-δ) := by gcongr
  nlinarith

theorem eventually_filter_le_lem_51 {δ : ℝ} (h_step_47370 : δ ≤ 1) (h : AuxNs4325 δ) :
    ∃ C : ℝ, ∀ᶠ t in atTop, ∃ t' ≥ t + Real.log 2,
      auxDef_9133 t' - auxDef_9133 t ≤ C * rexp (-δ * t) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually hC, eventually_ge_atTop 0] with t ht aux_sym_9449
  obtain ⟨x', hx', hS⟩ := ht
  have hx1 : 1 ≤ rexp t := Real.one_le_exp aux_sym_9449
  have hx0 : 0 < rexp t := Real.exp_pos t
  have hxx : rexp t ≤ x' := by linarith
  have h_step_13186 : 0 < x' := by linarith
  refine ⟨Real.log x', ?_, ?_⟩
  · have h2 : Real.log (2 * rexp t) ≤ Real.log x' := Real.log_le_log (by positivity) hx'
    rw [Real.log_mul (by norm_num) hx0.ne', Real.log_exp] at h2
    linarith
  · have aux_sym_8526 := integral_log_lem_2 hx1 hxx
    rw [Real.log_exp] at aux_sym_8526
    have hbound : ∀ N : ℕ, 1 ≤ N → 4 * (Real.log x' - t) +
        (auxDef_9133 (Real.log x') - auxDef_9133 t) ≤
        4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ) + 12 * Real.log 4 * x' / N := by
      intro N hN
      have h1 := integral_log_le_lem_15 hx1 hxx hN
      rw [Real.log_exp, aux_sym_8526] at h1
      have h2 := hS (primeFinsetDef_19 N) (fun p hp => (Finset.mem_filter.1 hp).2)
      linarith
    have hlim : Tendsto (fun N : ℕ => 4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ) +
        12 * Real.log 4 * x' / N) atTop (𝓝 (4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ))) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (12 * Real.log 4 * x'))
    have hle := ge_of_tendsto hlim ((eventually_ge_atTop 1).mono hbound)
    have h_step_40286 : Real.log (x' / rexp t) = Real.log x' - t := by
      rw [Real.log_div h_step_13186.ne' hx0.ne', Real.log_exp]
    have aux_sym_5406 : rexp t ^ (-δ) = rexp (-δ * t) := by
      rw [Real.rpow_def_of_pos hx0, Real.log_exp]
      ring_nf
    rw [h_step_40286, aux_sym_5406] at hle
    linarith

end aux_sym_9833
