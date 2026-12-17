module

public import Proofs.Measure.MeasureIntegralGalois4
public import Proofs.Measure.MeasureIntegralPrime9
public import Proofs.Measure.MeasureIntegrableIntegral98

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology

theorem exp_log_eq_lem_8 (a : ℕ → ℝ) {u : ℝ} {N : ℕ} (hN : exp u < N + 1) :
    primeLogFinsetDef a (exp u) = ∑ p ∈ primeFinsetDef_19 N, a p * log p * max (u - log p) 0 := by
  rw [primeLogFinsetDef, prime_exp_le_lem_4 hN]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : (0 : ℝ) < p := by
    simp only [primeFinsetDef_19, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact_mod_cast hp.1.1
  split_ifs with h
  · rw [log_div (exp_pos u).ne' hp0.ne', log_exp, max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith [not_le.mp h]), mul_zero]

theorem continuous_exp_lem_5 (a : ℕ → ℝ) :
    Continuous fun u : ℝ => primeLogFinsetDef a (exp u) := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  have aux_sym_398 : (fun v => ∑ p ∈ primeFinsetDef_19 N, a p * log p * max (v - log p) 0) =ᶠ[𝓝 u]
      fun v => primeLogFinsetDef a (exp v) := by
    filter_upwards [continuous_exp.continuousAt.eventually_lt continuousAt_const hN] with v aux_sym_6589
    exact (exp_log_eq_lem_8 a (by linarith)).symm
  refine ContinuousAt.congr ?_ aux_sym_398
  exact (continuous_finsetSum _ fun p _ =>
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).continuousAt

theorem exp_le_lem_91 {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (u : ℝ) :
    0 ≤ primeLogFinsetDef a (exp u) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  rw [exp_log_eq_lem_8 a (by linarith)]
  exact Finset.sum_nonneg fun p _ =>
    mul_nonneg (mul_nonneg (ha p) (log_natCast_nonneg p)) (le_max_right _ _)

theorem exp_le_lem_358 {a : ℕ → ℝ} (ha' : ∀ p, a p ≤ 1) (u : ℝ) :
    primeLogFinsetDef a (exp u) ≤ primeLogFinsetDef_12 (exp u) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  rw [exp_log_eq_lem_8 a (by linarith), exp_log_eq_lem_5 (by linarith)]
  refine Finset.sum_le_sum fun p _ => ?_
  have h0 : 0 ≤ log (p : ℝ) * max (u - log p) 0 :=
    mul_nonneg (log_natCast_nonneg p) (le_max_right _ _)
  rw [mul_assoc]
  exact mul_le_of_le_one_left h0 (ha' p)

theorem exp_le_lem_253 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) (u : ℝ) :
    |primeLogFinsetDef a (exp u) * exp (-u) - α| ≤ 2 := by
  have h1 := exp_le_lem_91 ha u
  have h2 := (exp_le_lem_358 ha' u).trans (exp_log_le_lem_16 u)
  have he : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have hpos : 0 < exp (-u) := exp_pos _
  have h4 : log (4 : ℝ) < 2 := by
    have : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      norm_num
    linarith [log_two_lt_d9]
  have hA : 0 ≤ primeLogFinsetDef a (exp u) * exp (-u) := mul_nonneg h1 hpos.le
  have hB : primeLogFinsetDef a (exp u) * exp (-u) ≤ log 4 := by
    calc primeLogFinsetDef a (exp u) * exp (-u) ≤ log 4 * exp u * exp (-u) :=
          mul_le_mul_of_nonneg_right h2 hpos.le
      _ = log 4 := by rw [mul_assoc, he, mul_one]
  rw [abs_le]
  constructor <;> linarith

theorem exp_le_lem_259 {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) (α u : ℝ) :
    |primeLogFinsetDef a (exp u) * exp (-u) - α| ≤ 2 + |α| := by
  have h := exp_le_lem_253 ha ha' le_rfl zero_le_one u
  rw [sub_zero] at h
  calc |primeLogFinsetDef a (exp u) * exp (-u) - α|
      ≤ |primeLogFinsetDef a (exp u) * exp (-u)| + |α| := abs_sub _ _
    _ ≤ 2 + |α| := by linarith

theorem continuous_exp_lem_6 (a : ℕ → ℝ) (α : ℝ) :
    Continuous fun u : ℝ => primeLogFinsetDef a (exp u) * exp (-u) - α :=
  ((continuous_exp_lem_5 a).mul (continuous_exp.comp continuous_neg)).sub
    continuous_const

theorem deriv_exp_lem_3 (a : ℕ → ℝ) (α t : ℝ) :
    HasDerivAt (integralDef_8 a α)
      (primeLogFinsetDef a (exp t) * exp (-t) - α) t :=
  ((continuous_exp_lem_6 a α).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem continuous_lem_130 (a : ℕ → ℝ) (α : ℝ) :
    Continuous (integralDef_8 a α) :=
  continuous_iff_continuousAt.2 fun t => (deriv_exp_lem_3 a α t).continuousAt

theorem aux_le_lem_1749 {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1)
    (α t : ℝ) : |integralDef_8 a α t| ≤ (2 + |α|) * |t| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 2 + |α|)
    (f := fun u : ℝ => primeLogFinsetDef a (exp u) * exp (-u) - α)
    fun u _ => by rw [Real.norm_eq_abs]; exact exp_le_lem_259 ha ha' α u
  simpa [integralDef_8, Real.norm_eq_abs] using h

theorem aux_lem_14991 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    LipschitzWith 2 (integralDef_8 a α) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hc := continuous_exp_lem_6 a α
  rw [Real.dist_eq, Real.dist_eq, integralDef_8, integralDef_8,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 2)
    (f := fun u : ℝ => primeLogFinsetDef a (exp u) * exp (-u) - α)
    fun u _ => by rw [Real.norm_eq_abs]; exact exp_le_lem_253 ha ha' hα hα' u
  rw [Real.norm_eq_abs] at hb
  simpa using hb

end aux_sym_9833
