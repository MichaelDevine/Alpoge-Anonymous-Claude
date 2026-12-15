module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs786ExpZmodEventually
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs786LogSumLe

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CombinatoricsGraphNs786

abbrev IsConvexMeasureLePred94 (b : ℕ) (J : ℝ) : ℕ := ⌈Real.log J ^ b⌉₊

theorem tendsto_log_le_lem_18 (k : ℕ) {s : ℝ} (hs : 0 < s) : ∀ᶠ J : ℝ in atTop, Real.log J ^ k ≤ J ^ s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop k hs).eventuallyLE, eventually_ge_atTop 0] with J h h₀
  rw [Real.rpow_natCast, Real.norm_of_nonneg (Real.rpow_nonneg h₀ s)] at h
  exact (le_abs_self _).trans h

theorem tendsto_log_eq_lem_32 (k : ℕ) : Tendsto (fun J : ℝ => Real.log J ^ k / J) atTop (𝓝 0) :=
  Real.isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero

theorem tendsto_log_eq_lem_16 : Tendsto (fun J : ℝ => (Real.log J)⁻¹) atTop (𝓝 0) :=
  Real.tendsto_log_atTop.inv_tendsto_atTop

theorem tendsto_eq_lem_274 : Tendsto IsConvexMeasureLePred atTop (𝓝 0) := by
  have := tendsto_log_eq_lem_16.pow 2
  rwa [zero_pow two_ne_zero] at this

variable {b : ℕ} {J : ℝ}

theorem tendsto_log_prime_eq_lem_2 (hb : b ≠ 0) : Tendsto (fun J : ℝ => Real.log J ^ b) atTop atTop :=
  (tendsto_pow_atTop hb).comp Real.tendsto_log_atTop

theorem convex_measure_le_lem_3932 : Real.log J ^ b ≤ IsConvexMeasureLePred94 b J := Nat.le_ceil _

theorem log_le_lem_1028 (h : 3 ≤ Real.log J) : (1 : ℝ) ≤ IsConvexMeasureLePred94 b J := (one_le_pow₀ (by linarith)).trans convex_measure_le_lem_3932

theorem log_le_lem_240 (h : 3 ≤ Real.log J) : IsConvexMeasureLePred94 b J ≤ Real.log J ^ (b + 1) := by
  have one : 1 ≤ Real.log J ^ b := one_le_pow₀ (by linarith)
  have := Nat.ceil_lt_add_one (zero_le_one.trans one)
  rw [pow_succ]
  nlinarith

theorem tendsto_eq_of_log_abs_lem (hb : b ≠ 0) (m : ℕ) {f : ℝ → ℝ} {κ : ℝ}
    (h : ∀ᶠ J in atTop, |f J - κ * (Real.log J ^ b) ^ m| ≤ 3 * IsConvexMeasureLePred J * (Real.log J ^ b) ^ m) :
    Tendsto (fun J => f J / (IsConvexMeasureLePred94 b J : ℝ) ^ m) atTop (𝓝 κ) := by
  have pos := (tendsto_log_prime_eq_lem_2 hb).eventually_gt_atTop 0
  have first : Tendsto (fun J => f J / (Real.log J ^ b) ^ m) atTop (𝓝 κ) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (by simpa only [mul_zero] using tendsto_eq_lem_274.const_mul 3))
    filter_upwards [h, pos] with J matrix_eq_zero_lem_168 h₀
    rwa [Real.dist_eq, div_sub' (by positivity), abs_div, abs_of_pos (pow_pos h₀ m), div_le_iff₀ (by positivity),
      mul_comm _ κ]
  have second := (tendsto_nat_ceil_div_atTop.comp (tendsto_log_prime_eq_lem_2 hb)).pow m
  have := first.div second (by simp)
  rw [one_pow, div_one] at this
  refine this.congr' (pos.mono fun J h₀ => ?_)
  simp only [Pi.div_apply, Function.comp, div_pow]
  exact div_div_div_cancel_right₀ (by positivity) _ _

end PlacedTensorLiouville.Heights.CombinatoricsGraphNs786
