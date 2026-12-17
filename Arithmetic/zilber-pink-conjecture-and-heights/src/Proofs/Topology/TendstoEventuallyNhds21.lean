module

public import Proofs.Measure.MeasurableMeasureZmod66
import Proofs.Finset.LogFinsetCardLe24

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs5013

abbrev aux_sym_7722 (b : ℕ) (J : ℝ) : ℕ := ⌈Real.log J ^ b⌉₊

theorem eventually_filter_le_lem_100 (k : ℕ) {s : ℝ} (hs : 0 < s) : ∀ᶠ J : ℝ in atTop, Real.log J ^ k ≤ J ^ s := by
  have key := (isLittleO_log_rpow_rpow_atTop k hs).bound one_pos
  filter_upwards [key, eventually_ge_atTop 0] with J aux_sym_5952 h_step_35628
  simp only [Real.rpow_natCast, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h_step_35628 s)] at aux_sym_5952
  exact (le_abs_self _).trans aux_sym_5952

theorem tendsto_nhds_lem_253 (k : ℕ) : Tendsto (fun J : ℝ => Real.log J ^ k / J) atTop (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero

theorem tendsto_nhds_lem_130 : Tendsto (fun J : ℝ => (Real.log J)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop

theorem tendsto_nhds_lem_144 : Tendsto aux_sym_36 atTop (𝓝 0) := by
  have h2 := tendsto_nhds_lem_130.pow 2
  rw [zero_pow two_ne_zero] at h2
  exact h2

variable {b : ℕ} {J : ℝ}

theorem tendsto_log_lem (hb : b ≠ 0) : Tendsto (fun J : ℝ => Real.log J ^ b) atTop atTop :=
  (tendsto_pow_atTop hb).comp Real.tendsto_log_atTop

theorem aux_le_lem_9632 : Real.log J ^ b ≤ aux_sym_7722 b J := Nat.le_ceil (Real.log J ^ b)

theorem le_of_log_lem_42 (h : 3 ≤ Real.log J) : (1 : ℝ) ≤ aux_sym_7722 b J :=
  le_trans (one_le_pow₀ (by linarith)) aux_le_lem_9632

theorem log_le_lem_123 (h : 3 ≤ Real.log J) : aux_sym_7722 b J ≤ Real.log J ^ (b + 1) := by
  have h1 : (1 : ℝ) ≤ Real.log J ^ b := one_le_pow₀ (by linarith)
  have h2 : (aux_sym_7722 b J : ℝ) < Real.log J ^ b + 1 := Nat.ceil_lt_add_one (by linarith)
  have h3 : Real.log J ^ b + 1 ≤ Real.log J ^ b * Real.log J := by nlinarith
  rw [pow_succ]
  linarith

theorem tendsto_nhds_of_eventually_lem_19 (hb : b ≠ 0) (m : ℕ) {f : ℝ → ℝ} {κ : ℝ}
    (h : ∀ᶠ J in atTop, |f J - κ * (Real.log J ^ b) ^ m| ≤ 3 * aux_sym_36 J * (Real.log J ^ b) ^ m) :
    Tendsto (fun J => f J / (aux_sym_7722 b J : ℝ) ^ m) atTop (𝓝 κ) := by
  have hpos : ∀ᶠ J in atTop, 0 < Real.log J ^ b := (tendsto_log_lem hb).eventually_gt_atTop 0
  have hL : Tendsto (fun J => f J / (Real.log J ^ b) ^ m) atTop (𝓝 κ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h3 : Tendsto (fun J => 3 * aux_sym_36 J) atTop (𝓝 0) := by simpa using tendsto_nhds_lem_144.const_mul 3
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h3
    filter_upwards [h, hpos] with J aux_sym_5952 h_step_35628
    have hm : 0 < (Real.log J ^ b) ^ m := pow_pos h_step_35628 m
    rw [Real.dist_eq, div_sub' hm.ne', abs_div, abs_of_pos hm, div_le_iff₀ hm, mul_comm _ κ]
    exact aux_sym_5952
  have hr : Tendsto (fun J => ((aux_sym_7722 b J : ℝ) / Real.log J ^ b) ^ m) atTop (𝓝 1) := by
    simpa using (tendsto_nat_ceil_div_atTop.comp (tendsto_log_lem hb)).pow m
  have hq := hL.div hr one_ne_zero
  rw [div_one] at hq
  refine hq.congr' ?_
  filter_upwards [hpos] with J h_step_35628
  simp only [Pi.div_apply]
  rw [div_pow, div_div_div_cancel_right₀ (pow_pos h_step_35628 m).ne']

end aux_sym_4249.AuxNs1028.AuxNs5013
