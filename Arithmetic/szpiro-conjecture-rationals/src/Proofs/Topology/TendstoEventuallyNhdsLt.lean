module

public import Proofs.Measure.MeasureTendstoEventually11

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs4958
variable {R : AuxNs6363} (S : AuxStruct10 R)

theorem aux_sym_9855 : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < S.lam i :=
  ((tendsto_natCast_atTop_atTop.comp S.aux_sym_9372).mono_left R.hU).eventually_gt_atTop 0

theorem tendsto_nhds_lem_301 : Tendsto (fun i => (S.lam i : ℝ) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have pow := (tendsto_rpow_neg_atTop (y := 19 / 20) (by norm_num)).comp (AuxNs6363.tendsto_filter_lem_9 (R := R))
  refine squeeze_zero' ?_ ?_ pow
  · filter_upwards [AuxNs6363.tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi using by positivity
  · filter_upwards [AuxNs6363.tendsto_filter_lem_9.eventually_gt_atTop 0, S.aux_sym_1290.filter_mono R.hU] with i hi h
    rw [Function.comp, show -(19 / 20 : ℝ) = 1 / 20 - 1 by norm_num, Real.rpow_sub_one hi.ne']
    gcongr

variable {S} {ρ : ℕ → ℕ} {c : ℝ}

theorem tendsto_nhds_exists_of_eventually_lem_2 (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    ∃ q, Tendsto (fun i => (ρ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 q) := by
  refine ⟨_, tendsto_nhds_lem_109 R.U (C := c) ?_⟩
  filter_upwards [h, aux_sym_9855 S] with i h hl
  rwa [abs_of_nonneg (by positivity), div_le_iff₀ hl]

theorem tendsto_nhds_of_eventually_lem_2 (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => Real.log (ρ i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have lim := (tendsto_nhds_lem_301 S).const_mul c
  rw [mul_zero] at lim
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [AuxNs6363.tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi
    exact div_nonneg (Real.log_natCast_nonneg _) hi.le
  · filter_upwards [AuxNs6363.tendsto_filter_lem_9.eventually_gt_atTop 0, h] with i hi h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((Real.log_le_self (Nat.cast_nonneg _)).trans h) hi.le

theorem tendsto_nhds_of_eventually_lem_5 (C : ℝ) (k H : ℕ) (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => logDef_7 C k (ρ i) H / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
  obtain ⟨q, hq⟩ := tendsto_nhds_exists_of_eventually_lem_2 h
  have log : Tendsto (fun i => Real.log (2 * k * ρ i : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_nhds_of_eventually_lem_2 (S := S) (c := 2 * k * c) (h.mono fun i hi => by push_cast; rw [mul_assoc _ c]; gcongr)
  have const : Tendsto (fun i => Real.log (2 * H) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop AuxNs6363.tendsto_filter_lem_9
  have lim := (((hq.pow 2).mul const).const_mul (C * k ^ 3)).add (((hq.pow 2).mul log).const_mul (C * k ^ 2))
  simp only [mul_zero, add_zero] at lim
  refine lim.congr fun i => ?_
  rw [logDef_7]
  push_cast
  ring

theorem aux_le_lem_28 (S : AuxStruct10 R) (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [aux_sym_9855 S] with i hl
  have one : (1 : ℝ) ≤ S.lam i := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.1 hl)
  have := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  linarith

end aux_sym_4249.AuxNs1028.AuxNs4958
