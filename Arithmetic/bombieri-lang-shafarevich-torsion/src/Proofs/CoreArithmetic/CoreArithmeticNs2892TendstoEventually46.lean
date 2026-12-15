module

public import Proofs.ConvexMeasure.HeightsConvexMeasure686

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs2892
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)

theorem tendsto_eventually_lem_46 : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < S.lam i :=
  ((tendsto_natCast_atTop_atTop.comp S.tendsto_eventually_lem_44).mono_left R.hU).eventually_gt_atTop 0

theorem tendsto_eq_lem_618 : Tendsto (fun i => (S.lam i : ℝ) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have pow := (tendsto_rpow_neg_atTop (y := 19 / 20) (by norm_num)).comp (ConvexMeasureNs2052.tendsto_abs_eventually_lem_2 (R := R))
  refine squeeze_zero' ?_ ?_ pow
  · filter_upwards [ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i hi using by positivity
  · filter_upwards [ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_gt_atTop 0, S.exp_le_lem_62.filter_mono R.hU] with i hi h
    rw [Function.comp, show -(19 / 20 : ℝ) = 1 / 20 - 1 by norm_num, Real.rpow_sub_one hi.ne']
    gcongr

variable {S} {ρ : ℕ → ℕ} {c : ℝ}

theorem tendsto_exists_lem_26 (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    ∃ q, Tendsto (fun i => (ρ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 q) := by
  refine ⟨_, tendsto_eq_lem_214 R.U (C := c) ?_⟩
  filter_upwards [h, tendsto_eventually_lem_46 S] with i h hl
  rwa [abs_of_nonneg (by positivity), div_le_iff₀ hl]

theorem tendsto_log_eq_lem_8 (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => Real.log (ρ i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have lim := (tendsto_eq_lem_618 S).const_mul c
  rw [mul_zero] at lim
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i hi
    exact div_nonneg (Real.log_natCast_nonneg _) hi.le
  · filter_upwards [ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_gt_atTop 0, h] with i hi h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((Real.log_le_self (Nat.cast_nonneg _)).trans h) hi.le

theorem tendsto_eq_lem_102 (C : ℝ) (k H : ℕ) (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => logDef_2 C k (ρ i) H / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
  obtain ⟨q, hq⟩ := tendsto_exists_lem_26 h
  have log : Tendsto (fun i => Real.log (2 * k * ρ i : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_log_eq_lem_8 (S := S) (c := 2 * k * c) (h.mono fun i hi => by push_cast; rw [mul_assoc _ c]; gcongr)
  have const : Tendsto (fun i => Real.log (2 * H) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop ConvexMeasureNs2052.tendsto_abs_eventually_lem_2
  have lim := (((hq.pow 2).mul const).const_mul (C * k ^ 3)).add (((hq.pow 2).mul log).const_mul (C * k ^ 2))
  simp only [mul_zero, add_zero] at lim
  refine lim.congr fun i => ?_
  rw [logDef_2]
  push_cast
  ring

theorem core_arithmetic_eventually_lem (S : ConvexMeasureNs30 R) (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [tendsto_eventually_lem_46 S] with i hl
  have one : (1 : ℝ) ≤ S.lam i := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.1 hl)
  have := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  linarith

end PlacedTensorLiouville.Heights.CoreArithmeticNs2892
