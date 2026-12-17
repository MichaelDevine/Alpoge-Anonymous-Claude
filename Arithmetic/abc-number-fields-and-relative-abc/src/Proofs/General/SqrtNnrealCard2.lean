import Proofs.General.AuxLemmas1392
import Proofs.Measure.MeasureIntegrableIntegral25
import Proofs.Measure.MeasureMatrixEventuallyMem
import Proofs.Measure.MeasureFilterDistLe2
import Proofs.Measure.MeasurePolyFilter

open scoped NNReal BigOperators
namespace aux_sym_5167.E.AuxNs96.aux_sym_8188.Top
open aux_sym_5167.E aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs96 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

theorem aux_lem_2765 : auxDef_12061 := by
  intro _ _ A d n S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP h_step_55255 => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP h_step_55255
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩

theorem aux_lem_16617 : auxDef_14021 := by
  intro _ _ _ h_step_49945 A d n S I Φ a a' μ hΦ ha ha' hμ h_step_15434 j
  have c0 : 0 ≤ S.c₀ := S.hA.nonneg
  have aux_sym_2847 : 0 ≤ S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2 := mul_nonneg c0 (sq_nonneg _)
  have aux_sym_6778 : 0 ≤ S.aux_sym_79 := Real.sqrt_nonneg _
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt 2 := by nlinarith
  have h_step_25247 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m aux_sym_10730 ly hD hρ h_step_48837 _ _ _
    have hD0 := d.aux_sym_3481 aux_sym_10730
    simp only [pow_zero, one_mul] at hρ h_step_48837
    have low : S.AuxNs1402 y := ⟨aux_sym_10730, ly.mono hρ, by linarith⟩
    have h1 := hΦ.le y low
    have hY := aux_sym_6881 y.aux_sym_2728
    have h2 : 0 ≤ a' * aux_sym_2804 y.aux_sym_2728 := mul_nonneg ha' hY
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    nlinarith
  | succ j ih =>
    intro y ρ D e m aux_sym_10730 ly hD hρ h_step_48837 hsym he hm
    have hD0 := d.aux_sym_3481 aux_sym_10730
    have h_step_49983 : ρ ≤ S.aux_sym_4644 := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have h_step_18911 : 2 ^ j * (2 * ρ) ≤ S.aux_sym_4644 := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    rw [pow_succ] at h_step_48837
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.aux_sym_5341 := mul_nonneg (Nat.cast_nonneg j) h_step_15434
    have h_step_3639 : D + 2 * S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2 ≤ S.aux_sym_9049 := by nlinarith
    have low : S.AuxNs1402 y := ⟨aux_sym_10730, ly.mono h_step_49983, by linarith⟩
    have aux_sym_7415 : m + 2 * S.aux_sym_5341 < S.W.card := by linarith
    obtain ⟨g, hoff, hnorm, h_step_33385⟩ := h_step_49945 S I y e m low hsym he aux_sym_7415
    have fg : A.AuxNs1526 (g • y) := aux_sym_10730.aux_sym_192 g
    have aux_sym_6360 : aux_sym_10033.AuxNs2652 (g • y) S.aux_sym_4644 := AuxNs2793.aux_lem_1490 (ly.mono h_step_49983) g
    have h_step_6235 : aux_sym_10033.AuxNs2652 (g • y) ρ := AuxNs2793.aux_lem_1490 ly g
    have Dg : d.D (g • y) = d.D y := d.aux_eq_lem_5493 g aux_sym_10730
    have h_step_8496 : S.AuxNs1402 (g • y) := ⟨fg, aux_sym_6360, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low h_step_8496
    have hi := hΦ.inv g y hoff low
    have aux_sym_403 : A.AuxNs1526 (y ⊞₂ g • y) := aux_sym_10730.box fg
    have aux_sym_7392 : aux_sym_10033.AuxNs2652 (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box h_step_6235
    have aux_sym_903 := AuxNs2793.aux_le_lem_10485 d c0 S.hA.box S.one_le aux_sym_10730 fg (ly.mono h_step_49983) aux_sym_6360
    have aux_sym_1382 : d.D (y ⊞₂ g • y) ≤ 2 * D + 2 * S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2 := by linarith
    have h_step_54654 : 2 ^ j * ((2 * D + 2 * S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2) + 2 * S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2) ≤
        S.aux_sym_9049 := by linarith
    have aux_sym_7719 : 0 ≤ 2 * e + S.aux_sym_79 := by linarith
    have aux_sym_9102 : m + S.aux_sym_5341 + 2 * (j : ℝ) * S.aux_sym_5341 < S.W.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + 2 * S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2) (2 * e + S.aux_sym_79)
        (m + S.aux_sym_5341)
      aux_sym_403 aux_sym_7392 aux_sym_1382 h_step_18911 h_step_54654 h_step_33385 aux_sym_7719 aux_sym_9102
    have aux_sym_1386 : 1 ≤ Real.sqrt 2 ^ j := one_le_pow₀ hs1
    have aux_sym_2439 : Real.sqrt 2 ^ j ≠ 0 := by positivity
    have hsne : Real.sqrt 2 ≠ 0 := by positivity
    have hT : a / Real.sqrt 2 ^ (j + 1) * Real.sqrt 2 = a / Real.sqrt 2 ^ j := by
      rw [pow_succ]; field_simp
    have h_step_37723 : a / Real.sqrt 2 ^ j ≤ a := div_le_self ha aux_sym_1386
    have aux_sym_9449 : 0 ≤ a / Real.sqrt 2 ^ j := div_nonneg ha (by positivity)
    set t := a / Real.sqrt 2 ^ j with ht
    set T := a / Real.sqrt 2 ^ (j + 1) with h_step_53689
    set s := Real.sqrt 2 with hs
    set Y := aux_sym_2804 y.aux_sym_2728 with h_step_47949
    set Z := aux_sym_2804 (y ⊞₂ g • y).aux_sym_2728 with h_step_28647
    have hY : 0 ≤ Y := aux_sym_6881 _
    have h_step_44630 : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hA : 0 ≤ t + 2 * a' := by linarith
    have hc : 0 ≤ 4 * e + S.aux_sym_79 := by linarith
    have aux_sym_5555 : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.aux_sym_79)) :=
      mul_le_mul_of_nonneg_left hnorm hA
    have aux_sym_3657 : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * h_step_44630
    have aux_sym_9236 : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_25247 hY) ha'
    have aux_sym_4183 : t * (4 * e + S.aux_sym_79) ≤ a * (4 * e + S.aux_sym_79) := mul_le_mul_of_nonneg_right h_step_37723 hc
    have aux_sym_7150 : 0 ≤ (a + 2 * a') * (4 * e + 7 * S.aux_sym_79) := mul_nonneg (by linarith) (by linarith)
    have aux_sym_9378 : 0 ≤ a' * Y := mul_nonneg ha' hY
    have aux_sym_7587 : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.aux_sym_79) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (by linarith)) (by linarith)
    nlinarith

end aux_sym_5167.E.AuxNs96.aux_sym_8188.Top
