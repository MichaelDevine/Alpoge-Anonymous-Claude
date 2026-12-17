import Proofs.Metric.DistSqrtNnrealMem
import Proofs.Measure.MeasureIntegrableIntegral25
import Proofs.Measure.MeasureMatrixEventuallyMem
import Proofs.Measure.MeasureFilterDistLe2
import Proofs.Measure.MeasurePolyFilter

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs114
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

theorem aux_lem_1466 : finsetDef_383 := by
  intro _ _ _ S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP h_step_55255 => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP h_step_55255
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩

theorem aux_decl_798 (hR : AuxNs6801.auxDef_5394) : auxDef_5060 := by
  intro A d _ S I Φ a a' μ hΦ ha ha' hμ h_step_15434 j
  have c0 : 0 ≤ S.aux_sym_9884 := S.aux_sym_9712.nonneg
  have aux_sym_2847 : 0 ≤ S.aux_sym_9884 * (S.aux_sym_1745 : ℝ) ^ 2 := by positivity
  have aux_sym_6778 : 0 ≤ S.auxDef_9810 := Real.sqrt_nonneg _
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs1 : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  have h_step_25247 : √2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m aux_sym_10730 ly hD hρ h_step_48837 _ _ _
    simp only [pow_zero, one_mul] at hρ h_step_48837
    have h1 := hΦ.le y ⟨aux_sym_10730, ly.mono hρ, by linarith⟩
    have h2 : 0 ≤ a' * aux_sym_2804 y.aux_sym_2728 := mul_nonneg ha' (aux_sym_6881 _)
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D e m aux_sym_10730 ly hD hρ h_step_48837 hsym he hm
    have hD0 := d.aux_sym_3481 aux_sym_10730
    have h_step_49983 : ρ ≤ S.aux_sym_1745 := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have h_step_18911 : 2 ^ j * (2 * ρ) ≤ S.aux_sym_1745 := by rwa [← mul_assoc, ← pow_succ]
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    rw [pow_succ] at h_step_48837
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.auxDef_1307 := mul_nonneg (Nat.cast_nonneg j) h_step_15434
    have h_step_3639 : D + 2 * S.aux_sym_9884 * (S.aux_sym_1745 : ℝ) ^ 2 ≤ S.aux_sym_8016 := by nlinarith
    have low : S.AuxNs4488 y := ⟨aux_sym_10730, ly.mono h_step_49983, by linarith⟩
    obtain ⟨g, hoff, hnorm, h_step_33385⟩ := aux_lem_22349 hR S I y e m low hsym he (by linarith)
    have fg : A.AuxNs1526 (g • y) := aux_sym_10730.aux_sym_192 g
    have aux_sym_6360 : aux_sym_10033.AuxNs2652 (g • y) S.aux_sym_1745 := AuxNs2793.aux_lem_1490 (ly.mono h_step_49983) g
    have Dg : d.D (g • y) = d.D y := d.aux_eq_lem_5493 g aux_sym_10730
    have h_step_8496 : S.AuxNs4488 (g • y) := ⟨fg, aux_sym_6360, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low h_step_8496
    have hi := hΦ.inv g y hoff low
    have aux_sym_7392 : aux_sym_10033.AuxNs2652 (y ⊞₂ g • y) (2 * ρ) := by
      rw [two_mul]; exact ly.box (AuxNs2793.aux_lem_1490 ly g)
    have aux_sym_903 := AuxNs2793.aux_le_lem_10485 d c0 S.aux_sym_9712.box S.fld_1139 aux_sym_10730 fg (ly.mono
        h_step_49983) aux_sym_6360
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + 2 * S.aux_sym_9884 * (S.aux_sym_1745 : ℝ) ^ 2) (2 *
        e + S.auxDef_9810)
      (m + S.auxDef_1307) (aux_sym_10730.box fg) aux_sym_7392 (by linarith) h_step_18911 (by linarith) h_step_33385 (by linarith)
      (by linarith)
    have hT : a / √2 ^ (j + 1) * √2 = a / √2 ^ j := by
      rw [pow_succ]; field_simp
    have h_step_37723 : a / √2 ^ j ≤ a := div_le_self ha (one_le_pow₀ hs1)
    have aux_sym_9449 : 0 ≤ a / √2 ^ j := by positivity
    set t := a / √2 ^ j
    set T := a / √2 ^ (j + 1)
    set s := √2
    set Y := aux_sym_2804 y.aux_sym_2728
    set Z := aux_sym_2804 (y ⊞₂ g • y).aux_sym_2728
    have hY : 0 ≤ Y := aux_sym_6881 _
    have h_step_44630 : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hc : 0 ≤ 4 * e + S.auxDef_9810 := by linarith
    have aux_sym_5555 : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.auxDef_9810)) :=
      mul_le_mul_of_nonneg_left hnorm (by linarith)
    have aux_sym_3657 : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * h_step_44630
    have aux_sym_9236 : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_25247 hY) ha'
    have aux_sym_4183 : t * (4 * e + S.auxDef_9810) ≤ a * (4 * e + S.auxDef_9810) :=
        mul_le_mul_of_nonneg_right h_step_37723 hc
    have aux_sym_7587 : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.auxDef_9810) := by positivity
    nlinarith

end aux_sym_4781.AuxNs114
