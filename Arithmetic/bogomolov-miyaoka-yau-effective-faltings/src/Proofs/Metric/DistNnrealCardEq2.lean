import Proofs.General.CardLe7
import Proofs.Metric.ZmodDistNnreal4

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

namespace AuxNs6710

private theorem aux_lem_4296 {L : Type*} [aux_sym_7861 L] (u v : aux_sym_6440 L) :
    u.aux_sym_2728 ⊞₂ v.aux_sym_2728 = (u ⊞₂ v).aux_sym_2728 := by
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494,
    aux_sym_6440.aux_eq_lem_752, aux_sym_6440.aux_eq_lem_2289, neg_add_rev]

private theorem aux_le_lem_943 {A : AuxStruct6} (g : aux_sym_4202) (y : A.M.F) :
    aux_sym_10020.aux_sym_2804 (y ⊞₂ g • y).aux_sym_2728 ≤ 2 * aux_sym_10020.aux_sym_2804 y.aux_sym_2728 := by
  have hg : dist (g • y).aux_sym_2728 0 = dist y.aux_sym_2728 0 := by
    change dist (A.toAuxStruct53.aux_sym_192 g y).aux_sym_2728 0 = _
    rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, A.toAuxStruct53.aux_eq_lem_14757]
    change dist (A.toAuxStruct53.aux_sym_192 g (y.aux_sym_366 (-y.aux_sym_181))) 0 = _
    calc _ = dist (A.toAuxStruct53.aux_sym_192 g (y.aux_sym_366 (-y.aux_sym_181))) (A.toAuxStruct53.aux_sym_192 g 0) := by
          rw [A.toAuxStruct53.aux_sym_4690]
      _ = _ := (A.toAuxStruct53.aux_lem_11934 g).dist_eq _ _
  have hb := aux_sym_10020.dist_lem_19 y.aux_sym_2728 (g • y).aux_sym_2728 0 0
  rw [aux_sym_10020.aux_sym_4274] at hb
  unfold aux_sym_10020.aux_sym_2804
  rw [← aux_lem_4296]
  linarith

private theorem aux_eq_lem_15188 (δ : ℝ) (j : ℕ) :
    2 * (√2 * δ) / √2 ^ j = 2 * (2 * δ / √2 ^ (j + 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  have hq : √2 ^ j ≠ 0 := by positivity
  have e : 2 * δ / (√2 ^ j * √2) = √2 * δ / √2 ^ j := by
    rw [div_eq_div_iff (by positivity) hq]
    linear_combination (-(δ * √2 ^ j)) * hs
  rw [pow_succ, e]
  ring

end AuxNs6710

open AuxNs6710 in
theorem aux_lem_27470 : auxDef_7643 := by
  intro hT h_step_49945 A n S I₀ I Φ j₀ h a₀ a₁ a' μ hI keep hΦ ha₀ ha₁ ha' hμ j
  have c0 : 0 ≤ S.c₀ := S.aux_sym_8186.nonneg
  have aux_sym_3325 : 0 ≤ S.aux_sym_9945 := by unfold AuxNs218.aux_sym_9945; positivity
  have aux_sym_1558 : 0 ≤ S.aux_sym_79 := Real.sqrt_nonneg _
  induction j with
  | zero =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨aux_sym_10730, ly, aux_sym_2073⟩ := hy
    simp only [pow_zero, one_mul] at hρ hD
    push_cast at hm
    have low : S.AuxNs1402 y := ⟨aux_sym_10730, ly.mono hρ, by linarith⟩
    have aux_sym_4717 := (h_step_49945 S I₀ I y δ e m hI low hsym).2 (by linarith)
    have hε : 0 ≤ 2 * δ + 2 * e + S.aux_sym_79 := by linarith
    have hle := hΦ.le y _ low hε fun l => aux_sym_4717 (h l) (keep l)
    have aux_sym_5336 : a₁ * (2 * δ + 2 * e + S.aux_sym_79) ≤ a₁ * (2 * δ + 2 * (e + S.aux_sym_79)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨aux_sym_10730, ly, aux_sym_2073⟩ := hy
    have aux_sym_1531 : 0 ≤ A.D y := A.aux_sym_3481 aux_sym_10730
    have h_step_49983 : ρ ≤ S.aux_sym_4644 := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have h_step_18911 : 2 ^ j * (2 * ρ) ≤ S.aux_sym_4644 := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have aux_sym_8433 : 2 ^ j * ((2 * D + S.aux_sym_9945) + S.aux_sym_9945) ≤ S.aux_sym_9049 := by
      have e2 : (2 : ℝ) ^ j * ((2 * D + S.aux_sym_9945) + S.aux_sym_9945) = 2 ^ (j + 1) * (D + S.aux_sym_9945) := by ring
      rw [e2]; exact hD
    have h_step_48837 : D + S.aux_sym_9945 ≤ S.aux_sym_9049 := by nlinarith
    have low : S.AuxNs1402 y := ⟨aux_sym_10730, ly.mono h_step_49983, by linarith⟩
    obtain ⟨⟨g, hoff, h_step_33385⟩, -⟩ := h_step_49945 S I₀ I y δ e m hI low hsym
    have fg : A.AuxNs1526 (g • y) := aux_sym_10730.aux_sym_192 g
    have aux_sym_6360 : aux_sym_10033.AuxNs2652 (g • y) ρ := AuxNs1028.AuxNs2793.aux_lem_1490 ly g
    have Dg : A.D (g • y) = A.D y := A.aux_eq_lem_5493 g aux_sym_10730
    have h_step_8496 : S.AuxNs1402 (g • y) := ⟨fg, aux_sym_6360.mono h_step_49983, by rw [Dg]; exact low.2.2⟩
    obtain ⟨hDz, -⟩ := hT S y (g • y) low h_step_8496
    have hb := hΦ.box y (g • y) low h_step_8496
    have hi := hΦ.inv g y hoff low
    have aux_sym_7392 : aux_sym_10033.AuxNs2652 (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box aux_sym_6360
    have aux_sym_1382 : A.D (y ⊞₂ g • y) ≤ 2 * D + S.aux_sym_9945 := by linarith
    have aux_sym_7719 : 0 ≤ 2 * e + S.aux_sym_79 := by linarith
    have aux_sym_5513 : 0 ≤ √2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
    push_cast at hm ⊢
    have hm' : m + S.aux_sym_5341 + ((j : ℝ) + 1) * S.aux_sym_5341 < S.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + S.aux_sym_9945) (√2 * δ) (2 * e + S.aux_sym_79) (m + S.aux_sym_5341)
      ⟨aux_sym_10730.box fg, aux_sym_7392, aux_sym_1382⟩ h_step_18911 aux_sym_8433 h_step_33385 aux_sym_5513 aux_sym_7719 hm'
    rw [aux_eq_lem_15188] at IH
    set q := 2 * δ / √2 ^ (j + 1)
    set Y := aux_sym_10020.aux_sym_2804 y.aux_sym_2728
    have hY : 0 ≤ Y := aux_sym_10020.aux_sym_6881 _
    have hc : 0 ≤ a₀ + j * a' := add_nonneg ha₀ (mul_nonneg (Nat.cast_nonneg j) ha')
    have aux_sym_5336 : (a₀ + j * a') * aux_sym_10020.aux_sym_2804 (y ⊞₂ g • y).aux_sym_2728 ≤ (a₀ + j * a') * (2 * Y) :=
      mul_le_mul_of_nonneg_left (aux_le_lem_943 g y) hc
    have aux_sym_5555 : 0 ≤ a' * Y := mul_nonneg ha' hY
    nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs4887
