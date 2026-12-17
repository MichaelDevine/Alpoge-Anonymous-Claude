import Proofs.NumberField.NumberFieldMvpolyMatrix2
import Proofs.NumberField.NumberFieldMvpolyFinsetLe6

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open NumberField Module aux_sym_5167.V
open aux_sym_5167.V.aux_sym_7037 (aux_sym_8606 Lift)
open aux_sym_5167.V.aux_sym_309 (AuxNs1135)
open aux_sym_5167.V.aux_sym_7037.AuxNs207.AuxNs3465 (auxDef_11557 card_le_lem_183)
open aux_sym_5167.AuxNs105.AuxNs2938.AuxNs207.AuxNs1046 (aux_le_lem_2481 aux_le_lem_10490 aux_le_lem_4537 aux_le_lem_123 aux_le_lem_5211 aux_le_lem_4196)
open aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439.AuxNs4282 (number_field_ring_hom_ne_zero_of_mvpoly_lem)
open Fintype (card)

set_option maxHeartbeats 800000 in
theorem aux_lem_2287 : auxDef_7936 := by
  intro aux_sym_8186 cancel G G' hL wide algebra short bound γ α β σ _ _ _ _ den num e u n k a a' κ E g r hn hsize hden hnum
    hgr
  classical
  have hG : aux_sym_8606 G := hL.1
  have hg : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · subst h
      norm_num at hgr
    · exact h
  have h_step_52882 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := by linarith
  set μ := auxDef_11557 σ κ with hμ
  obtain ⟨c₀, h_step_31822, hc₀⟩ := algebra g n k a a' κ E hn
  set m := card μ with hm
  set cs := G m with hcs
  set W := κ * k + cs + 2 with hW
  set Γ := 2 * g * (c₀ * k + a' * (W + 1) + 1) with hΓ
  set h := g * g + g + 4 with hh
  set k' := G (g + n + k + a + a' + κ + E + Γ) + (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k +
    G g * (k + 1) + m * (W + cs) + m.factorial + h) with hk'
  have h_step_45077 : 0 < k' := by
    have := hG.aux_le_lem_2123 (g + n + k + a + a' + κ + E + Γ)
    omega
  obtain ⟨ρ', h_step_37195, h_step_39170⟩ := wide (auxDef_117 α β μ) (β ⊕ Unit ⊕ μ × μ) n 3 k' hn h_step_45077
  set N := card (auxDef_117 α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 + k' with hN
  have aux_sym_6360 : g ≤ G^[0] g := le_rfl
  have ln : n ≤ G^[0] g := by show n ≤ g; omega
  have aux_sym_3262 : k ≤ G^[0] g := by show k ≤ g; omega
  have la : a ≤ G^[0] g := by show a ≤ g; omega
  have la' : a' ≤ G^[0] g := by show a' ≤ g; omega
  have h_step_4448 : κ ≤ G^[0] g := by show κ ≤ g; omega
  have lE : E ≤ G^[0] g := by show E ≤ g; omega
  have lα : card α ≤ G^[0] g := by show card α ≤ g; omega
  have h_step_54977 : card β ≤ G^[0] g := by show card β ≤ g; omega
  have h_step_45741 : card σ ≤ G^[0] g := by show card σ ≤ g; omega
  have l1 : 1 ≤ G^[0] g := hg
  have aux_sym_1247 : 2 ≤ G^[2] g := aux_le_lem_4196 hG 2
  have aux_sym_2187 : 3 ≤ G^[3] g := aux_le_lem_4196 hG 3
  have aux_sym_3490 : 4 ≤ G^[4] g := aux_le_lem_4196 hG 4
  have lm : m ≤ G^[2] g := (card_le_lem_183 σ κ).trans (aux_le_lem_4537 hG (aux_le_lem_2481 (l := 1) hG h_step_4448 l1) h_step_45741)
  have lcs : cs ≤ G^[3] g := aux_le_lem_123 hG lm
  have h_step_36556 : g + n + k + a + a' + κ + E ≤ G^[6] g :=
    aux_le_lem_2481 hG (aux_le_lem_2481 (l := 5) hG (aux_le_lem_2481 (l := 4) hG (aux_le_lem_2481 (l := 3) hG (aux_le_lem_2481 (l := 2) hG
      (aux_le_lem_2481 (l := 1) hG aux_sym_6360 ln) aux_sym_3262) la) la') h_step_4448) lE
  have h_step_34285 : c₀ ≤ G^[7] g := h_step_31822.trans (aux_le_lem_123 hG h_step_36556)
  have h_step_29592 : c₀ * k ≤ G^[8] g := aux_le_lem_10490 hG h_step_34285 aux_sym_3262
  have aux_sym_3329 : W ≤ G^[5] g := aux_le_lem_2481 hG (aux_le_lem_2481 (l := 4) hG (aux_le_lem_10490 (l := 1) hG h_step_4448 aux_sym_3262) lcs) aux_sym_1247
  have h_step_33755 : Γ ≤ G^[11] g :=
    aux_le_lem_10490 hG (aux_le_lem_10490 (l := 3) hG aux_sym_1247 aux_sym_6360) (aux_le_lem_2481 (l := 10) hG (aux_le_lem_2481 (l := 9) hG h_step_29592
      (aux_le_lem_10490 (l := 7) hG la' (aux_le_lem_2481 (l := 6) hG aux_sym_3329 l1))) l1)
  have h_step_8940 : G g ≤ G^[1] g := aux_le_lem_123 hG aux_sym_6360
  have aux_sym_5659 : k + 1 ≤ G^[1] g := aux_le_lem_2481 hG aux_sym_3262 l1
  have h_step_8658 : G g * (k + 1) ≤ G^[2] g := aux_le_lem_10490 hG h_step_8940 aux_sym_5659
  have aux_sym_2211 : h ≤ G^[5] g := aux_le_lem_2481 hG (aux_le_lem_2481 (l := 2) hG (aux_le_lem_10490 (l := 1) hG aux_sym_6360 aux_sym_6360) aux_sym_6360) aux_sym_3490
  have h_step_22928 : W + cs ≤ G^[6] g := aux_le_lem_2481 hG aux_sym_3329 lcs
  have h_step_55577 : c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k + G g * (k + 1) + m * (W + cs) + m.factorial + h ≤
      G^[17] g :=
    aux_le_lem_2481 hG (aux_le_lem_2481 (l := 16) hG (aux_le_lem_2481 (l := 15) hG (aux_le_lem_2481 (l := 14) hG (aux_le_lem_2481 (l := 13) hG
      (aux_le_lem_2481 (l := 12) hG (aux_le_lem_2481 (l := 11) hG (aux_le_lem_2481 (l := 10) hG (aux_le_lem_2481 (l := 9) hG h_step_29592 aux_sym_3490)
        (aux_le_lem_10490 (l := 3) hG lE h_step_8658)) (aux_le_lem_10490 (l := 6) hG aux_sym_1247 aux_sym_3329)) lcs) aux_sym_3262) h_step_8658)
      (aux_le_lem_10490 (l := 7) hG lm h_step_22928)) (aux_le_lem_5211 (l := 3) hG lm)) aux_sym_2211
  have h_step_24051 : k' ≤ G^[18] g :=
    aux_le_lem_2481 hG (aux_le_lem_123 (l := 13) hG (aux_le_lem_2481 (l := 12) hG h_step_36556 h_step_33755)) h_step_55577
  have h_step_44439 : card (auxDef_117 α β μ) = card α + card β + (3 + (m + m * (m * 2))) := by
    simp only [auxDef_117, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hm]
  have h_step_15435 : card (β ⊕ Unit ⊕ μ × μ) = card β + (1 + m * m) := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, hm]
  have h_step_2445 : card (auxDef_117 α β μ) ≤ G^[7] g := by
    rw [h_step_44439]
    exact aux_le_lem_2481 hG (aux_le_lem_2481 (l := 1) hG lα h_step_54977) (aux_le_lem_2481 (l := 6) hG aux_sym_2187 (aux_le_lem_2481 (l := 5) hG lm
      (aux_le_lem_10490 (l := 4) hG lm (aux_le_lem_10490 (l := 3) hG lm aux_sym_1247))))
  have h_step_53487 : card (β ⊕ Unit ⊕ μ × μ) ≤ G^[5] g := by
    rw [h_step_15435]
    exact aux_le_lem_2481 hG h_step_54977 (aux_le_lem_2481 (l := 4) hG l1 (aux_le_lem_10490 (l := 3) hG lm lm))
  have aux_sym_9989 : N ≤ G^[19] g :=
    aux_le_lem_2481 hG (aux_le_lem_2481 (l := 10) hG (aux_le_lem_2481 (l := 9) hG (aux_le_lem_2481 (l := 8) hG h_step_2445 h_step_53487) ln) aux_sym_2187) h_step_24051
  have h_step_22438 : G N ≤ G^[20] g := aux_le_lem_123 hG aux_sym_9989
  have h_step_51853 : G h ≤ G^[6] g := aux_le_lem_123 hG aux_sym_2211
  have aux_sym_9303 : 2 * g * (cs + 1) ≤ G' g := hL.le (aux_le_lem_10490 (l := 5) hG (aux_le_lem_10490 (l := 3) hG aux_sym_1247 aux_sym_6360) (aux_le_lem_2481 (l := 4) hG lcs l1))
    (by norm_num)
  have hL2 : G h * G N ≤ G' g := hL.le (aux_le_lem_10490 (l := 21) hG h_step_51853 h_step_22438) (by norm_num)
  have h_step_13256 : 1 ≤ G h := (hG.aux_le_lem_2123 h).trans' (by omega)
  have h_step_45258 : (0 : ℝ) ≤ G N := Nat.cast_nonneg _
  have h_step_53667 : 0 < ρ' := by
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos h_step_45258 (not_lt.1 hle)
    linarith
  have h_step_18677 : (1 : ℝ) ≤ G h := by exact_mod_cast h_step_13256
  have h_step_35786 : (0 : ℝ) < 2 * g * (cs + 1) := by positivity
  set ρ : ℝ := min (min 1 (1 / (2 * g * (cs + 1)))) (ρ' / G h) with hρ
  have h_step_22640 : 0 < ρ := lt_min (lt_min one_pos (by positivity)) (div_pos h_step_53667 (by linarith))
  have h_step_36804 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h_step_17822 : ρ * (2 * g * (cs + 1)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _) : ρ ≤ 1 / (2 * g * (cs + 1)))
      h_step_35786.le
    rwa [one_div_mul_cancel h_step_35786.ne'] at this
  have h_step_9996 : ρ * G h ≤ ρ' := by
    have := mul_le_mul_of_nonneg_right (min_le_right _ _ : ρ ≤ ρ' / G h) (by linarith : (0 : ℝ) ≤ G h)
    rwa [div_mul_cancel₀ _ (by linarith)] at this
  have h_step_2917 : ρ ≤ ρ' := by nlinarith
  have h_step_41258 : (1 : ℝ) ≤ G' g := by
    have : (2 * g * (cs + 1) : ℕ) ≤ G' g := aux_sym_9303
    have h2 : (1 : ℝ) ≤ ((2 * g * (cs + 1) : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (Nat.mul_pos two_pos hg) (Nat.succ_pos cs))
    exact h2.trans (by exact_mod_cast this)
  have aux_sym_9862 : G N ≤ G' g := (Nat.le_mul_of_pos_left _ (by omega)).trans hL2
  refine ⟨ρ, ?_, ?_⟩
  ·
    have h_step_20820 : (0 : ℝ) ≤ G' g := by linarith
    rw [hρ, mul_min_of_nonneg _ _ h_step_20820, mul_min_of_nonneg _ _ h_step_20820]
    refine le_min (le_min (by linarith) ?_) ?_
    · rw [mul_one_div, le_div_iff₀ h_step_35786, one_mul]
      exact_mod_cast aux_sym_9303
    · rw [← mul_div_assoc, le_div_iff₀ (by linarith), one_mul]
      have h1 : ((G h * G N : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hL2
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_left h_step_37195 (by linarith : (0 : ℝ) ≤ G h)
      nlinarith
  intro F _ _ J γ' c z τ M hP hγ' h_step_34892 h_step_12634
  have h_step_35628 : 0 ≤ J := by
    have h1 := ((aux_sym_8186 F).2 (G' g)).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h1.trans hP.aux_sym_7170)) h_step_22640.le).le
  have hr₀ : (1 / g : ℝ) * g = 1 := one_div_mul_cancel hg0.ne'
  have hr₀r : (1 / g : ℝ) ≤ r := by rw [div_le_iff₀ hg0]; linarith [mul_comm (g : ℝ) r]
  obtain ⟨H, hH, hhom, aux_sym_8282, aux_sym_398⟩ := number_field_ring_hom_ne_zero_of_mvpoly_lem aux_sym_8186 cancel hG bound short den num e u n k a a' κ E g c₀ W Γ
    k' (G' g) (1 / g) ρ ρ' hn hg hden hnum (by omega) (by omega) hc₀ rfl rfl le_rfl h_step_39170 (by exact_mod_cast h_step_41258)
    aux_sym_9862 h_step_22640 h_step_36804 h_step_17822 h_step_9996 h_step_2917 hr₀ F J γ' c z τ M hP hγ' h_step_34892 h_step_12634
  exact ⟨H, hH, hhom, fun i => (aux_sym_8282 i).trans (mul_le_mul_of_nonneg_right hr₀r h_step_35628), aux_sym_398⟩

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
