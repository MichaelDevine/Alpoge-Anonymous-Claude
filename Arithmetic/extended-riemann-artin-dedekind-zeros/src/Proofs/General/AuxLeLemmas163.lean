module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs5719

theorem aux_le_lem_3979 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem aux_le_lem_9373 {k σ' Y aux_sym_5393 aux_sym_7894 h_step_48203 aux_sym_2679 NF o ε T M Θ c Pl lo hi ϖ q g AuxNs4330 Dg I I' r e₀ : ℝ}
    (hk : 3 ≤ k) (h_step_33949 : k ≤ T) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (h_step_6475 : 0 ≤ o) (h_step_6791 : o ≤ 1) (h_step_9320 : o * T ^ 10 ≤ ε)
    (h_step_33655 : 0 ≤ Y) (h_step_48604 : Y ≤ aux_sym_5393) (h_step_39760 : aux_sym_5393 ≤ T) (h_step_54353 : 0 ≤ aux_sym_7894) (h_step_1663 : aux_sym_7894 ≤ T) (h_step_9157 : 0 ≤ h_step_48203) (h_step_30511 : h_step_48203 ≤ aux_sym_7894)
    (h_step_27947 : 0 ≤ aux_sym_2679) (h_step_25263 : aux_sym_2679 ≤ T)
    (h_step_49023 : M = 0 ∨ (1 ≤ M ∧ 1 ≤ Θ)) (h_step_39114 : aux_sym_5393 ^ 2 ≤ 2 * M * Θ) (h_step_55647 : 0 ≤ Pl) (hPl : Pl ≤ M)
    (hc : 200 ≤ c) (h_step_47700 : 0 ≤ ϖ) (h_step_11548 : 1 ≤ lo) (h_step_26770 : lo ≤ hi) (h_step_50557 : 4 * lo ≤ k * σ')
    (hq : q = √M * Θ * ϖ) (hg0 : 0 ≤ g) (h_step_46016 : g ≤ o)
    (h_step_42400 : 0 ≤ NF) (hNF : NF ≤ k * (σ' * aux_sym_7894 + σ' * o + 4) + (lo * aux_sym_2679 + lo * g + 4)) (hr0 : 0 ≤ r) (hr : r ≤ o)
    (h_step_47883 : 0 ≤ e₀) (he₀ : e₀ ≤ 11 * o)
    (hI' : k * σ' * AuxNs4330 - Dg - 2 * Pl -
        ((((k + 1) * (σ' * o + 4 + lo * g) + k * σ' * o + lo * (q + o)) * aux_sym_5393) +
          o * (k * (σ' * (h_step_48203 + o)) + lo * (aux_sym_2679 + q + o))) -
        r * Y - ((NF + Y) * e₀ + e₀ ^ 2 / 2) ≤ I')
    (hI : I' - (k * (3 * (σ' * o) + 10) + (3 * (lo * g) + 10)) * Y ≤ I) :
    k * σ' * AuxNs4330 - Dg - (c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 + k * σ' * ε) ≤ I := by
  have aux_sym_6142 : 0 ≤ k := by linarith
  have h_step_41279 : 0 ≤ σ' := by linarith
  have h_step_51713 : 0 ≤ aux_sym_5393 := h_step_33655.trans h_step_48604
  have h_step_16452 : 1 ≤ k * σ' := one_le_mul_of_one_le_of_one_le (by linarith) hσ
  have h_step_54627 : 0 ≤ lo := by linarith
  have hK0 : 0 ≤ k * σ' := by linarith
  have hU : 0 ≤ k * σ' * o := mul_nonneg hK0 h_step_6475
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h_step_27748 : Y ≤ T := h_step_48604.trans h_step_39760
  have h_step_34892 : 2 * Pl + 14 * (k + 1) * aux_sym_5393 + lo * q * aux_sym_5393 + o * (lo * q) ≤
      c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 := by
    rcases h_step_49023 with hM | ⟨hM, hΘ⟩
    · subst hM
      have hP : Pl = 0 := le_antisymm hPl h_step_55647
      have hY : aux_sym_5393 = 0 :=
        le_antisymm (aux_le_lem_3979 h_step_51713 le_rfl (by linarith [h_step_39114])) h_step_51713
      have hq' : q = 0 := by simp [hq]
      rw [hP, hY, hq']
      simp
    · have aux_sym_7333 : 0 ≤ M := by linarith
      have h_step_23845 : 0 ≤ Θ := by linarith
      have hs0 : 0 ≤ √M := Real.sqrt_nonneg _
      have hss : √M ^ 2 = M :=    Real.sq_sqrt aux_sym_7333
      have h_step_28023 : 1 ≤ √M := Real.one_le_sqrt.mpr hM
      have hs1 : √M ≤ M := by
        calc √M ≤ √M * √M := le_mul_of_one_le_right hs0 h_step_28023
          _ = M := Real.mul_self_sqrt aux_sym_7333
      have h_step_8675 : Θ ≤ Θ ^ 2 := le_self_pow₀ hΘ (by norm_num)
      have aux_sym_2439 : 0 ≤ q := by rw [hq]; exact mul_nonneg (mul_nonneg hs0 h_step_23845) h_step_47700
      have h_step_51761 : 1 ≤ M * Θ := one_le_mul_of_one_le_of_one_le hM hΘ
      have h_step_15281 : aux_sym_5393 ≤ 2 * M * Θ := by
        rcases le_total aux_sym_5393 1 with h | h
        · linarith
        · have : aux_sym_5393 ≤ aux_sym_5393 ^ 2 := le_self_pow₀ h (by norm_num)
          linarith
      have h_step_50213 : q ≤ M * Θ ^  2 * ϖ := by
        have h1 : √M * Θ ≤ M *    Θ ^ 2 := mul_le_mul hs1 h_step_8675 h_step_23845 aux_sym_7333
        rw [hq]
        exact mul_le_mul_of_nonneg_right h1 h_step_47700
      have hV0 : 0 ≤ M * Θ ^ 2    * ϖ := by positivity
      have h_step_532 : q * aux_sym_5393 ≤ 2 * (M * Θ ^ 2 * ϖ) := by
        have hsq : (q * aux_sym_5393) ^ 2 ≤ (2 * (M * Θ ^ 2 * ϖ)) ^ 2 := by
          have e : (q * aux_sym_5393) ^ 2 = M * Θ ^ 2 * ϖ ^ 2 * aux_sym_5393 ^ 2 := by
            calc (q * aux_sym_5393) ^ 2 = √M ^ 2 * Θ ^ 2 * ϖ ^ 2 * aux_sym_5393 ^ 2 := by rw [hq]; ring
              _ = M * Θ ^ 2 *     ϖ ^ 2 * aux_sym_5393 ^ 2 := by rw [hss]
          rw [e]
          have h1 : M * Θ ^ 2     * ϖ ^ 2 * aux_sym_5393 ^ 2 ≤ M * Θ ^ 2 * ϖ ^ 2 * (2 * M * Θ) :=
            mul_le_mul_of_nonneg_left h_step_39114 (by positivity)
          have h_step_42604 : Θ ≤ 2 * Θ ^ 2 := by linarith
          have h2 := mul_le_mul_of_nonneg_left h_step_42604 (by positivity : 0 ≤ 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2))
          have e2 : M * Θ ^ 2     * ϖ ^ 2 * (2 * M * Θ) = 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2) * Θ := by ring
          have aux_sym_7858 : (2 * (M * Θ ^ 2 * ϖ)) ^ 2 = 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2) * (2 * Θ ^ 2) := by ring
          rw [aux_sym_7858]
          linarith
        exact aux_le_lem_3979             (mul_nonneg aux_sym_2439 h_step_51713) (by linarith) hsq
      have h_step_45477 : lo * q ≤ hi  * (M * Θ ^ 2 * ϖ) := mul_le_mul h_step_26770 h_step_50213 aux_sym_2439 (by linarith)
      have h_step_17409 : lo * (q *    aux_sym_5393) ≤ hi * (2 * (M * Θ ^ 2 * ϖ)) :=
        mul_le_mul h_step_26770 h_step_532 (mul_nonneg aux_sym_2439 h_step_51713) (by linarith)
      have h_step_1349 : o * (lo * q) ≤ lo * q := mul_le_of_le_one_left (mul_nonneg h_step_54627 aux_sym_2439) h_step_6791
      have h_step_34904 : (k + 1) * aux_sym_5393 ≤ (2 * k) * (2 * M * Θ) := mul_le_mul (by linarith) h_step_15281 h_step_51713 (by linarith)
      have h_step_48200 : M * Θ ≤ M *  Θ ^ 2 := mul_le_mul_of_nonneg_left h_step_8675 aux_sym_7333
      have h_step_32070 : k * (M * Θ)  ≤ k * (M * Θ ^ 2) := mul_le_mul_of_nonneg_left h_step_48200 aux_sym_6142
      have h_step_30850 : 0 ≤ k * (M * Θ ^ 2) := by positivity
      have h_step_12658 : M ≤ k * (M * Θ ^ 2) := by
        have h1 : M ≤ M * Θ ^     2 := le_mul_of_one_le_right aux_sym_7333 (by linarith)
        have h2 : M * Θ ^ 2 ≤     k * (M * Θ ^ 2) := le_mul_of_one_le_left (by positivity) (by linarith)
        linarith
      have h_step_37944 := mul_le_mul_of_nonneg_right hc h_step_30850
      have h_step_24147 : 0 ≤ hi * (M  * Θ ^ 2 * ϖ) := mul_nonneg (by linarith) hV0
      have h_step_5169 := mul_le_mul_of_nonneg_right hc h_step_24147
      have aux_sym_10106 : c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 =
          c * (k * (M * Θ ^ 2))   / 2 + c * (hi * (M * Θ ^ 2 * ϖ)) / 2 := by ring
      have h_step_33036 : lo * q * aux_sym_5393 = lo * (q * aux_sym_5393) := by ring
      rw [aux_sym_10106, h_step_33036]
      linarith
  have h_step_29553 : lo ≤ k * σ' / 4 := by linarith
  have h_step_21682 : lo * o ≤ k * σ' * o / 4 := by
    have := mul_le_mul_of_nonneg_right h_step_29553 h_step_6475
    linarith
  have hlg : lo * g ≤ k * σ' * o / 4 := le_trans (mul_le_mul_of_nonneg_left h_step_46016 h_step_54627) h_step_21682
  have h_step_18960 : 0 ≤ lo * g := mul_nonneg h_step_54627 hg0
  have aux_sym_6640 : k + 1 ≤ 2 * k := by linarith
  have h_step_22573 : k + 1 ≤ 2 * T := by linarith
  have hA1 : (k + 1) * (σ' * o) ≤ 2 * (k * σ' * o) := by
    have := mul_le_mul_of_nonneg_right aux_sym_6640 (mul_nonneg h_step_41279 h_step_6475)
    linarith
  have hA2 : (k + 1) * (lo * g) ≤ (2 * T) * (k * σ' * o / 4) := mul_le_mul h_step_22573 hlg h_step_18960 (by linarith)
  have hS1 : (k + 1) * (σ' * o + lo * g) * aux_sym_5393 ≤ (2 * (k * σ' * o) + (2 * T) * (k * σ' * o / 4)) * T := by
    have h : (k + 1) * (σ' * o + lo * g) ≤ 2 * (k * σ' * o) + (2 * T) * (k * σ' * o / 4) := by
      have e : (k + 1) * (σ' * o + lo * g) = (k + 1) * (σ' * o) + (k + 1) * (lo * g) := by ring
      linarith
    exact mul_le_mul h h_step_39760 h_step_51713 (by positivity)
  have hS2 : k * σ' * o * aux_sym_5393 ≤ k * σ' * o * T := mul_le_mul_of_nonneg_left h_step_39760 hU
  have aux_sym_6639 : lo * o * aux_sym_5393 ≤ k * σ' * o / 4 * T := mul_le_mul h_step_21682 h_step_39760 h_step_51713 (by positivity)
  have h_step_47685 : k * σ' * o * (h_step_48203 + o) ≤ k * σ' * o * (T + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hU
  have h_step_50145 : lo * o * (aux_sym_2679 + o) ≤ k * σ' * o / 4 * (T + 1) :=
    mul_le_mul h_step_21682 (by linarith) (by linarith) (by positivity)
  have h_step_54317 : o ≤ k * σ' * o := le_mul_of_one_le_left h_step_6475 h_step_16452
  have aux_sym_4548 : r * Y ≤ k * σ' * o * T := by
    have h1 : r * Y ≤ o * T := mul_le_mul hr h_step_27748 h_step_33655 h_step_6475
    have h2 : o * T ≤ k * σ' * o * T := mul_le_mul_of_nonneg_right h_step_54317 (by linarith)
    linarith
  have h_step_33045 : NF + Y ≤ k * σ' * (3 * T + 10) := by
    have h1 : k * σ' * aux_sym_7894 ≤ k * σ' * T := mul_le_mul_of_nonneg_left h_step_1663 hK0
    have h2 : k * σ' * o ≤ k * σ' := mul_le_of_le_one_right hK0 h_step_6791
    have h3 : k ≤ k * σ' := le_mul_of_one_le_right aux_sym_6142 hσ
    have h4 : lo * aux_sym_2679 ≤ k * σ' / 4 * T := mul_le_mul h_step_29553 h_step_25263 h_step_27947 (by positivity)
    have h5 : T ≤ k * σ' * T := le_mul_of_one_le_left (by linarith) h_step_16452
    have e1 : k * (σ' * aux_sym_7894 + σ' * o + 4) = k * σ' * aux_sym_7894 + k * σ' * o + 4 * k := by ring
    linarith
  have h_step_12023 : (NF + Y) * e₀ ≤ k * σ' * (3 * T + 10) * (11 * o) :=
    mul_le_mul h_step_33045 he₀ h_step_47883 (by positivity)
  have h_step_6398 : e₀ ^ 2 / 2 ≤ 61 * (k * σ' * o) := by
    have h1 : e₀ ^ 2 ≤ (11 * o) ^ 2 := pow_le_pow_left₀ h_step_47883 he₀ 2
    have h2 : (11 * o) ^ 2 ≤ 121 * o := by
      have h3 : o * o ≤ o := mul_le_of_le_one_left h_step_6475 h_step_6791
      have e : (11 * o) ^ 2 = 121 * (o * o) := by ring
      linarith
    linarith
  have h_step_3646 : k * σ' * o * Y ≤ k * σ' * o * T := mul_le_mul_of_nonneg_left h_step_27748 hU
  have h_step_28615 : lo * g * Y ≤ k * σ' * o / 4 * T := mul_le_mul hlg h_step_27748 h_step_33655 (by positivity)
  have h_step_41082 : (k + 1) * Y ≤ (k + 1) * aux_sym_5393 := mul_le_mul_of_nonneg_left h_step_48604 (by linarith)
  have h_step_34685 : 43 * T + 173 ≤ T ^ 2 := by
    have h1 : 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT (by linarith)
    have e : T ^ 2 = T * T := by ring
    linarith
  have h_step_44833 : (2 : ℝ) ≤ T ^ 8 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ aux_sym_9572 (by norm_num)))
  have h_step_53901 : 2 * T ^ 2 ≤ T ^ 10 := by
    calc 2 * T ^ 2 ≤ T ^ 8 * T ^ 2 := mul_le_mul_of_nonneg_right h_step_44833 (sq_nonneg T)
      _ = T ^ 10 := by ring
  have aux_sym_8118 := mul_le_mul_of_nonneg_left h_step_34685 hU
  have aux_sym_3777 := mul_le_mul_of_nonneg_left h_step_53901 hU
  have h_step_832 : k * σ' * (o * T ^ 10) ≤ k * σ' * ε := mul_le_mul_of_nonneg_left h_step_9320 hK0
  have hUT : 0 ≤ k * σ' * o * T := by positivity
  linarith [hI', hI, h_step_34892, hS1, hS2, aux_sym_6639, h_step_47685, h_step_50145, aux_sym_4548, h_step_12023, h_step_6398, h_step_3646, h_step_28615, h_step_41082, aux_sym_8118, aux_sym_3777, h_step_832]

end aux_sym_10207.AuxNs124.AuxNs5719
