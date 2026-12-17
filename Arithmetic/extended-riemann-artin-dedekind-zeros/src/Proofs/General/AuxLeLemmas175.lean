module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs515

theorem aux_le_lem_4588 {k σ' Y aux_sym_5393 aux_sym_7894 NF o ε T M Θ c Pl hw AuxNs4330 Dg I I' r e₀ : ℝ}
    (hk : 1 ≤ k) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (h_step_6475 : 0 ≤ o) (h_step_6791 : o ≤ 1) (h_step_9320 : o * T ^ 10 ≤ ε)
    (h_step_33655 : 0 ≤ Y) (h_step_48604 : Y ≤ aux_sym_5393) (h_step_39760 : aux_sym_5393 ≤ T) (h_step_54353 : 0 ≤ aux_sym_7894) (h_step_1663 : aux_sym_7894 ≤ T) {h_step_48203 : ℝ} (h_step_9157 : 0 ≤ h_step_48203) (h_step_30511 : h_step_48203 ≤ aux_sym_7894)
    (h_step_49023 : M = 0 ∨ (1 ≤ M ∧ 1 ≤ Θ)) (h_step_12316 : aux_sym_5393 ≤ 2 * M * Θ) (h_step_55647 : 0 ≤ Pl) (hPl : Pl ≤ M)
    (hc : 60 ≤ c) (hw0 : 0 ≤ hw)
    (h_step_42400 : 0 ≤ NF) (hNF : NF ≤ k * (σ' * aux_sym_7894 + σ' * o + 4)) (hr0 : 0 ≤ r) (hr : r ≤ o)
    (h_step_47883 : 0 ≤ e₀) (he₀ : e₀ ≤ 11 * o)
    (hI' : k * σ' * AuxNs4330 - Dg - 2 * Pl - (k * ((σ' * o + 4) + σ' * o) * aux_sym_5393 + o * (k * (σ' * (h_step_48203 + o)))) -
        r * Y - ((NF + Y) * e₀ + e₀ ^ 2 / 2) ≤ I')
    (hI : I' - k * (3 * (σ' * o) + 10) * Y ≤ I) :
    k * σ' * AuxNs4330 - Dg - (c * Θ ^ 2 * (M * (hw + k)) / 2 + k * σ' * ε) ≤ I := by
  have aux_sym_6142 : 0 ≤ k := by linarith
  have h_step_41279 : 0 ≤ σ' := by linarith
  have h_step_51713 : 0 ≤ aux_sym_5393 := h_step_33655.trans h_step_48604
  have h_step_16452 : 1 ≤ k * σ' := one_le_mul_of_one_le_of_one_le hk hσ
  have h_step_34892 : 2 * Pl + 14 * (k * aux_sym_5393) ≤ c * Θ ^ 2 * (M * (hw + k)) / 2 := by
    rcases h_step_49023 with hM | ⟨hM, hΘ⟩
    · subst hM
      have hP : Pl = 0 := le_antisymm hPl h_step_55647
      have hY : aux_sym_5393 = 0 := le_antisymm (by simpa using h_step_12316) h_step_51713
      subst hP hY
      simp
    · have aux_sym_7333 : 0 ≤ M := by linarith
      have h_step_23845 : 0 ≤ Θ := by linarith
      have h_step_8675 : Θ ≤ Θ ^ 2 := by nlinarith
      have h_step_45788 : M ≤ M * Θ ^ 2 := le_mul_of_one_le_right aux_sym_7333 (by nlinarith)
      have h1 : aux_sym_5393 ≤ 2 * (M * Θ ^ 2) := by
        have : M * Θ ≤ M * Θ ^    2 := mul_le_mul_of_nonneg_left h_step_8675 aux_sym_7333
        linarith
      have h2 : k * aux_sym_5393 ≤ k * (2 * (M * Θ ^ 2)) := mul_le_mul_of_nonneg_left h1 aux_sym_6142
      have h3 : M * Θ ^ 2 ≤ k     * (M * Θ ^ 2) := le_mul_of_one_le_left (by positivity) hk
      have h4 : 30 * (k * (M *    Θ ^ 2)) ≤ c * (k * (M * Θ ^ 2)) / 2 := by
        have : 0 ≤ k * (M * Θ     ^ 2) := by positivity
        have := mul_le_mul_of_nonneg_right hc this
        linarith
      have h5 : 0 ≤ c * Θ ^ 2     * (M * hw) / 2 := by
        have : 0 ≤ c := by linarith
        positivity
      have aux_sym_10106 : c * Θ ^ 2 * (M * (hw + k)) / 2 = c * (k * (M * Θ ^ 2)) / 2 + c * Θ ^ 2 * (M * hw) / 2 := by ring
      linarith
  have h_step_25852 : 0 ≤ k * σ' * o := by positivity
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h_step_53901 : 40 * T ≤ T ^ 10 := by
    have h_step_256 : (100 : ℝ) ≤ T ^ 9 := le_trans hT (le_self_pow₀ aux_sym_9572 (by norm_num))
    calc 40 * T ≤ T ^ 9 * T := by nlinarith
      _ = T ^ 10 := by ring
  have hs1 : 5 * (k * σ' * o) * aux_sym_5393 ≤ 5 * (k * σ' * o) * T := mul_le_mul_of_nonneg_left h_step_39760 (by positivity)
  have aux_sym_4074 : o * (k * (σ' * (h_step_48203 + o))) ≤ k * σ' * o * (T + 1) := by
    have : h_step_48203 + o ≤ T + 1 := by linarith
    have h := mul_le_mul_of_nonneg_left this h_step_25852
    have e : o * (k * (σ' * (h_step_48203 + o))) = k * σ' * o * (h_step_48203 + o) := by ring
    rw [e]; exact h
  have h_step_49251 : r * Y ≤ k * σ' * o * T := by
    have h1 : r * Y ≤ o * T := mul_le_mul hr (h_step_48604.trans h_step_39760) h_step_33655 h_step_6475
    have h2 : o * T ≤ k * σ' * o * T := by
      have h := mul_le_mul_of_nonneg_right h_step_16452 (by positivity : 0 ≤ o * T)
      have e : k * σ' * o * T = k * σ' * (o * T) := by ring
      rw [e]; linarith
    linarith
  have h_step_50259 : NF + Y ≤ k * σ' * (2 * T + 5) := by
    have h1 : k * (σ' * aux_sym_7894) ≤ k * σ' * T := by
      have h := mul_le_mul_of_nonneg_left h_step_1663 (by positivity : 0 ≤ k * σ')
      have e : k * (σ' * aux_sym_7894) = k * σ' * aux_sym_7894 := by ring
      rw [e]; exact h
    have h2 : k * (σ' * o) ≤ k * σ' := by
      have h := mul_le_mul_of_nonneg_left h_step_6791 (by positivity : 0 ≤ k * σ')
      have e : k * (σ' * o) = k * σ' * o := by ring
      rw [e]; simpa using h
    have h3 : k ≤ k * σ' := le_mul_of_one_le_right aux_sym_6142 hσ
    have h4 : Y ≤ k * σ' * T := by
      have : T ≤ k * σ' * T := le_mul_of_one_le_left (by linarith) h_step_16452
      linarith [h_step_48604.trans h_step_39760]
    have e1 : k * (σ' * aux_sym_7894 + σ' * o + 4) = k * (σ' * aux_sym_7894) + k * (σ' * o) + 4 * k := by ring
    have e2 : k * σ' * (2 * T + 5) = 2 * (k * σ' * T) + 5 * (k * σ') := by ring
    linarith
  have h_step_6837 : (NF + Y) * e₀ ≤ 11 * (k * σ' * o) * (2 * T + 5) := by
    have h1 : (NF + Y) * e₀ ≤ (k * σ' * (2 * T + 5)) * (11 * o) :=
      mul_le_mul h_step_50259 he₀ h_step_47883 (by positivity)
    linarith
  have h_step_39230 : e₀ ^ 2 / 2 ≤ 61 * (k * σ' * o) := by
    have h1 : e₀ ^ 2 ≤ (11 * o) ^ 2 := pow_le_pow_left₀ h_step_47883 he₀ 2
    have h2 : (11 * o) ^ 2 ≤ 121 * o := by nlinarith
    have h3 : o ≤ k * σ' * o := le_mul_of_one_le_left h_step_6475 h_step_16452
    linarith
  have h_step_41736 : 5 * (k * σ' * o) * aux_sym_5393 + o * (k * (σ' * (h_step_48203 + o))) + r * Y + (NF + Y) * e₀ + e₀ ^ 2 / 2 ≤
      k * σ' * ε := by
    have h0 : 30 * T + 117 ≤ T ^ 10 := le_trans (by linarith) h_step_53901
    have h1 : k * σ' * o * (30 * T + 117) ≤ k * σ' * o * T ^ 10 := mul_le_mul_of_nonneg_left h0 h_step_25852
    have h2 : k * σ' * o * T ^ 10 ≤ k * σ' * ε := by
      have : k * σ' * (o * T ^ 10) ≤ k * σ' * ε := mul_le_mul_of_nonneg_left h_step_9320 (by positivity)
      linarith [this]
    have h_step_54828 : 0 ≤ k * σ' * o * T := by positivity
    linarith
  have h_step_13760 : k * (3 * (σ' * o) + 10) * Y ≤ 3 * (k * σ' * o) * aux_sym_5393 + 10 * (k * aux_sym_5393) := by
    have : k * (3 * (σ' * o) + 10) * Y ≤ k * (3 * (σ' * o) + 10) * aux_sym_5393 :=
      mul_le_mul_of_nonneg_left h_step_48604 (by positivity)
    have e : k * (3 * (σ' * o) + 10) * aux_sym_5393 = 3 * (k * σ' * o) * aux_sym_5393 + 10 * (k * aux_sym_5393) := by ring
    linarith
  have aux_sym_4200 : k * ((σ' * o + 4) + σ' * o) * aux_sym_5393 = 2 * (k * σ' * o) * aux_sym_5393 + 4 * (k * aux_sym_5393) := by ring
  linarith

end aux_sym_10207.AuxNs124.AuxNs515
