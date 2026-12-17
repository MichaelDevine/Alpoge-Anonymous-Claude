module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs1074

theorem aux_le_lem_6111 {k σ' aux_sym_7894 aux_sym_2679 o g lo T NF : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ') (hT : 0 ≤ T) (h_step_42629 : aux_sym_7894 ≤ T) (h_step_27947 : 0 ≤ aux_sym_2679)
    (h_step_54353 : aux_sym_2679 ≤ T) (ho : o ≤ 1) (hg0 : 0 ≤ g) (hg : g ≤ 1) (h_step_54627 : 0 ≤ lo) (hlo : lo ≤ k * σ' / 4)
    (hNF : NF ≤ k * (σ' * aux_sym_7894 + σ' * o + 4) + (lo * aux_sym_2679 + lo * g + 4)) :
    NF ≤ (2 * k + 2) * (σ' * T + σ' + 4) := by
  have e1 : σ' * aux_sym_7894 + σ' * o + 4 ≤ σ' * T + σ' + 4 := by nlinarith
  have h_step_44587 : k * (σ' * aux_sym_7894 + σ' * o + 4) ≤ k * (σ' * T + σ' + 4) := mul_le_mul_of_nonneg_left e1 hk
  have e2 : lo * aux_sym_2679 ≤ k * σ' / 4 * T := mul_le_mul hlo h_step_54353 h_step_27947 (by positivity)
  have aux_sym_7858 : lo * g ≤ lo := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg hk hσ) hT, mul_nonneg hσ hT, mul_nonneg hk hσ]

theorem aux_le_lem_1854 {k σ' lo G a b : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ') (hG : 0 ≤ G) (hlo : lo ≤ k * σ' / 4)
    (ha : a ≤ k * (σ' * G)) (hb : b ≤ lo * G) : a + b ≤ (2 * k + 2) * (σ' * G) := by
  have h3 : lo * G ≤ k * σ' / 4 * G := mul_le_mul_of_nonneg_right hlo hG
  nlinarith [mul_nonneg (mul_nonneg hk hσ) hG, mul_nonneg hσ hG]

theorem aux_le_lem_8075 {o k T l Λ : ℝ} (hk : 0 ≤ k) (h_step_33949 : k + 1 ≤ T) (h_step_17229 : 0 ≤ l) (hl : l ≤ 1 + T) (hΛ : 0 < Λ) :
    o + (k + 2) ^ 2 * l / Λ ≤ o + (T + 1) ^ 2 * (1 + T) / Λ := by
  have h1 : (k + 2) ^ 2 ≤ (T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (k + 2) ^ 2 * l ≤ (T + 1) ^ 2 * (1 + T) := mul_le_mul h1 hl h_step_17229 (by positivity)
  have h3 := div_le_div_of_nonneg_right h2 hΛ.le
  linarith

end aux_sym_10207.AuxNs124.AuxNs1074
