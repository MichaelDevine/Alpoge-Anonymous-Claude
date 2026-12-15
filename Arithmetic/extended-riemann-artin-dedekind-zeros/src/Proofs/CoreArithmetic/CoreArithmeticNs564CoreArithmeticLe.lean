module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs564

theorem core_arithmetic_le_lem_3998 {k σ' artinGaloisDef_1172 MatrixLinearNs766 o g lo T NF : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ') (hT : 0 ≤ T) (h_le_hyp_11880 : artinGaloisDef_1172 ≤ T) (h_le_hyp_7816 : 0 ≤ MatrixLinearNs766)
    (h_step_hyp_61424 : MatrixLinearNs766 ≤ T) (ho : o ≤ 1) (hg0 : 0 ≤ g) (hg : g ≤ 1) (h_le_hyp_15048 : 0 ≤ lo) (hlo : lo ≤ k * σ' / 4)
    (hNF : NF ≤ k * (σ' * artinGaloisDef_1172 + σ' * o + 4) + (lo * MatrixLinearNs766 + lo * g + 4)) :
    NF ≤ (2 * k + 2) * (σ' * T + σ' + 4) := by
  have e1 : σ' * artinGaloisDef_1172 + σ' * o + 4 ≤ σ' * T + σ' + 4 := by nlinarith
  have h_step_hyp_50370 : k * (σ' * artinGaloisDef_1172 + σ' * o + 4) ≤ k * (σ' * T + σ' + 4) := mul_le_mul_of_nonneg_left e1 hk
  have e2 : lo * MatrixLinearNs766 ≤ k * σ' / 4 * T := mul_le_mul hlo h_step_hyp_61424 h_le_hyp_7816 (by positivity)
  have matrix_linear_eq_lem_9940 : lo * g ≤ lo := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg hk hσ) hT, mul_nonneg hσ hT, mul_nonneg hk hσ]

theorem core_arithmetic_le_lem_1276 {k σ' lo G a b : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ') (hG : 0 ≤ G) (hlo : lo ≤ k * σ' / 4)
    (ha : a ≤ k * (σ' * G)) (hb : b ≤ lo * G) : a + b ≤ (2 * k + 2) * (σ' * G) := by
  have h3 : lo * G ≤ k * σ' / 4 * G := mul_le_mul_of_nonneg_right hlo hG
  nlinarith [mul_nonneg (mul_nonneg hk hσ) hG, mul_nonneg hσ hG]

theorem convex_measure_prop_of_matrix_sum_lem {o k T l Λ : ℝ} (hk : 0 ≤ k) (h_mem_hyp_2636 : k + 1 ≤ T) (h_ne_zero_hyp_608 : 0 ≤ l) (hl : l ≤ 1 + T) (hΛ : 0 < Λ) :
    o + (k + 2) ^ 2 * l / Λ ≤ o + (T + 1) ^ 2 * (1 + T) / Λ := by
  have h1 : (k + 2) ^ 2 ≤ (T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (k + 2) ^ 2 * l ≤ (T + 1) ^ 2 * (1 + T) := mul_le_mul h1 hl h_ne_zero_hyp_608 (by positivity)
  have h3 := div_le_div_of_nonneg_right h2 hΛ.le
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs564
