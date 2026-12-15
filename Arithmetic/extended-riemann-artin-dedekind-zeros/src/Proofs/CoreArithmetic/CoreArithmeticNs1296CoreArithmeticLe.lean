module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs1296

theorem core_arithmetic_le_lem_3838 {x : ℝ} (hx : 1 ≤ x) {k m : ℕ} (artin_galois_eq_lem_8704 : k ≤ m) : x ^ k * (x ^ m)⁻¹ ≤ 1 := by
  have hm : 0 < x ^ m := pow_pos (by linarith) m
  rw [← div_eq_mul_inv, div_le_one hm]
  exact pow_le_pow_right₀ hx artin_galois_eq_lem_8704

theorem polynomial_rings_eq_lem_56 {S D h_step_hyp_14860 G h x I a₀ μ sumDef_210 IdealIdealStruct c₁ c₂ c₃ c₄ : ℝ} (hh : 1 ≤ h) (hI : 1 ≤ I) (hQ : 0 ≤ h_step_hyp_14860)
    (hx : (99 + 18 * h_step_hyp_14860) ^ 2 ≤ x) (ha₀ : a₀ = h * x) (hμ : μ ≤ h)
    (prod_prop_lem : sumDef_210 + IdealIdealStruct ≤ D + I * h + h / x + h / x + 2 * μ) (hc : S - c₁ - c₃ ≤ sumDef_210)
    (hq : h_step_hyp_14860 * (G - c₂) - c₄ ≤ IdealIdealStruct) (h₁ : c₁ ≤ 6 * I * h) (h₂ : c₂ ≤ 6 * I * h)
    (h₃₄ : c₃ + c₄ ≤ 22 * I * h) :
    S ≤ D - h_step_hyp_14860 * G + I * a₀ / (3 * Real.sqrt x) := by
  have h_step_hyp_53004 : 0 < 99 + 18 * h_step_hyp_14860 := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hx1 : 1 ≤ x := le_trans (by nlinarith) hx
  have hs : 99 + 18 * h_step_hyp_14860 ≤ Real.sqrt x := by
    have := Real.sqrt_le_sqrt hx
    rwa [Real.sqrt_sq h_step_hyp_53004.le] at this
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have he : I * a₀ / (3 * Real.sqrt x) = I * h * Real.sqrt x / 3 := by
    rw [ha₀, div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-3 * I * h) * hsq
  have hhx : h / x ≤ h := div_le_self (by linarith) hx1
  have h_step_hyp_3804 : h ≤ I * h := by nlinarith
  have h_le_hyp_8776 : 0 ≤ I * h := by positivity
  have norm_le_lem_540 : h_step_hyp_14860 * c₂ ≤ h_step_hyp_14860 * (6 * I * h) := mul_le_mul_of_nonneg_left h₂ hQ
  have key : I * h * (33 + 6 * h_step_hyp_14860) ≤ I * h * Real.sqrt x / 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hs h_le_hyp_8776]
  rw [he]
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs1296
