module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

theorem core_arithmetic_le_lem_6094 {val_fld_3224 β IsFinrankExistsPred28 nN wittSubspaceDef_592 : ℝ} (hT : 100 ≤ val_fld_3224) (hβ : 1 ≤ β) (h_step_hyp_52242 : β ≤ IsFinrankExistsPred28) (val_fld_4070 : 0 ≤ nN)
    (hN : nN ≤ val_fld_3224 ^ 6) (h_le_hyp_6554 : 0 ≤ wittSubspaceDef_592) (hU : wittSubspaceDef_592 ≤ val_fld_3224 ^ 6) :
    val_fld_3224 ^ (-40 : ℤ) * (nN + wittSubspaceDef_592) / 2 + 12 * (β * val_fld_3224 ^ (-140 : ℤ)) / ((val_fld_3224 ^ (-40 : ℤ)) ^ 2 * IsFinrankExistsPred28) +
      2 * val_fld_3224 ^ (-200 : ℤ) / val_fld_3224 ^ (-40 : ℤ) ≤ val_fld_3224 ^ (-31 : ℤ) := by
  have val_fld_2864 : 0 < val_fld_3224 := by linarith
  have val_fld_5822 : 1 ≤ val_fld_3224 := by linarith
  have coeff_ne_zero_of_val_lem : val_fld_3224 ≠ 0 := val_fld_2864.ne'
  have h_lt_hyp_1870 : 0 < IsFinrankExistsPred28 := by linarith
  have hp : ∀ k : ℤ, 0 < val_fld_3224 ^ k := fun k => zpow_pos val_fld_2864 k
  have h1 : val_fld_3224 ^ (-40 : ℤ) * (nN + wittSubspaceDef_592) / 2 ≤ val_fld_3224 ^ (-34 : ℤ) := by
    have core_arithmetic_eq_lem_23628 : val_fld_3224 ^ (-40 : ℤ) * val_fld_3224 ^ (6 : ℕ) = val_fld_3224 ^ (-34 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ coeff_ne_zero_of_val_lem]; norm_num
    have a := mul_le_mul_of_nonneg_left hN (hp (-40)).le
    have b := mul_le_mul_of_nonneg_left hU (hp (-40)).le
    linarith
  have h2 : 12 * (β * val_fld_3224 ^ (-140 : ℤ)) / ((val_fld_3224 ^ (-40 : ℤ)) ^ 2 * IsFinrankExistsPred28) ≤ 12 * val_fld_3224 ^ (-60 : ℤ) := by
    have hsq : (val_fld_3224 ^ (-40 : ℤ)) ^ 2 * val_fld_3224 ^ (-60 : ℤ) = val_fld_3224 ^ (-140 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ coeff_ne_zero_of_val_lem]; norm_num
    have hq : 0 < (val_fld_3224 ^ (-40 : ℤ)) ^ 2 * val_fld_3224 ^ (-60 : ℤ) := by
      have := hp (-40); have := hp (-60); positivity
    have hd : 0 < (val_fld_3224 ^ (-40 : ℤ)) ^ 2 * IsFinrankExistsPred28 := by
      have := hp (-40); positivity
    rw [div_le_iff₀ hd, ← hsq]
    have c := mul_le_mul_of_nonneg_left h_step_hyp_52242 hq.le
    nlinarith
  have h3 : 2 * val_fld_3224 ^ (-200 : ℤ) / val_fld_3224 ^ (-40 : ℤ) = 2 * val_fld_3224 ^ (-160 : ℤ) := by
    rw [div_eq_iff (hp _).ne', mul_assoc, ← zpow_add₀ coeff_ne_zero_of_val_lem]; norm_num
  have h_le_hyp_4054 : val_fld_3224 ^ (-60 : ℤ) ≤ val_fld_3224 ^ (-34 : ℤ) := zpow_le_zpow_right₀ val_fld_5822 (by norm_num)
  have h_step_hyp_58068 : val_fld_3224 ^ (-160 : ℤ) ≤ val_fld_3224 ^ (-34 : ℤ) := zpow_le_zpow_right₀ val_fld_5822 (by norm_num)
  have h31 : val_fld_3224 ^ (3 : ℕ) * val_fld_3224 ^ (-34 : ℤ) = val_fld_3224 ^ (-31 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ coeff_ne_zero_of_val_lem]; norm_num
  have hc : (100 : ℝ) ^ 3 ≤ val_fld_3224 ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
  have h_norm_lt_hyp_10 : (15 : ℝ) ≤ val_fld_3224 ^ 3 := by linarith
  have d := mul_le_mul_of_nonneg_right h_norm_lt_hyp_10 (hp (-34)).le
  linarith

theorem exp_le_lem_28 {val_fld_3224 η β : ℝ} (hT : 0 < val_fld_3224) (hη : val_fld_3224⁻¹ ≤ η) (h_le_hyp_6070 : η ≤ 1) (hβ : 0 ≤ β) :
    β / (2 * val_fld_3224) ≤ (1 - Real.exp (-η)) * β := by
  have h_lt_hyp_1032 : 0 < η := lt_of_lt_of_le (inv_pos.mpr hT) hη
  have hE : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have hinv : (Real.exp η)⁻¹ ≤ (1 + η)⁻¹ := inv_anti₀ (by linarith) hE
  have hk : (1 + η)⁻¹ ≤ 1 - η / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  have hc : val_fld_3224⁻¹ / 2 ≤ 1 - Real.exp (-η) := by
    rw [Real.exp_neg]; linarith
  have he : β / (2 * val_fld_3224) = (val_fld_3224⁻¹ / 2) * β := by
    rw [div_eq_mul_inv, mul_inv]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hc hβ

theorem core_arithmetic_le_lem_4482 {val_fld_3224 : ℝ} (hT : 2 ≤ val_fld_3224) : 2 * val_fld_3224 ^ (-31 : ℤ) ≤ val_fld_3224 ^ (-30 : ℤ) := by
  have val_fld_2864 : 0 < val_fld_3224 := by linarith
  have h : val_fld_3224 ^ (-30 : ℤ) = val_fld_3224 ^ (-31 : ℤ) * val_fld_3224 := by
    rw [← zpow_add_one₀ val_fld_2864.ne']; norm_num
  have hp := zpow_pos val_fld_2864 (-31 : ℤ)
  rw [h]; nlinarith

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
