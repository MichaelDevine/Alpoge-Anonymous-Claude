module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs3558


theorem core_arithmetic_le_lem_532 {polynomialRingsDef_896 T β Q : ℝ} (hT : 100 ≤ polynomialRingsDef_896) (h_step_hyp_26376 : T = polynomialRingsDef_896 ^ 30) (hβ : 0 < β) (h_ne_zero_hyp_604 : 0 ≤ Q) (hQ : Q ≤ T) :
    Q * (20 * β * T ^ (-20 : ℤ)) ≤ β * polynomialRingsDef_896 ^ (-140 : ℤ) := by
  have matrix_linear_exists_lem_1318 : 0 < polynomialRingsDef_896 := by linarith
  have h1 : (1 : ℝ) ≤ polynomialRingsDef_896 := by linarith
  have e1 : T ^ (-20 : ℤ) = (polynomialRingsDef_896 ^ 600)⁻¹ := by
    rw [h_step_hyp_26376, ← zpow_natCast, ← zpow_mul]; norm_num
  have e2 : polynomialRingsDef_896 ^ (-140 : ℤ) = (polynomialRingsDef_896 ^ 140)⁻¹ := by
    rw [zpow_neg]; norm_num
  have hQ' : Q ≤ polynomialRingsDef_896 ^ 30 := h_step_hyp_26376 ▸ hQ
  have h_eq_hyp_6070 : (100 : ℝ) ≤ polynomialRingsDef_896 ^ 430 := le_trans hT (le_self_pow₀ h1 (by norm_num))
  have key : 20 * Q * polynomialRingsDef_896 ^ 140 ≤ polynomialRingsDef_896 ^ 600 := by
    have hs : polynomialRingsDef_896 ^ 600 = polynomialRingsDef_896 ^ 30 * polynomialRingsDef_896 ^ 140 * polynomialRingsDef_896 ^ 430 := by ring
    have hp : 0 < polynomialRingsDef_896 ^ 140 := by positivity
    have hp2 : 0 < polynomialRingsDef_896 ^ 30 * polynomialRingsDef_896 ^ 140 := by positivity
    rw [hs]
    nlinarith
  rw [e1, e2, show Q * (20 * β * (polynomialRingsDef_896 ^ 600)⁻¹) = β * (20 * Q / polynomialRingsDef_896 ^ 600) by ring]
  gcongr
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

theorem core_arithmetic_le_lem_1366 {polynomialRingsDef_896 T x : ℝ} (hT : 100 ≤ polynomialRingsDef_896) (h_step_hyp_26376 : T = polynomialRingsDef_896 ^ 30) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ polynomialRingsDef_896 ^ 6) :
    (x + 1) * T ^ (-8 : ℤ) ≤ polynomialRingsDef_896 ^ (-200 : ℤ) := by
  have matrix_linear_exists_lem_1318 : 0 < polynomialRingsDef_896 := by linarith
  have h1 : (1 : ℝ) ≤ polynomialRingsDef_896 := by linarith
  have e1 : T ^ (-8 : ℤ) = (polynomialRingsDef_896 ^ 240)⁻¹ := by
    rw [h_step_hyp_26376, ← zpow_natCast, ← zpow_mul]; norm_num
  have e2 : polynomialRingsDef_896 ^ (-200 : ℤ) = (polynomialRingsDef_896 ^ 200)⁻¹ := by
    rw [zpow_neg]; norm_num
  have h3 : (1 : ℝ) ≤ polynomialRingsDef_896 ^ 3 := one_le_pow₀ h1
  have hx3 : x ≤ polynomialRingsDef_896 ^ 3 := by
    have core_arithmetic_eq_lem_23628 : polynomialRingsDef_896 ^ 6 = (polynomialRingsDef_896 ^ 3) ^ 2 := by ring
    nlinarith
  have h_eq_hyp_6070 : (100 : ℝ) ≤ polynomialRingsDef_896 ^ 37 := le_trans hT (le_self_pow₀ h1 (by norm_num))
  have key : (x + 1) * polynomialRingsDef_896 ^ 200 ≤ polynomialRingsDef_896 ^ 240 := by
    have hs : polynomialRingsDef_896 ^ 240 = polynomialRingsDef_896 ^ 3 * polynomialRingsDef_896 ^ 200 * polynomialRingsDef_896 ^ 37 := by ring
    have hp : 0 < polynomialRingsDef_896 ^ 200 := by positivity
    have hp2 : 0 < polynomialRingsDef_896 ^ 3 * polynomialRingsDef_896 ^ 200 := by positivity
    rw [hs]
    nlinarith
  rw [e1, e2, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact key

theorem core_arithmetic_le_lem_420 {polynomialRingsDef_896 T β IsFinrankExistsPred28 x : ℝ} (hT : 100 ≤ polynomialRingsDef_896) (h_step_hyp_26376 : T = polynomialRingsDef_896 ^ 30) (hβ : 0 < β) (h_lt_hyp_1870 : 0 ≤ IsFinrankExistsPred28)
    (h_step_hyp_52242 : IsFinrankExistsPred28 ≤ β * polynomialRingsDef_896 ^ 2) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ polynomialRingsDef_896 ^ 6) :
    polynomialRingsDef_896 ^ (-40 : ℤ) * IsFinrankExistsPred28 * ((x + 1) * T ^ (-8 : ℤ)) ≤ β * polynomialRingsDef_896 ^ (-140 : ℤ) := by
  have matrix_linear_exists_lem_1318 : 0 < polynomialRingsDef_896 := by linarith
  have h1 : (1 : ℝ) ≤ polynomialRingsDef_896 := by linarith
  have hn := core_arithmetic_le_lem_1366 hT h_step_hyp_26376 hx0 hx
  have ha : 0 ≤ (x + 1) * T ^ (-8 : ℤ) := by
    have : 0 < T := by rw [h_step_hyp_26376]; positivity
    positivity
  have h_eq_hyp_9720 : polynomialRingsDef_896 ^ (-40 : ℤ) = (polynomialRingsDef_896 ^ 40)⁻¹ := by rw [zpow_neg]; norm_num
  have h_step_hyp_56992 : polynomialRingsDef_896 ^ (-200 : ℤ) = (polynomialRingsDef_896 ^ 200)⁻¹ := by rw [zpow_neg]; norm_num
  have h_step_hyp_30196 : polynomialRingsDef_896 ^ (-140 : ℤ) = (polynomialRingsDef_896 ^ 140)⁻¹ := by rw [zpow_neg]; norm_num
  rw [h_step_hyp_56992] at hn
  rw [h_eq_hyp_9720, h_step_hyp_30196]
  calc (polynomialRingsDef_896 ^ 40)⁻¹ * IsFinrankExistsPred28 * ((x + 1) * T ^ (-8 : ℤ))
      ≤ (polynomialRingsDef_896 ^ 40)⁻¹ * (β * polynomialRingsDef_896 ^ 2) * (polynomialRingsDef_896 ^ 200)⁻¹ := by gcongr
    _ = β * (polynomialRingsDef_896 ^ 238)⁻¹ := by field_simp
    _ ≤ β * (polynomialRingsDef_896 ^ 140)⁻¹ := by
        gcongr <;> first | exact h1 | norm_num

theorem log_le_lem_688 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have val_fld_2864 : 0 < T := by linarith
  have h1 : (1 : ℝ) ≤ T := by linarith
  have p : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ h1
  have hsq : (10000 : ℝ) ≤ T ^ 2 := by nlinarith
  have h_le_hyp_118 : 1 + h ≤ T ^ 64 := by
    have q : T ^ 64 = T ^ 62 * T ^ 2 := by ring
    rw [q]
    nlinarith
  calc Real.log (1 + h) ≤ Real.log (T ^ 64) := Real.log_le_log (by linarith) h_le_hyp_118
    _ = 64 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 64 * (T - 1) := by gcongr; exact Real.log_le_sub_one_of_pos val_fld_2864
    _ ≤ T ^ 2 := by nlinarith

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs3558
