module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs2946

theorem artin_galois_le_lem_1846 {val_fld_3224 : ℝ} (hT : 100 ≤ val_fld_3224) : 100 ≤ val_fld_3224 ^ 30 :=
  hT.trans (le_self_pow₀ (by linarith) (by norm_num))

theorem core_arithmetic_le_lem_2680 {val_fld_3224 : ℝ} (hT : 100 ≤ val_fld_3224) {a b : ℤ} (hab : a + 1 ≤ b) : val_fld_3224 ^ a ≤ val_fld_3224 ^ b / 100 := by
  have h0 : 0 < val_fld_3224 := by linarith
  have h1 : val_fld_3224 ^ a = val_fld_3224 ^ b * val_fld_3224 ^ (a - b) := by rw [← zpow_add₀ h0.ne']; ring_nf
  have h2 : val_fld_3224 ^ (a - b) ≤ val_fld_3224 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by linarith) (by omega)
  have h3 : val_fld_3224 ^ (-1 : ℤ) ≤ 1 / 100 := by
    rw [zpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hT
  have h4 : 0 ≤ val_fld_3224 ^ b := zpow_nonneg h0.le _
  rw [h1]; nlinarith

theorem core_arithmetic_le_lem_646 (val_fld_3224 : ℝ) (n : ℤ) : (val_fld_3224 ^ 30) ^ n = val_fld_3224 ^ (30 * n) := by
  rw [← zpow_natCast, ← zpow_mul]; norm_num

theorem core_arithmetic_le_lem_6666 {val_fld_3224 x : ℝ} (hT : 100 ≤ val_fld_3224) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ val_fld_3224 ^ 6) :
    (x + 1) * (val_fld_3224 ^ 30) ^ (-8 : ℤ) ≤ val_fld_3224 ^ (-200 : ℤ) := by
  have h0 : 0 < val_fld_3224 := by linarith
  have hx3 : x ≤ val_fld_3224 ^ 3 := by
    by_contra h
    push_neg at h
    have : (val_fld_3224 ^ 3) ^ 2 < x ^ 2 := by
      exact pow_lt_pow_left₀ h (by positivity) (by norm_num)
    nlinarith
  have h4 : x + 1 ≤ val_fld_3224 ^ (4 : ℤ) := by
    have e : val_fld_3224 ^ 4 = val_fld_3224 ^ 3 * val_fld_3224 := pow_succ val_fld_3224 3
    have core_arithmetic_ne_zero_lem_70 : 1 ≤ val_fld_3224 ^ 3 := one_le_pow₀ (by linarith)
    have : val_fld_3224 ^ 3 + 1 ≤ val_fld_3224 ^ 4 := by rw [e]; nlinarith
    exact_mod_cast (show x + 1 ≤ val_fld_3224 ^ (4 : ℕ) by linarith)
  rw [core_arithmetic_le_lem_646]
  have h5 : val_fld_3224 ^ (4 : ℤ) * val_fld_3224 ^ (30 * -8 : ℤ) = val_fld_3224 ^ (-236 : ℤ) := by
    rw [← zpow_add₀ h0.ne']; norm_num
  have core_arithmetic_eq_lem_23628 := core_arithmetic_le_lem_2680 hT (a := -236) (b := -200) (by norm_num)
  have h7 : 0 ≤ val_fld_3224 ^ (30 * -8 : ℤ) := zpow_nonneg h0.le _
  have h_dvd_hyp_98 : 0 ≤ val_fld_3224 ^ (-200 : ℤ) := zpow_nonneg h0.le _
  nlinarith

theorem core_arithmetic_le_lem_2186 {val_fld_3224 β : ℝ} (hT : 100 ≤ val_fld_3224) (hβ : 0 ≤ β) :
    20 * β * (val_fld_3224 ^ 30) ^ (-20 : ℤ) ≤ β * val_fld_3224 ^ (-140 : ℤ) := by
  have h0 : 0 < val_fld_3224 := by linarith
  rw [core_arithmetic_le_lem_646, show (30 : ℤ) * -20 = -600 by norm_num]
  have h1 := core_arithmetic_le_lem_2680 hT (a := -600) (b := -140) (by norm_num)
  have h2 : 0 ≤ val_fld_3224 ^ (-140 : ℤ) := zpow_nonneg h0.le _
  have h3 := mul_le_mul_of_nonneg_left h1 hβ
  have h4 := mul_nonneg hβ h2
  nlinarith

theorem sqrt_prop_of_abs_lem {val_fld_3224 β t x : ℝ} (hT : 100 ≤ val_fld_3224) (matrix_linear_exists_lem_1318 : 0 ≤ t) (ht : t ≤ β) (hx0 : 0 ≤ x)
    (hx : x ^ 2 ≤ val_fld_3224 ^ 6) : t * (x + 1) * (val_fld_3224 ^ 30) ^ (-8 : ℤ) ≤ β * val_fld_3224 ^ (-140 : ℤ) := by
  have h0 : 0 < val_fld_3224 := by linarith
  have h1 := core_arithmetic_le_lem_6666 hT hx0 hx
  have h2 := core_arithmetic_le_lem_2680 hT (a := -200) (b := -140) (by norm_num)
  have h3 : 0 ≤ val_fld_3224 ^ (-140 : ℤ) := zpow_nonneg h0.le _
  have h4 : 0 ≤ (x + 1) * (val_fld_3224 ^ 30) ^ (-8 : ℤ) := by positivity
  calc t * (x + 1) * (val_fld_3224 ^ 30) ^ (-8 : ℤ) = t * ((x + 1) * (val_fld_3224 ^ 30) ^ (-8 : ℤ)) := by ring
    _ ≤ β * val_fld_3224 ^ (-140 : ℤ) := by nlinarith

theorem core_arithmetic_le_lem_4416 {val_fld_3224 β IsFinrankExistsPred28 : ℝ} (hT : 100 ≤ val_fld_3224) (hβ : 0 ≤ β) (h_lt_hyp_1870 : 0 ≤ IsFinrankExistsPred28)
    (h_step_hyp_52242 : IsFinrankExistsPred28 ≤ β * val_fld_3224 ^ 2) : val_fld_3224 ^ (-40 : ℤ) * IsFinrankExistsPred28 ≤ β := by
  have h0 : 0 < val_fld_3224 := by linarith
  have h1 : val_fld_3224 ^ (-40 : ℤ) * val_fld_3224 ^ (2 : ℤ) = val_fld_3224 ^ (-38 : ℤ) := by rw [← zpow_add₀ h0.ne']; norm_num
  have h2 : val_fld_3224 ^ (-38 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have h3 : 0 ≤ val_fld_3224 ^ (-40 : ℤ) := zpow_nonneg h0.le _
  have h4 : (val_fld_3224 ^ (2 : ℤ)) = val_fld_3224 ^ 2 := by norm_cast
  calc val_fld_3224 ^ (-40 : ℤ) * IsFinrankExistsPred28 ≤ val_fld_3224 ^ (-40 : ℤ) * (β * val_fld_3224 ^ 2) := mul_le_mul_of_nonneg_left h_step_hyp_52242 h3
    _ = β * (val_fld_3224 ^ (-40 : ℤ) * val_fld_3224 ^ (2 : ℤ)) := by rw [h4]; ring
    _ ≤ β := by rw [h1]; nlinarith

theorem log_le_lem_1112 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have val_fld_2864 : 0 < T := by linarith
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 62 * 1 ≤ T ^ 62 * (T - 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : 1 ≤ T ^ 62 := one_le_pow₀ (by linarith)
    nlinarith [pow_succ T 62]
  have h2 : Real.log (1 + h) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos val_fld_2864
  push_cast at h2
  nlinarith

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs2946
