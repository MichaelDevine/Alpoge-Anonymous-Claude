module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_86.LogNs14

theorem log_le_lem_224 {a G r ρ : ℝ} (ha : 10 ^ 5 ≤ a) (hG : a ^ 1000 ≤ G) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hra : r + ρ ≤ a) :
    a ^ 10 * G + 20 * (r + ρ + 1) * a * (1 + Real.log (a / (2 * a ^ 10 * G)⁻¹)) + r + 1 ≤ 2 * a ^ 10 * G := by
  have aux_sym_4153 : 1 ≤ a := le_trans (by norm_num) ha
  have ha0 : 0 < a := by linarith
  have aux_sym_5406 : a ≤ a ^ 1000 := le_self_pow₀ aux_sym_4153 (by norm_num)
  have aux_sym_4939 : 1 ≤ G := le_trans (le_trans aux_sym_4153 aux_sym_5406) hG
  have h_step_41509 : 0 < G := by linarith
  have h_step_41701 : (0 : ℝ) < a ^ 20 := by positivity
  have aux_sym_5417 : Real.log (a / (2 * a ^ 10 * G)⁻¹) = Real.log 2 + 11 * Real.log a + Real.log G := by
    rw [div_inv_eq_mul]
    have e : a * (2 * a ^ 10 * G) = 2 * a ^ 11 * G := by ring
    rw [e, Real.log_mul (by positivity) h_step_41509.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  have aux_sym_7560 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hla : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha0).trans (by linarith)
  have h_step_16797 : 0 ≤ Real.log a := Real.log_nonneg aux_sym_4153
  have h_step_40934 : Real.log G ≤ G / a ^ 20 + 20 * a := by
    have e : Real.log G = Real.log (G / a ^ 20) + 20 * Real.log a := by
      rw [Real.log_div h_step_41509.ne' h_step_41701.ne', Real.log_pow]
      push_cast
      ring
    have h1 := Real.log_le_sub_one_of_pos (div_pos h_step_41509 h_step_41701)
    rw [e]
    linarith
  have h_step_49051 : 0 ≤ Real.log G := Real.log_nonneg aux_sym_4939
  set L := 1 + Real.log (a / (2 * a ^ 10 * G)⁻¹) with hL
  have h_step_14704 : 0 ≤ L := by
    rw [hL, aux_sym_5417]
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have h_step_47151 : L ≤ 2 + 31 * a + G / a ^ 20 := by
    rw [hL, aux_sym_5417]
    linarith
  have hK : 20 * (r + ρ + 1) * a ≤ 40 * a ^ 2 := by nlinarith
  have s1 : 20 * (r + ρ + 1) * a * L ≤ 40 * a ^ 2 * L := mul_le_mul_of_nonneg_right hK h_step_14704
  have s2 : 40 * a ^ 2 * L ≤ 40 * a ^ 2 * (2 + 31 * a + G / a ^ 20) :=
    mul_le_mul_of_nonneg_left h_step_47151 (by positivity)
  have aux_sym_7098 : 40 * a ^ 2 * (G / a ^ 20) ≤ G := by
    have e : 40 * a ^ 2 * (G / a ^ 20) = (40 / a ^ 18) * G := by
      field_simp
    rw [e]
    have h_step_36220 : 40 ≤ a ^ 18 := le_trans (by linarith) (le_self_pow₀ aux_sym_4153 (by norm_num))
    have hq : 40 / a ^ 18 ≤ 1 := (div_le_one (by positivity)).2 h_step_36220
    exact mul_le_of_le_one_left h_step_41509.le hq
  have aux_sym_9858 : 40 * a ^ 2 * (2 + 31 * a) + a + 1 ≤ a ^ 4 := by
    have h3 : 0 ≤ a ^ 3 := by positivity
    have aux_sym_755 : a ^ 4 = a * a ^ 3 := by ring
    have aux_sym_8664 : a ≤ a ^ 3 := le_self_pow₀ aux_sym_4153 (by norm_num)
    have aux_sym_2090 : a ^ 2 ≤ a ^ 3 := pow_le_pow_right₀ aux_sym_4153 (by norm_num)
    have h_step_28754 : 1322 * a ^ 3 ≤ a * a ^ 3 := mul_le_mul_of_nonneg_right (by linarith) h3
    nlinarith
  have aux_sym_4813 : a ^ 4 ≤ G := le_trans (pow_le_pow_right₀ aux_sym_4153 (by norm_num)) hG
  have aux_sym_2697 : 2 * G ≤ a ^ 10 * G := by
    have : (2 : ℝ) ≤ a ^ 10 := le_trans (by linarith) (le_self_pow₀ aux_sym_4153 (by norm_num))
    exact mul_le_mul_of_nonneg_right this h_step_41509.le
  have e2 : 40 * a ^ 2 * (2 + 31 * a + G / a ^ 20) = 40 * a ^ 2 * (2 + 31 * a) + 40 * a ^ 2 * (G / a ^ 20) := by
    ring
  linarith

end aux_sym_10207.aux_sym_86.LogNs14
