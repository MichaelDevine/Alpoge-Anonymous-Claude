module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.LogNs15

theorem aux_sym_5686 {aux_sym_5427 : ℝ} (hT : 100 ≤ aux_sym_5427) : 100 ≤ aux_sym_5427 ^ 30 :=
  hT.trans (le_self_pow₀ (by linarith) (by norm_num))

theorem aux_le_lem_4039 {aux_sym_5427 : ℝ} (hT : 100 ≤ aux_sym_5427) {a b : ℤ} (hab : a + 1 ≤ b) : aux_sym_5427 ^ a ≤ aux_sym_5427 ^ b / 100 := by
  have h0 : 0 < aux_sym_5427 := by linarith
  have h1 : aux_sym_5427 ^ a = aux_sym_5427 ^ b * aux_sym_5427 ^ (a - b) := by rw [← zpow_add₀ h0.ne']; ring_nf
  have h2 : aux_sym_5427 ^ (a - b) ≤ aux_sym_5427 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by linarith) (by omega)
  have h3 : aux_sym_5427 ^ (-1 : ℤ) ≤ 1 / 100 := by
    rw [zpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hT
  have h4 : 0 ≤ aux_sym_5427 ^ b := zpow_nonneg h0.le _
  rw [h1]; nlinarith

theorem aux_eq_lem_1518 (aux_sym_5427 : ℝ) (n : ℤ) : (aux_sym_5427 ^ 30) ^ n = aux_sym_5427 ^ (30 * n) := by
  rw [← zpow_natCast, ← zpow_mul]; norm_num

theorem aux_le_lem_10447 {aux_sym_5427 x : ℝ} (hT : 100 ≤ aux_sym_5427) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ aux_sym_5427 ^ 6) :
    (x + 1) * (aux_sym_5427 ^ 30) ^ (-8 : ℤ) ≤ aux_sym_5427 ^ (-200 : ℤ) := by
  have h0 : 0 < aux_sym_5427 := by linarith
  have hx3 : x ≤ aux_sym_5427 ^ 3 := by
    by_contra h
    push_neg at h
    have : (aux_sym_5427 ^ 3) ^ 2 < x ^ 2 := by
      exact pow_lt_pow_left₀ h (by positivity) (by norm_num)
    nlinarith
  have h4 : x + 1 ≤ aux_sym_5427 ^ (4 : ℤ) := by
    have e : aux_sym_5427 ^ 4 = aux_sym_5427 ^ 3 * aux_sym_5427 := pow_succ aux_sym_5427 3
    have aux_sym_838 : 1 ≤ aux_sym_5427 ^ 3 := one_le_pow₀ (by linarith)
    have : aux_sym_5427 ^ 3 + 1 ≤ aux_sym_5427 ^ 4 := by rw [e]; nlinarith
    exact_mod_cast (show x + 1 ≤ aux_sym_5427 ^ (4 : ℕ) by linarith)
  rw [aux_eq_lem_1518]
  have h5 : aux_sym_5427 ^ (4 : ℤ) * aux_sym_5427 ^ (30 * -8 : ℤ) = aux_sym_5427 ^ (-236 : ℤ) := by
    rw [← zpow_add₀ h0.ne']; norm_num
  have aux_sym_10106 := aux_le_lem_4039 hT (a := -236) (b := -200) (by norm_num)
  have h7 : 0 ≤ aux_sym_5427 ^ (30 * -8 : ℤ) := zpow_nonneg h0.le _
  have h_step_21241 : 0 ≤ aux_sym_5427 ^ (-200 : ℤ) := zpow_nonneg h0.le _
  nlinarith

theorem aux_sym_3641 {aux_sym_5427 β : ℝ} (hT : 100 ≤ aux_sym_5427) (hβ : 0 ≤ β) :
    20 * β * (aux_sym_5427 ^ 30) ^ (-20 : ℤ) ≤ β * aux_sym_5427 ^ (-140 : ℤ) := by
  have h0 : 0 < aux_sym_5427 := by linarith
  rw [aux_eq_lem_1518, show (30 : ℤ) * -20 = -600 by norm_num]
  have h1 := aux_le_lem_4039 hT (a := -600) (b := -140) (by norm_num)
  have h2 : 0 ≤ aux_sym_5427 ^ (-140 : ℤ) := zpow_nonneg h0.le _
  have h3 := mul_le_mul_of_nonneg_left h1 hβ
  have h4 := mul_nonneg hβ h2
  nlinarith

theorem aux_le_lem_538 {aux_sym_5427 β t x : ℝ} (hT : 100 ≤ aux_sym_5427) (aux_sym_9449 : 0 ≤ t) (ht : t ≤ β) (hx0 : 0 ≤ x)
    (hx : x ^ 2 ≤ aux_sym_5427 ^ 6) : t * (x + 1) * (aux_sym_5427 ^ 30) ^ (-8 : ℤ) ≤ β * aux_sym_5427 ^ (-140 : ℤ) := by
  have h0 : 0 < aux_sym_5427 := by linarith
  have h1 := aux_le_lem_10447 hT hx0 hx
  have h2 := aux_le_lem_4039 hT (a := -200) (b := -140) (by norm_num)
  have h3 : 0 ≤ aux_sym_5427 ^ (-140 : ℤ) := zpow_nonneg h0.le _
  have h4 : 0 ≤ (x + 1) * (aux_sym_5427 ^ 30) ^ (-8 : ℤ) := by positivity
  calc t * (x + 1) * (aux_sym_5427 ^ 30) ^ (-8 : ℤ) = t * ((x + 1) * (aux_sym_5427 ^ 30) ^ (-8 : ℤ)) := by ring
    _ ≤ β * aux_sym_5427 ^ (-140 : ℤ) := by nlinarith

theorem aux_le_lem_6812 {aux_sym_5427 β aux_sym_2277 : ℝ} (hT : 100 ≤ aux_sym_5427) (hβ : 0 ≤ β) (h_step_45186 : 0 ≤ aux_sym_2277)
    (h_step_46242 : aux_sym_2277 ≤ β * aux_sym_5427 ^ 2) : aux_sym_5427 ^ (-40 : ℤ) * aux_sym_2277 ≤ β := by
  have h0 : 0 < aux_sym_5427 := by linarith
  have h1 : aux_sym_5427 ^ (-40 : ℤ) * aux_sym_5427 ^ (2 : ℤ) = aux_sym_5427 ^ (-38 : ℤ) := by rw [← zpow_add₀ h0.ne']; norm_num
  have h2 : aux_sym_5427 ^ (-38 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have h3 : 0 ≤ aux_sym_5427 ^ (-40 : ℤ) := zpow_nonneg h0.le _
  have h4 : (aux_sym_5427 ^ (2 : ℤ)) = aux_sym_5427 ^ 2 := by norm_cast
  calc aux_sym_5427 ^ (-40 : ℤ) * aux_sym_2277 ≤ aux_sym_5427 ^ (-40 : ℤ) * (β * aux_sym_5427 ^ 2) := mul_le_mul_of_nonneg_left h_step_46242 h3
    _ = β * (aux_sym_5427 ^ (-40 : ℤ) * aux_sym_5427 ^ (2 : ℤ)) := by rw [h4]; ring
    _ ≤ β := by rw [h1]; nlinarith

theorem log_le_lem_601 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have aux_sym_4786 : 0 < T := by linarith
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 62 * 1 ≤ T ^ 62 * (T - 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : 1 ≤ T ^ 62 := one_le_pow₀ (by linarith)
    nlinarith [pow_succ T 62]
  have h2 : Real.log (1 + h) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos aux_sym_4786
  push_cast at h2
  nlinarith

end aux_sym_9833.Field.AuxNs305.AuxNs6869.LogNs15
