module

public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5028

theorem sqrt_le_lem_13 {T Θ o N₃ N₄ : ℝ} (hT : 100 ≤ T) (hΘ : 100 ≤ Θ) (aux_sym_7601 : Θ ^ 602000 ≤ T) (ho : 0 ≤ o)
    (ho' : o ≤ T ^ (-(3 / 5 : ℝ))) (hN₃ : 1 ≤ N₃) (h_step_43300 : N₃ ≤ Θ ^ 301) (h_step_31784 : 1 ≤ N₄) :
    Θ ^ 3 * o + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧ N₃ ≤ T ^ (1 / 2000 : ℝ) ∧
      Real.sqrt N₃ * (Θ ^ 3 * o + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
      Real.sqrt N₄ * (Real.sqrt N₃ * (Θ ^ 3 * o + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ))) +
          T ^ (-(9 / 10 : ℝ)) ≤ Θ ^ 100 * Real.sqrt (N₃ * N₄) * (o + T ^ (-(9 / 10 : ℝ))) := by
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_36657 : 1 ≤ Θ := by linarith
  set u : ℝ := T ^ (-(1 / 10 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos aux_sym_4786 _
  have hu1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have aux_sym_5406 : ∀ k : ℕ, T ^ (-((k : ℝ) / 10)) = u ^ k := by
    intro k
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    congr 1
    ring
  have h5 : T ^ (-(1 / 2 : ℝ)) = u ^ 5 := by rw [← aux_sym_5406 5]; norm_num
  have aux_sym_10106 : T ^ (-(3 / 5 : ℝ)) = u ^ 6 := by rw [← aux_sym_5406 6]; norm_num
  have h_step_256 : T ^ (-(9 / 10 : ℝ)) = u ^ 9 := by rw [← aux_sym_5406 9]; norm_num
  have h_step_42554 : u ^ 10 * T = 1 := by
    rw [← aux_sym_5406 10]
    have e : (-(((10 : ℕ) : ℝ) / 10)) = -1 := by norm_num
    rw [e, Real.rpow_neg_one, inv_mul_cancel₀ aux_sym_4786.ne']
  set a : ℝ := Θ ^ 154 * u with h_step_6211
  have ha0 : 0 ≤ a := by positivity
  have ha : a ≤ 1 / 4 := by
    have hb : Θ ^ 1540 * 4 ^ 10 ≤ T := by
      calc Θ ^ 1540 * 4 ^ 10 ≤ Θ ^ 1540 * Θ ^ 10 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (by norm_num) (by linarith) 10
        _ = Θ ^ 1550 := by ring
        _ ≤ Θ ^ 602000 := pow_le_pow_right₀ h_step_36657 (by norm_num)
        _ ≤ T := aux_sym_7601
    have e : a ^ 10 * T = Θ ^ 1540 * (u ^ 10 * T) := by rw [h_step_6211]; ring
    rw [h_step_42554, mul_one] at e
    have h1 : (a ^ 10 * 4 ^ 10) * T ≤ 1 * T := by
      have : (a ^ 10 * 4 ^ 10) * T = (a ^ 10 * T) * 4 ^ 10 := by ring
      rw [this, e]
      linarith
    have h2 : a ^ 10 * 4 ^ 10 ≤ 1 := le_of_mul_le_mul_right h1 aux_sym_4786
    have h3 : a ^ 10 ≤ (1 / 4) ^ 10 := by
      have : ((1 : ℝ) / 4) ^ 10 = 1 / 4 ^ 10 := by norm_num
      rw [this, le_div_iff₀ (by positivity)]
      exact h2
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h3
  have h_step_14865 : u ^ 4 ≤ u := pow_le_of_le_one hu0.le hu1 (by norm_num)
  have h_step_32386 : u ≤ a := by
    rw [h_step_6211]
    exact le_mul_of_one_le_left hu0.le (one_le_pow₀ h_step_36657)
  have h_step_7507 : Θ ^ 3 * u ≤ a := by
    rw [h_step_6211]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_step_36657 (by norm_num)) hu0.le
  have h_step_24828 : Θ ^ 151 * u ^ 4 ≤ a := by
    rw [h_step_6211]
    exact mul_le_mul (pow_le_pow_right₀ h_step_36657 (by norm_num)) h_step_14865 (by positivity) (by positivity)
  rw [aux_sym_10106] at ho'
  rw [h5, h_step_256]
  have h_step_8421 : 0 ≤ u ^ 5 := by positivity
  have p1 : Θ ^ 3 * o ≤ Θ ^ 3 * u ^ 6 := mul_le_mul_of_nonneg_left ho' (by positivity)
  have aux_sym_1323 : Θ ^ 3 * u ^ 6 ≤ (1 / 4) * u ^ 5 := by
    have : Θ ^ 3 * u ^ 6 = (Θ ^ 3 * u) * u ^ 5 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (h_step_7507.trans ha) h_step_8421
  have aux_sym_1492 : u ^ 9 ≤ (1 / 4) * u ^ 5 := by
    have : u ^ 9 = u ^ 4 * u ^ 5 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right ((h_step_14865.trans h_step_32386).trans ha) h_step_8421
  have h_step_49251 : Real.sqrt N₃ ≤ Θ ^ 151 := by
    have h := Real.sqrt_le_sqrt (show N₃ ≤ (Θ ^ 151) ^ 2 by
      calc N₃ ≤ Θ ^ 301 := h_step_43300
        _ ≤ Θ ^ 302 := pow_le_pow_right₀ h_step_36657 (by norm_num)
        _ = (Θ ^ 151) ^ 2 := by ring)
    rwa [Real.sqrt_sq (by positivity)] at h
  have h_step_6475 : 0 ≤ Θ ^ 3 * o + u ^ 9 := by positivity
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ Θ ^ 602000) aux_sym_7601 (by norm_num : (0 : ℝ) ≤ 1 / 2000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show ((602000 : ℕ) : ℝ) * (1 / 2000) = ((301 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    linarith
  · have r1 : Real.sqrt N₃ * (Θ ^ 3 * o + u ^ 9) ≤ Θ ^ 151 * (Θ ^ 3 * u ^ 6 + u ^ 9) :=
      mul_le_mul h_step_49251 (by linarith) h_step_6475 (by positivity)
    have r2 : Θ ^ 151 * (Θ ^ 3 * u ^ 6 + u ^ 9) = (Θ ^ 154 * u) * u ^ 5 + (Θ ^ 151 * u ^ 4) * u ^ 5 := by ring
    have aux_sym_1252 : (Θ ^ 154 * u) * u ^ 5 ≤ (1 / 4) * u ^ 5 := mul_le_mul_of_nonneg_right ha h_step_8421
    have aux_sym_8663 : (Θ ^ 151 * u ^ 4) * u ^ 5 ≤ (1 / 4) * u ^ 5 := mul_le_mul_of_nonneg_right (h_step_24828.trans ha) h_step_8421
    linarith
  · set b : ℝ := u ^ 9 with h_step_42297
    have hb : 0 ≤ b := by positivity
    have h3 : 1 ≤ Real.sqrt N₃ := Real.one_le_sqrt.mpr hN₃
    have h4 : 1 ≤ Real.sqrt N₄ := Real.one_le_sqrt.mpr h_step_31784
    rw [Real.sqrt_mul (by linarith : (0 : ℝ) ≤ N₃)]
    set aux_sym_9616 := Real.sqrt N₃
    set aux_sym_647 := Real.sqrt N₄
    have hP : 1 ≤ aux_sym_9616 * aux_sym_647 := one_le_mul_of_one_le_of_one_le h3 h4
    have h_step_28230 : aux_sym_647 ≤ aux_sym_9616 * aux_sym_647 := le_mul_of_one_le_left (by linarith) h3
    have h_step_16016 : Θ ^ 3 ≤ Θ ^ 100 := pow_le_pow_right₀ h_step_36657 (by norm_num)
    have h_step_4647 : (3 : ℝ) ≤ Θ ^ 100 := le_trans (by linarith) (le_self_pow₀ h_step_36657 (by norm_num))
    have s1 : (aux_sym_9616 * aux_sym_647) * (Θ ^ 3 * o) ≤ (aux_sym_9616 * aux_sym_647) * (Θ ^ 100 * o) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_16016 ho) (by positivity)
    have s2 : aux_sym_647 * b ≤ (aux_sym_9616 * aux_sym_647) * b := mul_le_mul_of_nonneg_right h_step_28230 hb
    have aux_sym_7098 : b ≤ (aux_sym_9616 * aux_sym_647) * b := le_mul_of_one_le_left hb hP
    have aux_sym_9858 : 3 * ((aux_sym_9616 * aux_sym_647) * b) ≤ Θ ^ 100 * ((aux_sym_9616 * aux_sym_647) * b) := mul_le_mul_of_nonneg_right h_step_4647 (by positivity)
    have e1 : aux_sym_647 * (aux_sym_9616 * (Θ ^ 3 * o + b) + b) + b = (aux_sym_9616 * aux_sym_647) * (Θ ^ 3 * o) + (aux_sym_9616 * aux_sym_647) * b + aux_sym_647 * b + b := by ring
    have e2 : Θ ^ 100 * (aux_sym_9616 * aux_sym_647) * (o + b) = (aux_sym_9616 * aux_sym_647) * (Θ ^ 100 * o) + Θ ^ 100 * ((aux_sym_9616 * aux_sym_647) * b) := by ring
    rw [e1, e2]
    linarith

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5028
