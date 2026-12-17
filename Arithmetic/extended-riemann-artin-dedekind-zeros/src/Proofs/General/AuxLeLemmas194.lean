module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs4051

set_option maxHeartbeats 800000 in
theorem aux_le_lem_4729 {aux_sym_5427 T β aux_sym_998 k ε t lo aux_sym_3172 ny h_step_46425 h_step_9067 Or : ℝ} (hT : 100 ≤ aux_sym_5427) (h_step_39840 : T = aux_sym_5427 ^ 30)
    (hβ : 0 < β) (h_step_5902 : β ≤ aux_sym_998) (hk : 0 ≤ k)
    (hOr : Or = k * aux_sym_998 * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ)))
    (hε : β / (2 * aux_sym_5427) ≤ ε) (h_step_19282 : ε ≤ β) (aux_sym_9449 : 0 ≤ t) (ht : t ≤ β * aux_sym_5427 ^ 3) (h_step_54627 : 0 ≤ lo)
    (hlo : lo ≤ β * aux_sym_5427 ^ 3) (h_step_25036 : 0 ≤ aux_sym_3172) (h_step_33009 : aux_sym_3172 ≤ aux_sym_5427 ^ (-145 : ℤ)) (hy0 : 0 ≤ ny)
    (hy : ny ^ 2 ≤ aux_sym_5427 ^ 6) (hF0 : 0 ≤ h_step_46425) (hF : h_step_46425 ^ 2 ≤ aux_sym_5427) (h_step_2164 : 0 ≤ h_step_9067) (hω : h_step_9067 ^ 2 ≤ aux_sym_5427 ^ 6 + 1) :
    t * aux_sym_3172 + 20 * β * T ^ (-20 : ℤ) + 4 * T ^ (-9 : ℤ) * (t * h_step_46425 + ε * ny) +
      h_step_9067 * √(ε ^ 2 * ((ny + 1) * T ^ (-8 : ℤ)) + 2 * ε * (20 * β * T ^ (-20 : ℤ) + Or / (k * aux_sym_998) + lo * aux_sym_3172 +
        β * (ny + 1) * T ^ (-8 : ℤ) + β * Or / (k * aux_sym_998 ^ 2) + t * h_step_46425 * (4 * T ^ (-9 : ℤ) + √(2 * Or / k) / aux_sym_998))) ≤
      ε * aux_sym_5427 ^ (-31 : ℤ) := by
  have hu : 0 < aux_sym_5427 := by linarith
  have h_step_47831 : 0 < aux_sym_998 := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  set v := aux_sym_5427⁻¹ with aux_sym_6589
  have aux_sym_10642 : 0 < v := inv_pos.mpr hu
  have huv : aux_sym_5427 * v = 1 := mul_inv_cancel₀ hu.ne'
  have hv1 : v ≤ 1 / 100 := by
    rw [aux_sym_6589, inv_le_comm₀ hu (by norm_num)]
    norm_num
    linarith
  have r : ∀ m n : ℕ, aux_sym_5427 ^ m * v ^ (m + n) = v ^ n := fun m n => by
    rw [pow_add, ← mul_assoc, ← mul_pow, huv, one_pow, one_mul]
  have aux_sym_10539 : ∀ m n : ℕ, m ≤ n → v ^ n ≤ v ^ m := fun m n h =>
    pow_le_pow_of_le_one aux_sym_10642.le (by linarith) h
  have hz : ∀ n : ℕ, aux_sym_5427 ^ (-(n : ℤ)) = v ^ n := fun n => by
    rw [zpow_neg, zpow_natCast, aux_sym_6589, inv_pow]
  have h_step_15173 : ∀ n : ℕ, T ^ (-(n : ℤ)) = v ^ (30 * n) := fun n => by
    rw [h_step_39840, zpow_neg, zpow_natCast, ← pow_mul, aux_sym_6589, inv_pow]
  have h_step_44833 : T ^ (-8 : ℤ) = v ^ 240 := by
    rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, h_step_15173]
  have h_step_5649 : T ^ (-9 : ℤ) = v ^ 270 := by
    rw [show (-9 : ℤ) = -((9 : ℕ) : ℤ) by norm_num, h_step_15173]
  have h_step_44386 : T ^ (-20 : ℤ) = v ^ 600 := by
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, h_step_15173]
  have h31 : aux_sym_5427 ^ (-31 : ℤ) = v ^ 31 := by
    rw [show (-31 : ℤ) = -((31 : ℕ) : ℤ) by norm_num, hz]
  have h_step_49510 : aux_sym_3172 ≤ v ^ 145 := by
    rw [show (-145 : ℤ) = -((145 : ℕ) : ℤ) by norm_num, hz] at h_step_33009
    exact h_step_33009
  have aux_sym_10464 : T ^ 2 = aux_sym_5427 ^ 60 := by rw [h_step_39840]; ring
  have h_step_53037 : √T = aux_sym_5427 ^ 15 := by
    rw [h_step_39840, show aux_sym_5427 ^ 30 = (aux_sym_5427 ^ 15) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [aux_sym_10464, h_step_5649, h_step_44833, h_step_53037] at hOr
  rw [h_step_44386, h_step_5649, h_step_44833, h31]
  have h_step_2374 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq ha, Real.sqrt_sq hb] at this
  have h1 : 1 ≤ aux_sym_5427 ^ 3 := one_le_pow₀ (by linarith)
  have hny : ny ≤ aux_sym_5427 ^ 3 := h_step_2374 _ _ hy0 (by positivity) (by nlinarith)
  have h_step_27243 : h_step_46425 ≤ aux_sym_5427 := h_step_2374 _ _ hF0 hu.le (by nlinarith)
  have h_step_36423 : h_step_9067 ≤ 2 * aux_sym_5427 ^ 3 := h_step_2374 _ _ h_step_2164 (by positivity) (by nlinarith)
  have h_step_6342 : ny + 1 ≤ 2 * aux_sym_5427 ^ 3 := by linarith
  have h_step_45913 : β ≤ 2 * ε * aux_sym_5427 := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * aux_sym_5427)).mp hε
    linarith
  have ht' : t ≤ 2 * ε * aux_sym_5427 ^ 4 := by
    calc t ≤ β * aux_sym_5427 ^ 3 := ht
      _ ≤ (2 * ε * aux_sym_5427) * aux_sym_5427 ^ 3 := by gcongr
      _ = 2 * ε * aux_sym_5427 ^ 4 := by ring
  have hW : aux_sym_5427 ^ 60 * (6 * (4 * v ^ 270) * aux_sym_5427 ^ 15 + v ^ 240) = 24 * v ^ 195 + v ^ 180 := by
    have a : aux_sym_5427 ^ 75 * v ^ 270 = v ^ 195 := r 75 195
    have b : aux_sym_5427 ^ 60 * v ^ 240 = v ^ 180 := r 60 180
    linear_combination 24 * a + b
  have h_step_31569 : Or = k * aux_sym_998 * β * (24 * v ^ 195 + v ^ 180) := by
    rw [hOr]; linear_combination (k * aux_sym_998 * β) * hW
  have h_step_32225 : 24 * v ^ 195 + v ^ 180 ≤ 25 * v ^ 180 := by
    have := aux_sym_10539 180 195 (by norm_num); linarith
  have h_step_30850 : 0 ≤ 24 * v ^ 195 + v ^ 180 := by positivity
  have e1 : β * (24 * v ^ 195 + v ^ 180) ≤ aux_sym_998 * (25 * v ^ 180) := mul_le_mul h_step_5902 h_step_32225 h_step_30850 h_step_47831.le
  have aux_sym_10729 : Or / (k * aux_sym_998) ≤ 25 * β * v ^ 180 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, zero_mul, div_zero]; positivity
    · rw [div_le_iff₀ (mul_pos h h_step_47831), h_step_31569]
      have := mul_le_mul_of_nonneg_left h_step_32225 (mul_nonneg (mul_nonneg h.le h_step_47831.le) hβ.le)
      linarith
  have aux_sym_7296 : β * Or / (k * aux_sym_998 ^ 2) ≤ 25 * β * v ^ 180 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, zero_mul, div_zero]; positivity
    · rw [div_le_iff₀ (mul_pos h (pow_pos h_step_47831 2)), h_step_31569]
      have := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg h.le h_step_47831.le) hβ.le)
      linarith
  have aux_sym_1455 : √(2 * Or / k) / aux_sym_998 ≤ 8 * v ^ 90 := by
    rcases hk.eq_or_lt with h | h
    · rw [← h, div_zero, Real.sqrt_zero, zero_div]; positivity
    · rw [div_le_iff₀ h_step_47831]
      have h2 : 2 * Or / k ≤ (8 * v ^ 90 * aux_sym_998) ^ 2 := by
        rw [div_le_iff₀ h, h_step_31569]
        have := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.le) h_step_47831.le)
        have : 0 ≤ k * aux_sym_998 ^ 2 * v ^ 180 := by positivity
        linarith
      calc √(2 * Or / k) ≤ √((8 * v ^ 90 * aux_sym_998) ^ 2) := Real.sqrt_le_sqrt h2
        _ = 8 * v ^ 90 * aux_sym_998 := Real.sqrt_sq (by positivity)
  have aux_sym_10896 : 20 * β * v ^ 600 ≤ 40 * ε * v ^ 85 := by
    calc 20 * β * v ^ 600 ≤ 20 * (2 * ε * aux_sym_5427) * v ^ 600 := by gcongr
      _ = 40 * ε * (aux_sym_5427 ^ 1 * v ^ (1 + 599)) := by ring
      _ = 40 * ε * v ^ 599 := by rw [r]
      _ ≤ 40 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (aux_sym_10539 85 599 (by norm_num)) (by linarith)
  have aux_sym_8738 : Or / (k * aux_sym_998) ≤ 50 * ε * v ^ 85 := by
    calc Or / (k * aux_sym_998) ≤ 25 * β * v ^ 180 := aux_sym_10729
      _ ≤ 25 * (2 * ε * aux_sym_5427) * v ^ 180 := by gcongr
      _ = 50 * ε * (aux_sym_5427 ^ 1 * v ^ (1 + 179)) := by ring
      _ = 50 * ε * v ^ 179 := by rw [r]
      _ ≤ 50 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (aux_sym_10539 85 179 (by norm_num)) (by linarith)
  have aux_sym_4538 : lo * aux_sym_3172 ≤ 2 * ε * v ^ 85 := by
    calc lo * aux_sym_3172 ≤ (β * aux_sym_5427 ^ 3) * v ^ 145 := mul_le_mul hlo h_step_49510 h_step_25036 (by positivity)
      _ ≤ ((2 * ε * aux_sym_5427) * aux_sym_5427 ^ 3) * v ^ 145 := by gcongr
      _ = 2 * ε * (aux_sym_5427 ^ 4 * v ^ (4 + 141)) := by ring
      _ = 2 * ε * v ^ 141 := by rw [r]
      _ ≤ 2 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (aux_sym_10539 85 141 (by norm_num)) (by linarith)
  have aux_sym_7311 : β * (ny + 1) * v ^ 240 ≤ 4 * ε * v ^ 85 := by
    calc β * (ny + 1) * v ^ 240 ≤ (2 * ε * aux_sym_5427) * (2 * aux_sym_5427 ^ 3) * v ^ 240 := by gcongr
      _ = 4 * ε * (aux_sym_5427 ^ 4 * v ^ (4 + 236)) := by ring
      _ = 4 * ε * v ^ 236 := by rw [r]
      _ ≤ 4 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (aux_sym_10539 85 236 (by norm_num)) (by linarith)
  have aux_sym_2758 : β * Or / (k * aux_sym_998 ^ 2) ≤ 50 * ε * v ^ 85 := by
    calc β * Or / (k * aux_sym_998 ^ 2) ≤ 25 * β * v ^ 180 := aux_sym_7296
      _ ≤ 25 * (2 * ε * aux_sym_5427) * v ^ 180 := by gcongr
      _ = 50 * ε * (aux_sym_5427 ^ 1 * v ^ (1 + 179)) := by ring
      _ = 50 * ε * v ^ 179 := by rw [r]
      _ ≤ 50 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (aux_sym_10539 85 179 (by norm_num)) (by linarith)
  have g : 4 * v ^ 270 + √(2 * Or / k) / aux_sym_998 ≤ 12 * v ^ 90 := by
    have := aux_sym_10539 90 270 (by norm_num); linarith
  have aux_sym_2110 : t * h_step_46425 * (4 * v ^ 270 + √(2 * Or / k) / aux_sym_998) ≤ 24 * ε * v ^ 85 := by
    calc t * h_step_46425 * (4 * v ^ 270 + √(2 * Or / k) / aux_sym_998) ≤ (2 * ε * aux_sym_5427 ^ 4) * aux_sym_5427 * (12 * v ^ 90) := by
          gcongr
      _ = 24 * ε * (aux_sym_5427 ^ 5 * v ^ (5 + 85)) := by ring
      _ = 24 * ε * v ^ 85 := by rw [r]
  have eg : ε ^ 2 * ((ny + 1) * v ^ 240) ≤ 2 * ε ^ 2 * v ^ 85 := by
    calc ε ^ 2 * ((ny + 1) * v ^ 240) ≤ ε ^ 2 * ((2 * aux_sym_5427 ^ 3) * v ^ 240) := by gcongr
      _ = 2 * ε ^ 2 * (aux_sym_5427 ^ 3 * v ^ (3 + 237)) := by ring
      _ = 2 * ε ^ 2 * v ^ 237 := by rw [r]
      _ ≤ 2 * ε ^ 2 * v ^ 85 := mul_le_mul_of_nonneg_left (aux_sym_10539 85 237 (by norm_num)) (by positivity)
  have hI : 20 * β * v ^ 600 + Or / (k * aux_sym_998) + lo * aux_sym_3172 + β * (ny + 1) * v ^ 240 + β * Or / (k * aux_sym_998 ^ 2) +
      t * h_step_46425 * (4 * v ^ 270 + √(2 * Or / k) / aux_sym_998) ≤ 170 * ε * v ^ 85 := by linarith
  have hI2 := mul_le_mul_of_nonneg_left hI (by linarith : (0 : ℝ) ≤ 2 * ε)
  have h_step_38136 : v ^ 3 ≤ 1 / 1000000 := by
    calc v ^ 3 ≤ (1 / 100) ^ 3 := pow_le_pow_left₀ aux_sym_10642.le hv1 3
      _ = 1 / 1000000 := by norm_num
  have hX : ε ^ 2 * ((ny + 1) * v ^ 240) + 2 * ε * (20 * β * v ^ 600 + Or / (k * aux_sym_998) + lo * aux_sym_3172 +
      β * (ny + 1) * v ^ 240 + β * Or / (k * aux_sym_998 ^ 2) + t * h_step_46425 * (4 * v ^ 270 + √(2 * Or / k) / aux_sym_998)) ≤
      (ε * v ^ 41) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 342 * v ^ 3 ≤ 1) (by positivity : 0 ≤ ε ^ 2 * v ^ 82)
    linarith
  have hs := Real.sqrt_le_sqrt hX
  rw [Real.sqrt_sq (by positivity)] at hs
  have aux_sym_448 : h_step_9067 * √(ε ^ 2 * ((ny + 1) * v ^ 240) + 2 * ε * (20 * β * v ^ 600 + Or / (k * aux_sym_998) + lo * aux_sym_3172 +
      β * (ny + 1) * v ^ 240 + β * Or / (k * aux_sym_998 ^ 2) + t * h_step_46425 * (4 * v ^ 270 + √(2 * Or / k) / aux_sym_998))) ≤
      2 * ε * v ^ 38 := by
    calc _ ≤ (2 * aux_sym_5427 ^ 3) * (ε * v ^ 41) := mul_le_mul h_step_36423 hs (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * ε * (aux_sym_5427 ^ 3 * v ^ (3 + 38)) := by ring
      _ = 2 * ε * v ^ 38 := by rw [r]
  have S1 : t * aux_sym_3172 ≤ 2 * ε * v ^ 85 := by
    calc t * aux_sym_3172 ≤ (2 * ε * aux_sym_5427 ^ 4) * v ^ 145 := mul_le_mul ht' h_step_49510 h_step_25036 (by positivity)
      _ = 2 * ε * (aux_sym_5427 ^ 4 * v ^ (4 + 141)) := by ring
      _ = 2 * ε * v ^ 141 := by rw [r]
      _ ≤ 2 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (aux_sym_10539 85 141 (by norm_num)) (by linarith)
  have aux_sym_9301 : 4 * v ^ 270 * (t * h_step_46425 + ε * ny) ≤ 12 * ε * v ^ 85 := by
    have h5 : aux_sym_5427 ^ 3 ≤ aux_sym_5427 ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc 4 * v ^ 270 * (t * h_step_46425 + ε * ny) ≤ 4 * v ^ 270 * ((2 * ε * aux_sym_5427 ^ 4) * aux_sym_5427 + ε * aux_sym_5427 ^ 5) := by
          gcongr
          exact hny.trans h5
      _ = 12 * ε * (aux_sym_5427 ^ 5 * v ^ (5 + 265)) := by ring
      _ = 12 * ε * v ^ 265 := by rw [r]
      _ ≤ 12 * ε * v ^ 85 := mul_le_mul_of_nonneg_left (aux_sym_10539 85 265 (by norm_num)) (by linarith)
  have h_step_25985 : v ^ 85 ≤ v ^ 38 := aux_sym_10539 38 85 (by norm_num)
  have h7 : v ^ 7 ≤ 1 / 100 := by
    calc v ^ 7 ≤ v ^ 1 := aux_sym_10539 1 7 (by norm_num)
      _ ≤ 1 / 100 := by simpa using hv1
  have hfin : 56 * v ^ 38 ≤ v ^ 31 := by
    have := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ v ^ 31)
    have : (0 : ℝ) ≤ v ^ 31 := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left h_step_25985 hε0.le
  have := mul_le_mul_of_nonneg_left hfin hε0.le
  linarith

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs4051
