module

public import Mathlib

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs4377

theorem aux_sym_6813 (aux_sym_7491 : ℝ) {k aux_sym_7579 a H : ℕ} (hk : 1 ≤ k) (h_step_12408 : 1 ≤ aux_sym_7579) (ha : 1 ≤ a) (hH : 1 ≤ H) {SL : ℝ}
    (aux_sym_9614 : SL ≤ k * (k * Real.log (2 * H))) :
    (k * (2 * aux_sym_7579 : ℕ) ^ 2 * Real.log 4 + aux_sym_7491 * (k * (2 * aux_sym_7579) : ℕ) * Real.log (2 * (k * (2 * aux_sym_7579) : ℕ))) +
        Real.log a * (k * aux_sym_7579) + 2 * (2 * aux_sym_7579 : ℕ) * SL +
        2 * Real.log (Real.exp 1 * k) * ((2 * aux_sym_7579 : ℕ) * ((k * (2 * aux_sym_7579)) : ℕ)) ≤
      (max aux_sym_7491 0 + 5) * k * (2 * aux_sym_7579 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
        (max aux_sym_7491 0 + 5) * k ^ 2 * (2 * aux_sym_7579 : ℕ) * Real.log (2 * a * H * k * (2 * aux_sym_7579 : ℕ)) := by
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_6142 : (0 : ℝ) < k := by linarith
  have h_step_2433 : (2 : ℝ) ≤ ((2 * aux_sym_7579 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * aux_sym_7579)
  have h_step_51620 : (aux_sym_7579 : ℝ) ≤ ((2 * aux_sym_7579 : ℕ) : ℝ) := by exact_mod_cast (by omega : aux_sym_7579 ≤ 2 * aux_sym_7579)
  have h_step_916 : (0 : ℝ) ≤ aux_sym_7579 := by positivity
  have h_step_45970 : (((k * (2 * aux_sym_7579)) : ℕ) : ℝ) = k * ((2 * aux_sym_7579 : ℕ) : ℝ) := by push_cast; ring
  have aux_sym_4153 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h_step_6656 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set R : ℝ := ((2 * aux_sym_7579 : ℕ) : ℝ) with hR
  set L1 := Real.log (Real.exp 1 * k) with h_step_13753
  set L2 := Real.log (2 * a * H * k * R) with h_step_37994
  have h_step_53081 : (1 : ℝ) ≤ k * R := one_le_mul_of_one_le_of_one_le aux_sym_6640 (by linarith)
  have h_step_52246 : (1 : ℝ) ≤ H * (k * R) := one_le_mul_of_one_le_of_one_le h_step_6656 h_step_53081
  have h_step_34892 : 2 * a * H * k * R = 2 * a * (H * (k * R)) := by ring
  have h_step_16172 : Real.log a ≤ L2 := Real.log_le_log (by linarith) (by rw [h_step_34892]; nlinarith)
  have h_step_14896 : Real.log (2 * H) ≤ L2 := by
    refine Real.log_le_log (by linarith) ?_
    have : 2 * a * H * k * R = (2 * H) * (a * (k * R)) := by ring
    rw [this]
    have h1 : (1 : ℝ) ≤ a * (k * R) := one_le_mul_of_one_le_of_one_le aux_sym_4153 h_step_53081
    nlinarith
  have h_step_49708 : Real.log (2 * (k * R)) ≤ L2 := by
    refine Real.log_le_log (by linarith) ?_
    have : 2 * a * H * k * R = (2 * (k * R)) * (a * H) := by ring
    rw [this]
    have h1 : (1 : ℝ) ≤ a * H := one_le_mul_of_one_le_of_one_le aux_sym_4153 h_step_6656
    nlinarith
  have h_step_32162 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hL2 : 0 ≤ L2 := h_step_32162.trans h_step_14896
  have h_step_8977 : 0 ≤ Real.log (2 * (k * R)) := Real.log_nonneg (by linarith)
  have aux_sym_9303 : 1 ≤ L1 := by
    rw [h_step_13753, Real.log_mul (Real.exp_pos 1).ne' aux_sym_6142.ne', Real.log_exp]
    linarith [Real.log_nonneg aux_sym_6640]
  have h_step_25706 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  rw [h_step_45970]
  have e2 : 2 * L1 * (R * (k * R)) = 2 * (k * R ^ 2 * L1) := by ring
  rw [e2]
  have g1 : k * R ^ 2 * Real.log 4 ≤ 3 * (k * R ^ 2 * L1) := by
    have := mul_le_mul_of_nonneg_left (h_step_25706.trans (by linarith : (3 : ℝ) ≤ 3 * L1))
      (by positivity : (0 : ℝ) ≤ k * R ^ 2)
    linarith
  have h_step_3248 : (k : ℝ) * R ≤ k ^ 2 * R := by
    have h : (k : ℝ) ≤ k ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right aux_sym_6142.le aux_sym_6640
    exact mul_le_mul_of_nonneg_right h (by linarith)
  have hx0 : 0 ≤ k * R * Real.log (2 * (k * R)) := mul_nonneg (by positivity) h_step_8977
  have hx1 : k * R * Real.log (2 * (k * R)) ≤ k ^ 2 * R * L2 := by
    have h1 := mul_le_mul_of_nonneg_left h_step_49708 (by positivity : (0 : ℝ) ≤ k * R)
    have h2 := mul_le_mul_of_nonneg_right h_step_3248 hL2
    linarith
  have g2 : aux_sym_7491 * (k * R) * Real.log (2 * (k * R)) ≤ max aux_sym_7491 0 * (k ^ 2 * R * L2) := by
    have h3 := mul_le_mul_of_nonneg_right (le_max_left aux_sym_7491 0) hx0
    have h4 := mul_le_mul_of_nonneg_left hx1 (le_max_right aux_sym_7491 0)
    linarith
  have aux_sym_8244 : Real.log a * (k * aux_sym_7579) ≤ k ^ 2 * R * L2 := by
    have h1 : (k : ℝ) * aux_sym_7579 ≤ k ^ 2 * R := (mul_le_mul_of_nonneg_left h_step_51620 aux_sym_6142.le).trans h_step_3248
    have := mul_le_mul h_step_16172 h1 (by positivity) hL2
    linarith
  have aux_sym_10718 : 2 * R * SL ≤ 2 * (k ^ 2 * R * L2) := by
    have h1 : SL ≤ k ^ 2 * L2 := by
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_14896 aux_sym_6142.le) aux_sym_6142.le
      have e : (k : ℝ) * (k * L2) = k ^ 2 * L2 := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * R)
    linarith
  have aux_sym_1654 : 0 ≤ max aux_sym_7491 0 * (k * R ^ 2 * L1) := mul_nonneg (le_max_right _ _) (by positivity)
  have aux_sym_4651 : 0 ≤ k ^ 2 * R * L2 := mul_nonneg (by positivity) hL2
  linarith

end aux_sym_10207.aux_sym_4778.AuxNs4377
