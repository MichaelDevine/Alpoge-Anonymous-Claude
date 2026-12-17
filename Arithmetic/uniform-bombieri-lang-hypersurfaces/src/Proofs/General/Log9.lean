module
public import Proofs.General.LogLe18

@[expose] public section

namespace AuxNs3019.AuxNs273

open Real

theorem of_log_lem_2 {p A d h : ℝ} (hd : 1 ≤ d) (hA : 10 ^ 30 * d ^ 7 ≤ A) (hp : A ^ 600 < p)
    (hh : 0 ≤ h) (hbound : h ≤ 10 ^ 6 * A * d ^ 3 * log p ^ 2)
    (himage : p ≤ 10 ^ 700 * (d + h) ^ 120) : False := by
  obtain ⟨h_step_34892, aux_sym_9303, h_step_30974, -⟩ := log_le_lem_27 hd hA hp
  have hp0 : 0 < p := lt_trans (by positivity) h_step_34892
  set q : ℝ := p ^ (1 / 1200 : ℝ) with h_step_34025
  have aux_sym_2439 : 0 < q := rpow_pos_of_pos hp0 _
  have hqp : q ^ 1200 = p := by
    rw [h_step_34025, ← rpow_natCast, ← rpow_mul hp0.le]
    norm_num
  have h_step_46590 : (10 : ℝ) ^ 15 < q := by
    refine lt_of_pow_lt_pow_left₀ 1200 aux_sym_2439.le ?_
    rw [← pow_mul, hqp]
    exact h_step_34892
  have h_step_56180 : d ^ 3 ≤ d ^ 7 := pow_le_pow_right₀ hd (by norm_num)
  have h_step_33361 : d ≤ d ^ 7 := le_self_pow₀ hd (by norm_num)
  have h_step_39386 : d ^ 7 ≤ A := by
    have h1 : 1 ≤ d ^ 7 := one_le_pow₀ hd
    nlinarith
  have hA1 : 1 ≤ A := le_trans (one_le_pow₀ hd) h_step_39386
  have h_step_37499 : A ^ 2 < q ^ 4 := by
    refine lt_of_pow_lt_pow_left₀ 300 (by positivity) ?_
    calc (A ^ 2) ^ 300 = A ^ 600 := by ring
      _ < p := hp
      _ = q ^ 1200 := hqp.symm
      _ = (q ^ 4) ^ 300 := by ring
  have h_step_14704 : 0 ≤ log p := by linarith
  have h_step_40752 : 1 ≤ log p ^ 2 := one_le_pow₀ aux_sym_9303
  have h_step_49554 : d ≤ A ^ 2 * log p ^ 2 := by
    have h_step_41257 : A ≤ A ^ 2 := by nlinarith
    have hA2 : A ^ 2 ≤ A ^ 2 * log p ^ 2 := le_mul_of_one_le_right (by positivity) h_step_40752
    linarith
  have h_step_37103 : h ≤ 10 ^ 6 * (A ^ 2 * log p ^ 2) := by
    calc h ≤ 10 ^ 6 * A * d ^ 3 * log p ^ 2 := hbound
      _ ≤ 10 ^ 6 * A * A * log p ^ 2 := by gcongr; linarith
      _ = 10 ^ 6 * (A ^ 2 * log p ^ 2) := by ring
  have h_step_9267 : A ^ 2 * log p ^ 2 ≤ 1440000 * q ^ 6 := by
    calc A ^ 2 * log p ^ 2 ≤ q ^ 4 * (1200 * q) ^ 2 :=
          mul_le_mul h_step_37499.le (pow_le_pow_left₀ h_step_14704 h_step_30974 2) (by positivity) (by positivity)
      _ = 1440000 * q ^ 6 := by ring
  have hX : d + h ≤ 10 ^ 13 * q ^ 6 := by
    have h_step_1656 : 0 ≤ q ^ 6 := by positivity
    nlinarith
  have h_step_17066 : q ^ 480 * q ^ 720 ≤ (10 ^ 700 * (10 ^ 13) ^ 120) * q ^ 720 := by
    calc q ^ 480 * q ^ 720 = p := by rw [← pow_add, hqp]
      _ ≤ 10 ^ 700 * (d + h) ^ 120 := himage
      _ ≤ 10 ^ 700 * (10 ^ 13 * q ^ 6) ^ 120 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hX 120) (by positivity)
      _ = (10 ^ 700 * (10 ^ 13) ^ 120) * q ^ 720 := by rw [mul_pow, ← pow_mul q, mul_assoc]
  have h_step_43987 : q ^ 480 ≤ 10 ^ 700 * (10 ^ 13) ^ 120 :=
    le_of_mul_le_mul_right h_step_17066 (by positivity)
  have aux_sym_8976 : ((10 : ℝ) ^ 15) ^ 480 < q ^ 480 := pow_lt_pow_left₀ h_step_46590 (by positivity) (by norm_num)
  have hcmp : (10 : ℝ) ^ 700 * (10 ^ 13) ^ 120 ≤ ((10 : ℝ) ^ 15) ^ 480 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact lt_irrefl _ ((h_step_43987.trans hcmp).trans_lt aux_sym_8976)

end AuxNs3019.AuxNs273
