module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank12
public import Proofs.NumberField.NumberFieldExpLogLe3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

theorem lt_of_log_lem_8 {c γ d : ℕ} (hd : 1 ≤ d) {κ a t : ℝ} (hκ₁ : 1 ≤ κ)
    (hκ : κ < 6 / 5) (ha : 0 ≤ a) (ht : 0 ≤ t) {p : ℕ} (hp : auxDef_3976 c γ d κ a < p)
    (hH : t + 1 ≤ 200 * (1 + a) * log p / (1 - 5 * κ / 6)) : (c : ℝ) * (d + t) ^ γ < p := by
  unfold auxDef_3976 at hp
  have h_step_25833 : 0 < 1 - 5 * κ / 6 := by linarith
  set η : ℝ := 1 - 5 * κ / 6 with hη
  set Y : ℝ := (1 + a) / η with hY
  have h_step_40752 : 1 ≤ Y := by
    rw [hY, le_div_iff₀ h_step_25833]
    linarith
  have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_step_29846 : (0 : ℝ) ≤ γ := Nat.cast_nonneg γ
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  set B : ℝ := d * (γ + 1) * (1 + a) / η with hB
  have aux_sym_2192 : B = d * (γ + 1) * Y := by rw [hB, hY]; ring
  have hB1 : 1 ≤ B := by
    rw [aux_sym_2192]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le aux_sym_1538 (by linarith)) h_step_40752
  set Z : ℝ := 10 ^ 50 * (c + 1) * B ^ 2 with aux_sym_5944
  have hp' : Z ^ (8 * (γ + 1)) < p := hp
  clear_value η Y B Z
  have h_step_45557 : B ≤ (c + 1) * B ^ 2 := by
    nlinarith [mul_nonneg hc0 (sq_nonneg B), mul_nonneg (by linarith : (0 : ℝ) ≤ B)
      (by linarith : (0 : ℝ) ≤ B - 1)]
  have h_step_50309 : 10 ^ 50 * B ≤ Z := by
    rw [aux_sym_5944, mul_assoc]
    exact mul_le_mul_of_nonneg_left h_step_45557 (by norm_num)
  have aux_sym_1266 : 1 ≤ Z := by nlinarith
  have h_step_12891 : (c : ℝ) ≤ Z := by
    have h1 : 1 ≤ 10 ^ 50 * B ^ 2 := by nlinarith
    calc (c : ℝ) ≤ (c + 1) * 1 := by linarith
      _ ≤ (c + 1) * (10 ^ 50 * B ^ 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = Z := by rw [aux_sym_5944]; ring
  have h_step_14199 : Z ≤ Z ^ (8 * (γ + 1)) := le_self_pow₀ aux_sym_1266 (by omega)
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hL : 1 ≤ log p := by
    rw [Real.le_log_iff_exp_le hp0]
    have h3 : (3 : ℝ) ≤ 10 ^ 50 * B := by nlinarith
    linarith [Real.exp_one_lt_d9]
  set q : ℝ := (p : ℝ) ^ (1 / 8 : ℝ) with hq
  have aux_sym_1386 : 1 ≤ q := Real.one_le_rpow hp1 (by norm_num)
  have aux_sym_2439 : 0 < q := by linarith
  have h_step_40633 : q ^ 8 = p := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    norm_num
  clear_value q
  have h_step_51894 : Z ^ (γ + 1) < q := by
    refine lt_of_pow_lt_pow_left₀ 8 aux_sym_2439.le ?_
    rw [h_step_40633, ← pow_mul, mul_comm]
    exact hp'
  have aux_sym_5417 := log_le_lem_168 hp1 γ
  rw [← hq] at aux_sym_5417
  set L : ℝ := log p with h_step_47527
  clear_value L
  have ht' : t ≤ 200 * Y * L := by
    have h : 200 * (1 + a) * L / η = 200 * Y * L := by rw [hY]; ring
    linarith
  have h_step_44003 : 1 ≤ Y * L := one_le_mul_of_one_le_of_one_le h_step_40752 hL
  have hdt : (d : ℝ) + t ≤ 201 * d * Y * L := by
    have h1 : (d : ℝ) ≤ d * (Y * L) := le_mul_of_one_le_right (by linarith) h_step_44003
    have h2 : Y * L ≤ d * (Y * L) := le_mul_of_one_le_left (by linarith) aux_sym_1538
    nlinarith
  have aux_sym_7333 : 0 ≤ 201 * d * Y := by positivity
  have aux_sym_5406 : ((d : ℝ) + t) ^ γ ≤ (201 * d * Y) ^ γ * L ^ γ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hdt γ
  have h_step_26855 : 201 * d * Y * (8 * γ) ≤ Z := by
    have h : 201 * d * Y * (8 * γ) ≤ 1608 * B := by
      rw [aux_sym_2192]
      have h_step_49554 : 0 ≤ (d : ℝ) * Y := by positivity
      nlinarith
    have h' : 1608 * B ≤ 10 ^ 50 * B := by nlinarith
    linarith
  have h_step_27009 : (201 * d * Y) ^ γ * (8 * γ) ^ γ ≤ Z ^ γ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h_step_26855 γ
  have hdt' : ((d : ℝ) + t) ^ γ ≤ Z ^ γ * q := by
    calc ((d : ℝ) + t) ^ γ ≤ (201 * d * Y) ^ γ * L ^ γ := aux_sym_5406
      _ ≤ (201 * d * Y) ^ γ * ((8 * γ) ^ γ * q) :=
          mul_le_mul_of_nonneg_left aux_sym_5417 (pow_nonneg aux_sym_7333 _)
      _ = (201 * d * Y) ^ γ * (8 * γ) ^ γ * q := by ring
      _ ≤ Z ^ γ * q := mul_le_mul_of_nonneg_right h_step_27009 aux_sym_2439.le
  have h_step_55426 : q * q ≤ (p : ℝ) := by
    rw [← h_step_40633, ← pow_two]
    exact pow_le_pow_right₀ aux_sym_1386 (by norm_num)
  calc (c : ℝ) * (d + t) ^ γ ≤ c * (Z ^ γ * q) := mul_le_mul_of_nonneg_left hdt' hc0
    _ ≤ Z * (Z ^ γ * q) := mul_le_mul_of_nonneg_right h_step_12891 (by positivity)
    _ = Z ^ (γ + 1) * q := by ring
    _ < q * q := mul_lt_mul_of_pos_right h_step_51894 aux_sym_2439
    _ ≤ p := h_step_55426

end AuxNs3019
