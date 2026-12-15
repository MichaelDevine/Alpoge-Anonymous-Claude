module
public import Proofs.AbelianHeights.CorollariesAbelianHeights272
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart16

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

theorem core_arithmetic_lt_lem_818 {c γ d : ℕ} (hd : 1 ≤ d) {κ a t : ℝ} (hκ₁ : 1 ≤ κ)
    (hκ : κ < 6 / 5) (ha : 0 ≤ a) (ht : 0 ≤ t) {p : ℕ} (hp : abelianHeightsDef_272 c γ d κ a < p)
    (hH : t + 1 ≤ 200 * (1 + a) * log p / (1 - 5 * κ / 6)) : (c : ℝ) * (d + t) ^ γ < p := by
  unfold abelianHeightsDef_272 at hp
  have h_lt_hyp_1032 : 0 < 1 - 5 * κ / 6 := by linarith
  set η : ℝ := 1 - 5 * κ / 6 with hη
  set Y : ℝ := (1 + a) / η with hY
  have h_le_hyp_11368 : 1 ≤ Y := by
    rw [hY, le_div_iff₀ h_lt_hyp_1032]
    linarith
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_le_hyp_8336 : (0 : ℝ) ≤ γ := Nat.cast_nonneg γ
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  set B : ℝ := d * (γ + 1) * (1 + a) / η with hB
  have val_fld_1154 : B = d * (γ + 1) * Y := by rw [hB, hY]; ring
  have hB1 : 1 ≤ B := by
    rw [val_fld_1154]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le core_arithmetic_eq_lem_3242 (by linarith)) h_le_hyp_11368
  set Z : ℝ := 10 ^ 50 * (c + 1) * B ^ 2 with IsConvexMeasureExistsPred82
  have hp' : Z ^ (8 * (γ + 1)) < p := hp
  clear_value η Y B Z
  have h_nat_deg_eq_hyp_30 : B ≤ (c + 1) * B ^ 2 := by
    nlinarith [mul_nonneg hc0 (sq_nonneg B), mul_nonneg (by linarith : (0 : ℝ) ≤ B)
      (by linarith : (0 : ℝ) ≤ B - 1)]
  have h_disjoint_hyp_40 : 10 ^ 50 * B ≤ Z := by
    rw [IsConvexMeasureExistsPred82, mul_assoc]
    exact mul_le_mul_of_nonneg_left h_nat_deg_eq_hyp_30 (by norm_num)
  have val_fld_588 : 1 ≤ Z := by nlinarith
  have h_eq_hyp_2230 : (c : ℝ) ≤ Z := by
    have h1 : 1 ≤ 10 ^ 50 * B ^ 2 := by nlinarith
    calc (c : ℝ) ≤ (c + 1) * 1 := by linarith
      _ ≤ (c + 1) * (10 ^ 50 * B ^ 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = Z := by rw [IsConvexMeasureExistsPred82]; ring
  have h_step_hyp_16092 : Z ≤ Z ^ (8 * (γ + 1)) := le_self_pow₀ val_fld_588 (by omega)
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hL : 1 ≤ log p := by
    rw [Real.le_log_iff_exp_le hp0]
    have h3 : (3 : ℝ) ≤ 10 ^ 50 * B := by nlinarith
    linarith [Real.exp_one_lt_d9]
  set q : ℝ := (p : ℝ) ^ (1 / 8 : ℝ) with hq
  have polynomial_rings_eq_lem_774 : 1 ≤ q := Real.one_le_rpow hp1 (by norm_num)
  have polynomial_rings_eq_lem_1442 : 0 < q := by linarith
  have h_le_hyp_11334 : q ^ 8 = p := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    norm_num
  clear_value q
  have h_step_hyp_58618 : Z ^ (γ + 1) < q := by
    refine lt_of_pow_lt_pow_left₀ 8 polynomial_rings_eq_lem_1442.le ?_
    rw [h_le_hyp_11334, ← pow_mul, mul_comm]
    exact hp'
  have diff_on_diff_exists_lem_8 := core_arithmetic_le_lem_1446 hp1 γ
  rw [← hq] at diff_on_diff_exists_lem_8
  set L : ℝ := log p with h_log_abs_hyp_20
  clear_value L
  have ht' : t ≤ 200 * Y * L := by
    have h : 200 * (1 + a) * L / η = 200 * Y * L := by rw [hY]; ring
    linarith
  have h_le_hyp_12244 : 1 ≤ Y * L := one_le_mul_of_one_le_of_one_le h_le_hyp_11368 hL
  have hdt : (d : ℝ) + t ≤ 201 * d * Y * L := by
    have h1 : (d : ℝ) ≤ d * (Y * L) := le_mul_of_one_le_right (by linarith) h_le_hyp_12244
    have h2 : Y * L ≤ d * (Y * L) := le_mul_of_one_le_left (by linarith) core_arithmetic_eq_lem_3242
    nlinarith
  have prop_fld_1538 : 0 ≤ 201 * d * Y := by positivity
  have deriv_coeff_nat_deg_le_lem_6 : ((d : ℝ) + t) ^ γ ≤ (201 * d * Y) ^ γ * L ^ γ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hdt γ
  have h_le_hyp_7514 : 201 * d * Y * (8 * γ) ≤ Z := by
    have h : 201 * d * Y * (8 * γ) ≤ 1608 * B := by
      rw [val_fld_1154]
      have h_step_hyp_55956 : 0 ≤ (d : ℝ) * Y := by positivity
      nlinarith
    have h' : 1608 * B ≤ 10 ^ 50 * B := by nlinarith
    linarith
  have h_le_hyp_7552 : (201 * d * Y) ^ γ * (8 * γ) ^ γ ≤ Z ^ γ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h_le_hyp_7514 γ
  have hdt' : ((d : ℝ) + t) ^ γ ≤ Z ^ γ * q := by
    calc ((d : ℝ) + t) ^ γ ≤ (201 * d * Y) ^ γ * L ^ γ := deriv_coeff_nat_deg_le_lem_6
      _ ≤ (201 * d * Y) ^ γ * ((8 * γ) ^ γ * q) :=
          mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (pow_nonneg prop_fld_1538 _)
      _ = (201 * d * Y) ^ γ * (8 * γ) ^ γ * q := by ring
      _ ≤ Z ^ γ * q := mul_le_mul_of_nonneg_right h_le_hyp_7552 polynomial_rings_eq_lem_1442.le
  have h_step_hyp_62604 : q * q ≤ (p : ℝ) := by
    rw [← h_le_hyp_11334, ← pow_two]
    exact pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by norm_num)
  calc (c : ℝ) * (d + t) ^ γ ≤ c * (Z ^ γ * q) := mul_le_mul_of_nonneg_left hdt' hc0
    _ ≤ Z * (Z ^ γ * q) := mul_le_mul_of_nonneg_right h_eq_hyp_2230 (by positivity)
    _ = Z ^ (γ + 1) * q := by ring
    _ < q * q := mul_lt_mul_of_pos_right h_step_hyp_58618 polynomial_rings_eq_lem_1442
    _ ≤ p := h_step_hyp_62604

end Corollaries
