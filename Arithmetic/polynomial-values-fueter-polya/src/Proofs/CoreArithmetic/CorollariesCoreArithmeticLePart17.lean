module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticPred94Part3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

theorem core_arithmetic_le_lem_1804 {η q h L S : ℝ} (hη : 0 < η) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hq : 10 ^ 40 * (L ^ 3 + 1) ≤ η * q) (hS : q * S ≤ 10 ^ 36 * (h + L ^ 3)) :
    S ≤ η / 10 ^ 4 * (h + 1) := by
  have h_le_hyp_8588 : 0 < η * q := lt_of_lt_of_le (by positivity) hq
  have polynomial_rings_eq_lem_1442 : 0 < q := pos_of_mul_pos_right h_le_hyp_8588 hη.le
  have val_fld_4420 : 0 ≤ L ^ 3 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ polynomial_rings_eq_lem_1442
  have h1 : q * (S * 10 ^ 4) ≤ 10 ^ 40 * (h + L ^ 3) := by nlinarith
  have h2 : h + L ^ 3 ≤ (L ^ 3 + 1) * (h + 1) := by nlinarith
  have h3 : 10 ^ 40 * ((L ^ 3 + 1) * (h + 1)) ≤ η * q * (h + 1) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hq (by linarith)
  nlinarith

theorem core_arithmetic_le_lem_4510 {κ : ℝ} (hκ₁ : 1 ≤ κ) (hκ : κ < 6 / 5) :
    κ * (5 / 6 + 2 / ⌈8 / (1 - 5 * κ / 6)⌉₊ + 2 * ((1 - 5 * κ / 6) / 10 ^ 4)) ≤
      1 - 3 * (1 - 5 * κ / 6) / 5 := by
  set η : ℝ := 1 - 5 * κ / 6 with h_deg_mem_hyp_2
  have h_lt_hyp_1032 : 0 < η := by rw [h_deg_mem_hyp_2]; linarith
  set M : ℕ := ⌈8 / η⌉₊ with h_log_hyp_324
  have hM : 8 / η ≤ (M : ℝ) := Nat.le_ceil _
  have h_le_hyp_6180 : 8 ≤ (M : ℝ) * η := (div_le_iff₀ h_lt_hyp_1032).mp hM
  have h_lt_hyp_2154 : 0 < (M : ℝ) := by
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith
  have ht : (2 : ℝ) / M ≤ η / 4 := by
    rw [div_le_iff₀ h_lt_hyp_2154]
    nlinarith
  have h_le_hyp_5262 : 0 ≤ κ := by linarith
  have linear_recurrence_eq_lem_486 : κ * (2 / M) ≤ κ * (η / 4) := mul_le_mul_of_nonneg_left ht h_le_hyp_5262
  have linear_recurrence_eq_lem_500 : κ * (η / 4) ≤ 6 / 5 * (η / 4) :=
    mul_le_mul_of_nonneg_right hκ.le (by positivity)
  have linear_recurrence_eq_lem_320 : κ * (2 * (η / 10 ^ 4)) ≤ 6 / 5 * (2 * (η / 10 ^ 4)) :=
    mul_le_mul_of_nonneg_right hκ.le (by positivity)
  rw [mul_add, mul_add]
  linarith

theorem core_arithmetic_le_of_prime_lem_4 {p : ℕ} (hp : p.Prime) {η : ℝ} (hη : η ≤ 1)
    (h : 10 ^ 40 * (log p ^ 3 + 1) ≤ η * (p : ℝ) ^ (1 / 4 : ℝ)) : 1 ≤ log p := by
  have hp2 : 2 ≤ p := hp.two_le
  rcases hp2.eq_or_lt with h2 | h3
  · exfalso
    have hp' : (p : ℝ) = 2 := by exact_mod_cast h2.symm
    have diff_on_diff_exists_lem_8 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by rw [hp']; norm_num)
    have h_log_le_hyp_354 : 0 ≤ log (p : ℝ) ^ 3 := by positivity
    have hr : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le (x := (p : ℝ)) (by rw [hp']; norm_num)
        (show (1 / 4 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have hr0 : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hle : η * (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
      mul_le_of_le_one_left hr0 hη
    nlinarith
  · have h_eq_hyp_9622 : (3 : ℝ) ≤ p := by exact_mod_cast h3
    rw [Real.le_log_iff_exp_le (by    linarith)]
    linarith [Real.exp_one_lt_d9]

theorem log_lt_lem_12 : log (1728 : ℝ) < 8 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (2.7 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  have deriv_coeff_nat_deg_le_lem_6 : (2.7 : ℝ) ^ 8 < exp 1 ^ 8 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have h_dvd_hyp_98 : exp 1 ^ 8 = exp 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [← h_dvd_hyp_98]
  linarith [show (1728 : ℝ) < 2.7 ^ 8 by norm_num]

end Corollaries
