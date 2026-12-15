module
public import Proofs.CoreArithmetic.ConvexMeasureNs62CoreArithmeticLePart3

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Real

theorem core_arithmetic_not_lem {p A d h : ℝ} (hd : 1 ≤ d) (hA : 10 ^ 30 * d ^ 7 ≤ A) (hp : A ^ 600 < p)
    (hh : 0 ≤ h) (hbound : h ≤ 10 ^ 6 * A * d ^ 3 * log p ^ 2)
    (himage : p ≤ 10 ^ 700 * (d + h) ^ 120) : False := by
  obtain ⟨h_eq_hyp_6070, val_fld_5668, h_eq_hyp_5380, -⟩ := core_arithmetic_le_lem_366 hd hA hp
  have hp0 : 0 < p := lt_trans (by positivity) h_eq_hyp_6070
  set q : ℝ := p ^ (1 / 1200 : ℝ) with h_step_hyp_38540
  have polynomial_rings_eq_lem_1442 : 0 < q := rpow_pos_of_pos hp0 _
  have hqp : q ^ 1200 = p := by
    rw [h_step_hyp_38540, ← rpow_natCast, ← rpow_mul hp0.le]
    norm_num
  have h_lt_hyp_1932 : (10 : ℝ) ^ 15 < q := by
    refine lt_of_pow_lt_pow_left₀ 1200 polynomial_rings_eq_lem_1442.le ?_
    rw [← pow_mul, hqp]
    exact h_eq_hyp_6070
  have h_poly_hyp_102 : d ^ 3 ≤ d ^ 7 := pow_le_pow_right₀ hd (by norm_num)
  have h_step_hyp_37776 : d ≤ d ^ 7 := le_self_pow₀ hd (by norm_num)
  have h_le_hyp_11014 : d ^ 7 ≤ A := by
    have h1 : 1 ≤ d ^ 7 := one_le_pow₀ hd
    nlinarith
  have hA1 : 1 ≤ A := le_trans (one_le_pow₀ hd) h_le_hyp_11014
  have h_le_hyp_10526 : A ^ 2 < q ^ 4 := by
    refine lt_of_pow_lt_pow_left₀ 300 (by positivity) ?_
    calc (A ^ 2) ^ 300 = A ^ 600 := by ring
      _ < p := hp
      _ = q ^ 1200 := hqp.symm
      _ = (q ^ 4) ^ 300 := by ring
  have h_le_hyp_4022 : 0 ≤ log p := by linarith
  have h_le_hyp_11368 : 1 ≤ log p ^ 2 := one_le_pow₀ val_fld_5668
  have h_step_hyp_55956 : d ≤ A ^ 2 * log p ^ 2 := by
    have h_step_hyp_46682 : A ≤ A ^ 2 := by nlinarith
    have hA2 : A ^ 2 ≤ A ^ 2 * log p ^ 2 := le_mul_of_one_le_right (by positivity) h_le_hyp_11368
    linarith
  have h_le_hyp_10410 : h ≤ 10 ^ 6 * (A ^ 2 * log p ^ 2) := by
    calc h ≤ 10 ^ 6 * A * d ^ 3 * log p ^ 2 := hbound
      _ ≤ 10 ^ 6 * A * A * log p ^ 2 := by gcongr; linarith
      _ = 10 ^ 6 * (A ^ 2 * log p ^ 2) := by ring
  have h_step_hyp_10548 : A ^ 2 * log p ^ 2 ≤ 1440000 * q ^ 6 := by
    calc A ^ 2 * log p ^ 2 ≤ q ^ 4 * (1200 * q) ^ 2 :=
          mul_le_mul h_le_hyp_10526.le (pow_le_pow_left₀ h_le_hyp_4022 h_eq_hyp_5380 2) (by positivity) (by positivity)
      _ = 1440000 * q ^ 6 := by ring
  have hX : d + h ≤ 10 ^ 13 * q ^ 6 := by
    have h_lt_hyp_44 : 0 ≤ q ^ 6 := by positivity
    nlinarith
  have h_step_hyp_19300 : q ^ 480 * q ^ 720 ≤ (10 ^ 700 * (10 ^ 13) ^ 120) * q ^ 720 := by
    calc q ^ 480 * q ^ 720 = p := by rw [← pow_add, hqp]
      _ ≤ 10 ^ 700 * (d + h) ^ 120 := himage
      _ ≤ 10 ^ 700 * (10 ^ 13 * q ^ 6) ^ 120 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hX 120) (by positivity)
      _ = (10 ^ 700 * (10 ^ 13) ^ 120) * q ^ 720 := by rw [mul_pow, ← pow_mul q, mul_assoc]
  have h_le_hyp_12236 : q ^ 480 ≤ 10 ^ 700 * (10 ^ 13) ^ 120 :=
    le_of_mul_le_mul_right h_step_hyp_19300 (by positivity)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ((10 : ℝ) ^ 15) ^ 480 < q ^ 480 := pow_lt_pow_left₀ h_lt_hyp_1932 (by positivity) (by norm_num)
  have hcmp : (10 : ℝ) ^ 700 * (10 ^ 13) ^ 120 ≤ ((10 : ℝ) ^ 15) ^ 480 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact lt_irrefl _ ((h_le_hyp_12236.trans hcmp).trans_lt polynomial_rings_le_of_mvpoly_poly_lem_152)

end Corollaries.ConvexMeasureNs62
