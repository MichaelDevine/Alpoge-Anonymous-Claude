module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart16

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

theorem core_arithmetic_lt_lem_600 {d : ℕ} (hd : 1 ≤ d) {X : ℝ} (hX : 10 ^ 50 * d ≤ X) {p : ℕ}
    (hp : X ^ (640 * d) < p) : X ^ (65 * d) * log p ^ (8 * d + 3) < (p : ℝ) ^ (1 / 4 : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hX1 : 1 ≤ X := by
    have h_le_hyp_7904 : (1 : ℝ) ≤ 10 ^ 50 := by norm_num
    nlinarith
  have h_step_hyp_61424 : 0 ≤ X := by linarith
  have h_le_hyp_15196 : 1 ≤ X ^ (640 * d) := one_le_pow₀ hX1
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) ≤ p := by linarith
  set q : ℝ := (p : ℝ) ^ (1 / 8 : ℝ) with hq
  have polynomial_rings_eq_lem_1442 : 0 < q := Real.rpow_pos_of_pos (by linarith) _
  have h_le_hyp_11334 : q ^ 8 = p := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0]
    norm_num
  have h_step_hyp_62548 : X ^ (80 * d) < q := by
    refine lt_of_pow_lt_pow_left₀ 8 polynomial_rings_eq_lem_1442.le ?_
    rw [h_le_hyp_11334, ← pow_mul]
    have h : 80 * d * 8 = 640 * d := by ring
    rw [h]
    exact hp
  have diff_on_diff_exists_lem_8 := core_arithmetic_le_lem_1446 hp1 (8 * d + 3)
  rw [← hq] at diff_on_diff_exists_lem_8
  have hc : (8 * ((8 * d + 3 : ℕ) : ℝ)) ≤ X := by
    push_cast
    have h_le_hyp_7904 : (88 : ℝ) ≤ 10 ^ 50 := by norm_num
    nlinarith
  have hc0 : (0 : ℝ) ≤ 8 * ((8 * d + 3 : ℕ) : ℝ) := by positivity
  have h_subset_hyp_160 : (8 * ((8 * d + 3 : ℕ) : ℝ)) ^ (8 * d + 3) ≤ X ^ (11 * d) :=
    (pow_le_pow_left₀ hc0 hc _).trans (pow_le_pow_right₀ hX1 (by omega))
  have h_log_hyp_218 : log p ^ (8 * d + 3) ≤ X ^ (11 * d) * q :=
    diff_on_diff_exists_lem_8.trans (mul_le_mul_of_nonneg_right h_subset_hyp_160 polynomial_rings_eq_lem_1442.le)
  have h_norm_lt_hyp_22 : X ^ (65 * d) * X ^ (11 * d) ≤ X ^ (80 * d) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hX1 (by omega)
  have hq4 : (p : ℝ) ^ (1 / 4 : ℝ) = q * q := by
    rw [hq, ← Real.rpow_add (by linarith)]
    norm_num
  rw [hq4]
  calc X ^ (65 * d) * log p ^ (8 * d + 3) ≤ X ^ (65 * d) * (X ^ (11 * d) * q) :=
        mul_le_mul_of_nonneg_left h_log_hyp_218 (pow_nonneg h_step_hyp_61424 _)
    _ = X ^ (65 * d) * X ^ (11 * d) * q := by ring
    _ ≤ X ^ (80 * d) * q := mul_le_mul_of_nonneg_right h_norm_lt_hyp_22 polynomial_rings_eq_lem_1442.le
    _ < q * q := mul_lt_mul_of_pos_right h_step_hyp_62548 polynomial_rings_eq_lem_1442

end Corollaries
