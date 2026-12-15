import Proofs.CoreArithmetic.WittSubspaceNs1058Part2

namespace ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058

private lemma log_le_lem_1618 (n c : ℕ) (hc : 4 ≤ c)
    (hx : (n : ℝ) + 1 ≤ Real.logb 2 (Real.logb 2 (Real.logb 2 c))) :
    (AbcStatement.tower 2 n : ℝ) ≤ Real.log c := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have val_fld_5668 : (2 : ℝ) ≤ Real.logb 2 c := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hc0]
    norm_num
    exact_mod_cast hc
  have h_log_lt_hyp_22 : 0 < Real.logb 2 (Real.logb 2 c) := Real.logb_pos one_lt_two (by linarith)
  have h2 : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) ≤ Real.logb 2 (Real.logb 2 c) := by
    rw [← Real.le_logb_iff_rpow_le one_lt_two h_log_lt_hyp_22]
    push_cast
    exact hx
  rw [Real.rpow_natCast] at h2
  have h3 : (2 : ℝ) ^ (((2 ^ (n + 1) : ℕ) : ℝ)) ≤ Real.logb 2 c := by
    rw [← Real.le_logb_iff_rpow_le one_lt_two (by linarith)]
    push_cast
    exact h2
  rw [Real.rpow_natCast] at h3
  have hM : AbcStatement.tower 2 n = 2 ^ 2 ^ n := by simp [AbcStatement.tower]
  have hsq : (2 : ℝ) ^ 2 ^ (n + 1) = ((2 : ℝ) ^ 2 ^ n) ^ 2 := by
    rw [pow_succ, pow_mul]
  have hM2 : (2 : ℝ) ≤ (2 : ℝ) ^ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.one_le_two_pow)
  have diff_on_diff_exists_lem_8 : Real.log c = Real.log 2 * Real.logb 2 c := by
    rw [← Real.log_div_log]
    field_simp
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  rw [hM, diff_on_diff_exists_lem_8]
  push_cast
  rw [hsq] at h3
  nlinarith [mul_le_mul_of_nonneg_left h3 (le_of_lt (lt_trans (by norm_num) polynomial_rings_mem_of_mvpoly_poly_lem_170))]

theorem core_arithmetic_lt_lem_258 : IsCoreArithmeticExistsPred498 := by
  intro A C hA h_integral_hyp_2 a b c ha hb hab habc hc hx
  have hc1 : (1 : ℝ) < c := by exact_mod_cast (show 1 < c by omega)
  have h_log_hyp_482 : 0 < Real.log c := Real.log_pos hc1
  have h_log_le_hyp_538 : 0 ≤ Real.log (AbcStatement.naturalRadical (a * b * c)) := Real.log_natCast_nonneg _
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  set x := Real.logb 2 (Real.logb 2 (Real.logb 2 (c : ℝ))) with h_step_hyp_6264
  have hd : 0 < x - ((A + C + 1 : ℕ) : ℝ) := by linarith
  rw [le_div_iff₀ hd]
  set j := ⌊(x - C - 1) / A⌋₊ with h_step_hyp_56164
  have h_eq_hyp_322 : x - ((A + C + 1 : ℕ) : ℝ) < A * j := by
    have := (div_lt_iff₀ hA').1 (Nat.lt_floor_add_one ((x - C - 1) / A))
    push_cast
    linarith
  rcases lt_or_ge j 2 with hj | hj
  · have hj1 : (j : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hj
    have hxA : x - ((A + C + 1 : ℕ) : ℝ) ≤ A := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hxA h_log_hyp_482.le,
      mul_le_mul_of_nonneg_right (show Real.log c - Real.log
          (AbcStatement.naturalRadical (a * b * c)) ≤ Real.log c by linarith)
        hd.le]
  · obtain ⟨B, hB, hR⟩ := h_integral_hyp_2 j hj
    have hfl : (j : ℝ) ≤ (x - C - 1) / A := Nat.floor_le
        (div_nonneg (by push_cast at hx; linarith) hA'.le)
    have hn : ((A * j + C : ℕ) : ℝ) + 1 ≤ x := by
      have := (le_div_iff₀ hA').1 hfl
      push_cast
      linarith
    have h_log_le_hyp_456 : (B : ℝ) ≤ Real.log c :=
      le_trans (by exact_mod_cast hB) (log_le_lem_1618 (A * j + C) c hc hn)
    have hR' := hR a b c ha hb hab habc h_log_le_hyp_456
    have h_lt_hyp_1296 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have e : (1 - 1 / (j : ℝ)) * Real.log c * j = Real.log c * j - Real.log c := by
      field_simp
    have h_norm_hyp_46 : (Real.log c - Real.log (AbcStatement.naturalRadical (a * b * c))) * j < Real.log c := by
      nlinarith [mul_lt_mul_of_pos_right hR' h_lt_hyp_1296]
    rcases le_or_gt (Real.log c - Real.log (AbcStatement.naturalRadical (a * b * c))) 0 with hD | hD
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hD hd.le]
    · nlinarith [mul_le_mul_of_nonneg_left h_eq_hyp_322.le hD.le, mul_le_mul_of_nonneg_left h_norm_hyp_46.le hA'.le]

end ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
