module
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoprimeNeZero

@[expose] public section

namespace Corollaries.ConvexMeasureNs782

private theorem core_arithmetic_le_lem_6578 {Z : ℝ} (IsConvexMeasureExistsPred82 : 0 < Z) (hZ' : Z ≤ 6912) :
    1 / 5 ≤ Z ^ (-(1 : ℝ) / 6) := by
  have h : Z ^ ((1 : ℝ) / 6) ≤ 5 :=
    calc Z ^ ((1 : ℝ) / 6) ≤ ((5 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow IsConvexMeasureExistsPred82.le (by norm_num; linarith) (by norm_num)
      _ = 5 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [neg_div, Real.rpow_neg IsConvexMeasureExistsPred82.le, one_div]
  exact inv_anti₀ (Real.rpow_pos_of_pos IsConvexMeasureExistsPred82 _) h

private theorem core_arithmetic_ne_zero_lem_208 (B : ℤ) : convexMeasureDef_410 0 B = 1 := by
  simp [convexMeasureDef_410, convexMeasureDef_296]

private theorem core_arithmetic_eq_lem_10468 {A : ℤ} (hA : A ≠ 0) : convexMeasureDef_410 A 0 = 1728 := by
  have h : convexMeasureDef_296 A 0 = 1728 := by
    rw [convexMeasureDef_296, wittSubspaceDef_222]
    push_cast
    field_simp
    ring
  rw [convexMeasureDef_410, h]
  rfl

theorem core_arithmetic_lt_lem_274 : IsCoreArithmeticEqPred1312 := by
  intro C₁ C₂ h_step_hyp_45532 h_step_hyp_59878 matrix_eq_zero_lem_168 n X Z hX IsConvexMeasureExistsPred82 S hS
  have h_lt_hyp_530 : 0 < Z := by linarith
  have hXZ : 0 ≤ X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by positivity
  simp only [convexMeasureDef_780]
  push_cast
  rcases le_or_gt Z 6912 with h_le_hyp_12500 | h_step_hyp_45868
  · have hcard := h_step_hyp_59878 n X hX S fun q hq => ⟨(hS q hq).1, (hS q hq).2.1, (hS q hq).2.2.1⟩
    have deriv_coeff_nat_deg_le_lem_6 : X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) ≤ X ^ (1 + 1 / ((n : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    have h_eq_hyp_6298 := core_arithmetic_le_lem_6578 h_lt_hyp_530 h_le_hyp_12500
    have matrix_linear_le_lem_796 : 1 ≤ 5 * Z ^ (-(1 : ℝ) / 6) := by linarith
    calc (S.card : ℝ) ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := hcard
      _ ≤ C₂ n * (X ^ (1 + 1 / ((n : ℝ) + 1)) * (5 * Z ^ (-(1 : ℝ) / 6))) := by
          gcongr
          exact deriv_coeff_nat_deg_le_lem_6.trans (le_mul_of_one_le_right (by positivity) matrix_linear_le_lem_796)
      _ ≤ 5 * (C₁ n + C₂ n) * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (C₁ n)) hXZ]
  · have h_step_hyp_18170 : ∀ q ∈ S, IsConvexMeasureNeZeroPred6 X (Z / 6912) q.1 q.2 := by
      intro q hq
      obtain ⟨h_step_hyp_26672, hD, hN, hj⟩ := hS q hq
      have hA : q.1 ≠ 0 := by
        intro h
        rw [h, core_arithmetic_ne_zero_lem_208] at hj
        push_cast at hj
        linarith
      have hB : q.2 ≠ 0 := by
        intro h
        rw [h, core_arithmetic_eq_lem_10468 hA] at hj
        push_cast at hj
        linarith
      refine ⟨h_step_hyp_26672, hA, hB, hD, hN, ?_⟩
      rw [div_le_iff₀ (by norm_num)]
      calc Z ≤ convexMeasureDef_410 q.1 q.2 := hj
        _ ≤ ((6912 * artin_galois_eq_lem_3504 q.1 q.2 : ℕ) : ℝ) := by exact_mod_cast matrix_eq_zero_lem_168 q.1 q.2 hD
        _ = artin_galois_eq_lem_3504 q.1 q.2 * 6912 := by push_cast; ring
    have hcard :=
      h_step_hyp_45532 n X (Z / 6912) hX (by rw [le_div_iff₀ (by norm_num)]; linarith) S h_step_hyp_18170
    have h_eq_hyp_6298 := core_arithmetic_le_lem_6578 (Z := 6912) (by norm_num) le_rfl
    have h_step_hyp_32580 : 0 ≤ Z ^ (-(1 : ℝ) / 6) := by positivity
    have hc : (Z / 6912) ^ (-(1 : ℝ) / 6) ≤ 5 * Z ^ (-(1 : ℝ) / 6) := by
      rw [Real.div_rpow h_lt_hyp_530.le (by norm_num), div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h_eq_hyp_6298 h_step_hyp_32580]
    calc (S.card : ℝ)
        ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (Z / 6912) ^ (-(1 : ℝ) / 6) := hcard
      _ ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (5 * Z ^ (-(1 : ℝ) / 6)) := by gcongr
      _ ≤ 5 * (C₁ n + C₂ n) * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (C₂ n)) hXZ]

end Corollaries.ConvexMeasureNs782
