module
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.CoreArithmeticNs3484

theorem log_le_of_exp_lem_40 {n eq₁ G : ℕ} {C₂ h_lt_hyp_726 X : ℝ} (hC₂ : 0 ≤ C₂) (h_lt_hyp_398 : 0 ≤ h_lt_hyp_726) (hL : 700 ≤ Real.log n)
    (h1 : (C₂ + 4 + 2 * h_lt_hyp_726) * n * Real.log n ≤ eq₁ * Real.log 2) (h_step_hyp_61424 : 0 < X)
    (hX : X ≤ Real.exp 1 * (n : ℝ) ^ h_lt_hyp_726) (hG : (G : ℝ) + 1 ≤ C₂ * Real.log n + 2) :
    eq₁ - 3 * (1200 * n) - 6 * n + 3 * (1200 * n) + 6 * n ≤ eq₁ ∧
      (n : ℝ) * Real.log (8 * X) + n ≤ ((eq₁ - 3 * (1200 * n) - 6 * n : ℕ) : ℝ) * Real.log 2 ∧
      6 * n + (G + 1) * n + 2 * n ≤ eq₁ - 3 * (1200 * n) - 6 * n ∧ n ≤ eq₁ := by
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_gt_d9
  have h_log_eq_hyp_10 := Real.log_two_lt_d9
  have h_log_lt_hyp_18 : 0 < Real.log 2 := by linarith
  have hnpos : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hL; linarith
    · exact_mod_cast h
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := hnpos.le
  have h_log_le_hyp_168 : (n : ℝ) * Real.log 2 ≤ n * 0.6931471808 := mul_le_mul_of_nonneg_left h_log_eq_hyp_10.le core_arithmetic_le_lem_1142
  have prop_fld_1452 : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg core_arithmetic_le_lem_1142 (by linarith)
  have h_step_hyp_1556 : 700 * (n : ℝ) ≤ n * Real.log n := by nlinarith
  have h_le_hyp_10228 : 0 ≤ C₂ * (n * Real.log n) := mul_nonneg hC₂ prop_fld_1452
  have h_le_hyp_7726 : 0 ≤ h_lt_hyp_726 * (n * Real.log n) := mul_nonneg h_lt_hyp_398 prop_fld_1452
  have e1 : (C₂ + 4 + 2 * h_lt_hyp_726) * n * Real.log n = C₂ * (n * Real.log n) + 4 * (n * Real.log n) +
      2 * (h_lt_hyp_726 * (n * Real.log n)) := by ring
  have hA : (C₂ * (n * Real.log n) + 4000 * n) * Real.log 2 ≤ eq₁ * Real.log 2 := by
    have t1 : C₂ * (n * Real.log n) * Real.log 2 ≤ C₂ * (n * Real.log n) :=
      mul_le_of_le_one_right h_le_hyp_10228 (by linarith)
    nlinarith
  have hA' : C₂ * (n * Real.log n) + 4000 * n ≤ eq₁ := le_of_mul_le_mul_right hA h_log_lt_hyp_18
  have hN : 3 * (1200 * n) + 6 * n ≤ eq₁ := by
    have : ((3 * (1200 * n) + 6 * n : ℕ) : ℝ) ≤ eq₁ := by push_cast; linarith
    exact_mod_cast this
  have hcast : ((eq₁ - 3 * (1200 * n) - 6 * n : ℕ) : ℝ) = eq₁ - 3606 * n := by
    rw [Nat.sub_sub, Nat.cast_sub hN]; push_cast; ring
  refine ⟨by omega, ?_, ?_, by omega⟩
  · rw [hcast]
    have h_log_le_hyp_386 : Real.log X ≤ 1 + h_lt_hyp_726 * Real.log n := by
      have h := Real.log_le_log h_step_hyp_61424 hX
      rwa [Real.log_mul (Real.exp_pos 1).ne' (Real.rpow_pos_of_pos hnpos _).ne', Real.log_exp,
        Real.log_rpow hnpos] at h
    have h_dvd_hyp_98 : Real.log (8 * X) = 3 * Real.log 2 + Real.log X := by
      rw [Real.log_mul (by norm_num) h_step_hyp_61424.ne', show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    rw [h_dvd_hyp_98]
    have matrix_linear_le_lem_2088 := mul_le_mul_of_nonneg_left h_log_le_hyp_386 core_arithmetic_le_lem_1142
    nlinarith
  · have : ((6 * n + (G + 1) * n + 2 * n : ℕ) : ℝ) ≤ ((eq₁ - 3 * (1200 * n) - 6 * n : ℕ) : ℝ) := by
      rw [hcast]; push_cast
      have matrix_linear_eq_lem_12402 : ((G : ℝ) + 1) * n ≤ (C₂ * Real.log n + 2) * n := mul_le_mul_of_nonneg_right hG core_arithmetic_le_lem_1142
      nlinarith
    exact_mod_cast this

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.CoreArithmeticNs3484
