module
public import Proofs.CoreArithmetic.CoreArithmeticNs1832LogExpLe

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.CoreArithmeticNs1832

theorem sqrt_le_lem_52 {N L n q z ε o h_le_hyp_13528 : ℝ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hn : 2 ≤ n) (hnq : n ≤ q) (h_step_hyp_21172 : 0 ≤ z)
    (hz : z ≤ q) (hε0 : 0 ≤ ε) (hε : ε ≤ 2) (h_le_hyp_1724 : 0 ≤ o) (ho : o ≤ 1) (h_norm_hyp_30 : 1000 ≤ h_le_hyp_13528)
    (hnn : 10 ^ 5 * q * h_le_hyp_13528 ^ 2 ≤ n ^ 2) :
    10 * Real.sqrt N * (ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1) * h_le_hyp_13528 +
        100 * Real.sqrt (N * L * z) * h_le_hyp_13528 ≤ n * Real.sqrt (N * L) := by
  have h_le_hyp_4022 : (0 : ℝ) ≤ L := by linarith
  have val_fld_4070 : (0 : ℝ) ≤ N := by linarith
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := by linarith
  have h_ne_zero_hyp_1346 : (0 : ℝ) ≤ h_le_hyp_13528 := by linarith
  have polynomial_rings_lt_lem_106 : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN
  have hb1 : (1 : ℝ) ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL
  rw [Real.sqrt_mul h_le_hyp_4022 (n + 1), Real.sqrt_mul (mul_nonneg val_fld_4070 h_le_hyp_4022) z, Real.sqrt_mul val_fld_4070 L]
  set a := Real.sqrt N
  set b := Real.sqrt L
  set s := Real.sqrt (n + 1)
  set t := Real.sqrt z
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have matrix_linear_exists_lem_1318 : 0 ≤ t := Real.sqrt_nonneg _
  have hu0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have det_eq_lem_132 : s ^ 2 = n + 1 := Real.sq_sqrt (by linarith)
  have hu2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (by linarith)
  have htu : t ≤ Real.sqrt q := Real.sqrt_le_sqrt hz
  have h_le_hyp_15382 : 10 ^ 5 * n * h_le_hyp_13528 ^ 2 ≤ n ^ 2 := by nlinarith [sq_nonneg h_le_hyp_13528]
  have hlq : 10 ^ 5 * h_le_hyp_13528 ^ 2 ≤ n := by nlinarith
  have hl : h_le_hyp_13528 ≤ n / 10 ^ 8 := by nlinarith
  have hu : Real.sqrt q * h_le_hyp_13528 ≤ n / 316 := by
    have h1 : (Real.sqrt q * h_le_hyp_13528) ^ 2 ≤ (n / 316) ^ 2 := by
      rw [mul_pow, hu2]
      nlinarith
    nlinarith [mul_nonneg hu0 h_ne_zero_hyp_1346]
  have hs : s * h_le_hyp_13528 ≤ n / 200 := by
    have h1 : (s * h_le_hyp_13528) ^ 2 ≤ (n / 200) ^ 2 := by
      rw [mul_pow, det_eq_lem_132]
      nlinarith [sq_nonneg h_le_hyp_13528]
    nlinarith [mul_nonneg hs0 h_ne_zero_hyp_1346]
  have ht : t * h_le_hyp_13528 ≤ Real.sqrt q * h_le_hyp_13528 := mul_le_mul_of_nonneg_right htu h_ne_zero_hyp_1346
  have inner : 40 * h_le_hyp_13528 + 10 * (s * h_le_hyp_13528) + 100 * (t * h_le_hyp_13528) ≤ n := by linarith
  have polynomial_rings_eq_lem_496 : 0 ≤ b := by linarith
  have e1 : ε * b * h_le_hyp_13528 ≤ 2 * b * h_le_hyp_13528 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε polynomial_rings_eq_lem_496) h_ne_zero_hyp_1346
  have e2 : (o + 1) * h_le_hyp_13528 ≤ 2 * b * h_le_hyp_13528 :=
    mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_1346
  have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left inner polynomial_rings_eq_lem_496
  have h_sum_mem_hyp_90 : 10 * (ε * b + b * s + o + 1) * h_le_hyp_13528 + 100 * (b * t) * h_le_hyp_13528 ≤ n * b := by nlinarith
  calc 10 * a * (ε * b + b * s + o + 1) * h_le_hyp_13528 + 100 * (a * b * t) * h_le_hyp_13528
      = a * (10 * (ε * b + b * s + o + 1) * h_le_hyp_13528 + 100 * (b * t) * h_le_hyp_13528) := by ring
    _ ≤ a * (n * b) := mul_le_mul_of_nonneg_left h_sum_mem_hyp_90 (by linarith)
    _ = n * (a * b) := by ring

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.CoreArithmeticNs1832
