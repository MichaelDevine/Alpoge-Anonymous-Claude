module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1448.CoreArithmeticNs2848.CoreArithmeticNs2396

set_option maxHeartbeats 800000 in
theorem polynomial_rings_prop_lem_648 {C T S M β n z t L D W ε h_step_hyp_58836 h_step_hyp_13250 o R Rx : ℝ} (hC : 0 < C) (hCS : C ≤ S) (hz : 10 ^ 6 ≤ z)
    (h_step_hyp_3496 : z ≤ S) (hST : S ^ 40 ≤ T) (h_step_hyp_55652 : T ^ 4 ≤ β) (hM1 : 1 ≤ M) (hn1 : 1 ≤ n) (hnz : n ≤ z)
    (matrix_linear_exists_lem_1318 : 0 ≤ t) (ht : t ≤ 2 * n * β) (h_le_hyp_4022 : 0 ≤ L) (hL : L ≤ 2 * z) (hW : 0 ≤ W) (hε0 : 0 ≤ ε) (prop_fld_734 : ε ≤ 1)
    (h_le_hyp_1724 : 0 ≤ o) (ho : o ≤ (S ^ 10)⁻¹)
    (h_step_hyp_62574 : h_step_hyp_58836 ≤ 100 * M / Real.sqrt T + ε * Real.sqrt M * Real.sqrt (3 * z * M))
    (h_lt_hyp_922 : 0 ≤ h_step_hyp_13250) (h_step_hyp_32994 : h_step_hyp_13250 ≤ Real.sqrt (M * (z + 1)) + ε * Real.sqrt M)
    (hR1 : 1 ≤ R) (h_step_hyp_37832 : 0 ≤ Rx) (h_step_hyp_48066 : 2 * (R + Rx + 4) ≤ 4 * T ^ 2) :
    D - (W - L * (2 * M * β / z ^ 2 + M * β / S ^ 2 + ε * Real.sqrt M * t * Real.sqrt (3 * z * M))) +
        t * L * (h_step_hyp_58836 + h_step_hyp_13250 ^ 2 / (2 * S ^ 10)) + C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) +
        S ^ 10 * (2000 * (Real.sqrt (3 * z * M) + 1)) +
        2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T) ≤
      D - W + M * β * (20 * ε * n * z ^ 2 + 9 / z) := by
  have h_step_hyp_21172 : 0 < z := by linarith
  have hz' : z ≠ 0 := h_step_hyp_21172.ne'
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hS' : S ≠ 0 := hS0.ne'
  have h_le_hyp_10120 : 0 < S ^ 10 := pow_pos hS0 10
  have h_le_hyp_3982 : 1 ≤ S ^ 40 := one_le_pow₀ hS1
  have val_fld_5822 : 1 ≤ T := le_trans h_le_hyp_3982 hST
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_1524 : 1 ≤ T ^ 4 := one_le_pow₀ val_fld_5822
  have h_ne_zero_hyp_1696 : 0 < β := by linarith
  have prop_fld_1538 : 0 < M := by linarith
  have core_arithmetic_le_lem_1142 : 0 < n := by linarith
  have hB0 : 0 < M * β := mul_pos prop_fld_1538 h_ne_zero_hyp_1696
  have hu0 : 0 ≤ M * β / z := div_nonneg hB0.le h_step_hyp_21172.le
  have h_step_hyp_17672 : 0 ≤ ε * n * z ^ 2 * (M * β) := by
    have := mul_nonneg (mul_nonneg hε0 core_arithmetic_le_lem_1142.le) (sq_nonneg z)
    exact mul_nonneg this hB0.le
  have h_le_hyp_10262 : 0 ≤ t * L := mul_nonneg matrix_linear_exists_lem_1318 h_le_hyp_4022
  have h4 : 0 ≤ 4 * n * β * z := by
    have := mul_nonneg (mul_nonneg core_arithmetic_le_lem_1142.le h_ne_zero_hyp_1696.le) h_step_hyp_21172.le
    linarith
  have h_step_hyp_16722 : t * L ≤ 4 * n * β * z := by
    have := mul_le_mul ht hL h_le_hyp_4022 (by linarith)
    linarith
  have h_le_hyp_1550 : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ h_step_hyp_21172.le h_step_hyp_3496 2
  have h_sqrt_hyp_26 : Real.sqrt (3 * z) ≤ z := by
    calc Real.sqrt (3 * z) ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = z := Real.sqrt_sq h_step_hyp_21172.le
  have h_sqrt_le_hyp_72 : 0 ≤ Real.sqrt (3 * z) := Real.sqrt_nonneg _
  have h_step_hyp_40234 : Real.sqrt M ≤ M := by
    calc Real.sqrt M ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = M := Real.sqrt_sq prop_fld_1538.le
  have hsplit : Real.sqrt (3 * z * M) = Real.sqrt (3 * z) * Real.sqrt M := by
    rw [Real.sqrt_mul (by linarith)]
  have hQ : Real.sqrt M * Real.sqrt (3 * z * M) = M * Real.sqrt (3 * z) := by
    rw [hsplit, mul_comm (Real.sqrt (3 * z)), ← mul_assoc, Real.mul_self_sqrt prop_fld_1538.le]
  have h_ne_zero_hyp_604 : 0 ≤ Real.sqrt (3 * z * M) := Real.sqrt_nonneg _
  have h_sqrt_hyp_30 : Real.sqrt (3 * z * M) ≤ z * M := by
    rw [hsplit]
    exact mul_le_mul h_sqrt_hyp_26 h_step_hyp_40234 (Real.sqrt_nonneg _) h_step_hyp_21172.le
  have H1 : L * (2 * M * β / z ^ 2) ≤ 4 * (M * β / z) := by
    calc L * (2 * M * β / z ^ 2) ≤ 2 * z * (2 * M * β / z ^ 2) :=
          mul_le_mul_of_nonneg_right hL (div_nonneg (by linarith) (sq_nonneg z))
      _ = 4 * (M * β / z) := by field_simp <;> ring
  have H2 : L * (M * β / S ^ 2) ≤ 2 * (M * β / z) := by
    calc L * (M * β / S ^ 2) ≤ 2 * z * (M * β / S ^ 2) :=
          mul_le_mul_of_nonneg_right hL (div_nonneg hB0.le (sq_nonneg S))
      _ = 2 * (M * β / z) * (z ^ 2 / S ^ 2) := by field_simp <;> ring
      _ ≤ 2 * (M * β / z) * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ h_le_hyp_1550 (sq_nonneg S)) (by linarith)
      _ = 2 * (M * β / z) := mul_one _
  have MatrixLinearNs1458 : L * (ε * Real.sqrt M * t * Real.sqrt (3 * z * M)) ≤ 4 * ε * n * z ^ 2 * (M * β) := by
    have linear_recurrence_eq_lem_486 : ε * (M * Real.sqrt (3 * z)) ≤ ε * (M * z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_sqrt_hyp_26 prop_fld_1538.le) hε0
    have linear_recurrence_eq_lem_500 := mul_le_mul h_step_hyp_16722 linear_recurrence_eq_lem_486 (mul_nonneg hε0 (mul_nonneg prop_fld_1538.le h_sqrt_le_hyp_72)) h4
    have e : L * (ε * Real.sqrt M * t * Real.sqrt (3 * z * M)) = t * L * (ε * (Real.sqrt M * Real.sqrt (3 * z * M))) := by ring
    rw [e, hQ]
    linarith
  have ArtinGaloisNs2688 : t * L * h_step_hyp_58836 ≤ t * L * (100 * M / Real.sqrt T) + t * L * (ε * Real.sqrt M * Real.sqrt (3 * z * M)) := by
    have := mul_le_mul_of_nonneg_left h_step_hyp_62574 h_le_hyp_10262
    linarith
  have h_sum_hyp_338 : S ^ 20 ≤ Real.sqrt T := by
    calc S ^ 20 = Real.sqrt ((S ^ 20) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt T := Real.sqrt_le_sqrt (by
          calc (S ^ 20) ^ 2 = S ^ 40 := by ring
            _ ≤ T := hST)
  have h_step_hyp_11988 : z ^ 4 ≤ S ^ 20 := by
    have h1 : z ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ h_step_hyp_21172.le h_step_hyp_3496 4
    have h2 : S ^ 4 ≤ S ^ 20 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have h_le_hyp_12052 : n * z ^ 2 ≤ z ^ 3 := by
    have := mul_le_mul_of_nonneg_right hnz (sq_nonneg z)
    linarith
  have h_le_hyp_7572 : 800 * z ^ 3 ≤ z ^ 4 := by
    have := mul_le_mul_of_nonneg_right (show (800 : ℝ) ≤ z by linarith) (pow_nonneg h_step_hyp_21172.le 3)
    linarith
  have h_le_hyp_3612 : 0 < Real.sqrt T := Real.sqrt_pos.2 val_fld_2864
  have h_step_hyp_53982 : t * L * (100 * M / Real.sqrt T) ≤ 1 / 2 * (M * β / z) := by
    calc t * L * (100 * M / Real.sqrt T) ≤ 4 * n * β * z * (100 * M / Real.sqrt T) :=
          mul_le_mul_of_nonneg_right h_step_hyp_16722 (div_nonneg (by linarith) h_le_hyp_3612.le)
      _ = M * β / z * (400 * n * z ^ 2 / Real.sqrt T) := by field_simp <;> ring
      _ ≤ M * β / z * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hu0
          rw [div_le_iff₀ h_le_hyp_3612]
          linarith
      _ = 1 / 2 * (M * β / z) := by ring
  have hw : Real.sqrt (z + 1) ≤ z := by
    calc Real.sqrt (z + 1) ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = z := Real.sqrt_sq h_step_hyp_21172.le
  have hw0 : 0 ≤ Real.sqrt (z + 1) := Real.sqrt_nonneg _
  have core_arithmetic_exists_lem_718 : Real.sqrt (z + 1) ^ 2 = z + 1 := Real.sq_sqrt (by linarith)
  have h_le_hyp_11368 : h_step_hyp_13250 ≤ Real.sqrt M * (Real.sqrt (z + 1) + 1) := by
    rw [Real.sqrt_mul prop_fld_1538.le] at h_step_hyp_32994
    have := mul_le_of_le_one_left (Real.sqrt_nonneg M) prop_fld_734
    linarith
  have h_mem_hyp_2592 : h_step_hyp_13250 ^ 2 ≤ 4 * z * M := by
    have h1 := pow_le_pow_left₀ h_lt_hyp_922 h_le_hyp_11368 2
    rw [mul_pow, Real.sq_sqrt prop_fld_1538.le] at h1
    have h2 : (Real.sqrt (z + 1) + 1) ^ 2 ≤ 4 * z := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 prop_fld_1538.le
    linarith
  have h_le_hyp_6618 : 16 * n * z ^ 3 ≤ S ^ 9 := by
    have h1 := mul_le_mul_of_nonneg_right hnz (pow_nonneg h_step_hyp_21172.le 3)
    have h2 := mul_le_mul_of_nonneg_right (show (16 : ℝ) ≤ z by linarith) (pow_nonneg h_step_hyp_21172.le 4)
    have h3 : z ^ 5 ≤ S ^ 5 := pow_le_pow_left₀ h_step_hyp_21172.le h_step_hyp_3496 5
    have h4 : S ^ 5 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have h_le_hyp_5762 : S ^ 9 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
  have PolynomialRingsNs1640 : t * L * (h_step_hyp_13250 ^ 2 / (2 * S ^ 10)) ≤ 1 / 2 * (M * β / z) := by
    calc t * L * (h_step_hyp_13250 ^ 2 / (2 * S ^ 10)) ≤ 4 * n * β * z * (4 * z * M / (2 * S ^ 10)) :=
          mul_le_mul h_step_hyp_16722 (div_le_div_of_nonneg_right h_mem_hyp_2592 (by positivity))
            (div_nonneg (sq_nonneg h_step_hyp_13250) (by positivity)) h4
      _ = M * β / z * (8 * n * z ^ 3 / S ^ 10) := by field_simp <;> ring
      _ ≤ M * β / z * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hu0
          rw [div_le_iff₀ h_le_hyp_10120]
          linarith
      _ = 1 / 2 * (M * β / z) := by ring
  have h_le_hyp_14604 : o + 1 / T ≤ 2 / S ^ 10 := by
    have h1 : S ^ 10 ≤ T := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hST
    have h2 : 1 / T ≤ 1 / S ^ 10 := one_div_le_one_div_of_le h_le_hyp_10120 h1
    rw [inv_eq_one_div] at ho
    calc o + 1 / T ≤ 1 / S ^ 10 + 1 / S ^ 10 := add_le_add ho h2
      _ = 2 / S ^ 10 := by ring
  have h_le_hyp_6810 : 0 ≤ o + 1 / T := by positivity
  have ArtinGaloisNs122 : C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) ≤ 1 / 2 * (M * β / z) := by
    have a1 : C * (t * L) ≤ S * (4 * n * β * z) := mul_le_mul hCS h_step_hyp_16722 h_le_hyp_10262 hS0.le
    have a2 := mul_le_mul a1 h_le_hyp_14604 h_le_hyp_6810 (mul_nonneg hS0.le h4)
    have a3 := mul_le_mul a2 h_sqrt_hyp_30 h_ne_zero_hyp_604 (mul_nonneg (mul_nonneg hS0.le h4) (by positivity))
    have e : S * (4 * n * β * z) * (2 / S ^ 10) * (z * M) = M * β / z * (8 * n * z ^ 3 / S ^ 9) := by
      field_simp <;> ring
    have polynomial_rings_le_lem_1128 : M * β / z * (8 * n * z ^ 3 / S ^ 9) ≤ M * β / z * (1 / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hu0
      rw [div_le_iff₀ (pow_pos hS0 9)]
      linarith
    have e2 : C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) = C * (t * L) * (o + 1 / T) * Real.sqrt (3 * z * M) := by ring
    rw [e2]
    linarith
  have h_eq_hyp_2298 : 8000 * z ^ 2 * S ^ 10 ≤ β := by
    have h1 := mul_le_mul_of_nonneg_right (show (8000 : ℝ) ≤ z by linarith) (sq_nonneg z)
    have h2 : z ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ h_step_hyp_21172.le h_step_hyp_3496 3
    have h3 : S ^ 13 ≤ S ^ 160 := pow_le_pow_right₀ hS1 (by norm_num)
    have h4 : S ^ 160 ≤ T ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) hST 4
      calc S ^ 160 = (S ^ 40) ^ 4 := by ring
        _ ≤ T ^ 4 := this
    have h5 := mul_le_mul_of_nonneg_right (show 8000 * z ^ 2 ≤ S ^ 3 by linarith) (pow_nonneg hS0.le 10)
    have e : S ^ 3 * S ^ 10 = S ^ 13 := by ring
    linarith
  have CombinatoricsGraphNs170 : S ^ 10 * (2000 * (Real.sqrt (3 * z * M) + 1)) ≤ 1 / 2 * (M * β / z) := by
    have h1 : Real.sqrt (3 * z * M) + 1 ≤ 2 * z * M := by
      have : 1 ≤ z * M := one_le_mul_of_one_le_of_one_le (by linarith) hM1
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2000 * S ^ 10 by positivity)
    have h3 : 1 / 2 * (M * β / z) = M * β / (2 * z) := by field_simp
    rw [h3, le_div_iff₀ (by linarith)]
    have h4 := mul_le_mul_of_nonneg_left h_eq_hyp_2298 prop_fld_1538.le
    have h5 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 2 * z by linarith)
    linarith
  have h_step_hyp_61424 : 0 < R + Rx + 4 := by linarith
  have h_le_hyp_470 : R + Rx + 4 ≤ 2 * T ^ 2 := by linarith
  have h_le_hyp_8672 : 64 ≤ T := by
    have h1 : z ^ 2 ≤ S ^ 40 := le_trans h_le_hyp_1550 (pow_le_pow_right₀ hS1 (by norm_num))
    have := mul_le_mul hz hz (by norm_num) h_step_hyp_21172.le
    linarith
  have diff_on_diff_exists_lem_8 : Real.log (32 * (R + Rx + 4) * T) ≤ 4 * T := by
    have h1 : 32 * (R + Rx + 4) * T ≤ T ^ 4 := by
      have := mul_le_mul_of_nonneg_right h_le_hyp_470 val_fld_2864.le
      have h2 := mul_le_mul_of_nonneg_right h_le_hyp_8672 (pow_nonneg val_fld_2864.le 3)
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos val_fld_2864
    push_cast at h2
    linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (32 * (R + Rx + 4) * T) :=
    Real.log_nonneg (by
      have := mul_le_mul (show (1 : ℝ) ≤ 32 * (R + Rx + 4) by linarith) val_fld_5822 zero_le_one (by linarith)
      linarith)
  have PolynomialRingsNs128 : 2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T) ≤ 1 / 2 * (M * β / z) := by
    have h1 := mul_le_mul h_le_hyp_470 diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by positivity)
    have h_eq_hyp_6356 : 32000 * z ≤ T := by
      have h2 : z ^ 2 ≤ S ^ 40 := le_trans h_le_hyp_1550 (pow_le_pow_right₀ hS1 (by norm_num))
      have := mul_le_mul_of_nonneg_right (show (32000 : ℝ) ≤ z by linarith) h_step_hyp_21172.le
      linarith
    have h3 : 1 / 2 * (M * β / z) = M * β / (2 * z) := by field_simp
    rw [h3, le_div_iff₀ (by linarith)]
    have h4 := mul_le_mul_of_nonneg_right h_eq_hyp_6356 (pow_nonneg val_fld_2864.le 3)
    have h5 := le_mul_of_one_le_left h_ne_zero_hyp_1696.le hM1
    have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ z by linarith)
    linarith
  have core_arithmetic_eq_lem_2660 : M * β * (20 * ε * n * z ^ 2 + 9 / z) = 20 * (ε * n * z ^ 2 * (M * β)) + 9 * (M * β / z) := by
    field_simp
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1448.CoreArithmeticNs2848.CoreArithmeticNs2396

end
