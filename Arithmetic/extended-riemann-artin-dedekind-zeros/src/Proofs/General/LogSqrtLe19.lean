module

public import Proofs.Measure.MeasureIntegralZmodDefs

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs4588.AuxNs4877.AuxNs4077

set_option maxHeartbeats 800000 in
theorem aux_sym_3638 {C T S M β n z t L D W ε h_step_52082 h_step_11684 o R Rx : ℝ} (hC : 0 < C) (hCS : C ≤ S) (hz : 10 ^ 6 ≤ z)
    (h_step_3067 : z ≤ S) (hST : S ^ 40 ≤ T) (h_step_49283 : T ^ 4 ≤ β) (hM1 : 1 ≤ M) (hn1 : 1 ≤ n) (hnz : n ≤ z)
    (aux_sym_9449 : 0 ≤ t) (ht : t ≤ 2 * n * β) (h_step_14704 : 0 ≤ L) (hL : L ≤ 2 * z) (hW : 0 ≤ W) (hε0 : 0 ≤ ε) (aux_sym_3785 : ε ≤ 1)
    (h_step_6475 : 0 ≤ o) (ho : o ≤ (S ^ 10)⁻¹)
    (h_step_55401 : h_step_52082 ≤ 100 * M / Real.sqrt T + ε * Real.sqrt M * Real.sqrt (3 * z * M))
    (h_step_23350 : 0 ≤ h_step_11684) (h_step_29079 : h_step_11684 ≤ Real.sqrt (M * (z + 1)) + ε * Real.sqrt M)
    (hR1 : 1 ≤ R) (h_step_33415 : 0 ≤ Rx) (h_step_42525 : 2 * (R + Rx + 4) ≤ 4 * T ^ 2) :
    D - (W - L * (2 * M * β / z ^ 2 + M * β / S ^ 2 + ε * Real.sqrt M * t * Real.sqrt (3 * z * M))) +
        t * L * (h_step_52082 + h_step_11684 ^ 2 / (2 * S ^ 10)) + C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) +
        S ^ 10 * (2000 * (Real.sqrt (3 * z * M) + 1)) +
        2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T) ≤
      D - W + M * β * (20 * ε * n * z ^ 2 + 9 / z) := by
  have h_step_18726 : 0 < z := by linarith
  have hz' : z ≠ 0 := h_step_18726.ne'
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hS' : S ≠ 0 := hS0.ne'
  have h_step_36010 : 0 < S ^ 10 := pow_pos hS0 10
  have h_step_14537 : 1 ≤ S ^ 40 := one_le_pow₀ hS1
  have aux_sym_9572 : 1 ≤ T := le_trans h_step_14537 hST
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_2708 : 1 ≤ T ^ 4 := one_le_pow₀ aux_sym_9572
  have h_step_45916 : 0 < β := by linarith
  have aux_sym_7333 : 0 < M := by linarith
  have aux_sym_1930 : 0 < n := by linarith
  have hB0 : 0 < M * β := mul_pos aux_sym_7333 h_step_45916
  have hu0 : 0 ≤ M * β / z := div_nonneg hB0.le h_step_18726.le
  have h_step_15580 : 0 ≤ ε * n * z ^ 2 * (M * β) := by
    have := mul_nonneg (mul_nonneg hε0 aux_sym_1930.le) (sq_nonneg z)
    exact mul_nonneg this hB0.le
  have h_step_36577 : 0 ≤ t * L := mul_nonneg aux_sym_9449 h_step_14704
  have h4 : 0 ≤ 4 * n * β * z := by
    have := mul_nonneg (mul_nonneg aux_sym_1930.le h_step_45916.le) h_step_18726.le
    linarith
  have h_step_14728 : t * L ≤ 4 * n * β * z := by
    have := mul_le_mul ht hL h_step_14704 (by linarith)
    linarith
  have h_step_5709 : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ h_step_18726.le h_step_3067 2
  have h_step_24113 : Real.sqrt (3 * z) ≤ z := by
    calc Real.sqrt (3 * z) ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = z := Real.sqrt_sq h_step_18726.le
  have h_step_27175 : 0 ≤ Real.sqrt (3 * z) := Real.sqrt_nonneg _
  have h_step_35520 : Real.sqrt M ≤ M := by
    calc Real.sqrt M ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = M := Real.sqrt_sq aux_sym_7333.le
  have hsplit : Real.sqrt (3 * z * M) = Real.sqrt (3 * z) * Real.sqrt M := by
    rw [Real.sqrt_mul (by linarith)]
  have hQ : Real.sqrt M * Real.sqrt (3 * z * M) = M * Real.sqrt (3 * z) := by
    rw [hsplit, mul_comm (Real.sqrt (3 * z)), ← mul_assoc, Real.mul_self_sqrt aux_sym_7333.le]
  have h_step_17208 : 0 ≤ Real.sqrt (3 * z * M) := Real.sqrt_nonneg _
  have h_step_30240 : Real.sqrt (3 * z * M) ≤ z * M := by
    rw [hsplit]
    exact mul_le_mul h_step_24113 h_step_35520 (Real.sqrt_nonneg _) h_step_18726.le
  have H1 : L * (2 * M * β / z ^ 2) ≤ 4 * (M * β / z) := by
    calc L * (2 * M * β / z ^ 2) ≤ 2 * z * (2 * M * β / z ^ 2) :=
          mul_le_mul_of_nonneg_right hL (div_nonneg (by linarith) (sq_nonneg z))
      _ = 4 * (M * β / z) := by field_simp <;> ring
  have H2 : L * (M * β / S ^ 2) ≤ 2 * (M * β / z) := by
    calc L * (M * β / S ^ 2) ≤ 2 * z * (M * β / S ^ 2) :=
          mul_le_mul_of_nonneg_right hL (div_nonneg hB0.le (sq_nonneg S))
      _ = 2 * (M * β / z) * (z ^ 2 / S ^ 2) := by field_simp <;> ring
      _ ≤ 2 * (M * β / z) * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ h_step_5709 (sq_nonneg S)) (by linarith)
      _ = 2 * (M * β / z) := mul_one _
  have aux_sym_5587 : L * (ε * Real.sqrt M * t * Real.sqrt (3 * z * M)) ≤ 4 * ε * n * z ^ 2 * (M * β) := by
    have aux_sym_5336 : ε * (M * Real.sqrt (3 * z)) ≤ ε * (M * z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_24113 aux_sym_7333.le) hε0
    have aux_sym_5555 := mul_le_mul h_step_14728 aux_sym_5336 (mul_nonneg hε0 (mul_nonneg aux_sym_7333.le h_step_27175)) h4
    have e : L * (ε * Real.sqrt M * t * Real.sqrt (3 * z * M)) = t * L * (ε * (Real.sqrt M * Real.sqrt (3 * z * M))) := by ring
    rw [e, hQ]
    linarith
  have aux_sym_9345 : t * L * h_step_52082 ≤ t * L * (100 * M / Real.sqrt T) + t * L * (ε * Real.sqrt M * Real.sqrt (3 * z * M)) := by
    have := mul_le_mul_of_nonneg_left h_step_55401 h_step_36577
    linarith
  have h_step_53037 : S ^ 20 ≤ Real.sqrt T := by
    calc S ^ 20 = Real.sqrt ((S ^ 20) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt T := Real.sqrt_le_sqrt (by
          calc (S ^ 20) ^ 2 = S ^ 40 := by ring
            _ ≤ T := hST)
  have h_step_10556 : z ^ 4 ≤ S ^ 20 := by
    have h1 : z ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ h_step_18726.le h_step_3067 4
    have h2 : S ^ 4 ≤ S ^ 20 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have h_step_43298 : n * z ^ 2 ≤ z ^ 3 := by
    have := mul_le_mul_of_nonneg_right hnz (sq_nonneg z)
    linarith
  have h_step_27076 : 800 * z ^ 3 ≤ z ^ 4 := by
    have := mul_le_mul_of_nonneg_right (show (800 : ℝ) ≤ z by linarith) (pow_nonneg h_step_18726.le 3)
    linarith
  have h_step_13103 : 0 < Real.sqrt T := Real.sqrt_pos.2 aux_sym_4786
  have h_step_47777 : t * L * (100 * M / Real.sqrt T) ≤ 1 / 2 * (M * β / z) := by
    calc t * L * (100 * M / Real.sqrt T) ≤ 4 * n * β * z * (100 * M / Real.sqrt T) :=
          mul_le_mul_of_nonneg_right h_step_14728 (div_nonneg (by linarith) h_step_13103.le)
      _ = M * β / z * (400 * n * z ^ 2 / Real.sqrt T) := by field_simp <;> ring
      _ ≤ M * β / z * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hu0
          rw [div_le_iff₀ h_step_13103]
          linarith
      _ = 1 / 2 * (M * β / z) := by ring
  have hw : Real.sqrt (z + 1) ≤ z := by
    calc Real.sqrt (z + 1) ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = z := Real.sqrt_sq h_step_18726.le
  have hw0 : 0 ≤ Real.sqrt (z + 1) := Real.sqrt_nonneg _
  have aux_sym_5848 : Real.sqrt (z + 1) ^ 2 = z + 1 := Real.sq_sqrt (by linarith)
  have h_step_40752 : h_step_11684 ≤ Real.sqrt M * (Real.sqrt (z + 1) + 1) := by
    rw [Real.sqrt_mul aux_sym_7333.le] at h_step_29079
    have := mul_le_of_le_one_left (Real.sqrt_nonneg M) aux_sym_3785
    linarith
  have h_step_33477 : h_step_11684 ^ 2 ≤ 4 * z * M := by
    have h1 := pow_le_pow_left₀ h_step_23350 h_step_40752 2
    rw [mul_pow, Real.sq_sqrt aux_sym_7333.le] at h1
    have h2 : (Real.sqrt (z + 1) + 1) ^ 2 ≤ 4 * z := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 aux_sym_7333.le
    linarith
  have h_step_23719 : 16 * n * z ^ 3 ≤ S ^ 9 := by
    have h1 := mul_le_mul_of_nonneg_right hnz (pow_nonneg h_step_18726.le 3)
    have h2 := mul_le_mul_of_nonneg_right (show (16 : ℝ) ≤ z by linarith) (pow_nonneg h_step_18726.le 4)
    have h3 : z ^ 5 ≤ S ^ 5 := pow_le_pow_left₀ h_step_18726.le h_step_3067 5
    have h4 : S ^ 5 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have h_step_20735 : S ^ 9 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
  have aux_sym_7683 : t * L * (h_step_11684 ^ 2 / (2 * S ^ 10)) ≤ 1 / 2 * (M * β / z) := by
    calc t * L * (h_step_11684 ^ 2 / (2 * S ^ 10)) ≤ 4 * n * β * z * (4 * z * M / (2 * S ^ 10)) :=
          mul_le_mul h_step_14728 (div_le_div_of_nonneg_right h_step_33477 (by positivity))
            (div_nonneg (sq_nonneg h_step_11684) (by positivity)) h4
      _ = M * β / z * (8 * n * z ^ 3 / S ^ 10) := by field_simp <;> ring
      _ ≤ M * β / z * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hu0
          rw [div_le_iff₀ h_step_36010]
          linarith
      _ = 1 / 2 * (M * β / z) := by ring
  have h_step_52891 : o + 1 / T ≤ 2 / S ^ 10 := by
    have h1 : S ^ 10 ≤ T := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hST
    have h2 : 1 / T ≤ 1 / S ^ 10 := one_div_le_one_div_of_le h_step_36010 h1
    rw [inv_eq_one_div] at ho
    calc o + 1 / T ≤ 1 / S ^ 10 + 1 / S ^ 10 := add_le_add ho h2
      _ = 2 / S ^ 10 := by ring
  have h_step_24496 : 0 ≤ o + 1 / T := by positivity
  have aux_sym_515 : C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) ≤ 1 / 2 * (M * β / z) := by
    have a1 : C * (t * L) ≤ S * (4 * n * β * z) := mul_le_mul hCS h_step_14728 h_step_36577 hS0.le
    have a2 := mul_le_mul a1 h_step_52891 h_step_24496 (mul_nonneg hS0.le h4)
    have a3 := mul_le_mul a2 h_step_30240 h_step_17208 (mul_nonneg (mul_nonneg hS0.le h4) (by positivity))
    have e : S * (4 * n * β * z) * (2 / S ^ 10) * (z * M) = M * β / z * (8 * n * z ^ 3 / S ^ 9) := by
      field_simp <;> ring
    have aux_sym_6438 : M * β / z * (8 * n * z ^ 3 / S ^ 9) ≤ M * β / z * (1 / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hu0
      rw [div_le_iff₀ (pow_pos hS0 9)]
      linarith
    have e2 : C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) = C * (t * L) * (o + 1 / T) * Real.sqrt (3 * z * M) := by ring
    rw [e2]
    linarith
  have h_step_13205 : 8000 * z ^ 2 * S ^ 10 ≤ β := by
    have h1 := mul_le_mul_of_nonneg_right (show (8000 : ℝ) ≤ z by linarith) (sq_nonneg z)
    have h2 : z ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ h_step_18726.le h_step_3067 3
    have h3 : S ^ 13 ≤ S ^ 160 := pow_le_pow_right₀ hS1 (by norm_num)
    have h4 : S ^ 160 ≤ T ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) hST 4
      calc S ^ 160 = (S ^ 40) ^ 4 := by ring
        _ ≤ T ^ 4 := this
    have h5 := mul_le_mul_of_nonneg_right (show 8000 * z ^ 2 ≤ S ^ 3 by linarith) (pow_nonneg hS0.le 10)
    have e : S ^ 3 * S ^ 10 = S ^ 13 := by ring
    linarith
  have aux_sym_1594 : S ^ 10 * (2000 * (Real.sqrt (3 * z * M) + 1)) ≤ 1 / 2 * (M * β / z) := by
    have h1 : Real.sqrt (3 * z * M) + 1 ≤ 2 * z * M := by
      have : 1 ≤ z * M := one_le_mul_of_one_le_of_one_le (by linarith) hM1
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2000 * S ^ 10 by positivity)
    have h3 : 1 / 2 * (M * β / z) = M * β / (2 * z) := by field_simp
    rw [h3, le_div_iff₀ (by linarith)]
    have h4 := mul_le_mul_of_nonneg_left h_step_13205 aux_sym_7333.le
    have h5 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 2 * z by linarith)
    linarith
  have h_step_54353 : 0 < R + Rx + 4 := by linarith
  have h_step_1663 : R + Rx + 4 ≤ 2 * T ^ 2 := by linarith
  have h_step_31038 : 64 ≤ T := by
    have h1 : z ^ 2 ≤ S ^ 40 := le_trans h_step_5709 (pow_le_pow_right₀ hS1 (by norm_num))
    have := mul_le_mul hz hz (by norm_num) h_step_18726.le
    linarith
  have aux_sym_5417 : Real.log (32 * (R + Rx + 4) * T) ≤ 4 * T := by
    have h1 : 32 * (R + Rx + 4) * T ≤ T ^ 4 := by
      have := mul_le_mul_of_nonneg_right h_step_1663 aux_sym_4786.le
      have h2 := mul_le_mul_of_nonneg_right h_step_31038 (pow_nonneg aux_sym_4786.le 3)
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos aux_sym_4786
    push_cast at h2
    linarith
  have h_step_46413 : 0 ≤ Real.log (32 * (R + Rx + 4) * T) :=
    Real.log_nonneg (by
      have := mul_le_mul (show (1 : ℝ) ≤ 32 * (R + Rx + 4) by linarith) aux_sym_9572 zero_le_one (by linarith)
      linarith)
  have aux_sym_428 : 2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T) ≤ 1 / 2 * (M * β / z) := by
    have h1 := mul_le_mul h_step_1663 aux_sym_5417 h_step_46413 (by positivity)
    have h_step_36618 : 32000 * z ≤ T := by
      have h2 : z ^ 2 ≤ S ^ 40 := le_trans h_step_5709 (pow_le_pow_right₀ hS1 (by norm_num))
      have := mul_le_mul_of_nonneg_right (show (32000 : ℝ) ≤ z by linarith) h_step_18726.le
      linarith
    have h3 : 1 / 2 * (M * β / z) = M * β / (2 * z) := by field_simp
    rw [h3, le_div_iff₀ (by linarith)]
    have h4 := mul_le_mul_of_nonneg_right h_step_36618 (pow_nonneg aux_sym_4786.le 3)
    have h5 := le_mul_of_one_le_left h_step_45916.le hM1
    have aux_sym_10106 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ z by linarith)
    linarith
  have aux_sym_1340 : M * β * (20 * ε * n * z ^ 2 + 9 / z) = 20 * (ε * n * z ^ 2 * (M * β)) + 9 * (M * β / z) := by
    field_simp
  linarith

end aux_sym_10207.AuxNs4588.AuxNs4877.AuxNs4077

end
