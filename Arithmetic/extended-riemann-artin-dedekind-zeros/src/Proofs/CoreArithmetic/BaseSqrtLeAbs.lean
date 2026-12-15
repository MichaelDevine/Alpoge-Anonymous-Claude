module
public import Proofs.CoreArithmetic.CoreArithmeticNs3222Base

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs3222.Base

variable {T h Y h_step_hyp_47426 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_step_hyp_47426 Θ η s c K n)
include b

theorem sqrt_le_of_abs_lem_2 {C₄ core_arithmetic_eq_lem_2660 witt_subspace_eq_lem_2668 r rr o : ℝ} (h_le_hyp_8496 : |C₄| ≤ K) (h_eq_hyp_32 : Θ ^ 100 * core_arithmetic_eq_lem_2660 ≤ η) (h_le_hyp_10574 : witt_subspace_eq_lem_2668 ≤ core_arithmetic_eq_lem_2660) (h_le_hyp_10902 : 0 ≤ witt_subspace_eq_lem_2668)
    (hr0 : 0 ≤ r) (hr : r ≤ n) (h_lt_hyp_2170 : 0 ≤ rr) (h_eq_hyp_2206 : rr ≤ h_step_hyp_47426) (h_le_hyp_1724 : 0 ≤ o) (h_le_hyp_14604 : o ≤ T ^ (-(1 / 2 : ℝ))) :
    C₄ * witt_subspace_eq_lem_2668 + C₄ * η * Real.sqrt (r * h_step_hyp_47426) + C₄ * Real.sqrt (rr + 1) * o + C₄ * T⁻¹ +
        C₄ * (rr + 1) * (T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
          Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ))) ≤ Real.sqrt η := by
  have hT := b.core_arithmetic_le_lem_58
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith [b.artin_galois_le_lem_1846]
  have hK := b.prop_fld_420
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hΘ := b.core_arithmetic_le_lem_686
  have h_mem_hyp_3464 := b.prop_fld_1494
  have h_le_hyp_1522 := b.prop_fld_430
  have hCK : C₄ ≤ K := (le_abs_self C₄).trans h_le_hyp_8496
  have h_sqrt_le_hyp_38 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have h_ne_zero_hyp_1368 : 0 ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT.le _
  have t1 : C₄ * witt_subspace_eq_lem_2668 ≤ Real.sqrt η / 100 :=
    (mul_le_mul_of_nonneg_right hCK h_le_hyp_10902).trans (b.sqrt_le_lem_48 h_eq_hyp_32 h_le_hyp_10574 h_le_hyp_10902)
  have hsr : Real.sqrt (r * h_step_hyp_47426) ≤ h_step_hyp_47426 := by
    rw [Real.sqrt_le_left (by linarith)]
    have h_le_hyp_2382 : r ≤ h_step_hyp_47426 := hr.trans b.inj_le_lem_42
    nlinarith
  have t2 : C₄ * η * Real.sqrt (r * h_step_hyp_47426) ≤ Real.sqrt η / 100 := by
    have h1 : C₄ * η ≤ K * η := mul_le_mul_of_nonneg_right hCK b.val_fld_6058.le
    have h2 : C₄ * η * Real.sqrt (r * h_step_hyp_47426) ≤ K * η * h_step_hyp_47426 :=
      mul_le_mul h1 hsr (Real.sqrt_nonneg _) (mul_nonneg hK0 b.val_fld_6058.le)
    exact h2.trans b.sqrt_le_lem_202
  have matrix_linear_le_lem_2088 : C₄ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    have hs1 : Real.sqrt (rr + 1) ≤ rr + 1 := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h1 : C₄ * Real.sqrt (rr + 1) ≤ K * Real.sqrt (rr + 1) :=
      mul_le_mul_of_nonneg_right hCK (Real.sqrt_nonneg _)
    have h2 : C₄ * Real.sqrt (rr + 1) * o ≤ K * Real.sqrt (rr + 1) * T ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul h1 h_le_hyp_14604 h_le_hyp_1724 (mul_nonneg hK0 (Real.sqrt_nonneg _))
    have norm_le_lem_480 : rr + 1 ≤ Θ ^ 2 := by nlinarith
    have hx : K * Real.sqrt (rr + 1) ≤ K * Θ ^ 2 := mul_le_mul_of_nonneg_left (hs1.trans norm_le_lem_480) hK0
    exact h2.trans (b.sqrt_le_lem_70 hx)
  have matrix_linear_lt_lem_352 : C₄ * T⁻¹ ≤ Real.sqrt η / 100 := by
    have h1 : C₄ * T⁻¹ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul hCK b.core_arithmetic_le_lem_3866 (inv_nonneg.2 hT.le) hK0
    have hx : K ≤ K * Θ ^ 2 := le_mul_of_one_le_right hK0 (one_le_pow₀ (by linarith))
    exact h1.trans (b.sqrt_le_lem_70 hx)
  have h_eq_hyp_282 : (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) = T ^ (-(9 / 4 : ℝ)) := by
    rw [← Real.rpow_mul hT.le]; norm_num
  have matrix_linear_eq_lem_13958 : T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ) = T ^ (-(2999 / 1000 : ℝ)) := by
    rw [← Real.rpow_add hT]; norm_num
  have p1 : T ^ (-(9 / 4 : ℝ)) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have p2 : T ^ (-(2999 / 1000 : ℝ)) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have e2 : T ^ (-2 : ℝ) = T ^ (-1 : ℝ) * T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hT]; norm_num
  have hm0 : 0 ≤ T ^ (-1 : ℝ) := Real.rpow_nonneg hT.le _
  have hsq : Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤
      2 * T ^ (-1 : ℝ) := by
    rw [h_eq_hyp_282, matrix_linear_eq_lem_13958]
    calc Real.sqrt (3 * T ^ (-(9 / 4 : ℝ)) + T ^ (-(2999 / 1000 : ℝ)))
        ≤ Real.sqrt ((2 * T ^ (-1 : ℝ)) * (2 * T ^ (-1 : ℝ))) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * T ^ (-1 : ℝ) := Real.sqrt_mul_self (mul_nonneg (by norm_num) hm0)
  have h_step_hyp_30358 : T ^ (1 / 100 : ℝ) * (2 * T ^ (-1 : ℝ)) = 2 * T ^ (-(99 / 100 : ℝ)) := by
    rw [mul_left_comm, ← Real.rpow_add hT]; norm_num
  have core_arithmetic_ne_zero_lem_70 : T ^ (-(99 / 100 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hb : T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤
      3 * T ^ (-(1 / 2 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hT.le (1 / 100 : ℝ))
    linarith
  have polynomial_rings_eq_lem_496 : 0 ≤ T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) :=
    add_nonneg h_ne_zero_hyp_1368 (mul_nonneg (Real.rpow_nonneg hT.le _) (Real.sqrt_nonneg _))
  have matrix_linear_eq_lem_12402 : C₄ * (rr + 1) * (T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ))) ≤
      Real.sqrt η / 100 := by
    have h1 : C₄ * (rr + 1) ≤ K * (rr + 1) := mul_le_mul_of_nonneg_right hCK (by linarith)
    have h2 := mul_le_mul h1 hb polynomial_rings_eq_lem_496 (mul_nonneg hK0 (by linarith))
    have h3 : (rr + 1) * 3 ≤ Θ ^ 2 := by nlinarith
    have hx : K * (rr + 1) * 3 ≤ K * Θ ^ 2 := by
      calc K * (rr + 1) * 3 = K * ((rr + 1) * 3) := by ring
        _ ≤ K * Θ ^ 2 := mul_le_mul_of_nonneg_left h3 hK0
    calc _ ≤ K * (rr + 1) * (3 * T ^ (-(1 / 2 : ℝ))) := h2
      _ = K * (rr + 1) * 3 * T ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ Real.sqrt η / 100 := b.sqrt_le_lem_70 hx
  linarith

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs3222.Base
