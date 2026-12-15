module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs1602

theorem log_le_lem_456 {T G N : ℝ} (a : ℕ) (hT : 100 ≤ T) (hG : T ^ (a + 8) ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 2 * T) :
    2 * (N * (G + 2)) ≤ G ^ 2 ∧
    N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹) ≤ G ^ 4 ∧
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) *
      Real.log (2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹)) / ((T ^ (a + 3))⁻¹) ^ 3 ≤ G ^ 20 ∧
    20 * N * (T ^ (a + 3))⁻¹ ≤ (T ^ a)⁻¹ / 2 := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have val_fld_4070 : 0 ≤ N := by linarith
  have h_step_hyp_26376 : 100 * T ≤ T ^ 2 := by
    calc 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT val_fld_2864.le
      _ = T ^ 2 := by ring
  have val_fld_6406 : 10 ^ 4 ≤ T ^ 2 := by linarith
  have h_le_hyp_14658 : 100 * T ^ 2 ≤ T ^ 3 := by
    calc 100 * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right hT (pow_nonneg val_fld_2864.le 2)
      _ = T ^ 3 := by ring
  have val_fld_5644 : 10 ^ 4 * T ≤ T ^ 3 := by linarith
  have val_fld_5458 : 10 ^ 4 * T ^ 3 ≤ T ^ 5 := by
    calc 10 ^ 4 * T ^ 3 ≤ T ^ 2 * T ^ 3 := mul_le_mul_of_nonneg_right val_fld_6406 (pow_nonneg val_fld_2864.le 3)
      _ = T ^ 5 := by ring
  have h_le_hyp_8816 : 10 ^ 6 * T ^ 2 ≤ T ^ 5 := by linarith
  have core_arithmetic_eq_lem_1284 : 1 ≤ T ^ (a + 3) := one_le_pow₀ val_fld_5822
  have matrix_linear_exists_lem_1318 : 0 < T ^ (a + 3) := by linarith
  have h_le_hyp_1668 : T ^ (a + 3) * T ^ 5 ≤ G := by
    calc T ^ (a + 3) * T ^ 5 = T ^ (a + 8) := by ring
      _ ≤ G := hG
  have h_le_hyp_9544 : 1 ≤ T ^ 5 := one_le_pow₀ val_fld_5822
  have val_fld_3692 : T ^ 5 ≤ G := le_trans (le_mul_of_one_le_left (pow_nonneg val_fld_2864.le 5) core_arithmetic_eq_lem_1284) h_le_hyp_1668
  have h_step_hyp_21088 : T ^ (a + 3) ≤ G := le_trans (le_mul_of_one_le_right matrix_linear_exists_lem_1318.le h_le_hyp_9544) h_le_hyp_1668
  have h_le_hyp_11924 : 8 * T ≤ T ^ 5 := by linarith
  have h_step_hyp_11962 : 8 * T * T ^ (a + 3) ≤ G := by
    calc 8 * T * T ^ (a + 3) = T ^ (a + 3) * (8 * T) := by ring
      _ ≤ T ^ (a + 3) * T ^ 5 := mul_le_mul_of_nonneg_left h_le_hyp_11924 matrix_linear_exists_lem_1318.le
      _ ≤ G := h_le_hyp_1668
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have h_le_hyp_6532 : 8 * T ≤ G := by linarith
  have hS : N * (G + 2) ≤ 4 * T * G := by
    calc N * (G + 2) ≤ (2 * T) * (2 * G) := mul_le_mul hN (by linarith) (by linarith) (by linarith)
      _ = 4 * T * G := by ring
  have hS0 : 0 ≤ N * (G + 2) := mul_nonneg val_fld_4070 (by linarith)
  have hS1 : 1 ≤ N * (G + 2) := one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have r1 : 2 * (N * (G + 2)) ≤ G ^ 2 := by
    have : 8 * T * G ≤ G * G := mul_le_mul_of_nonneg_right h_le_hyp_6532 h_ne_zero_hyp_1506.le
    nlinarith
  set X : ℝ := 2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹ with h_step_hyp_53260
  have hXe : X = 2 * (N * (G + 2)) * T ^ (a + 3) := by rw [h_step_hyp_53260, div_inv_eq_mul]
  have hX1 : 1 ≤ X := by
    rw [hXe]
    exact one_le_mul_of_one_le_of_one_le (by linarith) core_arithmetic_eq_lem_1284
  have h_eq_hyp_1560 : X ≤ G ^ 2 := by
    rw [hXe]
    calc 2 * (N * (G + 2)) * T ^ (a + 3) ≤ 2 * (4 * T * G) * T ^ (a + 3) :=
          mul_le_mul_of_nonneg_right (by linarith) matrix_linear_exists_lem_1318.le
      _ = G * (8 * T * T ^ (a + 3)) := by ring
      _ ≤ G * G := mul_le_mul_of_nonneg_left h_step_hyp_11962 h_ne_zero_hyp_1506.le
      _ = G ^ 2 := by ring
  have hL : Real.log X ≤ G ^ 2 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_le_hyp_4022 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have h_le_hyp_10898 : 0 ≤ 2 * T * (4 * T * G) := by
    have := mul_pos (mul_pos val_fld_2864 val_fld_2864) h_ne_zero_hyp_1506
    nlinarith
  have h_le_hyp_12420 : N * (N * (G + 2)) ≤ 2 * T * (4 * T * G) := mul_le_mul hN hS hS0 (by linarith)
  have hB : 2000 * N * (N * (G + 2)) * Real.log X ≤ G ^ 4 / 2 := by
    have linear_recurrence_eq_lem_476 := mul_le_mul h_le_hyp_12420 hL h_le_hyp_4022 h_le_hyp_10898
    have linear_recurrence_eq_lem_486 : 2000 * N * (N * (G + 2)) * Real.log X = 2000 * (N * (N * (G + 2)) * Real.log X) := by ring
    have linear_recurrence_eq_lem_500 : 32000 * T ^ 2 ≤ G := by linarith
    have linear_recurrence_eq_lem_320 : 2000 * ((2 * T * (4 * T * G)) * G ^ 2) = (32000 * T ^ 2) * G ^ 3 / 2 := by ring
    have linear_recurrence_eq_lem_844 : (32000 * T ^ 2) * G ^ 3 ≤ G * G ^ 3 := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_500 (pow_nonneg h_ne_zero_hyp_1506.le 3)
    have linear_recurrence_eq_lem_372 : G * G ^ 3 = G ^ 4 := by ring
    linarith
  have hA : N * G ≤ G ^ 4 / 2 := by
    have linear_recurrence_eq_lem_486 : N * G ≤ G * G := mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_1506.le
    have linear_recurrence_eq_lem_500 : 2 ≤ G * G := by nlinarith
    have linear_recurrence_eq_lem_320 : G * G * 2 ≤ G * G * (G * G) := mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_500 (by positivity)
    nlinarith
  have r2 : N * G + 2000 * N * (N * (G + 2)) * Real.log X ≤ G ^ 4 := by linarith
  refine ⟨r1, r2, ?_, ?_⟩
  · have hD0 : 0 ≤ N * G + 2000 * N * (N * (G + 2)) * Real.log X :=
      add_nonneg (mul_nonneg val_fld_4070 h_ne_zero_hyp_1506.le) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) val_fld_4070) hS0) h_le_hyp_4022)
    have a1 : 8 * (N * (G + 2)) ≤ 8 * G ^ 2 := by
      have : 4 * T * G ≤ G * G := mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_1506.le
      nlinarith
    have a2 : N ^ 3 ≤ G := by
      have h1 : N ^ 3 ≤ (2 * T) ^ 3 := pow_le_pow_left₀ val_fld_4070 hN 3
      have h2 : (2 * T) ^ 3 = 8 * T ^ 3 := by ring
      linarith
    have polynomial_rings_le_lem_1128 : (T ^ (a + 3)) ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ matrix_linear_exists_lem_1318.le h_step_hyp_21088 3
    have h_le_hyp_13034 : 8 ≤ G ^ 10 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ G) 10)
    have p1 : 0 ≤ 8 * (N * (G + 2)) := mul_nonneg (by norm_num) hS0
    have p2 : 0 ≤ N ^ 3 := pow_nonneg val_fld_4070 3
    have core_arithmetic_ne_zero_lem_70 : 0 ≤ 8 * G ^ 2 * G := mul_nonneg (by positivity) h_ne_zero_hyp_1506.le
    have matrix_linear_le_lem_512 : 0 ≤ 8 * G ^ 2 * G * G ^ 4 := mul_nonneg core_arithmetic_ne_zero_lem_70 (by positivity)
    calc 8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log X) / ((T ^ (a + 3))⁻¹) ^ 3
        = 8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log X) * (T ^ (a + 3)) ^ 3 := by
          rw [inv_pow, div_inv_eq_mul]
      _ ≤ 8 * G ^ 2 * G * G ^ 4 * G ^ 3 :=
          mul_le_mul (mul_le_mul (mul_le_mul a1 a2 p2 (by positivity)) r2 hD0 core_arithmetic_ne_zero_lem_70) polynomial_rings_le_lem_1128
            (pow_nonneg matrix_linear_exists_lem_1318.le 3) matrix_linear_le_lem_512
      _ = 8 * G ^ 10 := by ring
      _ ≤ G ^ 10 * G ^ 10 := mul_le_mul_of_nonneg_right h_le_hyp_13034 (by positivity)
      _ = G ^ 20 := by ring
  · have hs0 : 0 < (T ^ a)⁻¹ := inv_pos.2 (pow_pos val_fld_2864 a)
    have h3 : 20 * N * (T ^ 3)⁻¹ ≤ 1 / 2 := by
      rw [mul_inv_le_iff₀ (pow_pos val_fld_2864 3)]
      linarith
    rw [pow_add, mul_inv]
    calc 20 * N * ((T ^ a)⁻¹ * (T ^ 3)⁻¹) = (T ^ a)⁻¹ * (20 * N * (T ^ 3)⁻¹) := by ring
      _ ≤ (T ^ a)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left h3 hs0.le
      _ = (T ^ a)⁻¹ / 2 := by ring

theorem abelian_heights_le_lem_264 {T : ℝ} (a : ℕ) (hT : 100 ≤ T) :
    (T ^ a)⁻¹ / 2 + (T ^ (a + 3))⁻¹ + T * (3 * (T ^ (a + 2))⁻¹) ≤ (T ^ a)⁻¹ := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have h_ne_zero_hyp_318 : T ≠ 0 := val_fld_2864.ne'
  have hs0 : 0 < (T ^ a)⁻¹ := inv_pos.2 (pow_pos val_fld_2864 a)
  have h3 : (T ^ (a + 3))⁻¹ = (T ^ a)⁻¹ * (T ^ 3)⁻¹ := by rw [pow_add, mul_inv]
  have h2 : T * (3 * (T ^ (a + 2))⁻¹) = 3 * (T ^ a)⁻¹ * T⁻¹ := by
    rw [pow_add, mul_inv, sq, mul_inv,
      show T * (3 * ((T ^ a)⁻¹ * (T⁻¹ * T⁻¹))) = 3 * (T ^ a)⁻¹ * T⁻¹ * (T * T⁻¹) by ring,
      mul_inv_cancel₀ h_ne_zero_hyp_318, mul_one]
  have core_arithmetic_le_lem_4728 : T⁻¹ ≤ 1 / 100 := by
    rw [inv_le_comm₀ val_fld_2864 (by norm_num)]
    norm_num
    linarith
  have core_arithmetic_le_lem_3670 : (T ^ 3)⁻¹ ≤ T⁻¹ := inv_anti₀ val_fld_2864 (le_self_pow₀ val_fld_5822 (by norm_num))
  rw [h3, h2]
  nlinarith [mul_le_mul_of_nonneg_left core_arithmetic_le_lem_3670 hs0.le, mul_le_mul_of_nonneg_left core_arithmetic_le_lem_4728 hs0.le]

end ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs1602
