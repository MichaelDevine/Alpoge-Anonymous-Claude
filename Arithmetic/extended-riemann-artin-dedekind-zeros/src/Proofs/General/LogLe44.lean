module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open scoped BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs2782

theorem log_le_lem_225 {T G N : ℝ} (a : ℕ) (hT : 100 ≤ T) (hG : T ^ (a + 8) ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 2 * T) :
    2 * (N * (G + 2)) ≤ G ^ 2 ∧
    N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹) ≤ G ^ 4 ∧
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) *
      Real.log (2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹)) / ((T ^ (a + 3))⁻¹) ^ 3 ≤ G ^ 20 ∧
    20 * N * (T ^ (a + 3))⁻¹ ≤ (T ^ a)⁻¹ / 2 := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have aux_sym_6804 : 0 ≤ N := by linarith
  have h_step_23329 : 100 * T ≤ T ^ 2 := by
    calc 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT aux_sym_4786.le
      _ = T ^ 2 := by ring
  have aux_sym_10464 : 10 ^ 4 ≤ T ^ 2 := by linarith
  have h_step_53049 : 100 * T ^ 2 ≤ T ^ 3 := by
    calc 100 * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right hT (pow_nonneg aux_sym_4786.le 2)
      _ = T ^ 3 := by ring
  have aux_sym_9278 : 10 ^ 4 * T ≤ T ^ 3 := by linarith
  have aux_sym_8951 : 10 ^ 4 * T ^ 3 ≤ T ^ 5 := by
    calc 10 ^ 4 * T ^ 3 ≤ T ^ 2 * T ^ 3 := mul_le_mul_of_nonneg_right aux_sym_10464 (pow_nonneg aux_sym_4786.le 3)
      _ = T ^ 5 := by ring
  have h_step_31534 : 10 ^ 6 * T ^ 2 ≤ T ^ 5 := by linarith
  have aux_sym_799 : 1 ≤ T ^ (a + 3) := one_le_pow₀ aux_sym_9572
  have aux_sym_9449 : 0 < T ^ (a + 3) := by linarith
  have h_step_6257 : T ^ (a + 3) * T ^ 5 ≤ G := by
    calc T ^ (a + 3) * T ^ 5 = T ^ (a + 8) := by ring
      _ ≤ G := hG
  have h_step_33925 : 1 ≤ T ^ 5 := one_le_pow₀ aux_sym_9572
  have aux_sym_6163 : T ^ 5 ≤ G := le_trans (le_mul_of_one_le_left (pow_nonneg aux_sym_4786.le 5) aux_sym_799) h_step_6257
  have h_step_18662 : T ^ (a + 3) ≤ G := le_trans (le_mul_of_one_le_right aux_sym_9449.le h_step_33925) h_step_6257
  have h_step_42788 : 8 * T ≤ T ^ 5 := by linarith
  have h_step_10540 : 8 * T * T ^ (a + 3) ≤ G := by
    calc 8 * T * T ^ (a + 3) = T ^ (a + 3) * (8 * T) := by ring
      _ ≤ T ^ (a + 3) * T ^ 5 := mul_le_mul_of_nonneg_left h_step_42788 aux_sym_9449.le
      _ ≤ G := h_step_6257
  have h_step_41509 : 0 < G := by linarith
  have h_step_23384 : 8 * T ≤ G := by linarith
  have hS : N * (G + 2) ≤ 4 * T * G := by
    calc N * (G + 2) ≤ (2 * T) * (2 * G) := mul_le_mul hN (by linarith) (by linarith) (by linarith)
      _ = 4 * T * G := by ring
  have hS0 : 0 ≤ N * (G + 2) := mul_nonneg aux_sym_6804 (by linarith)
  have hS1 : 1 ≤ N * (G + 2) := one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have r1 : 2 * (N * (G + 2)) ≤ G ^ 2 := by
    have : 8 * T * G ≤ G * G := mul_le_mul_of_nonneg_right h_step_23384 h_step_41509.le
    nlinarith
  set X : ℝ := 2 * (N * (G + 2)) / (T ^ (a + 3))⁻¹ with h_step_47152
  have hXe : X = 2 * (N * (G + 2)) * T ^ (a + 3) := by rw [h_step_47152, div_inv_eq_mul]
  have hX1 : 1 ≤ X := by
    rw [hXe]
    exact one_le_mul_of_one_le_of_one_le (by linarith) aux_sym_799
  have h_step_9071 : X ≤ G ^ 2 := by
    rw [hXe]
    calc 2 * (N * (G + 2)) * T ^ (a + 3) ≤ 2 * (4 * T * G) * T ^ (a + 3) :=
          mul_le_mul_of_nonneg_right (by linarith) aux_sym_9449.le
      _ = G * (8 * T * T ^ (a + 3)) := by ring
      _ ≤ G * G := mul_le_mul_of_nonneg_left h_step_10540 h_step_41509.le
      _ = G ^ 2 := by ring
  have hL : Real.log X ≤ G ^ 2 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_step_14704 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have h_step_38969 : 0 ≤ 2 * T * (4 * T * G) := by
    have := mul_pos (mul_pos aux_sym_4786 aux_sym_4786) h_step_41509
    nlinarith
  have h_step_44574 : N * (N * (G + 2)) ≤ 2 * T * (4 * T * G) := mul_le_mul hN hS hS0 (by linarith)
  have hB : 2000 * N * (N * (G + 2)) * Real.log X ≤ G ^ 4 / 2 := by
    have aux_sym_5270 := mul_le_mul h_step_44574 hL h_step_14704 h_step_38969
    have aux_sym_5336 : 2000 * N * (N * (G + 2)) * Real.log X = 2000 * (N * (N * (G + 2)) * Real.log X) := by ring
    have aux_sym_5555 : 32000 * T ^ 2 ≤ G := by linarith
    have aux_sym_3657 : 2000 * ((2 * T * (4 * T * G)) * G ^ 2) = (32000 * T ^ 2) * G ^ 3 / 2 := by ring
    have aux_sym_9236 : (32000 * T ^ 2) * G ^ 3 ≤ G * G ^ 3 := mul_le_mul_of_nonneg_right aux_sym_5555 (pow_nonneg h_step_41509.le 3)
    have aux_sym_4183 : G * G ^ 3 = G ^ 4 := by ring
    linarith
  have hA : N * G ≤ G ^ 4 / 2 := by
    have aux_sym_5336 : N * G ≤ G * G := mul_le_mul_of_nonneg_right (by linarith) h_step_41509.le
    have aux_sym_5555 : 2 ≤ G * G := by nlinarith
    have aux_sym_3657 : G * G * 2 ≤ G * G * (G * G) := mul_le_mul_of_nonneg_left aux_sym_5555 (by positivity)
    nlinarith
  have r2 : N * G + 2000 * N * (N * (G + 2)) * Real.log X ≤ G ^ 4 := by linarith
  refine ⟨r1, r2, ?_, ?_⟩
  · have hD0 : 0 ≤ N * G + 2000 * N * (N * (G + 2)) * Real.log X :=
      add_nonneg (mul_nonneg aux_sym_6804 h_step_41509.le) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) aux_sym_6804) hS0) h_step_14704)
    have a1 : 8 * (N * (G + 2)) ≤ 8 * G ^ 2 := by
      have : 4 * T * G ≤ G * G := mul_le_mul_of_nonneg_right (by linarith) h_step_41509.le
      nlinarith
    have a2 : N ^ 3 ≤ G := by
      have h1 : N ^ 3 ≤ (2 * T) ^ 3 := pow_le_pow_left₀ aux_sym_6804 hN 3
      have h2 : (2 * T) ^ 3 = 8 * T ^ 3 := by ring
      linarith
    have aux_sym_6438 : (T ^ (a + 3)) ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ aux_sym_9449.le h_step_18662 3
    have h_step_46964 : 8 ≤ G ^ 10 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ G) 10)
    have p1 : 0 ≤ 8 * (N * (G + 2)) := mul_nonneg (by norm_num) hS0
    have p2 : 0 ≤ N ^ 3 := pow_nonneg aux_sym_6804 3
    have aux_sym_838 : 0 ≤ 8 * G ^ 2 * G := mul_nonneg (by positivity) h_step_41509.le
    have aux_sym_2364 : 0 ≤ 8 * G ^ 2 * G * G ^ 4 := mul_nonneg aux_sym_838 (by positivity)
    calc 8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log X) / ((T ^ (a + 3))⁻¹) ^ 3
        = 8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log X) * (T ^ (a + 3)) ^ 3 := by
          rw [inv_pow, div_inv_eq_mul]
      _ ≤ 8 * G ^ 2 * G * G ^ 4 * G ^ 3 :=
          mul_le_mul (mul_le_mul (mul_le_mul a1 a2 p2 (by positivity)) r2 hD0 aux_sym_838) aux_sym_6438
            (pow_nonneg aux_sym_9449.le 3) aux_sym_2364
      _ = 8 * G ^ 10 := by ring
      _ ≤ G ^ 10 * G ^ 10 := mul_le_mul_of_nonneg_right h_step_46964 (by positivity)
      _ = G ^ 20 := by ring
  · have hs0 : 0 < (T ^ a)⁻¹ := inv_pos.2 (pow_pos aux_sym_4786 a)
    have h3 : 20 * N * (T ^ 3)⁻¹ ≤ 1 / 2 := by
      rw [mul_inv_le_iff₀ (pow_pos aux_sym_4786 3)]
      linarith
    rw [pow_add, mul_inv]
    calc 20 * N * ((T ^ a)⁻¹ * (T ^ 3)⁻¹) = (T ^ a)⁻¹ * (20 * N * (T ^ 3)⁻¹) := by ring
      _ ≤ (T ^ a)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left h3 hs0.le
      _ = (T ^ a)⁻¹ / 2 := by ring

theorem aux_le_lem_2116 {T : ℝ} (a : ℕ) (hT : 100 ≤ T) :
    (T ^ a)⁻¹ / 2 + (T ^ (a + 3))⁻¹ + T * (3 * (T ^ (a + 2))⁻¹) ≤ (T ^ a)⁻¹ := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have h_step_9666 : T ≠ 0 := aux_sym_4786.ne'
  have hs0 : 0 < (T ^ a)⁻¹ := inv_pos.2 (pow_pos aux_sym_4786 a)
  have h3 : (T ^ (a + 3))⁻¹ = (T ^ a)⁻¹ * (T ^ 3)⁻¹ := by rw [pow_add, mul_inv]
  have h2 : T * (3 * (T ^ (a + 2))⁻¹) = 3 * (T ^ a)⁻¹ * T⁻¹ := by
    rw [pow_add, mul_inv, sq, mul_inv,
      show T * (3 * ((T ^ a)⁻¹ * (T⁻¹ * T⁻¹))) = 3 * (T ^ a)⁻¹ * T⁻¹ * (T * T⁻¹) by ring,
      mul_inv_cancel₀ h_step_9666, mul_one]
  have aux_sym_7635 : T⁻¹ ≤ 1 / 100 := by
    rw [inv_le_comm₀ aux_sym_4786 (by norm_num)]
    norm_num
    linarith
  have aux_sym_5959 : (T ^ 3)⁻¹ ≤ T⁻¹ := inv_anti₀ aux_sym_4786 (le_self_pow₀ aux_sym_9572 (by norm_num))
  rw [h3, h2]
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_5959 hs0.le, mul_le_mul_of_nonneg_left aux_sym_7635 hs0.le]

end aux_sym_10207.AuxNs124.AuxNs2782
