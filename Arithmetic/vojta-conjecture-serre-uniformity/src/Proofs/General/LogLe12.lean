import Proofs.NumberField.NumberFieldPlaceMvpoly43

noncomputable section
namespace aux_sym_5167.AuxNs108
open aux_sym_5167.One

namespace AuxNs6328

theorem log_le_lem_542 {d : ℕ} (hd : 1 ≤ d) : Real.log (4 * d * 4 ^ d) ≤ 5 * d := by
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  have aux_sym_6653 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have h_step_6129 : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 aux_sym_6653.le
  linarith

theorem log_le_lem_839 {d : ℕ} (hd : 1 ≤ d) : 0 ≤ Real.log (4 * d * 4 ^ d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
  exact Real.log_nonneg (by nlinarith)

theorem aux_le_lem_5524 {d : ℕ} : d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) + d.factorial ≤ (d + 3).factorial ^ 6 := by
  have h_step_51556 : 6 ≤ (d + 3).factorial := by
    have := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    rwa [show Nat.factorial 3 = 6 by rfl] at this
  have h_step_27621 : d + 1 ≤ (d + 3).factorial := (by omega : d + 1 ≤ d + 3).trans (Nat.self_le_factorial _)
  have hfN : d.factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  generalize (d + 3).factorial = N at h_step_51556 h_step_27621 hfN ⊢
  have aux_sym_1323 : (d + 1) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left h_step_27621 3
  have aux_sym_1492 : d ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have aux_sym_4257 : 2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2 ≤ 17 * N ^ 3 := by
    have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
    have : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have aux_sym_9620 : d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) ≤ N * (17 * N ^ 3) :=
    Nat.mul_le_mul (by omega) aux_sym_4257
  have aux_sym_4065 : N ≤ N ^ 4 := Nat.le_self_pow (by norm_num) N
  have aux_sym_3922 : 18 * N ^ 4 ≤ N ^ 6 := by
    calc 18 * N ^ 4 ≤ (N * N) * N ^ 4 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = N ^ 6 := by ring
  have e : N * (17 * N ^ 3) = 17 * N ^ 4 := by ring
  omega

end AuxNs6328

open AuxNs6328 in
theorem aux_lem_23090 : AuxNs6328 := by
  intro d s hs
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : s = 0 := by omega
    simp [aux_sym_471]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have hK := log_le_lem_542 hd
  have hK0 := log_le_lem_839 hd
  have hA : 2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d) ≤ 2 + 10 * ((d : ℝ) + 1) ^ 3 + 5 * d ^ 2 := by
    have := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ d)
    nlinarith
  have h_step_37854 : 0 ≤ 2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d) :=
    add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg d) hK0)
  have a1 := mul_le_mul hs' hA h_step_37854 (by linarith)
  have hfac : Real.log s.factorial ≤ d.factorial := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast Nat.factorial_le hs
  have key : ((d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) + d.factorial : ℕ) : ℝ) ≤ (aux_sym_471 d : ℝ) := by
    unfold aux_sym_471
    exact_mod_cast aux_le_lem_5524
  push_cast at key
  linarith

end aux_sym_5167.AuxNs108
