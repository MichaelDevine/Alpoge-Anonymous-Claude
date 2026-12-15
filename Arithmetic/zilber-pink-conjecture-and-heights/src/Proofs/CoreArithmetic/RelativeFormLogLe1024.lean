import Proofs.WittSubspace.RelativeFormCoreArithmeticModel

noncomputable section
namespace Arithmetic2.RelativeForm
open Arithmetic2.One

namespace CoreArithmeticNs3678

theorem log_le_lem_1024 {d : ℕ} (hd : 1 ≤ d) : Real.log (4 * d * 4 ^ d) ≤ 5 * d := by
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have h_eq_hyp_1048 : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 core_arithmetic_exists_lem_828.le
  linarith

theorem log_le_lem_1568 {d : ℕ} (hd : 1 ≤ d) : 0 ≤ Real.log (4 * d * 4 ^ d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
  exact Real.log_nonneg (by nlinarith)

theorem abelian_heights_le_lem_600 {d : ℕ} : d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) + d.factorial ≤ (d + 3).factorial ^ 6 := by
  have h_le_hyp_14256 : 6 ≤ (d + 3).factorial := by
    have := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    rwa [show Nat.factorial 3 = 6 by rfl] at this
  have h_le_hyp_7720 : d + 1 ≤ (d + 3).factorial := (by omega : d + 1 ≤ d + 3).trans (Nat.self_le_factorial _)
  have hfN : d.factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  generalize (d + 3).factorial = N at h_le_hyp_14256 h_le_hyp_7720 hfN ⊢
  have witt_subspace_eq_lem_336 : (d + 1) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left h_le_hyp_7720 3
  have core_arithmetic_exists_lem_182 : d ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have matrix_linear_ne_zero_lem_334 : 2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2 ≤ 17 * N ^ 3 := by
    have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
    have : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have core_arithmetic_exists_lem_1208 : d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) ≤ N * (17 * N ^ 3) :=
    Nat.mul_le_mul (by omega) matrix_linear_ne_zero_lem_334
  have polynomial_rings_eq_lem_2634 : N ≤ N ^ 4 := Nat.le_self_pow (by norm_num) N
  have core_arithmetic_eq_lem_8902 : 18 * N ^ 4 ≤ N ^ 6 := by
    calc 18 * N ^ 4 ≤ (N * N) * N ^ 4 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = N ^ 6 := by ring
  have e : N * (17 * N ^ 3) = 17 * N ^ 4 := by ring
  omega

end CoreArithmeticNs3678

open CoreArithmeticNs3678 in
theorem abs_eq_zero_lem_330 : CoreArithmeticNs3678 := by
  intro d s hs
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : s = 0 := by omega
    simp [wittSubspaceDef_38]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have hK := log_le_lem_1024 hd
  have hK0 := log_le_lem_1568 hd
  have hA : 2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d) ≤ 2 + 10 * ((d : ℝ) + 1) ^ 3 + 5 * d ^ 2 := by
    have := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ d)
    nlinarith
  have h_ne_zero_hyp_1368 : 0 ≤ 2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d) :=
    add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg d) hK0)
  have a1 := mul_le_mul hs' hA h_ne_zero_hyp_1368 (by linarith)
  have hfac : Real.log s.factorial ≤ d.factorial := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast Nat.factorial_le hs
  have key : ((d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) + d.factorial : ℕ) : ℝ) ≤ (wittSubspaceDef_38 d : ℝ) := by
    unfold wittSubspaceDef_38
    exact_mod_cast abelian_heights_le_lem_600
  push_cast at key
  linarith

end Arithmetic2.RelativeForm
