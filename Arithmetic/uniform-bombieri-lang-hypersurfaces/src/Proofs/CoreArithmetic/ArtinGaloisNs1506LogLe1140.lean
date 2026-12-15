module
public import Proofs.ArtinGalois.ArtinGaloisNs1506MvpolyPoly500

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506

open Real

namespace CoreArithmeticNs1414

theorem log_le_lem_1140 (p T : ℕ) (hp : 1 ≤ p) (hT : 1 ≤ T) (h_prime_mem_hyp_6 : T ≤ p ^ 2) :
    Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) ≤ 19 * T * (1 + Real.log p) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h_le_hyp_2776 : (T : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast h_prime_mem_hyp_6
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp'
  have h_le_hyp_13528 : Real.log T ≤ 2 * Real.log p := by
    have h2 := Real.log_le_log (by linarith) h_le_hyp_2776
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have core_arithmetic_le_lem_1406 : Real.log 7 ≤ 6 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 by norm_num)
    linarith
  have h_le_hyp_5838 : Real.log 14 ≤ 13 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 14 by norm_num)
    linarith
  have hpos : (0 : ℝ) < p := by linarith
  have h_lt_hyp_1728 : (0 : ℝ) < T := by linarith
  have hL : Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) =
      Real.log 7 + 10 * Real.log p + T * (Real.log 14 + 2 * Real.log T) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [hL]
  nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_13528 h_lt_hyp_1728.le, mul_le_mul_of_nonneg_left h_le_hyp_5838 h_lt_hyp_1728.le,
    mul_le_mul_of_nonneg_left hT' lp]

end CoreArithmeticNs1414

theorem core_arithmetic_eq_lem_4220 : CoreArithmeticNs1414 := by
  intro d p T h hp hT h_prime_mem_hyp_6 hh
  have hL := CoreArithmeticNs1414.log_le_lem_1140 p T hp hT h_prime_mem_hyp_6
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp'
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hS : tensorLiouvilleDef_6 d h p = 10 ^ 8 + 10 ^ 4 * d * (h + Real.log p + 1) := rfl
  set S := tensorLiouvilleDef_6 d h p
  set x : ℝ := d * (1 + Real.log p) with hx
  have hx0 : 0 ≤ x := by positivity
  have hxS : 10 ^ 4 * x ≤ S := by
    rw [hS, hx]
    nlinarith [mul_nonneg hd hh]
  have val_fld_3424 : 10 ^ 8 ≤ S := by
    rw [hS]
    have : 0 ≤ (d : ℝ) * (h + Real.log p + 1) := by positivity
    linarith
  have h_finrank_le_hyp_120 : (d : ℝ) * Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) ≤ 19 * T * x := by
    rw [hx]
    nlinarith [mul_le_mul_of_nonneg_left hL hd]
  have h_step_hyp_20156 : (T : ℝ) * (10 ^ 4 * x) ≤ T * S := mul_le_mul_of_nonneg_left hxS (by linarith)
  have hST : S * (T + 3) ≤ S * (4 * T) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_step_hyp_48238 : 10 ^ 8 * (S * T) ≤ S * (S * T) :=
    mul_le_mul_of_nonneg_right val_fld_3424 (by nlinarith)
  nlinarith

end Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506
