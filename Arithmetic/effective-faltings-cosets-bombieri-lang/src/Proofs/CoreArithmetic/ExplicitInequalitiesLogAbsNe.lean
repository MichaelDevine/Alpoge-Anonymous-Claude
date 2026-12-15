module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticNs3072

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

namespace CoreArithmeticNs1956

theorem log_abs_ne_zero_lem (a b k n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 1 ≤ k) (hn : n ≤ 2 * k) :
    2 * a * b ^ n ≤ (2 * a * b ^ 2) ^ k := by
  rw [mul_pow, ← pow_mul]
  apply Nat.mul_le_mul
  · calc 2 * a = (2 * a) ^ 1 := (pow_one _).symm
      _ ≤ (2 * a) ^ k := Nat.pow_le_pow_right (by omega) hk
  · exact Nat.pow_le_pow_right hb (by omega)

end CoreArithmeticNs1956

open CoreArithmeticNs1956 in
theorem core_arithmetic_eq_lem_21630 : CoreArithmeticNs1956 := by
  intro A B n hA hB hn
  set h := n / 2 with hh
  have val_fld_2436 : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ hB
  have hc : 1 ≤ A * B ^ 2 := Nat.mul_le_mul hA val_fld_2436
  have hn' : 4 * (A * B ^ 2) ≤ n := by rw [← mul_assoc]; exact hn
  clear hn
  have h_le_hyp_12748 : 1 ≤ A * B ^ n := Nat.mul_le_mul hA (Nat.one_le_pow _ _ hB)
  have h_step_hyp_26740 : 2 * A * B ^ 2 ≤ h + 1 := by
    have e2 : 2 * A * B ^ 2 = 2 * (A * B ^ 2) := by ring
    rw [e2]
    omega
  have hk : 1 ≤ n - h := by omega
  have core_arithmetic_eq_lem_1694 : n ≤ 2 * (n - h) := by omega
  have hsum : h + (n - h) = n := by omega
  have hfac : h.factorial * (h + 1) ^ (n - h) ≤ n.factorial := by
    have key : h.factorial * (h + 1) ^ (n - h) ≤ (h + (n - h)).factorial :=
      Nat.factorial_mul_pow_le_factorial
    rwa [hsum] at key
  have deriv_coeff_nat_deg_le_lem_6 : (2 * A * B ^ 2) ^ (n - h) ≤ (h + 1) ^ (n - h) := Nat.pow_le_pow_left h_step_hyp_26740 _
  have h_eq_hyp_1326 := log_abs_ne_zero_lem A B (n - h) n hA hB hk core_arithmetic_eq_lem_1694
  have hf1 : (h + 1) ^ (n - h) ≤ h.factorial * (h + 1) ^ (n - h) :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos h)
  have : 2 * A * B ^ n = 2 * (A * B ^ n) := by ring
  omega

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
