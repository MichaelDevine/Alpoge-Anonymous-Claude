module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

public section

namespace Corollaries

private theorem abs_le_lem_492 (h_step_hyp_31388 : IsPolynomialRingsLePred86) {a : ℕ} (ha : 2 ≤ a)
    {b : ℤ} {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : IsPrimeEqZeroPred22 ((a : ℤ) ^ n + b).natAbs)
    (h_integral_hyp_2 : c * (a : ℝ) ^ ((n : ℝ) * (1 - 1 / 4)) ≤ coreArithmeticDef_1038 ((a : ℤ) ^ n + b)) :
    (a : ℝ) ^ n ≤ ((1 + |(b : ℝ)|) / c ^ 2) ^ 2 := by
  set t : ℝ := (a : ℝ) ^ ((n : ℝ) / 4) with ht
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ a)) (by positivity)
  have deriv_coeff_nat_deg_le_lem_6 (k : ℕ) : t ^ k = (a : ℝ) ^ ((n : ℝ) / 4 * k) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul ha0]
  have h4 : (a : ℝ) ^ n = t ^ 4 := by
    rw [deriv_coeff_nat_deg_le_lem_6, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have h3 : c * t ^ 3 ≤ coreArithmeticDef_1038 ((a : ℤ) ^ n + b) := by
    convert h_integral_hyp_2 using 3
    rw [deriv_coeff_nat_deg_le_lem_6]
    congr 1
    push_cast
    ring
  have hsq : (coreArithmeticDef_1038 ((a : ℤ) ^ n + b) : ℝ) ^ 2 ≤ t ^ 4 * (1 + |(b : ℝ)|) := by
    have hle : (coreArithmeticDef_1038 ((a : ℤ) ^ n + b) : ℝ) ^ 2 ≤ (((a : ℤ) ^ n + b).natAbs : ℝ) := by
      exact_mod_cast h_step_hyp_31388 2 _ hn
    rw [Nat.cast_natAbs, Int.cast_abs] at hle
    push_cast at hle
    have hb := abs_add_le ((a : ℝ) ^ n) (b : ℝ)
    rw [abs_of_nonneg (pow_nonneg ha0 n), h4] at hb
    rw [h4] at hle
    nlinarith [abs_nonneg (b : ℝ), one_le_pow₀ (n := 4) core_arithmetic_eq_lem_1284]
  have matrix_linear_prop_lem_1010 : 0 < t ^ 4 := by positivity
  have hct : c ^ 2 * t ^ 2 ≤ 1 + |(b : ℝ)| := by
    have core_arithmetic_eq_lem_23628 : (c * t ^ 3) ^ 2 ≤ t ^ 4 * (1 + |(b : ℝ)|) :=
      (pow_le_pow_left₀ (by positivity) h3 2).trans hsq
    have : t ^ 4 * (c ^ 2 * t ^ 2) ≤ t ^ 4 * (1 + |(b : ℝ)|) := by nlinarith
    exact le_of_mul_le_mul_left this matrix_linear_prop_lem_1010
  have polynomial_rings_eq_lem_2624 : t ^ 2 ≤ (1 + |(b : ℝ)|) / c ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [h4, show t ^ 4 = (t ^ 2) ^ 2 by ring]
  exact pow_le_pow_left₀ (by positivity) polynomial_rings_eq_lem_2624 2

theorem core_arithmetic_eq_lem_466 : IsPolynomialRingsEqPred1088 := by
  intro h_step_hyp_31388 h_integral_hyp_2 a ha b hb
  obtain ⟨c, hc, hbound⟩ := h_integral_hyp_2 a ha b hb (1 / 4) (by norm_num)
  refine (Set.finite_Iic ⌈((1 + |(b : ℝ)|) / c ^ 2) ^ 2⌉₊).subset fun n hn => ?_
  have coeff_ne_zero_of_val_lem : (a : ℤ) ^ n + b ≠ 0 := Int.natAbs_pos.mp hn.1
  have hle := abs_le_lem_492 h_step_hyp_31388 ha hc hn (hbound n coeff_ne_zero_of_val_lem)
  have hlt : (n : ℝ) < (a : ℝ) ^ n :=
    calc (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      _ ≤ (a : ℝ) ^ n := pow_le_pow_left₀ zero_le_two (by exact_mod_cast ha) n
  exact Nat.cast_le.mp ((hlt.trans_le hle).le.trans (Nat.le_ceil _))

end Corollaries
