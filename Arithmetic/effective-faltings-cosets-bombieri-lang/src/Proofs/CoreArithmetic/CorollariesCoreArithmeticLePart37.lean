module

public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

@[expose] public section

namespace Corollaries

open AbcStatement

private theorem core_arithmetic_le_lem_1862 (h_eq_hyp_9320 : IsPolynomialRingsNeZeroPred26) (h_step_hyp_31388 : IsPolynomialRingsLePred86)
    {n : ℕ} (h0 : IsPrimeEqZeroPred22 n) (h1 : IsPrimeEqZeroPred22 (n + 1)) (h2 : IsPrimeEqZeroPred22 (n + 2)) :
    naturalRadical (1 * (n * (n + 2)) * (n + 1) ^ 2) ^ 2 ≤ (n + 1) ^ 3 := by
  obtain ⟨hmul, deriv_coeff_nat_deg_le_lem_6, -, -⟩ := h_eq_hyp_9320
  have h_integral_hyp_2 : naturalRadical (1 * (n * (n + 2)) * (n + 1) ^ 2) ≤ naturalRadical n * naturalRadical (n + 2) * naturalRadical (n + 1) := by
    rw [one_mul]
    calc naturalRadical (n * (n + 2) * (n + 1) ^ 2) ≤ naturalRadical (n * (n + 2)) * naturalRadical ((n + 1) ^ 2) := hmul _ _
      _ ≤ naturalRadical n * naturalRadical (n + 2) * naturalRadical (n + 1) := by
        rw [deriv_coeff_nat_deg_le_lem_6 _ _ two_pos]
        exact Nat.mul_le_mul_right _ (hmul _ _)
  calc naturalRadical (1 * (n * (n + 2)) * (n + 1) ^ 2) ^ 2
      ≤ (naturalRadical n * naturalRadical (n + 2) * naturalRadical (n + 1)) ^ 2 := Nat.pow_le_pow_left h_integral_hyp_2 2
    _ = naturalRadical n ^ 2 * naturalRadical (n + 2) ^ 2 * naturalRadical (n + 1) ^ 2 := by ring
    _ ≤ n * (n + 2) * (n + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (h_step_hyp_31388 2 n h0) (h_step_hyp_31388 2 _ h2)) (h_step_hyp_31388 2 _ h1)
    _ ≤ (n + 1) ^ 3 := by nlinarith

theorem core_arithmetic_eq_lem_22960 : IsPolynomialRingsEqPred1376 := by
  intro h_eq_hyp_9320 h_step_hyp_31388 K habc n h0 h1 h2
  have hR := core_arithmetic_le_lem_1862 h_eq_hyp_9320 h_step_hyp_31388 h0 h1 h2
  have h_eq_hyp_1510 := habc 1 (n * (n + 2)) ((n + 1) ^ 2) one_pos (Nat.mul_pos h0.1 (by omega))
    (Nat.coprime_one_left _) (by ring)
  have h_eq_hyp_322 : ((n : ℝ) + 1) ^ 2 ≤
      K * (naturalRadical (1 * (n * (n + 2)) * (n + 1) ^ 2) : ℝ) ^ (1 + 1 / 6 : ℝ) := by
    exact_mod_cast h_eq_hyp_1510
  have hcast : (naturalRadical (1 * (n * (n + 2)) * (n + 1) ^ 2) : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by
    exact_mod_cast hR
  set R := naturalRadical (1 * (n * (n + 2)) * (n + 1) ^ 2)
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  have h_mem_hyp_1210 : (R : ℝ) ^ (1 + 1 / 6 : ℝ) ≤ N ^ (7 / 4 : ℝ) := by
    calc (R : ℝ) ^ (1 + 1 / 6 : ℝ) = ((R : ℝ) ^ 2) ^ (7 / 12 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
      _ ≤ (N ^ 3) ^ (7 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) hcast (by norm_num)
      _ = N ^ (7 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
          norm_num
  have hK : 0 ≤ K := by
    by_contra hK
    have := Real.rpow_nonneg (Nat.cast_nonneg R) (1 + 1 / 6 : ℝ)
    nlinarith
  have h_step_hyp_48920 : N ^ (1 / 4 : ℝ) ≤ K := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hN (7 / 4 : ℝ))
    calc N ^ (1 / 4 : ℝ) * N ^ (7 / 4 : ℝ) = N ^ 2 := by
          rw [← Real.rpow_add hN]
          norm_num
      _ ≤ K * N ^ (7 / 4 : ℝ) := h_eq_hyp_322.trans (mul_le_mul_of_nonneg_left h_mem_hyp_1210 hK)
  calc ((n + 1 : ℕ) : ℝ) = (N ^ (1 / 4 : ℝ)) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
        norm_num [N]
    _ ≤ K ^ 4 := pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) h_step_hyp_48920 4

end Corollaries
