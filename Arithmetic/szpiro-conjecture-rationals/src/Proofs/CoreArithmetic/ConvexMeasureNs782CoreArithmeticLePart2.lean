module

public import Proofs.CoreArithmetic.ConvexMeasureNs782CoprimeNeZero

@[expose] public section

namespace Corollaries.ConvexMeasureNs782

open AbcStatement Real

private theorem core_arithmetic_le_lem_4648 {c M : ℝ} (hc : 0 < c)
    (h : c ≤ M * c ^ ((6 : ℝ) / 7)) : c ≤ M ^ 7 := by
  have hsplit : c = c ^ ((1 : ℝ) / 7) * c ^ ((6 : ℝ) / 7) := by
    rw [← rpow_add hc]; norm_num
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : c ^ ((1 : ℝ) / 7) ≤ M := by
    nth_rw 1 [hsplit] at h
    exact le_of_mul_le_mul_right h (rpow_pos_of_pos hc _)
  calc c = (c ^ ((1 : ℝ) / 7)) ^ 7 := by
        rw [← rpow_natCast, ← rpow_mul hc.le]; norm_num
    _ ≤ M ^ 7 := pow_le_pow_left₀ (rpow_nonneg hc.le _) witt_subspace_prop_of_mvpoly_poly_lem_138 7

theorem core_arithmetic_lt_lem_494 : IsCoreArithmeticEqPred1596 := by
  intro K hK L hL a b ha hb hab h_integral_hyp_2
  have hc : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by positivity
  have habc := hK 34 a b (a + b) ha hb hab rfl
  rw [show (1 : ℝ) + 1 / ((34 : ℕ) + 1 : ℝ) = 36 / 35 by norm_num] at habc
  have h_le_hyp_4022 : 0 ≤ L := zero_le_one.trans hL
  have h_eq_hyp_2980 : (naturalRadical (a * b * (a + b)) : ℝ) ^ ((36 : ℝ) / 35) ≤
      L ^ ((36 : ℝ) / 35) * ((a + b : ℕ) : ℝ) ^ ((6 : ℝ) / 7) := by
    calc (naturalRadical (a * b * (a + b)) : ℝ) ^ ((36 : ℝ) / 35)
        ≤ (L * ((a + b : ℕ) : ℝ) ^ ((5 : ℝ) / 6)) ^ ((36 : ℝ) / 35) :=
          rpow_le_rpow (Nat.cast_nonneg _) h_integral_hyp_2 (by norm_num)
      _ = L ^ ((36 : ℝ) / 35) * ((a + b : ℕ) : ℝ) ^ ((6 : ℝ) / 7) := by
          rw [mul_rpow h_le_hyp_4022 (rpow_nonneg hc.le _), ← rpow_mul hc.le]; norm_num
  have h_eq_hyp_1326 : ((a + b : ℕ) : ℝ) ≤ ((K 34 : ℝ) * L ^ ((36 : ℝ) / 35)) ^ 7 := by
    refine core_arithmetic_le_lem_4648 hc ?_
    calc ((a + b : ℕ) : ℝ) ≤ (K 34 : ℝ) * (naturalRadical (a * b * (a + b)) : ℝ) ^ ((36 : ℝ) / 35) := habc
      _ ≤ (K 34 : ℝ) * (L ^ ((36 : ℝ) / 35) * ((a + b : ℕ) : ℝ) ^ ((6 : ℝ) / 7)) :=
          mul_le_mul_of_nonneg_left h_eq_hyp_2980 (Nat.cast_nonneg _)
      _ = (K 34 : ℝ) * L ^ ((36 : ℝ) / 35) * ((a + b : ℕ) : ℝ) ^ ((6 : ℝ) / 7) := by ring
  calc ((a + b : ℕ) : ℝ) ≤ ((K 34 : ℝ) * L ^ ((36 : ℝ) / 35)) ^ 7 := h_eq_hyp_1326
    _ = (K 34 : ℝ) ^ 7 * L ^ ((36 : ℝ) / 5) := by
        rw [mul_pow, ← rpow_natCast (L ^ _), ← rpow_mul h_le_hyp_4022]; norm_num
    _ ≤ (K 34 : ℝ) ^ 7 * L ^ 8 := by
        gcongr
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_le hL (by norm_num)

end Corollaries.ConvexMeasureNs782
