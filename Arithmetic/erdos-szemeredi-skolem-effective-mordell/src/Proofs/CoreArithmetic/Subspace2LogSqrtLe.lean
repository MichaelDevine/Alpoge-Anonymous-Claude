module
public import Proofs.CoreArithmetic.Subspace2DiscrFinrankLog

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2

private theorem log_sqrt_le_lem_8 {u : ℝ} (hu : 0 ≤ u) : Real.log (u + 1) ≤ Real.sqrt u := by
  have hs0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have matrix_linear_eq_lem_5150 := Real.sum_le_exp_of_nonneg hs0 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at matrix_linear_eq_lem_5150
  rw [Real.log_le_iff_le_exp (by linarith)]
  nlinarith [mul_nonneg hs0 (sq_nonneg (Real.sqrt u - 3 / 2))]

theorem sqrt_le_lem_116 : IsLogLePred88 := by
  intro u a b hu hb h
  have hs0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have h2 : u ≤ a + b * Real.sqrt u := by
    linarith [mul_le_mul_of_nonneg_left (log_sqrt_le_lem_8 hu) hb]
  nlinarith [sq_nonneg (b - Real.sqrt u)]

end Arithmetic2.Roth.Subspace2
