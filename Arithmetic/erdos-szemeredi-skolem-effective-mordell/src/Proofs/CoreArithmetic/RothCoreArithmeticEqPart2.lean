module
public import Proofs.MatrixLinear.RothMvpolyPoly1302

@[expose] public section

namespace Arithmetic2.Roth

theorem core_arithmetic_eq_lem_18056 : IsSqrtLePred4 := by
  intro d κ _hd hk
  obtain ⟨h2, hineq⟩ := hk
  have hκ : 0 < κ := by linarith
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have deriv_coeff_nat_deg_le_lem_6 : κ ^ (2 * 2) = κ ^ 4 := by norm_num
  rw [deriv_coeff_nat_deg_le_lem_6] at hineq
  have h1 : 4 * κ ^ 2 ≤ (4 * (κ - 1)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0 : ℝ) ≤ 3 * κ - 2)]
  have hA : (d : ℝ) * (4 * κ ^ 2) ≤ κ ^ 4 :=
    le_trans (mul_le_mul_of_nonneg_left h1 core_arithmetic_exists_lem_828) hineq
  have hB : κ ^ 2 * (4 * d) ≤ κ ^ 2 * κ ^ 2 := by linarith
  have hC : 4 * (d : ℝ) ≤ κ ^ 2 := le_of_mul_le_mul_left hB (by positivity)
  calc Real.sqrt (2 * d) ≤ Real.sqrt (κ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = κ := Real.sqrt_sq hκ.le

end Arithmetic2.Roth
