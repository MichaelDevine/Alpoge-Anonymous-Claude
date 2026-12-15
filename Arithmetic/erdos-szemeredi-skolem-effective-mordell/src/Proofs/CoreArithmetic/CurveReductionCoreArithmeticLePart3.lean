module
public import Proofs.ArtinGalois.CurveReductionCoreArithmetic22

@[expose] public section

noncomputable section



namespace Arithmetic2.CurveReduction

private theorem core_arithmetic_le_lem_1116 : (1 / 4 : ℝ) ≤ Int.fract (liouvilleNumber 2) := by
  have hm : (1 : ℝ) < 2 := by norm_num
  have hL := LiouvilleNumber.partialSum_add_remainder hm 2
  have hpos := LiouvilleNumber.remainder_pos hm 2
  have hlt := LiouvilleNumber.remainder_lt 2 (m := (2 : ℝ)) le_rfl
  have hS : LiouvilleNumber.partialSum 2 2 = 5 / 4 := by
    simp [LiouvilleNumber.partialSum, Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hS] at hL
  norm_num [Nat.factorial] at hlt
  have hfl : ⌊liouvilleNumber 2⌋ = 1 := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [Int.fract, hfl]
  push_cast
  linarith

theorem norm_le_lem_1210 {D j k : ℕ} (hj : j ≤ D) (hk : k ≤ D) (hjk : j ≠ k) :
    ‖(coreArithmeticDef_22 j - coreArithmeticDef_22 k)⁻¹‖ ≤ 4 * ((D : ℝ) + 1) ^ 2 := by
  set τ := Int.fract (liouvilleNumber 2) with hτ
  have h_le_hyp_10768 : (1 / 4 : ℝ) ≤ τ := core_arithmetic_le_lem_1116
  have h_le_hyp_8702 : (0 : ℝ) < τ := by linarith
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have schemes_curves_mem_lem_272 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsub : coreArithmeticDef_22 j - coreArithmeticDef_22 k = ((τ * ((k : ℝ) - j) / (((j : ℝ) + 1) * ((k : ℝ) + 1)) : ℝ) : ℂ) := by
    simp only [coreArithmeticDef_22, ← hτ, ← Complex.ofReal_sub]
    congr 1
    field_simp
    ring
  have hkj : (1 : ℝ) ≤ |(k : ℝ) - j| := by
    have : (k : ℤ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hjk))
    have h1 : (1 : ℤ) ≤ |(k : ℤ) - j| := Int.one_le_abs this
    exact_mod_cast h1
  have h_le_hyp_2832 : (j : ℝ) + 1 ≤ (D : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have h_le_hyp_5516 : (k : ℝ) + 1 ≤ (D : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
  rw [hsub, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos h_le_hyp_8702,
    abs_of_pos (mul_pos hj1 schemes_curves_mem_lem_272), inv_div]
  have hden : (0 : ℝ) < τ * |(k : ℝ) - j| := mul_pos h_le_hyp_8702 (by linarith)
  rw [div_le_iff₀ hden]
  calc ((j : ℝ) + 1) * ((k : ℝ) + 1) ≤ ((D : ℝ) + 1) * ((D : ℝ) + 1) :=
        mul_le_mul h_le_hyp_2832 h_le_hyp_5516 schemes_curves_mem_lem_272.le (by positivity)
    _ = 4 * ((D : ℝ) + 1) ^ 2 * (1 / 4) * 1 := by ring
    _ ≤ 4 * ((D : ℝ) + 1) ^ 2 * (τ * |(k : ℝ) - j|) := by
        rw [mul_assoc (4 * ((D : ℝ) + 1) ^ 2)]
        gcongr

end Arithmetic2.CurveReduction
