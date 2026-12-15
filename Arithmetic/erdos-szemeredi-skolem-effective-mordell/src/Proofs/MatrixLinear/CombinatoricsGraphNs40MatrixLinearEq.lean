module
public import Proofs.CoreArithmetic.CoreAbsSumEq
public import Mathlib.LinearAlgebra.Matrix.Gershgorin

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.CombinatoricsGraphNs40

open Arithmetic2.WittSubspaceWeightNs10.Core

theorem matrix_linear_eq_lem_7260 : IsCoreArithmeticEqPred2450 := by
  intro hD ι _ _ Λ U B hU hB h_card_hyp_76 hN
  set M := Fintype.card ι
  set r : ℝ := √((M : ℝ) / B)
  have key := fun b : ι => hD ι Λ U B hU hB h_card_hyp_76 hN (fun i => if i = b then (M : ℝ) * r else 0)
  choose v h_mem_hyp_4258 abs_sum_le_lem_246 using key
  have core_arithmetic_eq_lem_15176 : ∀ b i, |(v b i : ℝ) - U * (if i = b then (M : ℝ) * r else 0)| ≤ U * (r / 2) := abs_sum_le_lem_246
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  have hoff : ∀ b i, i ≠ b → |(v b i : ℝ)| ≤ U * (r / 2) := by
    intro b i hib
    simpa only [hib, ite_false, mul_zero, sub_zero] using core_arithmetic_eq_lem_15176 b i
  have hdiag : ∀ b, U * (M * r) - |(v b b : ℝ)| ≤ U * (r / 2) := by
    intro b
    have hd : |(v b b : ℝ) - U * (M * r)| ≤ U * (r / 2) := by simpa only [eq_self_iff_true, ite_true] using core_arithmetic_eq_lem_15176 b b
    have h2 := abs_sub_abs_le_abs_sub (U * (M * r) : ℝ) (v b b)
    rw [abs_sub_comm] at h2
    rw [abs_of_nonneg (by positivity)] at h2
    linarith
  refine ⟨v, h_mem_hyp_4258, ?_, ?_⟩
  · have hA : ((Matrix.of v).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      apply det_ne_zero_of_sum_row_lt_diag
      intro k
      simp only [Matrix.map_apply, Matrix.of_apply, Real.norm_eq_abs]
      have hM : 0 < M := Fintype.card_pos_iff.mpr ⟨k⟩
      have hMr : (0 : ℝ) < r := Real.sqrt_pos.mpr (by positivity)
      have hsum : ∑ j ∈ Finset.univ.erase k, |(v k j : ℝ)|
          ≤ ((Finset.univ.erase k).card : ℝ) * (U * (r / 2)) := by
        rw [← nsmul_eq_mul]
        apply Finset.sum_le_card_nsmul
        intro j hj
        exact hoff k j (Finset.ne_of_mem_erase hj)
      have hcard : ((Finset.univ.erase k).card : ℝ) + 1 = M := by
        exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ k)
      have h_card_le_hyp_198 : ((Finset.univ.erase k).card : ℝ) = M - 1 := by linarith
      rw [h_card_le_hyp_198] at hsum
      have h_lt_hyp_2154 : (0 : ℝ) < M := by exact_mod_cast hM
      have h_lt_hyp_312 : 0 < (U : ℝ) * M * r := by positivity
      have := hdiag k
      nlinarith
    intro h0
    apply hA
    rw [← Int.cast_det, h0, Int.cast_zero]
  · intro b i
    have h_le_hyp_1910 : 0 ≤ (U : ℝ) * r := by positivity
    by_cases hib : i = b
    · subst hib
      have hd : |(v i i : ℝ) - U * (M * r)| ≤ U * (r / 2) := by simpa only [eq_self_iff_true, ite_true] using core_arithmetic_eq_lem_15176 i i
      have h2 := abs_sub_abs_le_abs_sub (v i i : ℝ) (U * (M * r))
      rw [abs_of_nonneg (show (0 : ℝ) ≤ U * (M * r) by positivity)] at h2
      nlinarith
    · have := hoff b i hib
      have h_lt_hyp_312 : 0 ≤ (U : ℝ) * M * r := by positivity
      nlinarith

end Arithmetic2.WittSubspaceWeightNs10.CombinatoricsGraphNs40
