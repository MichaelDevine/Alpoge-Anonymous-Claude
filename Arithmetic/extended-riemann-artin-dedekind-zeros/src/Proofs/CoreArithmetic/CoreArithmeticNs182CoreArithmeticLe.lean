module

public import Proofs.CoreArithmetic.CoreArithmeticNs182CoreArithmeticLt

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_le_lem_2730 (hM : M.mass_2 = 1) {z : M.F} {MatrixLinearNs1918 : ℕ} (hz : ConvexMeasureNs836 z MatrixLinearNs1918) :
    norm_integral_eq_of_measurable_lem (z.convex_measure_eq_lem_126 MatrixLinearNs1918) ≤ ((2 * MatrixLinearNs1918 : ℕ) : ℝ) := by
  obtain ⟨hc, htop, hbot⟩ := hz
  have hR : (0 : ℝ) ≤ ((2 * MatrixLinearNs1918 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : (z.convex_measure_eq_lem_126 MatrixLinearNs1918).step (-((2 * MatrixLinearNs1918 : ℕ) : ℝ)) = ⊤ := by
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_412]
    refine top_le_iff.mp (htop ▸ z.anti ?_)
    push_cast
    linarith [(Nat.cast_nonneg MatrixLinearNs1918 : (0 : ℝ) ≤ MatrixLinearNs1918)]
  have h2 : ∀ a > ((2 * MatrixLinearNs1918 : ℕ) : ℝ), (z.convex_measure_eq_lem_126 MatrixLinearNs1918).step a = ⊥ := by
    intro a ha
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, hc]
    refine le_bot_iff.mp (hbot ▸ z.anti ?_)
    have : ((MatrixLinearNs1918 : ℤ) : ℝ) + 1 < a - MatrixLinearNs1918 + 1 := by push_cast at ha ⊢; linarith
    have polynomial_rings_eq_lem_148 : (MatrixLinearNs1918 : ℤ) + 1 ≤ ⌈a - (MatrixLinearNs1918 : ℝ)⌉ := by
      rw [Int.le_ceil_iff]; push_cast at this ⊢; linarith
    exact_mod_cast polynomial_rings_eq_lem_148
  have hsq := FilteredRingGrading.convex_measure_le_lem_3332 h1 h2
  rw [ConvexMeasureNs826.sum_mem_lem_2074, hM, mul_one] at hsq
  have hn : 0 ≤ norm_integral_eq_of_measurable_lem (z.convex_measure_eq_lem_126 MatrixLinearNs1918) := dist_nonneg
  nlinarith

theorem core_arithmetic_le_lem_5254 {MatrixLinearNs1918 b : ℕ} (B : ℕ → MatrixLinearNs1896 M) : 0 ≤ sumDef_190 MatrixLinearNs1918 b B := by
  unfold sumDef_190
  refine Finset.sum_nonneg fun i hi => ?_
  have hrk : 0 ≤ (B i).artinGaloisDef_56 := by
    rw [← (B i).convex_measure_ne_zero_lem_90 (p := ((1 : K), (0 : K))) (by simp)]
    exact ConvexMeasureNs826.matrix_le_lem_220 _
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hw : 0 ≤ 2 * ((k * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2 := by
    push_cast
    nlinarith [sq_nonneg (b : ℝ)]
  exact mul_nonneg hrk hw

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182
