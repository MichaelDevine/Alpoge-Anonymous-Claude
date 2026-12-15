module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart9

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

variable {𝔽 : Type} [Field 𝔽] [Infinite 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}

theorem core_arithmetic_le_lem_3454 {k : ℕ} (D : Data2 M k) {a : ℝ} (ha : a ≤ -(D.PolynomialRingsNs1248 : ℝ)) : D.matrixLinearDef_38.step a = MatrixLinearNs1896.const ⊤ := by
  show D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a) = MatrixLinearNs1896.const ⊤
  have hc : ⌈a⌉ ≤ -(D.PolynomialRingsNs1248 : ℤ) := Int.ceil_le.2 (by exact_mod_cast ha)
  have hi : 2 * D.PolynomialRingsNs1248 < D.IsArtinGaloisLtPred2 a := by unfold Data2.IsArtinGaloisLtPred2; omega
  apply MatrixLinearNs1896.ext
  funext e'
  rw [MatrixLinearNs1896.convex_measure_eq_lem_7372]
  exact D.abs_le_lem_1034 hi e'

theorem core_arithmetic_lt_lem_900 {k : ℕ} (D : Data2 M k) {a : ℝ} (ha : (D.PolynomialRingsNs1248 : ℝ) < a) : D.matrixLinearDef_38.step a = MatrixLinearNs1896.const ⊥ := by
  show D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a) = MatrixLinearNs1896.const ⊥
  have hc : (D.PolynomialRingsNs1248 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  have hi : D.IsArtinGaloisLtPred2 a = 0 := by unfold Data2.IsArtinGaloisLtPred2; omega
  rw [hi]
  apply MatrixLinearNs1896.ext
  funext e'
  rw [MatrixLinearNs1896.convex_measure_eq_lem_694]
  exact D.matrix_linear_eq_lem_8132 e'

theorem core_arithmetic_le_lem_2912 (hM : M.mass_2 = 1) (𝔟 : MatrixLinearNs1896 M) : 𝔟.artinGaloisDef_56 ≤ 1 := by
  rw [← 𝔟.convex_measure_ne_zero_lem_90 (p := ((1 : ℚ), (0 : ℚ))) (by simp)]
  calc _ ≤ ConvexMeasureNs826.matrixLinearDef_900 (⊤ : M.Sub Unit) := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone le_top
    _ = 1 := by rw [ConvexMeasureNs826.card_eq_lem_38, hM]; simp

end AnalyticZeroFree.Field
