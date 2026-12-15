module
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem core_arithmetic_le_lem_5810 (s w : OnePoint K) (z : M.F) {ξ : CurveReduction p M} (hξ : ξ.ConvexMeasureNs310) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s z ξ - ξ.matrix_linear_le_lem_12 ≤ tensorLiouvilleDef_126 (ξ.convex_measure_eq_lem_120 w) z := by
  obtain ⟨b, hb⟩ : ∃ b : OnePoint K, b ≠ s := exists_ne s
  have h := convex_measure_le_lem_668 p hb.symm z 0 hξ
  rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, CoreArithmeticNs3666.convex_measure_eq_lem_2852] at h
  have h2 := ConvexMeasureNs1422.convex_measure_le_lem_186 ξ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z) w
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472] at h2
  linarith

end AnalyticZeroFree.Field.PolynomialRingsNs2332
