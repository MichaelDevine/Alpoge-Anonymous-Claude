module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

theorem convex_measure_eq_lem_1026 {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) {q : K × K}
    (hq : q ≠ 0) (j : ℕ) :
    (D.matrixLinearDef_38.convex_measure_eq_lem_120 q).step ((D.PolynomialRingsNs1248 : ℝ) - j) = (D.matrix_linear_le_lem_2438 (j + 1) (j + 1)).map (ConvexMeasureNs2026.matrixDef_770 q (j + 1)) := by
  have hidx : D.IsArtinGaloisLtPred2 ((D.PolynomialRingsNs1248 : ℝ) - j) = j + 1 := by
    unfold ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2
    have hc : ⌈((D.PolynomialRingsNs1248 : ℝ) - (j : ℝ))⌉ = (D.PolynomialRingsNs1248 : ℤ) - j := by
      rw [show ((D.PolynomialRingsNs1248 : ℝ) - (j : ℝ)) = (((D.PolynomialRingsNs1248 : ℤ) - j : ℤ) : ℝ) by push_cast; ring]
      exact Int.ceil_intCast _
    rw [hc]
    omega
  change (D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 ((D.PolynomialRingsNs1248 : ℝ) - j))).convex_measure_eq_lem_120 q = _
  rw [D.matrix_linear_eq_lem_7538 _ hq, hidx]

end AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436
