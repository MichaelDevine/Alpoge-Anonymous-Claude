module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370
namespace ArtinGaloisNs2854
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem witt_subspace_eq_lem_3204 {k : ℕ} (E : h.ArtinGaloisNs1830 k) {p : L × L} (hp : E.MatrixLinearNs2764 p) : h.ConvexMeasureReductionNs2 (E.convex_measure_eq_lem_120 p) := by
  refine ⟨?_, fun a => ?_⟩
  · refine Set.Finite.subset (((Set.finite_Iic (2 * E.PolynomialRingsNs1248)).image
      (fun e => (E.polynomialRingsDef_1168 e).map (ConvexMeasureNs2026.matrixDef_770 p e))).union (Set.finite_singleton ⊤)) ?_
    rintro _ ⟨a, rfl⟩
    rw [ConvexMeasureNs2026.Data2.matrix_linear_eq_lem_7882 E.toData2 hp]
    by_cases he : E.IsArtinGaloisLtPred2 a ≤ 2 * E.PolynomialRingsNs1248
    · exact Or.inl ⟨E.IsArtinGaloisLtPred2 a, he, rfl⟩
    · exact Or.inr (ConvexMeasureNs2026.Data2.sum_eq_lem_690 E.toData2 hp (by omega))
  · rw [ConvexMeasureNs2026.Data2.matrix_linear_eq_lem_7882 E.toData2 hp]
    exact CoreArithmeticNs170.ConvexMeasureNs104.map _ (ConvexMeasureNs2026.Data2.matrix_linear_prop_lem_1748 E.toData2 (fun v b => (E.fin v).2 b) 0 (E.IsArtinGaloisLtPred2 a)).2

end ArtinGaloisNs2854
end AnalyticZeroFree.Field
