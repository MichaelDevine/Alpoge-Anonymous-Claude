module
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureNs2114Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs2188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1474ConvexMeasure408

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {N : ConvexMeasureCellNs8 M}

theorem convex_measure_ne_lem_4 (matrix_linear_eq_zero_lem_912 : ∀ a, N.up.schemes_curves_eq_lem_2 {a} = 0) {y : M.F} {A : ℝ}
    (htop : ∀ a, a < -A → y.step a = ⊤) (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ}
    (hfp : ∀ D, D₀ ≤ D → N.WittSubspaceNs26 p D c y) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : ℕ) (t : (AlgClosureLoc6 p)ˣ), (t : AlgClosureLoc6 p) ^ p ^ D ≠ 1 →
      PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearExpansionNs (IsConvexMeasureEqZeroPred22 N (C⁻¹ • y) ((t : AlgClosureLoc6 p) ^ p ^ D : AlgClosureLoc6 p)) (convexMeasureDef_274 (N.tor p D t)⁻¹ • C⁻¹ • y)
        (3 / (p : ℝ) ^ D) := by
  obtain ⟨C, hC, hs⟩ := ConvexMeasureNs2188.convex_measure_eq_lem_868 htop hbot hfp
  exact ⟨C, hC, fun D t ht => ConvexMeasureNs1474.convex_measure_prop_lem_408 matrix_linear_eq_zero_lem_912 hs D t ht⟩

end ArtinDedekindLSeries.ConvexMeasureNs188
