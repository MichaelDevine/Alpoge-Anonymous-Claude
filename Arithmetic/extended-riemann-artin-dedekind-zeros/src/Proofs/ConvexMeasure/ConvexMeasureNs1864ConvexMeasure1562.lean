module
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureNs2114Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1864
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {N : ConvexMeasureCellNs8 M}

theorem convex_measure_prop_lem_1562 {D : ℕ} {c : ℝ} {y : M.F} (h : N.WittSubspaceNs26 p D c y) (A : ℝ≥0) :
    N.WittSubspaceNs26 p D (max c 0) (y.convex_measure_le_lem_8 A) := by
  intro f hf hper a
  have hs := (h.mono (le_max_left c 0)) f hf hper
  have h0 : 0 ≤ max c 0 / (p : ℝ) ^ D := div_nonneg (le_max_right c 0) (pow_nonneg (Nat.cast_nonneg p) D)
  rw [FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs <;> first
    | exact le_top
    | exact hs a
    | exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906 _).le.trans bot_le
    | (exfalso; linarith)

theorem convex_measure_eq_lem_2844 (u : (TensorLiouvilleTellNs M)ˣ) (A : ℝ≥0) (y : M.F) :
    convexMeasureDef_274 u • y.convex_measure_le_lem_8 A = (convexMeasureDef_274 u • y).convex_measure_le_lem_8 A := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [ConvexMeasureLatticeNs.convex_measure_eq_lem_7182, FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_le_lem_2954, ConvexMeasureLatticeNs.convex_measure_eq_lem_7182]
  split_ifs <;> first
    | rfl
    | exact OrderIso.map_top _
    | exact OrderIso.map_bot _

theorem convex_measure_prop_lem_1060 {L : Type} [CoreArithmeticExtendNs4 L] {x y : FilteredRingGrading L} {c : ℝ} (hc : 0 ≤ c) (h : MatrixLinearExpansionNs x y c)
    (A : ℝ≥0) : MatrixLinearExpansionNs (x.convex_measure_le_lem_8 A) (y.convex_measure_le_lem_8 A) c := by
  have key : ∀ {z w : FilteredRingGrading L}, (∀ a, z.step a ≤ w.step (a - c)) →
      ∀ a, (z.convex_measure_le_lem_8 A).step a ≤ (w.convex_measure_le_lem_8 A).step (a - c) := by
    intro z w hzw a
    rw [FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_le_lem_2954]
    split_ifs <;> first
      | exact le_top
      | exact bot_le
      | exact hzw a
      | (exfalso; linarith)
  exact ⟨key h.1, key h.2⟩

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1864
