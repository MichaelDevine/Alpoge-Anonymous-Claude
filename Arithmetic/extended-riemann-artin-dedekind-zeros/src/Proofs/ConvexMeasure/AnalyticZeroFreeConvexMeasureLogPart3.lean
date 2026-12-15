module
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNs228
import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure150

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_prop_of_log_lem_38 (w : CombinatoricsGraphNs232) {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : ConvexMeasureNs2052 ω S G) {n : ℕ} {V : Fin 2 → towerBound → ℤ}
    {q CoreArithmeticNs1650 : ℕ} [NeZero q] (hR : IsZmodExistsPred4 ω S n V q CoreArithmeticNs1650) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    IsConvexMeasureLePred88 w ω S G n V := by
  exact ConvexMeasureNs1094.convex_measure_prop_of_log_lem_44 w hreg hR hn

theorem convex_measure_prop_of_log_lem_40 (w : CombinatoricsGraphNs232) {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : ConvexMeasureNs2052 ω S G) {n : ℕ} {V : Fin 2 → towerBound → ℤ}
    {q CoreArithmeticNs1650 : ℕ} [NeZero q] (hR : IsZmodExistsPred4 ω S n V q CoreArithmeticNs1650) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    IsConvexMeasureLePred152 w ω S G n V q := by
  exact ConvexMeasureNs1094.convex_measure_prop_of_log_lem_42 w hreg hR hn

end AnalyticZeroFree
