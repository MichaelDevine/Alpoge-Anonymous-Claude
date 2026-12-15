module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618GaloisPrime
import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureZmod
import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLogPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem convex_measure_prop_of_log_lem_38 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {V : Fin 2 → towerBound → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.IsZmodExistsPred4 ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.IsConvexMeasureLePred88 ω S G n V := by
  exact ConvexMeasureNs1094.convex_measure_prop_of_log_lem_44 w hreg hR hn

theorem convex_measure_prop_of_log_lem_40 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {V : Fin 2 → towerBound → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.IsZmodExistsPred4 ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.IsConvexMeasureLePred152 ω S G n V β q := by
  exact ConvexMeasureNs1094.convex_measure_prop_of_log_lem_42 w hreg hR hn

end AnalyticZeroFree.Field.Quantitative
