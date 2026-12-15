module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLePart2
import Proofs.WittSubspace.WittSubspaceNs806AbsLe760Part2
import Proofs.CombinatoricsGraph.WittSubspaceNs806MvpolyPolyTotPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs62
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

theorem convex_measure_eventually_lem_158 : ∀ᶠ C in atTop, d.IsPadicValLogPrimeExistsPred C := by
  obtain ⟨C₀, hC₀⟩ := d.convex_measure_eventually_lem_88.exists
  filter_upwards [eventually_ge_atTop (C₀ + 96)] with C hC k E h₀
  exact ⟨WittSubspaceNs806.IsPrimeSumPrimeLePred E, WittSubspaceNs806.log_prime_sum_le_lem_16 E, WittSubspaceNs806.log_sum_le_of_prime_lem_48 d E hC₀ hC h₀,
    fun u ℓ _ _ hu hoff fin hz => WittSubspaceNs806.padic_val_sum_le_lem d E ℓ h₀ hu hoff fin hz⟩

end ConvexMeasureNs62
end PlacedTensorLiouville
