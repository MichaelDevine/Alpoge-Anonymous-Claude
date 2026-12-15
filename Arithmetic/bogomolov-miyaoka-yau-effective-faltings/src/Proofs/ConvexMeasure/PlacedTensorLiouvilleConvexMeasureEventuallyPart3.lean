module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLe
import Proofs.WittSubspace.WittSubspaceNs806AbsLe760
import Proofs.CombinatoricsGraph.WittSubspaceNs806MvpolyPolyTot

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
    fun u ℓ z' R' hu hoff fin hz => WittSubspaceNs806.padic_val_sum_le_lem d E ℓ h₀ hu hoff fin hz⟩

end ConvexMeasureNs62
end PlacedTensorLiouville
