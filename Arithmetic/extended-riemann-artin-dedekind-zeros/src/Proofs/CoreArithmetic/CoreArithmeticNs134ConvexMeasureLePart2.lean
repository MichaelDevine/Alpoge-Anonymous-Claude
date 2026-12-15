module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEventuallyPart5
public import Proofs.WittSubspace.WittSubspaceNs806AbsLe760Part2
public import Proofs.CombinatoricsGraph.WittSubspaceNs806MvpolyPolyTotPart2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs134LogPrimeSum

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

theorem convex_measure_le_lem_1526 {C : ℝ} (hC : 90 + 96 ≤ C) : d.IsPadicValLogPrimeExistsPred C := by
  intro k E h₀
  refine ⟨WittSubspaceNs806.IsPrimeSumPrimeLePred E, WittSubspaceNs806.log_prime_sum_le_lem_16 E,
    fun s => WittSubspaceNs806.log_sum_le_of_prime_lem_48 d E (combinatorics_graph_eq_lem_4570 d le_rfl) hC h₀ s, ?_⟩
  intro u ℓ z' R' hu hoff fin hz
  exact WittSubspaceNs806.padic_val_sum_le_lem d E ℓ h₀ hu hoff fin hz

end AnalyticZeroFree.CoreArithmeticNs134
