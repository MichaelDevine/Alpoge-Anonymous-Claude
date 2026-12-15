module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEventuallyPart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMemCoprimePart2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs134LogPrimeSum

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

theorem convex_measure_le_lem_3282 {C : ℝ} (hC : 16 * 90 + 416 ≤ C) : d.IsLogPrimeCoprimeExistsPred4 C := by
  intro k E p hp
  obtain ⟨hD, h_sum_hyp_8⟩ := CombinatoricsGraphSumsNs.log_prime_le_of_coprime_lem_2 d E (by norm_num : (0 : ℝ) ≤ 90)
    (combinatorics_graph_eq_lem_4570 d le_rfl) hC hp
  exact ⟨MatrixLinearNs110.convex_measure_prop_lem_1248 E.toData2 E.fin (CombinatoricsGraphSumsNs.prime_ne_zero_of_coprime_lem ℚ hp), hD, h_sum_hyp_8⟩

end AnalyticZeroFree.CoreArithmeticNs134
