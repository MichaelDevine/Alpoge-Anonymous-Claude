module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Trunc

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem TowerConstants.core_arithmetic_lt_lem_216 {g : CoreArithmeticNs2422} {L : ℕ} (t : TowerConstants g L) : (t.trunc t.n).convex_measure_eq_lem_2594 = t.IsSumLtPred4 g.K := by
  funext m μ
  simp only [WittSubspaceNs8.convex_measure_eq_lem_2594, TowerConstants.trunc, TowerConstants.IsSumLtPred4, TowerConstants.card_le_lem_910, TowerConstants.n, one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [min_eq_left (t.anti (Nat.zero_le i)), min_eq_left (t.anti (Nat.zero_le (i + L)))]
  by_cases h : m < t.scheme_eq_lem_284 i - t.scheme_eq_lem_284 (i + L) <;> simp [h]

end AnalyticZeroFree
