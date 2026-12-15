module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs50
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEqPart2
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem sum_mem_lem_1366 {h : ConvexMeasureReductionNs L} {σ : Type} (s : Finset σ) (p : σ → h.W.M.F) :
    (core_arithmetic_prop_lem_1546 s p).integrable_integral_eq_of_tendsto_lem = ∑ i ∈ s, (p i).integrable_integral_eq_of_tendsto_lem := by
  have key : ∀ l : List h.W.M.F, (l.foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem = (l.map FilteredRingGrading.integrable_integral_eq_of_tendsto_lem).sum := by
    intro l
    induction l with
    | nil => simpa using FilteredRingGrading.convex_measure_eq_zero_lem_854
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, FilteredRingGrading.convex_measure_eq_lem_1062, ih]
  unfold core_arithmetic_prop_lem_1546
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem combinatorics_graph_eq_lem_3636 {h : ConvexMeasureReductionNs L} {y : h.W.M.F} (hm : y.integrable_integral_eq_of_tendsto_lem = 0) : y.matrix_linear_eq_lem_3254 = y := by
  have h1 : dist y.matrix_linear_eq_lem_3254 y = |y.integrable_integral_eq_of_tendsto_lem| := by
    rw [dist_comm]
    exact Heights.CoreArithmeticNs1618.abs_le_lem_2408 (by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact h.W.mass) y
  rw [hm, abs_zero] at h1
  exact dist_eq_zero.1 h1

theorem combinatorics_graph_eq_zero_lem_106 {h : ConvexMeasureReductionNs L} {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, towerBound → Γ j} (hL : ∀ j, Loc (Z j))
    (t : ι → ℝ≥0) : (AnalyticZeroFree.coreArithmeticDef_1216 h.W Z t).integrable_integral_eq_of_tendsto_lem = 0 := by
  unfold AnalyticZeroFree.coreArithmeticDef_1216
  rw [sum_mem_lem_1366]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [FilteredRingGrading.integral_le_lem_12, AnalyticZeroFree.combinatorics_graph_eq_zero_lem_344 h.W (hL j), mul_zero]

end AnalyticZeroFree.Field.Quantitative
