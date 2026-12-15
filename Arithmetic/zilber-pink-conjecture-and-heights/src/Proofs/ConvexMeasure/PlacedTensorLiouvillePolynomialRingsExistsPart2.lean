module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDisjointEq54Part2
import Proofs.CombinatoricsGraph.ConvexMeasureNs140CombinatoricsGraph666Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

theorem ConvexMeasureNs2058.polynomial_rings_exists_of_matrix_lem (m : ConvexMeasureNs2058 matrixDef_658) : Nonempty (ConvexMeasureNs2058 CombinatoricsGraphNs16) :=
  open ConvexMeasureNs140 in
  ⟨⟨m.M, m.mass, tendstoDef_16 m, convex_measure_eq_of_matrix_lem_142 m, convex_measure_eq_lem_2912 m, convex_measure_eq_of_disjoint_lem_6 m, convex_measure_eq_lem_6060 m,
    combinatoricsGraphDef_52 ∘ m.Δ, combinatorics_graph_eq_lem_4564 m⟩⟩
end PlacedTensorLiouville
