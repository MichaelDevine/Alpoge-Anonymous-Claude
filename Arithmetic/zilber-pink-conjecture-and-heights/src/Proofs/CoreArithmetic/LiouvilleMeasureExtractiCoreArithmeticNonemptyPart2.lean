module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticExistsPart6
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiPowersMatrix440Part2
import Proofs.CoreArithmetic.TensorLiouvilleNs2CoverCoreArithmeticCoverPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

theorem core_arithmetic_nonempty_of_disjoint_lem {F : Flat} (hF : F.WittSubspaceNs908) {r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} (h : CombinatoricsGraphNs448 F r)
    (h0 : CombinatoricsGraphNs402 r) {I I' : Finset matrixDef_658} (hd : Disjoint I I') : Nonempty (MatrixStruct102 r I I') := by
  obtain ⟨F', hF', hm⟩ := combinatorics_graph_eq_lem_2560 F hF
  exact TensorLiouvilleNs2.ConvexMeasureNs30.core_arithmetic_nonempty_of_disjoint_lem ⟨hm, hF, hF', h, h0⟩ hd

end PlacedTensorLiouville.LiouvilleMeasureExtraction
