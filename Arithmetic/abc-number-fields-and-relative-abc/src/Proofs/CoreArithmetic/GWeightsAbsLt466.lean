import Proofs.CoreArithmetic.GModWittSubspaceNs122Part3
import Proofs.ConvexMeasure.ConvexMeasureFramesNsFramesAbsLt332

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.G
open PlacedTensorLiouville PlacedTensorLiouville.Heights

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem abs_lt_lem_466 (hd : ∀ l, dep l ≤ n) (β : WittSubspaceNs122 dep) : WittSubspaceNs122.coreArithmeticDef_96 β < n := lt_of_lt_of_le β.2 (hd _)

end Weights

end Arithmetic2.G
