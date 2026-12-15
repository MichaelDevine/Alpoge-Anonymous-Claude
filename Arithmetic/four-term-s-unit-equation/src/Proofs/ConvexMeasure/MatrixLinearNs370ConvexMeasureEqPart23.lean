module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart9
public import Proofs.ConvexMeasure.MatrixLinearNs370SumEqZero
import Proofs.MatrixLinear.MatrixLinearNs2544MatrixLinearEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}
theorem convex_measure_eq_lem_6026 (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) : Nonempty (ConvexMeasureNs1798 D η l G) := by
  obtain ⟨T⟩ := tensor_liouville_nonempty_lem W.mass (convexMeasureDef_540 W j) (convexMeasureDef_100 G) fun g => (matrix_linear_eventually_lem_128 h hG g).mono fun _ hd => hd.1
  obtain ⟨Z, hF, hH⟩ := (MatrixLinearNs2544.zmod_eq_lem_1024 T h hG).convex_measure_ne_zero_lem_190 T.mass
  exact ⟨T, Z, hF, hH⟩

end PlacedTensorLiouville.MatrixLinearNs370
