module

public import Proofs.ConvexMeasure.MatrixLinearNs370ApproxPart2
import Proofs.TensorLiouville.TopTensorLiouvilleEventuallyPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open ConvexMeasureNs34
theorem MatrixLinearNs2836.convex_measure_prop_lem_1656 (O : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (Q : MatrixLinearNs2836 O.a) (hQ : Q.CoreArithmeticNs2236) :
    ∃ (O' : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (d : ConvexMeasureNs552 O.a O'.a) (P : ConvexMeasureNs34 O'.a),
      (∀ v ≠ 0, P.F v = d.convexMeasureDef_370 (Q.F v)) ∧
      ∀ G : ConvexMeasureNs34 O.a, Q.ConvexMeasureNs1696 G → ∃ G' : ConvexMeasureNs34 O'.a, d.CoreArithmeticNs3616 G G' ∧ ConvexMeasureNs92 G' P :=
  Top.convex_measure_prop_lem_1656 O Q hQ
end PlacedTensorLiouville.MatrixLinearNs370
