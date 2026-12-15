module

public import Proofs.ConvexMeasure.MatrixLinearNs370MeasurableLogEq
import Proofs.ConvexMeasure.MatrixLinearNs370FlatSumNe8Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense]

theorem ConvexMeasureNs90.convex_measure_prop_lem_1822 (D : ConvexMeasureNs90 W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → towerBound → ZMod p}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, ConvexMeasureNs1140 p (γ α)) :
    ConvexMeasureExactNs2 (core_arithmetic_prop_lem_1546 Finset.univ fun α => D.zmod_eq_of_measurable_lem_2 (γ α) (E α)) :=
  D.abs_eq_lem_466 hγ hE hp
end PlacedTensorLiouville.MatrixLinearNs370
