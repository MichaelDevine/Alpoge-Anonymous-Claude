module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic1216Part3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def coreArithmeticDef_2094 (T : ∀ l : Λ, CoreArithmeticNs106 D n η l) (a : Λ × Fin n → ℝ≥0) : ConvexMeasureNs1340 W n := fun E =>
  core_arithmetic_prop_lem_1546 Finset.univ fun q : Λ × Fin n => a q • (T q.1).G (q.2 + 1) E

def sumDef_450 (D : ConvexMeasureNs90 W) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) : ConvexMeasureNs1340 W n :=
  convexMeasureDef_818 D n fun _ => 1 - ∑ l ∈ Λ, convexMeasureDef_566 η l

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
