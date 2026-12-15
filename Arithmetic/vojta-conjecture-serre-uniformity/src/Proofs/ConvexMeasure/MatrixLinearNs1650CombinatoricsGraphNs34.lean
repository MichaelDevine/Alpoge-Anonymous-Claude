module

public import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeZmod28
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1540

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs1650
open Heights

structure CombinatoricsGraphNs34 (X : WittSubspaceNs304) (R : ConvexMeasureNs2052) extends ConvexMeasureNs30 R where
  exact : ∀ᶠ p in R.primeDef_32, X p.2 (A.res p.2) R.n (ζ p) (abs_ne_zero_lem_140 p.1)
  normal : ∀ᶠ p in R.primeDef_32, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod ((p.2 : ℕ) ^ R.n)) a,
    MatrixLinearNs1134 (fun ω α => E α ω) →
      (ζ p E a).schemes_curves_eq_lem_2 = ProbabilityTheory.gaussianReal 0 (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ p E a) ^ 2).toNNReal

end PlacedTensorLiouville.MatrixLinearNs1650
