module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart36
import Proofs.CoreArithmetic.CoreArithmeticNs2004CoreArithmeticNs1538Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs176
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X]

theorem polynomial_rings_prop_of_abs_lem_38 (K : Set X) (x : X) : ∃ p : X, ConvexMeasureNs650 K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 :=
  CoreArithmeticNs2004.polynomial_rings_prop_of_abs_lem_38 K x
def proj (K : Set X) (x : X) : X := (polynomial_rings_prop_of_abs_lem_38 K x).choose
theorem sum_le_lem_562 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : ∃ b : X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b ^ 2 + ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  CoreArithmeticNs2004.sum_le_lem_562 s w x
def convexMeasureDef_750 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : X :=
  (sum_le_lem_562 s w x).choose
structure CoreArithmeticNs498 {r : Type} [DecidableEq r] (K : Finset r → Set X) : Prop where
  cc : ∀ S, ConvexMeasureNs650 (K S)
  inter : ∀ S T, K S ∩ K T = K (S ∩ T)
  abelian_heights_mem_of_submodule_lem_2 : ∀ S T, ∀ y ∈ K T, proj (K S) y ∈ K (S ∩ T)
end CoreArithmeticNs176

end PlacedTensorLiouville
