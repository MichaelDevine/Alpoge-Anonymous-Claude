module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

class CoreArithmeticNs3666 (X : Type*) [MetricSpace X] extends Zero X, MulAction ℝ≥0 X where
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  tensor_liouville_eq_lem_858 : ∀ (a : ℝ≥0) (x y : X), dist (a • x) (a • y) = a * dist x y
  abs_eq_fld : ∀ (a b : ℝ≥0) (x : X), dist (a • x) (b • x) = |(a:ℝ) - b| * dist x 0

namespace CoreArithmeticNs3666
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X]
def norm_integral_eq_of_measurable_lem (x : X) : ℝ := dist x 0
def tensorLiouvilleDef_126 (x y : X) : ℝ := (norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 - dist x y ^ 2) / 2
variable [CoreArithmeticNs176 X]
def box (x y : X) : X := (2 : ℝ≥0) • CoreArithmeticNs176.mid x y
scoped infixl:65 " ⊞₂ " => box
structure CoreArithmeticNs488 (K : Set X) : Prop where
  zero : (0 : X) ∈ K
  smul : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K
  box : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K
  add : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, tensorLiouvilleDef_126 z (x ⊞₂ y) = tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z y
def ConvexMeasureNs1122 (n n' z : X) : Prop := tensorLiouvilleDef_126 z n + tensorLiouvilleDef_126 z n' = 0
def abs_eq_zero_lem_246 (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => abs_eq_zero_lem_246 x n ⊞₂ x n
end CoreArithmeticNs3666

end PlacedTensorLiouville
