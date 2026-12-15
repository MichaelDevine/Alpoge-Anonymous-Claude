module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs176
import Proofs.CoreArithmetic.CoreArithmeticNs1706CoreArithmeticSubsetPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs176
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X]

theorem convex_measure_le_lem_3732 (x y : X) (t : ℝ) : ∃ p : X, t ∈ Set.Icc (0:ℝ) 1 → ∀ z,
    dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  CoreArithmeticNs1706.core_arithmetic_le_lem_4796 x y t
def polynomial_rings_eq_lem_2166 (x y : X) (t : ℝ) : X := (convex_measure_le_lem_3732 x y t).choose
def mid (x y : X) : X := polynomial_rings_eq_lem_2166 x y (1 / 2)
theorem convex_measure_le_lem_3406 (x y z : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : dist z (polynomial_rings_eq_lem_2166 x y t) ^ 2 ≤
    (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  (convex_measure_le_lem_3732 x y t).choose_spec ht z
def ConvexMeasureNs668 (K : Set X) : Prop := ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Set.Icc (0:ℝ) 1, polynomial_rings_eq_lem_2166 x y t ∈ K
def IsConvexMeasureLePred68 (f : X → ℝ) : Prop :=
  ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1, (1 - t) * f x + t * f y ≤ f (polynomial_rings_eq_lem_2166 x y t)
structure ConvexMeasureNs650 (K : Set X) : Prop where
  closed : IsClosed K
  convex : ConvexMeasureNs668 K
  ne : K.Nonempty
def IsAbsPropPred60 (x : ℕ → X) : ℕ → X
  | 0 => x 0
  | n + 1 => polynomial_rings_eq_lem_2166 (IsAbsPropPred60 x n) (x (n + 1)) (1 / (n + 2))
def CoreArithmeticNs1718 (γ : ℝ≥0 → X) (c : ℝ) : Prop := ∀ s t, dist (γ s) (γ t) = c * |(s:ℝ) - t|
def convexMeasureDef_398 (γ : ℝ≥0 → X) (n : X) : ℝ :=
  limUnder atTop fun t : ℝ≥0 => (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)
end CoreArithmeticNs176

end PlacedTensorLiouville
