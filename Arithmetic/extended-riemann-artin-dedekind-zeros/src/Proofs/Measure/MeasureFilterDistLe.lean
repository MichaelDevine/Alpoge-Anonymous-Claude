module

public import Proofs.Measure.MeasureFilterDistDefs
import Proofs.Topology.EventuallyFilterContinuousSubset

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxNs355
variable {X : Type*} [MetricSpace X] [AuxNs355 X]

theorem aux_lem_28189 (x y : X) (t : ℝ) : ∃ p : X, t ∈ Set.Icc (0:ℝ) 1 → ∀ z,
    dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  AuxNs2922.dist_le_lem_267 x y t
def aux_sym_3431 (x y : X) (t : ℝ) : X := (aux_lem_28189 x y t).choose
def mid (x y : X) : X := aux_sym_3431 x y (1 / 2)
theorem dist_le_lem_306 (x y z : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : dist z (aux_sym_3431 x y t) ^ 2 ≤
    (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  (aux_lem_28189 x y t).choose_spec ht z
def AuxNs2188 (K : Set X) : Prop := ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Set.Icc (0:ℝ) 1, aux_sym_3431 x y t ∈ K
def auxDef_7301 (f : X → ℝ) : Prop :=
  ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1, (1 - t) * f x + t * f y ≤ f (aux_sym_3431 x y t)
structure AuxNs2133 (K : Set X) : Prop where
  closed : IsClosed K
  convex : AuxNs2188 K
  ne : K.Nonempty
def auxDef_12919 (x : ℕ → X) : ℕ → X
  | 0 => x 0
  | n + 1 => aux_sym_3431 (auxDef_12919 x n) (x (n + 1)) (1 / (n + 2))
def AuxNs2942 (γ : ℝ≥0 → X) (c : ℝ) : Prop := ∀ s t, dist (γ s) (γ t) = c * |(s:ℝ) - t|
def aux_sym_5047 (γ : ℝ≥0 → X) (n : X) : ℝ :=
  limUnder atTop fun t : ℝ≥0 => (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)
end AuxNs355

end aux_sym_4249
