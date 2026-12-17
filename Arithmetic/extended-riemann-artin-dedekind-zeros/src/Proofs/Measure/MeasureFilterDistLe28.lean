module

public import Proofs.Measure.MeasureInnerProdTendstoLe2
import Proofs.Topology.TendstoNhdsFilter24

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxNs355
variable {X : Type*} [MetricSpace X] [AuxNs355 X]

theorem aux_lem_20990 (K : Set X) (x : X) : ∃ p : X, AuxNs2133 K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 :=
  AuxNs3420.aux_lem_20990 K x
def proj (K : Set X) (x : X) : X := (aux_lem_20990 K x).choose
theorem sum_le_lem_161 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : ∃ b : X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b ^ 2 + ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  AuxNs3420.sum_le_lem_161 s w x
def finsetDef_384 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : X :=
  (sum_le_lem_161 s w x).choose
structure AuxNs958 {r : Type} [DecidableEq r] (K : Finset r → Set X) : Prop where
  cc : ∀ S, AuxNs2133 (K S)
  inter : ∀ S T, K S ∩ K T = K (S ∩ T)
  aux_sym_5184 : ∀ S T, ∀ y ∈ K T, proj (K S) y ∈ K (S ∩ T)
end AuxNs355

end aux_sym_4249
