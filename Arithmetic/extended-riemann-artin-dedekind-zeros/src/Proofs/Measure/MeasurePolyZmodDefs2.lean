module

public import Proofs.General.AuxModule18
public import Proofs.Measure.MeasurePolyPrimeLt

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

open Classical in
structure AuxNs1729 (L : OnePoint K → aux_sym_6424 M) : Prop where
  aux_sym_2786 : ∀ s s', s ≠ s' → aux_sym_6440.aux_sym_9799 (L (aux_sym_138 p s)) (L (aux_sym_138 p s'))
  aux_sym_4357 : ∀ s, aux_sym_10283 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} L
    (aux_sym_138 p s) = L (aux_sym_138 p s)
def auxDef_1809 (L : OnePoint K → aux_sym_6424 M) (y : aux_sym_6424 M) : Prop :=
  aux_sym_6440.AuxNs5301 (L (0 : K)) (L (1 : K)) y ∧ aux_sym_6440.AuxNs5301 (L (0 : K)) (L OnePoint.infty) y ∧
    aux_sym_6440.AuxNs5301 (L (1 : K)) (L OnePoint.infty) y
def auxDef_6940 (L : OnePoint K → aux_sym_6424 M) : Prop := ∀ s a, (L (aux_sym_138 p s)).aux_decl_3 {a} = 0
end aux_sym_4249.aux_sym_1256
