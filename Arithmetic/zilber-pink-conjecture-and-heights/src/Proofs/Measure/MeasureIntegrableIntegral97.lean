module

public import Proofs.Measure.MeasurableMeasureIntegrableLe66
import Proofs.Measure.MeasurableMeasureIntegrable77
import Proofs.Measure.MeasurableMeasureIntegrableEq37

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]
def aux_sym_7623 (x y : aux_sym_6440 L) : ℝ := ∫ p, p.1 * p.2 ∂aux_decl_825 x y
theorem integral_eq_lem_76 (x y : aux_sym_6440 L) : integralDef_9 x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂aux_decl_825 x y :=
  AuxNs2919.integral_eq_lem_76 x y
theorem integrable_lem_19 (x y : aux_sym_6440 L) (r : ℝ) (hr : 0 ≤ r) :
    Integrable fun a => AuxStruct315.rel (x.step a) (y.step (a - r)) :=
  AuxNs2919.integrable_lem_19 x y r
theorem aux_sym_9886 (x y : aux_sym_6440 L) (r : ℝ) (hr : 0 ≤ r) :
    aux_sym_3447 x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂aux_decl_825 x y :=
  AuxNs2919.aux_sym_9886 x y r
theorem integrable_lem_15 (x y : aux_sym_6440 L) : IntegrableOn (aux_sym_3447 x y) (Set.Ioi 0) :=
  AuxNs2919.integrable_lem_15 x y
theorem aux_mem_lem_1750 {S : Sublattice L} {x y : aux_sym_6440 L} (hx : (Set.range x.step).Finite)
    (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (aux_sym_39 x y).step c ∈ S :=
  AuxNs4192.aux_mem_lem_1750 hx hxS hyS c
theorem aux_eq_lem_129 (x y : aux_sym_6440 L) : aux_sym_39 x y = aux_sym_39 y x :=
  AuxNs4192.aux_eq_lem_129 x y
theorem aux_le_lem_6268 (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : aux_sym_6440 L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : integralDef_6 deg x + integralDef_6 deg y ≤ integralDef_6 deg (aux_sym_39 x y) :=
  AuxNs4192.aux_le_lem_6268 deg S h0 sup hx hy hxS hyS
theorem aux_eq_lem_11156 (φ ψ : ℝ → ℝ) (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) (x y : aux_sym_6440 L) :
    aux_decl_825 (comp φ hφ x) (comp ψ hψ y) = (aux_decl_825 x y).map fun p => (φ p.1, ψ p.2) :=
  AuxNs4192.aux_eq_lem_11156 φ ψ hφ hψ x y
theorem aux_eq_lem_8437 (x : aux_sym_6440 L) : aux_decl_825 x x = x.aux_decl_3.map fun a => (a, a) :=
  AuxNs4192.aux_eq_lem_8437 x
theorem eq_of_nnreal_lem_490 (s t : ℝ≥0) (x y : aux_sym_6440 L) :
    aux_decl_825 (aux_sym_226 s x) (aux_sym_226 t y) = (aux_decl_825 x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) :=
  AuxNs4192.eq_of_nnreal_lem_490 s t x y
theorem aux_lem_26793 (x y : aux_sym_6440 L) :
    aux_decl_825 x (aux_sym_39 x y) = (aux_decl_825 x y).map fun p => (p.1, p.1 + p.2) :=
  AuxNs4192.aux_lem_26793 x y
theorem aux_lem_28969 (x y : aux_sym_6440 L) : (aux_sym_39 x y).aux_decl_3 = (aux_decl_825 x y).map fun p => p.1 + p.2 :=
  AuxNs4192.aux_lem_28969 x y
theorem aux_le_lem_2079 (z : aux_sym_6440 L) {x y : aux_sym_6440 L} (hx : (Set.range x.step).Finite)
    (hy : (Set.range y.step).Finite) :
    aux_sym_7623 z x + aux_sym_7623 z y ≤ aux_sym_7623 z (aux_sym_39 x y) :=
  AuxNs4192.aux_le_lem_3281 z hx hy
end aux_sym_6440

end aux_sym_4249
