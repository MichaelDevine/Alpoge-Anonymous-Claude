module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart57
import Proofs.ConvexMeasure.ConvexMeasureNs1322CardProdLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs914ConvexMeasureEqPart4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]
def integralDef_34 (x y : FilteredRingGrading L) : ℝ := ∫ p, p.1 * p.2 ∂complex_analytic_eq_lem_698 x y
theorem integral_eq_lem_296 (x y : FilteredRingGrading L) : integralDef_40 x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂complex_analytic_eq_lem_698 x y :=
  ConvexMeasureNs914.integral_eq_lem_296 x y
theorem integrable_integral_eq_lem_6 (x y : FilteredRingGrading L) (r : ℝ) (hr : 0 ≤ r) :
    Integrable fun a => ConvexMeasureNs2062.rel (x.step a) (y.step (a - r)) :=
  ConvexMeasureNs914.integrable_integral_eq_lem_6 x y r
theorem convex_measure_eq_lem_6880 (x y : FilteredRingGrading L) (r : ℝ) (hr : 0 ≤ r) :
    coeffAbsSumDef x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂complex_analytic_eq_lem_698 x y :=
  ConvexMeasureNs914.convex_measure_eq_lem_6880 x y r
theorem integrable_eq_lem_38 (x y : FilteredRingGrading L) : IntegrableOn (coeffAbsSumDef x y) (Set.Ioi 0) :=
  ConvexMeasureNs914.integrable_eq_lem_38 x y
theorem convex_measure_mem_lem_342 {S : Sublattice L} {x y : FilteredRingGrading L} (hx : (Set.range x.step).Finite)
    (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (core_arithmetic_prop_lem_8 x y).step c ∈ S :=
  ConvexMeasureNs1322.convex_measure_mem_lem_342 hx hxS hyS c
theorem convex_measure_eq_zero_lem_14 (x y : FilteredRingGrading L) : core_arithmetic_prop_lem_8 x y = core_arithmetic_prop_lem_8 y x :=
  ConvexMeasureNs1322.convex_measure_eq_zero_lem_14 x y
theorem convex_measure_le_lem_2508 (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : FilteredRingGrading L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : integralDef_30 deg x + integralDef_30 deg y ≤ integralDef_30 deg (core_arithmetic_prop_lem_8 x y) :=
  ConvexMeasureNs1322.convex_measure_le_lem_2508 deg S h0 sup hx hy hxS hyS
theorem convex_measure_eq_lem_5052 (φ ψ : ℝ → ℝ) (hφ : ConvexMeasureNs412 φ) (hψ : ConvexMeasureNs412 ψ) (x y : FilteredRingGrading L) :
    complex_analytic_eq_lem_698 (comp φ hφ x) (comp ψ hψ y) = (complex_analytic_eq_lem_698 x y).map fun p => (φ p.1, ψ p.2) :=
  ConvexMeasureNs1322.convex_measure_eq_lem_5052 φ ψ hφ hψ x y
theorem convex_measure_mem_lem_276 (x : FilteredRingGrading L) : complex_analytic_eq_lem_698 x x = x.schemes_curves_eq_lem_2.map fun a => (a, a) :=
  ConvexMeasureNs1322.convex_measure_mem_lem_276 x
theorem convex_measure_eq_lem_6924 (s t : ℝ≥0) (x y : FilteredRingGrading L) :
    complex_analytic_eq_lem_698 (tensorLiouvilleDef_6 s x) (tensorLiouvilleDef_6 t y) = (complex_analytic_eq_lem_698 x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) :=
  ConvexMeasureNs1322.convex_measure_eq_lem_6924 s t x y
theorem convex_measure_eq_lem_6124 (x y : FilteredRingGrading L) :
    complex_analytic_eq_lem_698 x (core_arithmetic_prop_lem_8 x y) = (complex_analytic_eq_lem_698 x y).map fun p => (p.1, p.1 + p.2) :=
  ConvexMeasureNs1322.convex_measure_eq_lem_6124 x y
theorem convex_measure_eq_lem_6668 (x y : FilteredRingGrading L) : (core_arithmetic_prop_lem_8 x y).schemes_curves_eq_lem_2 = (complex_analytic_eq_lem_698 x y).map fun p => p.1 + p.2 :=
  ConvexMeasureNs1322.convex_measure_eq_lem_6668 x y
theorem convex_measure_le_lem_870 (z : FilteredRingGrading L) {x y : FilteredRingGrading L} (hx : (Set.range x.step).Finite)
    (hy : (Set.range y.step).Finite) :
    integralDef_34 z x + integralDef_34 z y ≤ integralDef_34 z (core_arithmetic_prop_lem_8 x y) :=
  ConvexMeasureNs1322.convex_measure_le_lem_1318 z hx hy
end FilteredRingGrading

end PlacedTensorLiouville
