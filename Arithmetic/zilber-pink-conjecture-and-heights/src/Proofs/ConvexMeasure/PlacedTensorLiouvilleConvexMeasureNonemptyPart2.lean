module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart72
public import Proofs.ConvexMeasure.PlacedTensorLiouvillePolynomialRingsNePart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

namespace ConvexMeasureNs1812
variable {T : Type} [Preorder T] (τ : ConvexMeasureNs1812 T)

theorem convex_measure_nonempty_lem_12 : Nonempty τ.Real := by
  obtain ⟨P⟩ := τ.convex_measure_eq_lem_1616
  obtain ⟨C, ⟨e⟩⟩ := ConvexMeasureNs1682.polynomial_rings_ne_lem_18 P.N P.core_arithmetic_prop_of_prime_lem_8
  exact P.convex_measure_nonempty_lem_12 e

end ConvexMeasureNs1812

end PlacedTensorLiouville
