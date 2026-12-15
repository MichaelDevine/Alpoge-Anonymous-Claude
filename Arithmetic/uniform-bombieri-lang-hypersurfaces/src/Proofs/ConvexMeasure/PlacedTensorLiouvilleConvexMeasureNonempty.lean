module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart28
public import Proofs.ConvexMeasure.PlacedTensorLiouvillePolynomialRingsNe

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

theorem convex_measure_nonempty_lem_12 : Nonempty τ.Real :=
  let ⟨P⟩ := τ.convex_measure_eq_lem_1616
  let ⟨_, ⟨e⟩⟩ := P.N.polynomial_rings_ne_lem_18 P.core_arithmetic_prop_of_prime_lem_8
  P.convex_measure_nonempty_lem_12 e

end ConvexMeasureNs1812

end PlacedTensorLiouville
