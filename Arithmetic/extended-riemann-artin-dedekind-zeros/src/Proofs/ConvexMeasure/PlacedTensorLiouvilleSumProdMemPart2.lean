module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExistsPart9
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticDisjointPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

namespace ConvexMeasureNs2058
variable {m : ConvexMeasureNs2058 CombinatoricsGraphNs16} {J : MatrixStruct66 CombinatoricsGraphNs16} {Δ : ℕ → MatrixStruct66 CombinatoricsGraphNs16} (matrix_eq_zero_lem_168 : m.ConvexMeasureNs94 J)
  (h : IsModel ConvexMeasureNs406.CombinatoricsGraphNs34 J Δ)
  {M : ConvexMeasureNs826.{0} ℚ} {F : ConvexMeasureNs406 CombinatoricsGraphNs16 → M.F} (r : CoreArithmeticNs42 ConvexMeasureNs406.CombinatoricsGraphNs34 J M F)
include matrix_eq_zero_lem_168 h r
theorem ConvexMeasureNs94.sum_prod_mem_of_mvpoly_poly_lem : ConvexMeasureNs808 ConvexMeasureNs406.CombinatoricsGraphNs34 F :=
  matrix_eq_zero_lem_168.core_arithmetic_eq_lem_23380 h r
end ConvexMeasureNs2058

end PlacedTensorLiouville
