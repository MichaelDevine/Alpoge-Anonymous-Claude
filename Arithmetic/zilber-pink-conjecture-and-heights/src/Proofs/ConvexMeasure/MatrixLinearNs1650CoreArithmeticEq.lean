module

public import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmetic364
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624
import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasure238Part2
import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmeticPrimePart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.MatrixLinearNs1650
open Heights

private theorem core_arithmetic_eq_lem_10034 (h : IsConvexMeasureExistsPred10) (R : ConvexMeasureNs2052) : Nonempty (CombinatoricsGraphNs34 coreArithmeticDef_364 R) := by
  obtain ⟨A⟩ := convex_measure_eq_lem_6288 h.some
  obtain ⟨C, hC⟩ := (convex_measure_eq_lem_2980 A).some.core_arithmetic_eventually_lem_130
  obtain ⟨S, -, -, hS⟩ := core_arithmetic_eventually_lem_80 _ hC (θ := 1 / 2) le_rfl (by norm_num) R
  exact ⟨{ S with exact := hS, normal := hS.mono fun _ h _ _ _ E a hE => h.normal E a hE }⟩

theorem convex_measure_eq_lem_632 (h : IsConvexMeasureExistsPred10) : IsCoreArithmeticExistsPred170 coreArithmeticDef_364 :=
  convex_measure_eq_lem_1222 fun R _ => core_arithmetic_eq_lem_10034 h R

end PlacedTensorLiouville.MatrixLinearNs1650
