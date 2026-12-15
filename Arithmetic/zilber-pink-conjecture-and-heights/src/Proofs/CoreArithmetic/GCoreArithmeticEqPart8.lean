import Proofs.ConvexMeasure.MatrixLinearNs1650CombinatoricsGraphNs34
import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmetic364
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624
import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmeticPrimePart2

namespace Arithmetic2.G
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.Heights

theorem core_arithmetic_eq_lem_10034 (h : IsConvexMeasureExistsPred10) (R : ConvexMeasureNs2052) : Nonempty (CombinatoricsGraphNs34 coreArithmeticDef_364 R) := by
  obtain ⟨m⟩ := h
  obtain ⟨A⟩ := convex_measure_eq_lem_6288 m
  obtain ⟨d⟩ := convex_measure_eq_lem_2980 A
  obtain ⟨C, hA⟩ := d.core_arithmetic_eventually_lem_130
  obtain ⟨S, -, -, hS⟩ := core_arithmetic_eventually_lem_80 d hA (θ := 1 / 2) le_rfl one_half_lt_one R
  exact ⟨⟨S, hS, hS.mono fun _ hp => hp.normal⟩⟩

end Arithmetic2.G
