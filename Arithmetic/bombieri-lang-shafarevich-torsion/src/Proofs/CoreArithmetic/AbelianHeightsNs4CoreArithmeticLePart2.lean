import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.CoreArithmetic.ConvexMeasureNs2232CoreArithmetic180
import Proofs.CoreArithmetic.ConvexMeasureNs2232ComputableSumMem

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs2522.Closed2

theorem core_arithmetic_le_lem_104 : ConvexMeasureNs2232 := fun e C => ⟨ConvexMeasureNs2232.computable_eq_lem_1120, fun G hG he hC g d => by
  have : CoreArithmeticNs64 (jump G) C := ⟨fun n d => (hC n d).trans (hG.core_arithmetic_le_lem_3312 _)⟩
  have : CoreArithmeticNs908 (jump G) e := @CoreArithmeticNs64.bound _ e ⟨he⟩ hG
  have key := ConvexMeasureNs2232.core_arithmetic_le_lem_4734 (E := e) (C := C) hG.jump g d
  rw [Function.iterate_succ_apply']
  exact key.trans (hG.jump.jump.core_arithmetic_le_lem_3312 _)⟩

end CoreArithmeticNs2522.AbelianHeightsNs4
