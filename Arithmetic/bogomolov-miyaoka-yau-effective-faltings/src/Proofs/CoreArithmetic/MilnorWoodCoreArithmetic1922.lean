import Proofs.CoreArithmetic.MatrixLinearDefsNsCoreArithmetic2590
import Proofs.CoreArithmetic.MilnorWoodCoreArithmeticEqPart12

namespace Arithmetic2.MilnorWood

theorem core_arithmetic_prop_lem_1922 (s g n : ℕ) (pos : 0 < g) (le : g + n ≤ s) :
    FinPlaceDiscrFinrankStruct8 g n s (1 / (s + 1)) (nestedBound 23 s + 4 * s) :=
  CoreArithmeticNs2162.MatrixLinearDefsNs.core_arithmetic_prop_lem_22.1 g n s _ _ pos (core_arithmetic_eq_lem_19662.2 s g n pos le).1

end Arithmetic2.MilnorWood
