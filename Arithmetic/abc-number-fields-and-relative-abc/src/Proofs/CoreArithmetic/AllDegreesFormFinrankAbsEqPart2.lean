import Proofs.MatrixLinear.AllDegreesFormIdealNormIdealPart3
import Proofs.CoreArithmetic.AllDegreesFormFinrankEq88Part2

namespace Arithmetic2.AllDegreesForm
open Module

theorem finrank_abs_eq_lem_6 : IsMatrixLinearEqPred590 := by
  intro wide reduced F _ _
  rcases Nat.lt_or_ge (finrank ℚ F) 2 with h | h
  · exact finrank_prop_lem_12 (by have := Module.finrank_pos (R := ℚ) (M := F); omega)
  · exact finrank_prop_lem wide reduced h

end Arithmetic2.AllDegreesForm
