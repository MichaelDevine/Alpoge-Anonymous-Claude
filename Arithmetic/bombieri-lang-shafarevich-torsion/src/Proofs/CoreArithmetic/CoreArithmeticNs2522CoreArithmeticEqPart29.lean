import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic1608
import Proofs.ComplexAnalytic.CoreArithmeticNs2522ComplexAnalyticEq

namespace CoreArithmeticNs2522

open Arithmetic2.AbelianHeights.CoreArithmeticNs3868

theorem core_arithmetic_eq_lem_3438 : IsMvpolyPolyMatrixExistsPred164 coreArithmeticDef_1608 := fun g => ⟨by
  unfold coreArithmeticDef_1608
  positivity, fun _ h _ _ => complex_analytic_eq_of_mvpoly_poly_lem_18 h two_ne_zero even_two⟩

end CoreArithmeticNs2522
