import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticEqPart8
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticEqPart4
import Proofs.CoreArithmetic.SmoothCurveCoreArithmetic2756

namespace Arithmetic2.SmoothCurve
open MilnorWood

theorem core_arithmetic_eq_lem_22808 : DiscMordell (nestedBound 24) :=
  core_arithmetic_prop_lem_2756 core_arithmetic_eq_lem_8620 core_arithmetic_eq_lem_13530.core_arithmetic_eq_lem_11450 (core_arithmetic_le_lem_3188 23) (fun s => (matrixDef_584 s).1)
    fun s g n pos le => (((matrixDef_584 s).2 g pos).2 n le).1

theorem core_arithmetic_eq_lem_1712 : SharpMordellWith (nestedBound 24) := core_arithmetic_eq_lem_24906 core_arithmetic_eq_lem_11656 core_arithmetic_eq_lem_22808

end Arithmetic2.SmoothCurve
