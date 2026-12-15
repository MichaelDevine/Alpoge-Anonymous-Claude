import Proofs.CoreArithmetic.SmoothCurveSharpMordellExplicit
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticEqPart2

namespace Arithmetic2.SmoothCurve

theorem core_arithmetic_eq_lem_5906 : SharpMordellExplicit fun s => ack 19 (s + 5) := core_arithmetic_eq_lem_6840 core_arithmetic_eq_lem_7278

theorem core_arithmetic_eq_lem_5182 : SharpMordellAllWith fun s => ack 19 (s + 5) :=
  core_arithmetic_prop_lem_3378 matrix_exists_of_lin_indep_lem core_arithmetic_eq_lem_11656 core_arithmetic_eq_lem_7278

end Arithmetic2.SmoothCurve
