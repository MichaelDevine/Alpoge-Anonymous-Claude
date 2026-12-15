import Proofs.LinearRecurrence.TowerBoundsLinearRecurrenceEqPart2
import Proofs.CoreArithmetic.TowerBoundsCoreArithmeticPred46

namespace Arithmetic2.TowerBounds
open Arithmetic2.V.SharpForm

theorem core_arithmetic_eq_lem_15114 : IsCoreArithmeticLePred272 fiveExponentials (fun g j d => threeFold (g + d) j) fun g j d L => L + threeFold (g + d) j :=
  core_arithmetic_prop_lem_118 core_arithmetic_eq_lem_7868.2 linear_recurrence_eq_lem_176

end Arithmetic2.TowerBounds
