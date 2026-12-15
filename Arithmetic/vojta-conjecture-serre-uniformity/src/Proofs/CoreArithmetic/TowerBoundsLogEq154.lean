import Proofs.CoreArithmetic.TowerBoundsCoreArithmeticEq
import Proofs.CoreArithmetic.TowerBoundsCoreArithmeticPred46

namespace Arithmetic2.TowerBounds
open Arithmetic2.V.SharpForm

theorem log_eq_lem_154 : IsCoreArithmeticLePred272 fiveExponentials (fun g j _ => threeFold g j) fun g j d L =>
    threeFold g j * (d * (1 + Real.log d) ^ threeFold g j + L) :=
  core_arithmetic_prop_lem_118 core_arithmetic_eq_lem_7868.2 core_arithmetic_eq_lem_18824

end Arithmetic2.TowerBounds
