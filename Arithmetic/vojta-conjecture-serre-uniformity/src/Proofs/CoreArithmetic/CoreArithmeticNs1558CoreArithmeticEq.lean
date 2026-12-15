import Proofs.CoreArithmetic.PolynomialRingsNs1842LogEq52
import Proofs.CoreArithmetic.CoreArithmeticNs1558CoreArithmetic2590
import Proofs.CoreArithmetic.CoreArithmeticNs1558CoreArithmeticLePart2

namespace Arithmetic2.CoreArithmeticNs1558
open Arithmetic2.V Arithmetic2.PolynomialRingsNs1842

theorem core_arithmetic_eq_lem_4266 : IsLogEqPred4 := by
  have h := core_arithmetic_eq_lem_16688 core_arithmetic_prop_lem_2590 _ _ log_eq_lem_52
  beta_reduce at h
  have closed := (core_arithmetic_eq_lem_8724 (core_arithmetic_exists_lem_694 core_arithmetic_eq_lem_136.coreArithmeticDef_1626)).2
  unfold schemesCurvesDef_520 at closed
  exact closed h

theorem core_arithmetic_le_lem_2400 : IdealStruct46 := (core_arithmetic_prop_lem_990 core_arithmetic_prop_lem_2590).2.2 core_arithmetic_eq_lem_4266

theorem core_arithmetic_le_lem_1546 (g j : ℕ) : SharpForm.polynomialRingsDef_964 g j ≤ SharpForm.threeFold g j :=
  core_arithmetic_eq_lem_10784 core_arithmetic_eq_lem_136.coreArithmeticDef_1626 g j

end Arithmetic2.CoreArithmeticNs1558
