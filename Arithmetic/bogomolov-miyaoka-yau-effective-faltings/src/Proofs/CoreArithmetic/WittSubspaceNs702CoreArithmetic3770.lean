import Proofs.WittSubspace.WittSubspaceNs702ZmodExistsPred16
import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmeticEqPart10

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open Arithmetic2.AllDegreesForm

theorem core_arithmetic_prop_lem_3770 (polynomial_rings_eq_lem_4394 : WittSubspaceRuleNs2) (levels : CoreArithmeticNs1504) (comm : CoreArithmeticNs1026)
    (polynomial_rings_prop_lem_2038 : IsZmodLePred8) (coreArithmeticDef_826 : MatrixLinearNs1038) (core_arithmetic_prop_lem_3652 : IsWittSubspaceEqPred1100) (standard : WittSubspaceNs1150)
    (move : IsMatrixPrimeZmodEqPred) (matrix_linear_eq_lem_934 : MatrixLinearNs892) : IsWittSubspaceEqPred960 :=
  fun lim => standard (core_arithmetic_prop_lem_3652 lim polynomial_rings_eq_lem_4394 (levels move matrix_linear_eq_lem_934) (core_arithmetic_eq_lem_8852 comm polynomial_rings_prop_lem_2038 coreArithmeticDef_826))

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
