import Proofs.CoreArithmetic.PositivityCoreArithmetic2482
import Proofs.CoreArithmetic.PositivityComputableEq574
import Proofs.CoreArithmetic.PositivityNatDegSum
import Proofs.CoreArithmetic.PositivityMatrixLinear1300
import Proofs.CoreArithmetic.PositivityTendstoSumMem
import Proofs.CoreArithmetic.PositivityCoeffNormLe
import Proofs.CoreArithmetic.PositivityCoreArithmeticMem

namespace Arithmetic2.Roth.Positivity

theorem core_arithmetic_prop_lem_722 (h_step_hyp_61222 : SignThresholdEffective) (h_step_hyp_53414 : IsComputableExistsPred24)
    (h_step_hyp_28768 : IsComputableExistsPred28) (h_step_hyp_13884 : IsComputableExistsPred208) :
    ClassFormExists ∧ ClassFormCount ∧ SignThresholdEffective ∧ PositivityStableOrOscillating ∧
      PositivitySimpleDominant ∧ PositivityTame ∧ PositivityOrderFive :=
  core_arithmetic_prop_lem_1866 nat_deg_sum_eq_lem_4 combinatorics_graph_eq_lem_1928 core_arithmetic_eq_lem_9380
    core_arithmetic_eq_lem_1674 (core_arithmetic_eq_lem_10852 (core_arithmetic_eq_lem_9380 nat_deg_sum_eq_lem_4
      combinatorics_graph_eq_lem_1928)) core_arithmetic_eq_lem_10006 h_step_hyp_61222 h_step_hyp_53414 h_step_hyp_28768 h_step_hyp_13884 computable_eq_lem_574
    computable_eq_lem_516 abs_eq_lem_688

end Arithmetic2.Roth.Positivity
