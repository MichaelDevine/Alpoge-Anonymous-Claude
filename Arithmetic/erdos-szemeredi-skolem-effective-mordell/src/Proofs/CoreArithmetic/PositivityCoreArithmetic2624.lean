import Proofs.CoreArithmetic.PositivityCoreArithmetic722
import Proofs.CombinatoricsGraph.PositivityCombinatoricsGraphEq
import Proofs.CombinatoricsGraph.PositivityExpLe622
import Proofs.CoreArithmetic.PositivityNormAbsExists
import Proofs.CoreArithmetic.PositivityBoundedCombinatoricsGraph1026
import Proofs.CombinatoricsGraph.PositivityCombinatoricsGraph712
import Proofs.ArtinGalois.PositivityNatDegEq

namespace Arithmetic2.Roth.Positivity

theorem core_arithmetic_prop_lem_2624 :
    ClassFormExists ∧ ClassFormCount ∧ SignThresholdEffective ∧ PositivityStableOrOscillating ∧
      PositivitySimpleDominant ∧ PositivityTame ∧ PositivityOrderFive :=
  have h_step_hyp_58228 : IsNatDegSumExistsPred2 := core_arithmetic_eq_lem_9380 nat_deg_sum_eq_lem_4 combinatorics_graph_eq_lem_1928
  have h_step_hyp_61222 : SignThresholdEffective := combinatorics_graph_prop_lem_94 h_step_hyp_58228 artin_galois_eq_lem_7912
  have h_step_hyp_28768 : IsComputableExistsPred28 := combinatorics_graph_prop_lem_538 nat_deg_sum_eq_lem_4 h_step_hyp_58228 artin_galois_eq_lem_7912 h_step_hyp_61222
  core_arithmetic_prop_lem_722 h_step_hyp_61222 combinatorics_graph_eq_lem_742 h_step_hyp_28768 (core_arithmetic_prop_lem_3144 h_step_hyp_61222 h_step_hyp_28768 computable_eq_lem_856)

theorem core_arithmetic_eq_lem_13542 : ClassFormExists := core_arithmetic_prop_lem_2624.1

theorem core_arithmetic_eq_lem_15134 : ClassFormCount := core_arithmetic_prop_lem_2624.2.1

theorem core_arithmetic_eq_lem_13146 : SignThresholdEffective := core_arithmetic_prop_lem_2624.2.2.1

theorem core_arithmetic_eq_lem_18398 : PositivityStableOrOscillating := core_arithmetic_prop_lem_2624.2.2.2.1

theorem core_arithmetic_eq_lem_8020 : PositivitySimpleDominant := core_arithmetic_prop_lem_2624.2.2.2.2.1

theorem core_arithmetic_eq_lem_24052 : PositivityTame := core_arithmetic_prop_lem_2624.2.2.2.2.2.1

theorem core_arithmetic_eq_lem_6466 : PositivityOrderFive := core_arithmetic_prop_lem_2624.2.2.2.2.2.2

end Arithmetic2.Roth.Positivity
