import Proofs.MatrixLinear.CoreArithmeticNs2066MatrixLinearNs2816
import Proofs.CombinatoricsGraph.CoreArithmeticNs2066SumMem376
import Proofs.CoreArithmetic.CoreArithmeticNs2066WittSubspaceEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs2066SumEq2400
import Proofs.CoreArithmetic.CoreArithmeticNs2066CoreArithmeticNePart2
import Proofs.WittSubspace.CoreArithmeticNs2066LogPrimeSum
import Proofs.CoreArithmetic.CoreArithmeticNs2066CoreArithmeticNe

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs2066

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ExplicitBounds.CoreArithmeticNs3958

def IsCoreArithmeticEqPred1106 : Prop :=
  IsPrimeZmodNePred ∧ IsLogLePred82 ∧ IsExpInjAbsNePred2 ∧ IsMatrixLinearEqPred1686 ∧ IsCombinatoricsGraphLePred64 ∧
    IsCombinatoricsGraphEqPred6 ∧ IsCoreArithmeticNePred22 ∧ IsLogPrimeSumExistsPred ∧ IsCombinatoricsGraphLePred72

theorem core_arithmetic_eq_lem_22246 : IsCoreArithmeticEqPred1106 :=
  ⟨zmod_ne_zero_lem_118, combinatorics_graph_eq_lem_1558, exp_exists_lem_14, matrix_linear_eq_lem_874, combinatorics_graph_eq_lem_524,
    combinatorics_graph_le_lem_3082, core_arithmetic_eq_lem_18128, witt_subspace_lt_lem_134, sum_le_lem_1404⟩

def IsCoreArithmeticEqPred1474 : Prop :=
  IsCoreArithmeticNePred4

theorem core_arithmetic_eq_lem_9074 : IsCoreArithmeticEqPred1474 :=
  core_arithmetic_eq_lem_8016

end ExplicitBounds.CoreArithmeticNs2066
