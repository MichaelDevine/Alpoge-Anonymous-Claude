import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticLePart2
import Proofs.CombinatoricsGraph.ExplicitBoundsPrimeLePred32
import Proofs.CoreArithmetic.ExplicitBoundsPrime278
import Proofs.CombinatoricsGraph.ExplicitBoundsCardExistsPred144
import Proofs.CoreArithmetic.ExplicitBoundsLogLe66

namespace ExplicitBounds

def IsCoreArithmeticEqPred2008 : Prop :=
  IsCoreArithmeticLePred250 ∧ IsCoreArithmeticLePred380 ∧ IsCoreArithmeticLePred22 ∧ IsCoreArithmeticLePred60 ∧ IsCoreArithmeticLePred298 ∧ IsCoreArithmeticLePred490 ∧
  CardSumStruct8 ∧ IsPrimeLePred32 ∧ IsPrimeEqPred124 ∧ IsPrimeCardMemPred2 ∧ IsPrimeCardExistsPred8 ∧
  IsPrimeMemPred16 ∧ IsLogPrimeSumLePred2 ∧ IsExpAbsZmodNeZeroPred ∧ IsCardExistsPred144 ∧
  IsCoreArithmeticLePred300

theorem core_arithmetic_eq_lem_12288 : IsCoreArithmeticEqPred2008 :=
  ⟨core_arithmetic_eq_lem_1742, core_arithmetic_lt_lem_598, core_arithmetic_le_lem_3284, core_arithmetic_eq_lem_10042, core_arithmetic_le_lem_2072, core_arithmetic_le_lem_5434,
    core_arithmetic_lt_lem_86, combinatorics_graph_eq_lem_5418, card_le_lem_216, card_sum_le_lem_12, card_lt_lem_40,
    log_prime_card_le_lem_2, combinatorics_graph_lt_lem_480, prime_card_le_lem_4, combinatorics_graph_eq_lem_3308,
    core_arithmetic_le_lem_6542⟩

end ExplicitBounds
