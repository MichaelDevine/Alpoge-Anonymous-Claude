import Proofs.CombinatoricsGraph.CoreArithmeticNs3958ExpLeLog
import Proofs.CombinatoricsGraph.CoreArithmeticNs3958CombinatoricsGraphLe
import Proofs.ConvexMeasure.CoreArithmeticNs3958PointsConvexMeasureZmod
import Proofs.CoreArithmetic.CoreArithmeticNs3958CoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs3958CoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3958AbsLePrime
import Proofs.CombinatoricsGraph.CoreArithmeticNs3958CombinatoricsGraphEq
import Proofs.CoreArithmetic.CoreArithmeticNs3958CardSumExists

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs3958

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

def IsCoreArithmeticEqPred1134 : Prop :=
  IsExpSumEqPred2 ∧ IsExpAbsNeZeroPred4 ∧ IsMatrixSurjSumEqPred2 ∧ IsCombinatoricsGraphLePred14 ∧ IsPrimeSumZmodLePred ∧
      IsPrimeZmodMemPred ∧ IsAbsSumLePred20 ∧ IsCombinatoricsGraphExistsPred24 ∧ IsCardExistsPred18 ∧
      IsConvexMeasureEqPred26 ∧
  IsCoreArithmeticLePred496 ∧ IsCoreArithmeticEqPred736 ∧ IsCoreArithmeticLePred96 ∧ IsCoreArithmeticEqPred1420 ∧ IsCoreArithmeticEqPred1002 ∧ IsCoreArithmeticLePred174 ∧
      IsCoreArithmeticLePred470 ∧ IsPrimeSurjZmodEqPred2 ∧ IsCoreArithmeticEqPred1876 ∧ IsCardExistsPred72 ∧
  IsCoreArithmeticEqPred2114 ∧ IsCoreArithmeticEqZeroPred54 ∧ IsExpAbsNeZeroPred2 ∧ IsExpAbsProdNeZeroPred2 ∧
      IsCoreArithmeticEqPred2822 ∧ IsCoreArithmeticEqPred2664 ∧ IsCardAbsLePred2 ∧ IsCardAbsLePred18 ∧
      IsSumEqPred16 ∧ IsPrimeMemPred2 ∧ IsCardAbsLtPred ∧ IsCombinatoricsGraphEqPred36 ∧ IsCombinatoricsGraphLePred20

theorem core_arithmetic_eq_lem_12862 : IsCoreArithmeticEqPred1134 :=
  ⟨combinatorics_graph_eq_lem_984, combinatorics_graph_eq_lem_5838, combinatorics_graph_eq_lem_5602, combinatorics_graph_eq_lem_4054, convex_measure_le_lem_2702,
    convex_measure_eq_lem_3894, convex_measure_eq_lem_4462, combinatorics_graph_eq_lem_3630, combinatorics_graph_eq_lem_2908,
    convex_measure_eq_lem_6620, core_arithmetic_eq_lem_7142, core_arithmetic_eq_lem_25494, core_arithmetic_eq_lem_12526, core_arithmetic_eq_lem_1686, core_arithmetic_eq_lem_9916,
    core_arithmetic_eq_lem_1966, core_arithmetic_eq_lem_22980, core_arithmetic_eq_lem_832, core_arithmetic_eq_lem_10030, core_arithmetic_eq_lem_14502,
    core_arithmetic_eq_lem_19770, core_arithmetic_eq_lem_5410, core_arithmetic_eq_lem_23472, core_arithmetic_eq_lem_5970,
    core_arithmetic_eq_lem_21324, core_arithmetic_eq_lem_22136, core_arithmetic_eq_lem_6624, core_arithmetic_eq_lem_22062,
    core_arithmetic_le_lem_6386, core_arithmetic_eq_lem_1148, core_arithmetic_eq_lem_12184, combinatorics_graph_eq_lem_1474, combinatorics_graph_eq_lem_3328⟩

def IsCoreArithmeticEqPred922 : Prop :=
  IsCardLePred114 ∧ IsCardSumExistsPred4

theorem core_arithmetic_eq_lem_16104 : IsCoreArithmeticEqPred922 :=
  ⟨combinatorics_graph_eq_lem_2330, core_arithmetic_eq_lem_11072⟩

end ExplicitBounds.CoreArithmeticNs3958
