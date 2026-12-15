module
public import Proofs.LinearRecurrence.CorollariesCoprimeLePred20
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticField
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraphEqPart3

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_lem_18568 (h : IsLinearRecurrenceLePred12) : IsLinearRecurrenceLePred16 :=
  fun κ C hN ↦ h κ C hN combinatorics_graph_eq_lem_248

theorem core_arithmetic_prop_lem_2794 (h : IsLinearRecurrenceLePred12)
    (hP : IsLinearRecurrenceEqPred112) : IsLinearRecurrenceLePred22 :=
  fun κ C hN ↦ hP _ _ (core_arithmetic_eq_lem_18568 h κ C hN)

theorem core_arithmetic_prop_lem_3388 (h : IsLinearRecurrenceLePred12)
    (hP : IsLinearRecurrenceEqPred234) : IsLinearRecurrenceLePred20 :=
  fun κ C hN ↦ hP _ _ (core_arithmetic_eq_lem_18568 h κ C hN)

theorem core_arithmetic_prop_lem_1804 (h : IsCoreArithmeticEqPred1720)
    (hM : IsCoreArithmeticEqPred182) : IsCoreArithmeticEqPred38 :=
  fun M₁ hB ↦ hM _ (h M₁ hB)

end Corollaries
