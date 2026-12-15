module
public import Proofs.CoreArithmetic.CorollariesMatrixDetCard
public import Proofs.CombinatoricsGraph.UpperHalfPlaneCombinatoricsGraphEq

@[expose] public section

namespace Corollaries

open UpperHalfPlane

theorem core_arithmetic_eq_lem_24276 :
    Corollaries.mvpolyPolyExpDef = UpperHalfPlane.mvpolyPolyExpDef :=
  rfl

theorem core_arithmetic_eq_lem_9620 :
    Corollaries.coreArithmeticDef_1272 = UpperHalfPlane.coreArithmeticDef_1272 :=
  rfl

theorem core_arithmetic_eq_lem_7382 :
    Corollaries.logExpDef_6 = UpperHalfPlane.logExpDef_6 :=
  rfl

theorem core_arithmetic_eq_lem_14404 : DiffCardAbsStruct := by
  intro G _ _ red F k T M hF hbdd hk hT hM hequiv h_card_hyp_132
  rw [core_arithmetic_eq_lem_24276, core_arithmetic_eq_lem_9620,
    core_arithmetic_eq_lem_7382] at *
  exact combinatorics_graph_exists_of_diff_card_lem red F hF hbdd hk hT hM hequiv h_card_hyp_132

end Corollaries
