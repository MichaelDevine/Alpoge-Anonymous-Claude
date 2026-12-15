import Proofs.CoreArithmetic.CoreArithmeticNs216CoreArithmeticEqPart2

namespace Arithmetic2.E.CoreArithmeticNs216
open Arithmetic2.E.CoreArithmeticNs42

theorem core_arithmetic_prop_lem_3540 (hV : IsConvexMeasureEqPred252) (hW : IsCoreArithmeticEqPred1778) (hR : IsCoreArithmeticEqPred1736)
    (h_step_hyp_31438 : IsCoreArithmeticEqPred1304)
    (h_step_hyp_11434 : IsCoreArithmeticEqPred1434)
    (h_step_hyp_43390 : IsCoreArithmeticEqPred548)
    (h_step_hyp_61120 : IsCoreArithmeticEqPred1982)
    (h_step_hyp_25568 : IsCoreArithmeticEqPred806)
    (h_step_hyp_35652 : IsCoreArithmeticEqPred2100)
    (h_step_hyp_9758 : IsCoreArithmeticEqPred2350)
    (h_step_hyp_7760 : IsCoreArithmeticEqPred278)
    (h_step_hyp_32356 : IsCoreArithmeticEqPred716)
    (h_step_hyp_40960 : IsCoreArithmeticEqPred256)
    (h_step_hyp_48566 : IsCoreArithmeticEqPred994) :
    IsWittSubspaceEqPred970 := by
  have h_step_hyp_15212 : IsInjAbsLePred6 := h_step_hyp_31438 hV hW hR
  have h_step_hyp_62052 : ExpDisjointAbsStruct2 := h_step_hyp_11434 hV hW hR
  have matrix_linear_eq_lem_9792 : IsExpInjAbsNePred := h_step_hyp_43390 hV hW hR
  have matrix_linear_eq_lem_6434 : IsWittSubspaceEqPred1260 := h_step_hyp_61120 hV hW hR
  have combinatorics_graph_le_lem_288 : IsWittSubspaceLePred198 := h_step_hyp_25568 hV hW hR
  have combinatorics_graph_eq_lem_2086 : CoreArithmeticNs714 := h_step_hyp_35652 hV hW hR matrix_linear_eq_lem_6434
  have core_arithmetic_le_lem_3832 : IsWittSubspaceEqPred1072 := h_step_hyp_9758 hV hW hR matrix_linear_eq_lem_6434
  have witt_subspace_lt_lem_182 : WittSubspaceNs528 := h_step_hyp_7760 hV hW hR matrix_linear_eq_lem_6434 combinatorics_graph_eq_lem_2086 core_arithmetic_le_lem_3832
  have zmod_ne_zero_lem_50 : CoreArithmeticNs3096 := h_step_hyp_32356 hV hW hR
  have coreArithmeticDef_1612 : CombinatoricsGraphNs486 := h_step_hyp_40960 hV hW hR matrix_linear_eq_lem_6434 combinatorics_graph_eq_lem_2086
  have h_step_hyp_39932 : CoreArithmeticNs1142 := h_step_hyp_48566 hV hW hR matrix_linear_eq_lem_6434 combinatorics_graph_eq_lem_2086 core_arithmetic_le_lem_3832 combinatorics_graph_le_lem_288 zmod_ne_zero_lem_50 coreArithmeticDef_1612
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem core_arithmetic_eq_lem_16552 (hV : IsConvexMeasureEqPred252) (hW : IsCoreArithmeticEqPred1778) (hR : IsCoreArithmeticEqPred1736) (hF : IsWittSubspaceEqPred970) (h_step_hyp_14120 : IsCoreArithmeticEqPred2558) : IsWittSubspaceEqPred868 :=
  h_step_hyp_14120 hV hW hR hF

theorem core_arithmetic_prop_lem_2348 (hV : IsConvexMeasureEqPred252) (hW : IsCoreArithmeticEqPred1778) (hR : IsCoreArithmeticEqPred1736)
    (h_step_hyp_43390 : IsCoreArithmeticEqPred548)
    (h_step_hyp_61120 : IsCoreArithmeticEqPred1982)
    (h_step_hyp_25568 : IsCoreArithmeticEqPred806)
    (h_step_hyp_35652 : IsCoreArithmeticEqPred2100)
    (h_step_hyp_9758 : IsCoreArithmeticEqPred2350)
    (h_step_hyp_7760 : IsCoreArithmeticEqPred278)
    (h_step_hyp_32356 : IsCoreArithmeticEqPred716)
    (h_step_hyp_40960 : IsCoreArithmeticEqPred256)
    (h_step_hyp_48566 : IsCoreArithmeticEqPred994) :
    IsWittSubspaceEqPred1234 := by
  have matrix_linear_eq_lem_9792 : IsExpInjAbsNePred := h_step_hyp_43390 hV hW hR
  have matrix_linear_eq_lem_6434 : IsWittSubspaceEqPred1260 := h_step_hyp_61120 hV hW hR
  have combinatorics_graph_le_lem_288 : IsWittSubspaceLePred198 := h_step_hyp_25568 hV hW hR
  have combinatorics_graph_eq_lem_2086 : CoreArithmeticNs714 := h_step_hyp_35652 hV hW hR matrix_linear_eq_lem_6434
  have core_arithmetic_le_lem_3832 : IsWittSubspaceEqPred1072 := h_step_hyp_9758 hV hW hR matrix_linear_eq_lem_6434
  have witt_subspace_lt_lem_182 : WittSubspaceNs528 := h_step_hyp_7760 hV hW hR matrix_linear_eq_lem_6434 combinatorics_graph_eq_lem_2086 core_arithmetic_le_lem_3832
  have zmod_ne_zero_lem_50 : CoreArithmeticNs3096 := h_step_hyp_32356 hV hW hR
  have coreArithmeticDef_1612 : CombinatoricsGraphNs486 := h_step_hyp_40960 hV hW hR matrix_linear_eq_lem_6434 combinatorics_graph_eq_lem_2086
  have h_step_hyp_39932 : CoreArithmeticNs1142 := h_step_hyp_48566 hV hW hR matrix_linear_eq_lem_6434 combinatorics_graph_eq_lem_2086 core_arithmetic_le_lem_3832 combinatorics_graph_le_lem_288 zmod_ne_zero_lem_50 coreArithmeticDef_1612
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem core_arithmetic_prop_lem_1130 (hV : IsConvexMeasureEqPred252) (hW : IsCoreArithmeticEqPred1778) (hR : IsCoreArithmeticEqPred1736) (hF : IsWittSubspaceEqPred1234)
    (h_step_hyp_14120 : IsCoreArithmeticEqPred2912) : IsWittSubspaceEqPred868 :=
  h_step_hyp_14120 hV hW hR hF

end Arithmetic2.E.CoreArithmeticNs216
