import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmetic2590
import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmetic2590
import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart6
import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart2
import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart5
import Proofs.CombinatoricsGraph.LinearRecurrenceNs140LinearRecurrenceLt
import Proofs.CombinatoricsGraph.LinearRecurrenceNs140CoreArithmetic2304
import Proofs.CombinatoricsGraph.LinearRecurrenceNs140AbsLtPred6
import Proofs.CombinatoricsGraph.LinearRecurrenceNs140AbsIff170
import Proofs.CombinatoricsGraph.LinearRecurrenceNs140ExpNormLe
import Proofs.LinearRecurrence.LinearRecurrenceNs140LinearRecurrenceExists
import Proofs.CombinatoricsGraph.LinearRecurrenceNs140CombinatoricsGraphLt
import Proofs.LinearRecurrence.LinearRecurrenceNs140LinearRecurrenceDeriv
import Proofs.LinearRecurrence.LinearRecurrenceNs140FrameLinearRecurrence230
import Proofs.LinearRecurrence.LinearRecurrenceNs140ContEq266
import Proofs.LinearRecurrence.LinearRecurrenceNs140LinearRecurrence
import Proofs.LinearRecurrence.LinearRecurrenceNs140MvpolyPolyIff
import Proofs.LinearRecurrence.LinearRecurrenceNs140LinearRecurrenceLtPart2
import Proofs.LinearRecurrence.LinearRecurrenceNs140CardEqCont
import Proofs.CoreArithmetic.LinearRecurrenceNs140ContExists4
import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEq
import Proofs.LinearRecurrence.LinearRecurrenceNs140LinearRecurrenceEqPart2
import Proofs.LinearRecurrence.LinearRecurrenceNs140AbsExists508
import Proofs.CombinatoricsGraph.LinearRecurrenceNs140CombinatoricsGraph236
import Proofs.LinearRecurrence.LinearRecurrenceNs140ProdEqNat
import Proofs.LinearRecurrence.LinearRecurrenceNs140LinearRecurrenceEq
import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart3
import Proofs.CombinatoricsGraph.LinearRecurrenceNs140MatrixMatrix4
import Proofs.LinearRecurrence.LinearRecurrenceNs140LinearRecurrenceLt
import Proofs.CombinatoricsGraph.LinearRecurrenceNs140CombinatoricsGraphEq
import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart4
import Proofs.LinearRecurrence.LinearRecurrenceNs140ProdEqNatPart2
import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEventually
import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEventuallyPart2
import Proofs.CoreArithmetic.LinearRecurrenceNs140NormNeZero
import Proofs.CoreArithmetic.LinearRecurrenceNs140MatrixLinearEq

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140

theorem core_arithmetic_prop_lem_2590 : WittSubspaceNs1034 where
  val_fld_3700 := core_arithmetic_eq_lem_9564
  core_arithmetic_eq_lem_11004 := core_arithmetic_exists_lem_1076
  val_fld_896 := combinatorics_graph_eq_lem_706
  val_fld_3782 := combinatorics_graph_eq_lem_2240
  matrixDef_68 := combinatorics_graph_eq_lem_4008
  val_fld_5048 := combinatorics_graph_eq_lem_5782
  core_arithmetic_eq_lem_14054 := combinatorics_graph_eq_lem_3886
  nested := linear_recurrence_eq_lem_284
  infinity := combinatorics_graph_eq_lem_1074
  val_fld_6602 := linear_recurrence_eq_lem_308
  val_fld_2444 := linear_recurrence_eq_lem_1004
  val_fld_4648 := linear_recurrence_eq_lem_134
  val_fld_4318 := linear_recurrence_eq_lem_770
  val_fld_50 := linear_recurrence_eq_lem_930
  val_fld_3660 := PolynomialRingsNs420
  core_arithmetic_eq_lem_18788 := linear_recurrence_lt_lem_26
  val_fld_586 := core_arithmetic_eq_lem_21710
  val_fld_1884 := core_arithmetic_eq_lem_9476
  val_fld_3490 := linear_recurrence_eq_lem_334
  val_fld_2676 := linear_recurrence_eq_lem_82
  val_fld_476 := combinatorics_graph_eq_lem_3146
  zmodDef_138 := linear_recurrence_eq_lem_94
  val_fld_5382 := linear_recurrence_eq_lem_934
  val_fld_4922 := cont_eq_lem_370
  mvpolyPolyDef_616 := combinatorics_graph_eq_lem_5894
  separated := linear_recurrence_lt_lem_28
  val_fld_2102 := combinatorics_graph_eq_lem_520
  val_fld_188 := core_arithmetic_eq_lem_21214
  val_fld_6354 := linear_recurrence_eq_lem_538
  val_fld_6246 := core_arithmetic_eq_lem_15240
  val_fld_3658 := core_arithmetic_eq_lem_17536
  val_fld_1012 := core_arithmetic_lt_lem_376
  val_fld_2678 := abs_eq_lem_446

theorem core_arithmetic_eq_lem_14054 : IsSeparableProdEventuallyPred := core_arithmetic_prop_lem_2590.core_arithmetic_eq_lem_14054 core_arithmetic_prop_lem_2590.val_fld_896

theorem core_arithmetic_eq_lem_18788 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) : IsMvpolyPolyContEventuallyPred2 :=
  core_arithmetic_prop_lem_2590.core_arithmetic_eq_lem_18788 witt_subspace_eq_of_mvpoly_poly_lem_350 (core_arithmetic_prop_lem_2590.val_fld_6602 core_arithmetic_prop_lem_2590.val_fld_896 (core_arithmetic_prop_lem_2590.infinity core_arithmetic_prop_lem_2590.val_fld_896))

theorem core_arithmetic_eq_lem_8416 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) : IsContExistsPred8 := by
  have val_fld_3700 : ContStruct8 := core_arithmetic_prop_lem_2590.val_fld_3700 Order.core_arithmetic_prop_lem_2590.val_fld_6686
  have core_arithmetic_eq_lem_11004 : SchemesCurvesNs854 := core_arithmetic_prop_lem_2590.core_arithmetic_eq_lem_11004 Order.core_arithmetic_prop_lem_2590.val_fld_642 Order.core_arithmetic_prop_lem_2590.val_fld_2570
  have val_fld_896 : IsAnalyticNatDegNormEventuallyPred := core_arithmetic_prop_lem_2590.val_fld_896
  have val_fld_3782 : IsLinearRecurrenceEqPred148 := core_arithmetic_prop_lem_2590.val_fld_3782 core_arithmetic_eq_lem_11004 val_fld_896
  have matrixDef_68 : WittSubspaceNs788 := core_arithmetic_prop_lem_2590.matrixDef_68
  have val_fld_5048 : IsContMonoNormLtPred := core_arithmetic_prop_lem_2590.val_fld_5048
  have core_arithmetic_eq_lem_14054 : IsSeparableProdEventuallyPred := core_arithmetic_prop_lem_2590.core_arithmetic_eq_lem_14054 val_fld_896
  have nested : IsInjMonoProdEventuallyPred := core_arithmetic_prop_lem_2590.nested val_fld_3700 val_fld_896 matrixDef_68 val_fld_5048
  have infinity : IsContSeparableNormExistsPred := core_arithmetic_prop_lem_2590.infinity val_fld_896
  have val_fld_6602 : CoreArithmeticStruct388 := core_arithmetic_prop_lem_2590.val_fld_6602 val_fld_896 infinity
  have val_fld_2444 : IsLinearRecurrenceLtPred6 := core_arithmetic_prop_lem_2590.val_fld_2444 infinity val_fld_6602
  have val_fld_4648 : IsLinearRecurrenceEventuallyPred4 := core_arithmetic_prop_lem_2590.val_fld_4648 val_fld_6602
  have val_fld_4318 : IsCardEventuallyPred := core_arithmetic_prop_lem_2590.val_fld_4318 val_fld_6602 val_fld_4648
  have val_fld_50 : IsAbsEventuallyPred2 := core_arithmetic_prop_lem_2590.val_fld_50 val_fld_6602 val_fld_4648
  have val_fld_3660 : PolynomialRingsStruct76 := core_arithmetic_prop_lem_2590.val_fld_3660 val_fld_896
  have val_fld_586 : ContStruct6 := core_arithmetic_prop_lem_2590.val_fld_586
  have val_fld_1884 : ContStruct := core_arithmetic_prop_lem_2590.val_fld_1884
  have val_fld_3490 : IsLinearRecurrenceExistsPred38 := core_arithmetic_prop_lem_2590.val_fld_3490 CoreArithmeticNs52.core_arithmetic_eq_lem_6780 val_fld_6602 val_fld_4648 val_fld_4318
  have val_fld_2676 : IsContEventuallyPred := core_arithmetic_prop_lem_2590.val_fld_2676 CoreArithmeticNs52.core_arithmetic_eq_lem_6780 val_fld_6602 val_fld_4648
  have val_fld_476 : IsLinearRecurrenceExistsPred34 := core_arithmetic_prop_lem_2590.val_fld_476 CoreArithmeticNs52.core_arithmetic_eq_lem_6780 Order.core_arithmetic_prop_lem_2590.val_fld_6686 val_fld_2676
  have zmodDef_138 : IsLinearRecurrenceExistsPred := core_arithmetic_prop_lem_2590.zmodDef_138 val_fld_896 val_fld_6602 val_fld_3660
  have val_fld_5382 : IsCardAbsIffPred2 := core_arithmetic_prop_lem_2590.val_fld_5382 CoreArithmeticNs52.core_arithmetic_eq_lem_6780 val_fld_896 val_fld_6602 val_fld_4648 val_fld_4318
  have val_fld_4922 : IsContAbsExistsPred := core_arithmetic_prop_lem_2590.val_fld_4922 matrixDef_68
  have mvpolyPolyDef_616 : IsDiffOnDiffMatrixEventuallyPred := core_arithmetic_prop_lem_2590.mvpolyPolyDef_616 val_fld_6602
  have separated : PolynomialRingsNs68 := core_arithmetic_prop_lem_2590.separated
    CoreArithmeticNs52.core_arithmetic_eq_lem_6780 val_fld_896 val_fld_6602 val_fld_4648 val_fld_4318 val_fld_50 mvpolyPolyDef_616
  have val_fld_2102 : IsContAbsEventuallyPred := core_arithmetic_prop_lem_2590.val_fld_2102 CoreArithmeticNs52.core_arithmetic_eq_lem_6780 val_fld_5382 separated
  have val_fld_188 : IsLinearRecurrenceExistsPred10 := core_arithmetic_prop_lem_2590.val_fld_188
    CoreArithmeticNs52.core_arithmetic_eq_lem_6780 val_fld_3700 val_fld_3660 val_fld_586 val_fld_2676 zmodDef_138 val_fld_5382 val_fld_4922
  have val_fld_6354 : IsContAbsMemPred4 := core_arithmetic_prop_lem_2590.val_fld_6354 val_fld_896 val_fld_586 (WittSubspaceNs138.core_arithmetic_prop_lem_22 witt_subspace_eq_of_mvpoly_poly_lem_350).val_fld_1702 (WittSubspaceNs138.core_arithmetic_prop_lem_22 witt_subspace_eq_of_mvpoly_poly_lem_350).family val_fld_188
  have val_fld_6246 : IsLinearRecurrenceEventuallyPred10 := core_arithmetic_prop_lem_2590.val_fld_6246
    val_fld_3700 val_fld_896 matrixDef_68 val_fld_5048 val_fld_3660 val_fld_586 zmodDef_138 val_fld_5382 val_fld_4922 val_fld_2102
  have val_fld_3658 : IsLinearRecurrenceEventuallyPred8 := core_arithmetic_prop_lem_2590.val_fld_3658
    CoreArithmeticNs52.core_arithmetic_eq_lem_6780 val_fld_3700 core_arithmetic_eq_lem_14054 nested val_fld_3660 val_fld_586 zmodDef_138 val_fld_5382
  have val_fld_1012 : IsContIffPred2 := core_arithmetic_prop_lem_2590.val_fld_1012
    val_fld_3660 val_fld_586 val_fld_188 val_fld_6354 val_fld_6246 val_fld_3658
  have val_fld_2678 : IsContExistsPred6 := core_arithmetic_prop_lem_2590.val_fld_2678
    val_fld_3782 val_fld_2444 val_fld_3490 val_fld_1884 val_fld_476 val_fld_1012
  exact core_arithmetic_prop_lem_3776 val_fld_3782 val_fld_2444 val_fld_3490 val_fld_1884 val_fld_476 val_fld_1012 val_fld_2678

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
