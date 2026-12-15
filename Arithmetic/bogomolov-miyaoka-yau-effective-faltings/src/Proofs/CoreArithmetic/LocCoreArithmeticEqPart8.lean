import Proofs.MatrixLinear.LocCoreArithmeticLe
import Proofs.CoreArithmetic.LocDone

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_14004 : PolynomialRingsNs54 → IsCoreArithmeticEqPred1098 := fun T =>
have h_step_hyp_62160 : MatrixDetInjStruct := matrix_linear_eq_lem_7208
  have matrix_det_eq_lem_316 : CoreArithmeticNs110 := matrix_linear_eq_lem_2748 T.val.pole h_step_hyp_62160
  have h_step_hyp_16026 : SubmoduleStruct56 := matrix_linear_eq_lem_3038 T.matrix_linear_eq_lem_7804.val_fld_1726
  have h_step_hyp_1022 : MatrixDetSumStruct6 := matrix_linear_eq_lem_10544
  have h_step_hyp_5884 : SubmoduleMatrixDetStruct4 := matrix_linear_eq_lem_7620 T.matrix_linear_eq_lem_7804.val_fld_1726 h_step_hyp_16026 h_step_hyp_1022
  have avoid : MvpolyPolyCoeffStruct46 := ArtinGaloisNs1994
  have abs_iff_lem_210 : WittSubspaceNormsNs4 := core_arithmetic_eq_lem_10390 T
  have ideal : ArtinGaloisNs6 := mvpolyPolyIdealDef_162 T
  have mean : ArtinGaloisNs2264 := matrix_linear_eq_lem_3810 T ideal
  have WittSubspaceNs356 : WittSubspaceNs960 := core_arithmetic_eq_lem_11744 T ideal
  have deriv_sum_eq_of_coeff_lem : PolynomialRingsNs448 := core_arithmetic_eq_lem_17184 T ideal
  have h_step_hyp_34318 : IsMatrixLinearMemPred70 := core_arithmetic_eq_lem_7496 T
  have h_step_hyp_20304 : IsMatrixLinearNeZeroPred26 := core_arithmetic_eq_lem_24074 T abs_iff_lem_210 ideal deriv_sum_eq_of_coeff_lem h_step_hyp_34318
  have h_step_hyp_50118 : MatrixLinearStruct370 := combinatorics_graph_eq_lem_3714 T
  have h_step_hyp_13600 : MatrixLinearStruct244 := matrix_linear_eq_lem_3624 T
  have h_step_hyp_36698 : MatrixLinearStruct68 := combinatorics_graph_eq_lem_146 T h_step_hyp_50118 h_step_hyp_13600
  have matrixLinearDef_1598 : ArtinGaloisNs2124 := core_arithmetic_eq_lem_16984 T h_step_hyp_50118 h_step_hyp_13600 h_step_hyp_36698
  have exact : PolynomialRingsNs34 := core_arithmetic_eq_lem_14990 T abs_iff_lem_210 ideal mean matrixLinearDef_1598
  have h_step_hyp_9752 : IsMatrixLinearExistsPred134 := core_arithmetic_eq_lem_1428 T
  have h_step_hyp_27430 : MatrixLinearStruct358 := combinatorics_graph_iff_lem_62 T.loc.skel
  have h_step_hyp_3248 : IsMatrixLinearExistsPred446 := core_arithmetic_eq_lem_17156 T h_step_hyp_27430
  have short : CoreArithmeticNs1004 := core_arithmetic_eq_lem_1364 T h_step_hyp_9752 h_step_hyp_3248
  have h_step_hyp_30486 : IsMatrixLinearIffPred46 := core_arithmetic_eq_lem_23604 T ideal mean
  have h_step_hyp_566 : IsMatrixLinearNeZeroPred16 := core_arithmetic_eq_lem_22084 T
  have h_step_hyp_50716 : IsMatrixLinearIffPred8 := core_arithmetic_eq_lem_1210 T abs_iff_lem_210 h_step_hyp_30486 h_step_hyp_566
  have h_step_hyp_35368 : IsMatrixLinearLtPred6 := core_arithmetic_eq_lem_14206 T abs_iff_lem_210 ideal
  have coreArithmeticDef_1768 : IsMatrixLinearExistsPred266 := core_arithmetic_eq_lem_9842 T abs_iff_lem_210 ideal WittSubspaceNs356 h_step_hyp_35368
  have combine : IsMatrixLinearExistsPred34 := core_arithmetic_eq_lem_2004 T avoid abs_iff_lem_210 ideal h_step_hyp_20304 matrixLinearDef_1598
  have pick : WittSubspaceNs224 := core_arithmetic_eq_lem_18016 T abs_iff_lem_210 h_step_hyp_20304 combine
  have solve : IsMvpolyPolyMatrixExistsPred := matrix_linear_eq_lem_10772 T abs_iff_lem_210 ideal coreArithmeticDef_1768
  have IsCardSumLtPred2 : IsMatrixLinearExistsPred166 := core_arithmetic_exists_lem_640 T abs_iff_lem_210 ideal
  have span : Span := artin_galois_eq_lem_9884 T abs_iff_lem_210 ideal pick solve IsCardSumLtPred2
  have h_step_hyp_11238 : IsMatrixLinearExistsPred110 := core_arithmetic_eq_lem_1854 T abs_iff_lem_210 ideal mean exact
  have combinatoricsGraphDef_400 : IsMatrixLinearIffPred38 := matrix_linear_eq_lem_4046 T h_step_hyp_16026 abs_iff_lem_210 mean
  have h_step_hyp_17566 : IsArtinGaloisLtPred68 := core_arithmetic_eq_lem_11692 T
  have h_step_hyp_29372 : IsExpLePred10 := core_arithmetic_eq_lem_4756 T matrix_det_eq_lem_316 h_step_hyp_5884 combinatoricsGraphDef_400 h_step_hyp_17566
  have scale : CoreArithmeticNs3364 := wittSubspaceDef_702 T h_step_hyp_17566
  have colon : IsSumIffPred := core_arithmetic_eq_lem_6002
  have wide : IsExpLePred16 := matrix_linear_eq_lem_7118 T matrixLinearDef_1598 h_step_hyp_50716 h_step_hyp_29372
  ⟨T.val.val_fld_3316, h_step_hyp_17566, matrix_linear_eq_lem_4160 T h_step_hyp_17566 wide, matrix_linear_prop_lem_2100 T h_step_hyp_62160 abs_iff_lem_210 (artin_galois_eq_lem_4804 T abs_iff_lem_210 ideal mean exact)
    short span h_step_hyp_11238 h_step_hyp_17566 scale colon wide⟩

end Arithmetic2.Parshin.Loc
