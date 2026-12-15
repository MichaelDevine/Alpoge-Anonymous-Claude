import Proofs.MatrixLinear.LocMatrixDetInj

namespace Arithmetic2.Parshin.Loc

open CoreArithmeticNs3662

theorem polynomial_rings_eq_lem_56 (h1 : MatrixLinearNs2670) (h2 : MatrixLinearNs884) (h3 : MatrixLinearNs2218) (h4 : IsMatrixLinearEqPred938) (h5 : MatrixLinearNs2592) (core_arithmetic_eq_lem_23628 : IsArtinGaloisEqPred670)
    (h7 : IsMatrixLinearEqPred1462) (h_dvd_hyp_98 : IsMatrixLinearEqPred256) (h_eq_hyp_32 : IsMatrixLinearEqPred1066) (h_step_hyp_48100 : IsMatrixLinearEqPred226) (h_step_hyp_13094 : IsMatrixLinearEqPred1216) (h12 : IsMatrixLinearEqPred1834)
    (h13 : IsMatrixLinearEqPred132) (h_step_hyp_27294 : CombinatoricsGraphNs586) (h_norm_lt_hyp_10 : MatrixLinearNs1416) (h_norm_lt_hyp_22 : IsMatrixLinearEqPred852) (h_le_hyp_4630 : IsMatrixLinearEqPred1228) (h_step_hyp_41014 : IsArtinGaloisExistsPred212)
    (h_eq_hyp_1574 : IsMatrixLinearEqPred772) (h_le_hyp_11598 : IsMatrixLinearEqPred1092) (h21 : IsMatrixLinearEqPred1924) (h_step_hyp_13280 : IsMatrixLinearEqPred1182) (h23 : IsMatrixLinearEqPred1486)
    (h_le_hyp_12202 : IsMatrixLinearEqPred452) (h_le_hyp_6742 : IsMatrixLinearEqPred240) (h_step_hyp_31432 : IsMatrixLinearEqPred1304) (h_eq_hyp_3496 : IsMatrixLinearEqPred1388) (h_eq_hyp_7938 : CoreArithmeticNs2968) (h_step_hyp_53966 : IsArtinGaloisEqPred716)
    (h_le_hyp_10858 : IsMatrixLinearEqPred1786) (h31 : IsMatrixLinearEqPred1348) (h32 : IsPolynomialRingsEqPred952) (h_step_hyp_36580 : IsMatrixLinearEqPred1188) (complex_analytic_lt_lem_12 : IsArtinGaloisEqPred1858) (h_step_hyp_20874 : IsMatrixLinearEqPred180)
    (h_eq_hyp_8478 : IsMatrixLinearEqPred80) (h_dvd_hyp_30 : MatrixLinearNs1418) (h_le_hyp_14880 : IsMatrixLinearEqPred622) (h_eq_hyp_7130 : IsMatrixLinearEqPred1666) (h_eq_hyp_5498 : IsSchemesCurvesEqPred110)
    (h_le_hyp_6364 : CoreArithmeticNs720) (h42 : IsMatrixLinearEqPred270) (h_eq_hyp_9418 : IsMatrixLinearEqPred1380) :
    PolynomialRingsNs54 → Local2 := fun T =>
  have h_step_hyp_62160 : MatrixDetInjStruct := h1
  have matrix_det_eq_lem_316 : CoreArithmeticNs110 := h2 T.val.pole h_step_hyp_62160
  have h_step_hyp_16026 : SubmoduleStruct56 := h3 T.matrix_linear_eq_lem_7804.val_fld_1726
  have h_step_hyp_1022 : MatrixDetSumStruct6 := h4
  have h_step_hyp_5884 : SubmoduleMatrixDetStruct4 := h5 T.matrix_linear_eq_lem_7804.val_fld_1726 h_step_hyp_16026 h_step_hyp_1022
  have avoid : MvpolyPolyCoeffStruct46 := core_arithmetic_eq_lem_23628
  have abs_iff_lem_210 : WittSubspaceNormsNs4 := h7 T
  have ideal : ArtinGaloisNs6 := h_dvd_hyp_98 T
  have mean : ArtinGaloisNs2264 := h_eq_hyp_32 T ideal
  have WittSubspaceNs356 : WittSubspaceNs960 := h_step_hyp_48100 T ideal
  have deriv_sum_eq_of_coeff_lem : PolynomialRingsNs448 := h_step_hyp_13094 T ideal
  have h_step_hyp_34318 : IsMatrixLinearMemPred70 := h12 T
  have h_step_hyp_20304 : IsMatrixLinearNeZeroPred26 := h13 T abs_iff_lem_210 ideal deriv_sum_eq_of_coeff_lem h_step_hyp_34318
  have h_step_hyp_50118 : MatrixLinearStruct370 := h_step_hyp_27294 T
  have h_step_hyp_13600 : MatrixLinearStruct244 := h_norm_lt_hyp_10 T
  have h_step_hyp_36698 : MatrixLinearStruct68 := h_norm_lt_hyp_22 T h_step_hyp_50118 h_step_hyp_13600
  have matrixLinearDef_1598 : ArtinGaloisNs2124 := h_le_hyp_4630 T h_step_hyp_50118 h_step_hyp_13600 h_step_hyp_36698
  have exact : PolynomialRingsNs34 := h_step_hyp_41014 T abs_iff_lem_210 ideal mean matrixLinearDef_1598
  have h_step_hyp_9752 : IsMatrixLinearExistsPred134 := h_eq_hyp_1574 T
  have h_step_hyp_27430 : MatrixLinearStruct358 := h_le_hyp_11598 T.loc.skel
  have h_step_hyp_3248 : IsMatrixLinearExistsPred446 := h21 T h_step_hyp_27430
  have short : CoreArithmeticNs1004 := h_step_hyp_13280 T h_step_hyp_9752 h_step_hyp_3248
  have h_step_hyp_30486 : IsMatrixLinearIffPred46 := h23 T ideal mean
  have h_step_hyp_566 : IsMatrixLinearNeZeroPred16 := h_le_hyp_12202 T
  have h_step_hyp_50716 : IsMatrixLinearIffPred8 := h_le_hyp_6742 T abs_iff_lem_210 h_step_hyp_30486 h_step_hyp_566
  have h_step_hyp_35368 : IsMatrixLinearLtPred6 := h_step_hyp_31432 T abs_iff_lem_210 ideal
  have coreArithmeticDef_1768 : IsMatrixLinearExistsPred266 := h_eq_hyp_3496 T abs_iff_lem_210 ideal WittSubspaceNs356 h_step_hyp_35368
  have combine : IsMatrixLinearExistsPred34 := h_eq_hyp_7938 T avoid abs_iff_lem_210 ideal h_step_hyp_20304 matrixLinearDef_1598
  have pick : WittSubspaceNs224 := h_step_hyp_53966 T abs_iff_lem_210 h_step_hyp_20304 combine
  have solve : IsMvpolyPolyMatrixExistsPred := h_le_hyp_10858 T abs_iff_lem_210 ideal coreArithmeticDef_1768
  have IsCardSumLtPred2 : IsMatrixLinearExistsPred166 := h31 T abs_iff_lem_210 ideal
  have span : Span := h32 T abs_iff_lem_210 ideal pick solve IsCardSumLtPred2
  have h_step_hyp_11238 : IsMatrixLinearExistsPred110 := h_step_hyp_36580 T abs_iff_lem_210 ideal mean exact
  have choose : FinrankStruct2 := complex_analytic_lt_lem_12 T abs_iff_lem_210 ideal mean matrixLinearDef_1598 h_step_hyp_50716
  have prop_fld_2356 : CoreArithmeticNs3442 := h_step_hyp_20874 T abs_iff_lem_210 short span h_step_hyp_11238 choose
  have combinatoricsGraphDef_400 : IsMatrixLinearIffPred38 := h_eq_hyp_8478 T h_step_hyp_16026 abs_iff_lem_210 mean
  have length : IsSumNeZeroPred := h_dvd_hyp_30 T h_step_hyp_62160 abs_iff_lem_210 mean
  have h_step_hyp_17566 : IsArtinGaloisLtPred68 := h_le_hyp_14880 T
  have h_step_hyp_29372 : IsExpLePred10 := h_eq_hyp_7130 T matrix_det_eq_lem_316 h_step_hyp_5884 combinatoricsGraphDef_400 h_step_hyp_17566
  have scale : CoreArithmeticNs3364 := h_eq_hyp_5498 T h_step_hyp_17566
  have colon : IsSumIffPred := h_le_hyp_6364
  have h_step_hyp_42458 : IsArtinGaloisMemPred26 := h42 T matrixLinearDef_1598 h_step_hyp_17566 h_step_hyp_29372
  have h_step_hyp_37520 : IsArtinGaloisExistsPred94 := h_eq_hyp_9418 T abs_iff_lem_210 prop_fld_2356 length h_step_hyp_29372 scale colon
  ⟨T.val.val_fld_3316, h_step_hyp_17566, h_step_hyp_42458, h_step_hyp_37520⟩

end Arithmetic2.Parshin.Loc
