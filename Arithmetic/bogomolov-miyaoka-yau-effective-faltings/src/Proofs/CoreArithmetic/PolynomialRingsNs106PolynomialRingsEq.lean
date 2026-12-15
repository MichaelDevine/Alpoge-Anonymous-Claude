import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

theorem polynomial_rings_eq_lem_56 (h_step_hyp_26684 : ConvexMeasureNs1516) (h_step_hyp_34986 : IsArtinGaloisEqPred156) (h_step_hyp_16432 : IsMatrixLinearEqPred464) (h_step_hyp_60042 : IsMatrixLinearEqPred632)
    (h_step_hyp_47938 : IsMatrixLinearEqPred1936) (h_step_hyp_52286 : IsMatrixLinearEqPred1176) (h_step_hyp_5400 : IsMatrixLinearEqPred288)
    (h_step_hyp_57972 : IsMatrixLinearEqPred1272) (h_step_hyp_32742 : IsCoreArithmeticEqPred1986) (h_step_hyp_43882 : IsMatrixLinearEqPred766) (polynomial_rings_eq_lem_6306 : MatrixLinearNs2436) (h_step_hyp_7106 : IsMatrixLinearEqPred1000)
    (h_step_hyp_4230 : IsMatrixLinearEqPred2016) (h_step_hyp_19992 : IsMatrixLinearEqPred18) (h_step_hyp_60826 : IsMatrixLinearEqPred568) (h_step_hyp_26490 : IsMatrixLinearEqPred1226) (h_step_hyp_27832 : IsMatrixLinearEqPred1262)
    (h_step_hyp_15668 : IsMatrixLinearEqPred744) (h_step_hyp_53452 : IsMatrixLinearEqPred1218) (h_step_hyp_23632 : IsMatrixLinearEqPred946) (h_step_hyp_17996 : IsMatrixLinearEqPred490)
    (h_step_hyp_9238 : IsMatrixLinearEqPred128) (h_step_hyp_47320 : IsMatrixLinearEqPred360) (h_step_hyp_25130 : IsMatrixLinearEqPred64) (h_step_hyp_55618 : IsMatrixLinearEqPred116)
    (h_step_hyp_39398 : IsMatrixLinearEqPred1084) (h_eq_hyp_6892 : IsMatrixLinearEqPred1144) (h_step_hyp_44058 : IsMatrixLinearEqPred558) (h_step_hyp_44472 : IsMatrixLinearEqPred960)
    (h_step_hyp_26022 : IsMatrixLinearEqPred844) (h_step_hyp_42604 : IsMatrixLinearEqPred1650) (h_step_hyp_48304 : IsMatrixLinearEqPred1558) (h_step_hyp_9408 : IsMatrixLinearEqPred84)
    (h_step_hyp_59716 : IsMatrixLinearEqPred870) (h_step_hyp_8596 : IsMatrixLinearEqPred336) (h_step_hyp_18430 : IsMatrixLinearEqPred178) (h_step_hyp_47880 : IsMatrixLinearEqPred330)
    (h_step_hyp_45444 : IsMatrixLinearEqPred1832) (h_step_hyp_38132 : IsMatrixLinearEqPred1134) (h_step_hyp_45692 : IsMatrixLinearEqPred1426) (h_step_hyp_56330 : IsMatrixLinearEqPred1584)
    (h_step_hyp_27754 : IsMatrixLinearEqPred656) (h_eq_hyp_1352 : IsMatrixLinearEqPred446) (h_step_hyp_27738 : IsMatrixLinearEqPred918) (h_step_hyp_59000 : IsMatrixLinearEqPred8)
    (h_step_hyp_5798 : IsMatrixLinearEqPred578) (h_step_hyp_11776 : IsMatrixLinearEqPred52) (h_eq_hyp_9284 : IsArtinGaloisEqPred716) (h_step_hyp_33674 : IsMatrixLinearEqPred914)
    (h_step_hyp_29140 : IsMatrixLinearEqPred896) (h_step_hyp_12388 : IsMatrixLinearEqPred202) (h_step_hyp_25110 : IsMatrixLinearEqPred42) (h_step_hyp_43976 : IsMatrixLinearEqPred478)
    (h_step_hyp_21262 : PolynomialRingsNs1688) (h_step_hyp_61066 : LinearRecurrenceNs64) (h_step_hyp_36002 : DegStruct10) (h_step_hyp_9828 : CoreArithmeticNs3288)
    (h_step_hyp_6902 : IsMatrixLinearExistsPred354) (h_step_hyp_20738 : WittSubspaceWeightsNs4) (h_step_hyp_6206 : IsLinIndepSubmoduleExistsPred6) (h_step_hyp_13758 : MatrixLinearStruct8) (h_step_hyp_15326 : IsMatrixLinearEqPred1982)
    (h_step_hyp_39288 : Positivity) : WittSubspaceWeightsNs :=
  have h_step_hyp_17310 : PolynomialRingsNs74 := h_step_hyp_26684
  have h_step_hyp_43166 : Inter := h_step_hyp_34986
  have h_step_hyp_11034 : SubmoduleInjStruct := h_step_hyp_16432
  have h_step_hyp_46584 : IsSubmoduleEqPred24 := h_step_hyp_60042
  have h_step_hyp_40642 : IsSubmoduleLePred4 := h_step_hyp_47938 h_step_hyp_46584
  have h_step_hyp_23890 : IsSubmoduleEqPred20 := h_step_hyp_52286 h_step_hyp_36002 h_step_hyp_46584 h_step_hyp_40642
  have h_step_hyp_12430 : MatrixLinearNs824 := h_step_hyp_5400 h_step_hyp_36002
  have h_step_hyp_39502 : MatrixLinearStruct2 := h_step_hyp_57972 h_step_hyp_36002
  have h_step_hyp_39388 : WittSubspaceNs58 := h_step_hyp_32742
  have h_step_hyp_35160 : CombinatoricsGraphNs888 := h_step_hyp_43882
  have h_step_hyp_26056 : ArtinGaloisNs2974 := polynomial_rings_eq_lem_6306
  have h_step_hyp_42476 : MatrixLinearStruct18 := h_step_hyp_7106
  have h_step_hyp_18546 : SumStruct130 := h_step_hyp_4230 h_step_hyp_26056
  have h_step_hyp_36048 : ArtinGaloisNs206 := h_step_hyp_19992 h_step_hyp_61066
  have h_step_hyp_24410 : CoreArithmeticNs1114 := h_step_hyp_60826 h_step_hyp_61066
  have h_step_hyp_53106 : IsMatrixLinearExistsPred466 := h_step_hyp_26490 h_step_hyp_61066 h_step_hyp_36048 h_step_hyp_24410 h_step_hyp_35160
  have h_step_hyp_51494 : IsMatrixLinearExistsPred472 := h_step_hyp_27832 h_step_hyp_61066 h_step_hyp_43166 h_step_hyp_53106
  have h_step_hyp_27036 : IsSubmoduleExistsPred34 := h_step_hyp_15668 h_step_hyp_61066 h_step_hyp_36048
  have h_step_hyp_52178 : IsMatrixLinearExistsPred144 := h_step_hyp_53452 h_step_hyp_61066 h_step_hyp_36048 h_step_hyp_24410 h_step_hyp_35160
  have h_step_hyp_53100 : IsMatrixLinearLePred36 := h_step_hyp_23632 h_step_hyp_61066 h_step_hyp_36048 h_step_hyp_17310 h_step_hyp_43166 h_step_hyp_53106 h_step_hyp_52178
  have h_step_hyp_31000 : IsMatrixLinearExistsPred490 := h_step_hyp_17996 h_step_hyp_61066 h_step_hyp_36048 h_step_hyp_17310
  have h_step_hyp_47962 : IsMatrixLinearExistsPred422 := h_step_hyp_9238 h_step_hyp_61066 h_step_hyp_24410
  have h_step_hyp_8744 : CoreArithmeticNs1634 := h_step_hyp_47320 h_step_hyp_61066 h_step_hyp_47962
  have h_step_hyp_8752 : IsCardExistsPred142 := h_step_hyp_25130 h_step_hyp_61066 h_step_hyp_36048 h_step_hyp_24410
  have h_step_hyp_44746 : ComplexAnalyticNs4 := h_step_hyp_55618 h_step_hyp_61066 h_step_hyp_36048 h_step_hyp_24410 h_step_hyp_35160
  have h_step_hyp_24438 : IsMatrixLinearNeZeroPred := h_step_hyp_39398 h_step_hyp_61066 h_step_hyp_36048 h_step_hyp_17310 h_step_hyp_8752 h_step_hyp_44746
  have h_step_hyp_2782 : ConvexMeasureNs280 := h_eq_hyp_6892 h_step_hyp_61066 h_step_hyp_36048
  have h_step_hyp_1160 : IsMatrixLinearEqPred1252 := h_step_hyp_44058 h_step_hyp_61066
  have h_step_hyp_45130 : IsMatrixLinearExistsPred132 := h_step_hyp_44472 h_step_hyp_61066 h_step_hyp_24410
  have h_step_hyp_36214 : IsInjMemPred6 := h_step_hyp_26022 h_step_hyp_61066 h_step_hyp_45130
  have h_step_hyp_20010 : WittSubspaceSetupNs := h_step_hyp_42604 h_step_hyp_61066 h_step_hyp_36048 h_step_hyp_45130 h_step_hyp_36214
  have h_step_hyp_42428 : IsSumIffPred2 := h_step_hyp_48304 h_step_hyp_61066 h_step_hyp_24410 h_step_hyp_45130
  have h_step_hyp_57452 : IsMatrixLinearLePred56 := h_step_hyp_9408 h_step_hyp_61066 h_step_hyp_45130 h_step_hyp_36214 h_step_hyp_42428
  have h_step_hyp_13436 : MatrixLinearNs2346 := h_step_hyp_59716
  have h_step_hyp_36026 : IsMatrixLinearLePred50 := h_step_hyp_8596 h_step_hyp_61066 h_step_hyp_36048 h_step_hyp_27036 h_step_hyp_45130 h_step_hyp_36214 h_step_hyp_42428 h_step_hyp_57452 h_step_hyp_13436
  have h_step_hyp_15790 : IsMatrixLinearExistsPred98 := h_step_hyp_18430 h_step_hyp_61066 h_step_hyp_36048 h_step_hyp_17310 h_step_hyp_35160 h_step_hyp_45130 h_step_hyp_36214
  have h_step_hyp_10554 : IsMatrixLinearExistsPred374 := h_step_hyp_47880 h_step_hyp_61066 h_step_hyp_24410
  have h_step_hyp_16888 : ArtinGaloisNs72 := h_step_hyp_45444 h_step_hyp_61066 h_step_hyp_24410 h_step_hyp_8744 h_step_hyp_45130 h_step_hyp_20010
  have h_step_hyp_26546 : IsMatrixLinearExistsPred344 := h_step_hyp_38132 h_step_hyp_61066 h_step_hyp_36048 h_step_hyp_45130 h_step_hyp_36214 h_step_hyp_42428 h_step_hyp_10554 h_step_hyp_16888
  have h_step_hyp_36648 : IsMatrixLinearExistsPred86 := h_step_hyp_45692 h_step_hyp_61066 h_step_hyp_51494 h_step_hyp_45130 h_step_hyp_36214 h_step_hyp_42428 h_step_hyp_15790 h_step_hyp_26546
  have h_step_hyp_28266 : IsMatrixLinearExistsPred554 := h_step_hyp_56330 h_step_hyp_1160 h_step_hyp_20010 h_step_hyp_36648 h_step_hyp_31000 h_step_hyp_36026 h_step_hyp_53100
  have h_step_hyp_8790 : IsAbsSumLePred18 := h_step_hyp_27754 h_step_hyp_9828 h_step_hyp_20738 h_step_hyp_35160
  have h_step_hyp_59402 : ArtinGaloisNs86 := h_eq_hyp_1352 h_step_hyp_61066 h_step_hyp_36002 h_step_hyp_9828 h_step_hyp_20738
  have h_step_hyp_26590 : IsMatrixLinearNeZeroPred6 := h_step_hyp_27738 h_step_hyp_61066 h_step_hyp_9828 h_step_hyp_6902 h_step_hyp_35160 h_step_hyp_42476 h_step_hyp_18546
  have h_step_hyp_62578 : IsMatrixLinearExistsPred458 := h_step_hyp_59000 h_step_hyp_61066 h_step_hyp_9828 h_step_hyp_59402
  have h_step_hyp_32826 : IsMatrixLinearNeZeroPred20 := h_step_hyp_5798 h_step_hyp_9828 h_step_hyp_12430 h_step_hyp_24438 h_step_hyp_8790 h_step_hyp_59402 h_step_hyp_62578
  have h_step_hyp_12988 : SumStruct86 := h_step_hyp_11776 h_step_hyp_61066 h_step_hyp_9828 h_step_hyp_2782
  have h_step_hyp_15060 : WittSubspaceNs224 := h_eq_hyp_9284 h_step_hyp_61066 h_step_hyp_9828 h_step_hyp_11034 h_step_hyp_59402 h_step_hyp_12988
  have h_step_hyp_18014 : IsPrimePrimeEqPred := h_step_hyp_33674 h_step_hyp_36002 h_step_hyp_20738 h_step_hyp_40642 h_step_hyp_8790 h_step_hyp_59402
  have h_step_hyp_13720 : MatrixLinearNs516 := h_step_hyp_29140 h_step_hyp_9828 h_step_hyp_26590 h_step_hyp_15060
  have h_step_hyp_18650 : IsSumLePred4 := h_step_hyp_12388 h_step_hyp_59402 h_step_hyp_32826 h_step_hyp_15060
  have h_step_hyp_20614 : IsMatrixLinearLePred126 := h_step_hyp_25110 h_step_hyp_9828 h_step_hyp_18014 h_step_hyp_13720 h_step_hyp_18650
  have h_step_hyp_2488 : IsPrimeSpectrumIdealNormIdealExistsPred50 :=
    h_step_hyp_43976 h_step_hyp_61066 h_step_hyp_36002 h_step_hyp_6206 h_step_hyp_43166 h_step_hyp_40642 h_step_hyp_23890 h_step_hyp_39502 h_step_hyp_20614
  h_step_hyp_21262 h_step_hyp_13758 h_step_hyp_15326 h_step_hyp_39288 h_step_hyp_28266 h_step_hyp_2488 h_step_hyp_39388

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
