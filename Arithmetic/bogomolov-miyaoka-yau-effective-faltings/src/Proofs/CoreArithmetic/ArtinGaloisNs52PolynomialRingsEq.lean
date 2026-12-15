import Proofs.MatrixLinear.ArtinGaloisNs52ConvexMeasureNs12

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662

set_option linter.unusedVariables false

theorem polynomial_rings_eq_lem_56 (h_step_hyp_11590 : IsMatrixLinearEqPred1908) (h_step_hyp_45064 : IsMatrixLinearEqPred1454) (h_step_hyp_36508 : IsMatrixLinearEqPred404) (h_step_hyp_61998 : IsMatrixLinearEqPred550)
    (h_step_hyp_7180 : IsMatrixLinearEqPred560) (h_step_hyp_59046 : IsMatrixLinearEqPred252) (h_step_hyp_6642 : IsMatrixLinearEqPred226) (h_step_hyp_55878 : AbelianHeightsNs546) (h_step_hyp_48454 : IsMatrixLinearEqPred40)
    (h_step_hyp_12710 : IsMatrixLinearEqPred1706) (h_step_hyp_58680 : ArtinGaloisNs1700) (h_step_hyp_53764 : IsMatrixLinearEqPred1214) (h_step_hyp_29250 : PolynomialRingsNs720) (h_step_hyp_30800 : IsMatrixLinearEqPred1418)
    (h_step_hyp_6282 : IsArtinGaloisEqPred1300) (h_step_hyp_46974 : IsArtinGaloisEqPred1308) (h_step_hyp_32934 : IsArtinGaloisEqPred1876) (h_step_hyp_38768 : IsMatrixLinearEqPred930) (h_step_hyp_9844 : IsMatrixLinearEqPred1746) (h_step_hyp_42284 : IsMatrixLinearEqPred1292)
    (h_le_hyp_4390 : IsMatrixLinearEqPred272) (h_eq_hyp_4142 : IsIdealEqPred8) (h_step_hyp_51698 : IsMatrixLinearEqPred44) (h_step_hyp_4018 : IsMatrixLinearEqPred1628) (h_step_hyp_7258 : IsMatrixLinearEqPred596)
    (h_step_hyp_45480 : IsMatrixLinearEqPred686) (h_step_hyp_30008 : IsMatrixLinearEqPred786) (h_step_hyp_7376 : IsArtinGaloisEqPred1516) (h_card_hyp_106 : MatrixLinearNs550) (h_step_hyp_18900 : IsMatrixLinearEqPred426)
    (h_step_hyp_22012 : IsArtinGaloisEqPred1648) (h_step_hyp_37654 : IsMatrixLinearEqPred700) (h_step_hyp_52206 : IsMatrixLinearEqPred414) (h_le_hyp_8558 : IsArtinGaloisEqPred1086) (h_step_hyp_33766 : IsCoreArithmeticEqPred1606)
    (h_step_hyp_21988 : IsMatrixLinearEqPred724) (h_step_hyp_53108 : IsMatrixLinearEqPred340) (h_step_hyp_62460 : IsMatrixLinearEqPred624) (h_step_hyp_49848 : IsMatrixLinearEqPred768) (h_step_hyp_54660 : IsMatrixLinearEqPred1918) (h_step_hyp_14916 : IsMatrixLinearEqPred280)
    (h_step_hyp_57972 : IsMatrixLinearEqPred1272) (h_step_hyp_14736 : IsCoreArithmeticEqPred828) (h_step_hyp_602 : IsMatrixLinearEqPred1526) (h_step_hyp_25218 : IsMatrixLinearEqPred122) (h_step_hyp_16018 : IsSchemesCurvesEqPred132) (h_step_hyp_22584 : IsMatrixLinearEqPred36)
    (h_step_hyp_378 : IsMatrixLinearEqPred90) (h_step_hyp_15350 : IsArtinGaloisEqPred162) :
    DegStruct10 → LinearRecurrenceNs64 → ArtinGaloisNs3152.ArtinGaloisStruct454 → Dual := fun h_step_hyp_36002 h_step_hyp_61066 h_step_hyp_25934 =>
  have h_step_hyp_43682 : IsAbelianHeightsNeZeroPred70 := h_step_hyp_11590
  have h_step_hyp_27032 : ZetaLSeriesNs := h_step_hyp_45064
  have h_step_hyp_46884 : CombinatoricsGraphNs34 := h_step_hyp_61998
  have h_step_hyp_11292 : CombinatoricsGraphNs12 := h_step_hyp_7180
  have h_step_hyp_23436 : MatrixLinearStruct246 := h_step_hyp_59046 h_step_hyp_36002
  have h_step_hyp_1876 : Lift := h_step_hyp_58680
  have h_step_hyp_31144 : WittSubspaceNs896 := h_step_hyp_53764
  have h_step_hyp_30356 : MatrixLinearNs1826 := h_step_hyp_30800
  have h_step_hyp_48084 : MatrixLinearNs1024 := h_step_hyp_9844
  have h_step_hyp_16672 : IsInjSumExistsPred6 := h_step_hyp_42284
  have h_step_hyp_24982 : FinrankLogStruct10 := h_step_hyp_7258 h_step_hyp_36002 h_step_hyp_61066
  have h_step_hyp_3478 : FinrankStruct130 := h_step_hyp_45480
  have h_step_hyp_33156 : MatrixLinearStruct364 := h_step_hyp_30008
  have h_step_hyp_47484 : CoreArithmeticEvalNs := h_step_hyp_7376
  have h_step_hyp_38458 : ConvexMeasureNs12 := h_step_hyp_52206
  have h_step_hyp_9274 : IsMatrixLinearExistsPred412 := h_step_hyp_53108
  have h_step_hyp_46780 : IsMatrixLinearExistsPred88 := h_step_hyp_62460
  have h_step_hyp_43830 : MatrixLinearStruct := h_step_hyp_49848
  have h_step_hyp_35492 : MatrixLinearStruct128 := h_step_hyp_14916
  have h_step_hyp_4454 : IsMvpolyPolyFinrankExistsPred48 := h_step_hyp_14736
  have h_step_hyp_21008 : MatrixLinearStruct146 := h_step_hyp_36508 h_step_hyp_25934 h_step_hyp_27032
  have h_step_hyp_23002 : WittSubspaceNs960 := h_step_hyp_6642 h_step_hyp_27032
  have h_step_hyp_38580 : ArtinGaloisNs748 := h_step_hyp_29250 h_step_hyp_31144
  have h_step_hyp_7806 : MatrixLinearGradingNs := h_step_hyp_6282 h_step_hyp_1876
  have h_step_hyp_4946 : IsMatrixLinearEqPred := h_step_hyp_38768 h_step_hyp_1876
  have h_step_hyp_45934 : AbelianHeightsNs112 := h_le_hyp_4390 h_step_hyp_11292 h_step_hyp_48084 h_step_hyp_16672
  have h_step_hyp_1330 : General := h_eq_hyp_4142 h_step_hyp_25934 h_step_hyp_43682
  have h_step_hyp_19156 : IsMatrixLinearMemPred := h_step_hyp_51698 h_step_hyp_31144
  have h_step_hyp_37010 : WittSubspaceNs16 := h_card_hyp_106 h_step_hyp_3478 h_step_hyp_33156 h_step_hyp_47484
  have h_step_hyp_48940 : Full := h_le_hyp_8558 h_step_hyp_43682
  have h_step_hyp_48736 : CoreArithmeticNs64 := h_step_hyp_33766 h_step_hyp_43682
  have h_step_hyp_650 : CombinatoricsGraphNs838 := h_step_hyp_54660 h_step_hyp_46884 h_step_hyp_9274 h_step_hyp_46780 h_step_hyp_43830
  have h_step_hyp_39502 : MatrixLinearStruct2 := h_step_hyp_57972 h_step_hyp_35492
  have h_step_hyp_10908 : ConvexMeasureNs1588 := h_step_hyp_602 h_step_hyp_4454
  have h_step_hyp_48974 : CoreArithmeticNs24 := h_step_hyp_55878 h_step_hyp_23002
  have h_step_hyp_34888 : IsMatrixLinearEqPred690 := h_step_hyp_12710 h_step_hyp_21008
  have h_step_hyp_50360 : WittSubspaceNs64 := h_step_hyp_46974 h_step_hyp_31144 h_step_hyp_30356 h_step_hyp_7806
  have h_step_hyp_27542 : IsMatrixLinearEqPred1042 := h_step_hyp_4018 h_step_hyp_1330 h_step_hyp_19156
  have h_step_hyp_60390 : IsIdealExistsPred32 := h_step_hyp_18900 h_step_hyp_24982 h_step_hyp_37010
  have h_step_hyp_55424 : IsClosedSchemeExistsPred := h_step_hyp_21988 h_step_hyp_43682 h_step_hyp_21008 h_step_hyp_46884 h_step_hyp_38458 h_step_hyp_48940 h_step_hyp_48736
  have h_step_hyp_10262 : SchemesCurvesNs38 := h_step_hyp_25218 h_step_hyp_10908
  have h_step_hyp_42344 : IsMatrixLinearEqPred1712 := h_step_hyp_48454 h_step_hyp_48974
  have h_step_hyp_32688 : Indep := h_step_hyp_32934 h_step_hyp_38580 h_step_hyp_30356 h_step_hyp_50360
  have h_step_hyp_35192 : SchemesCurvesNs42 := h_step_hyp_16018 h_step_hyp_10262
  have h_step_hyp_59596 : IsMvpolyPolyFinrankExistsPred92 := h_step_hyp_22012 h_step_hyp_32688 h_step_hyp_27542 h_step_hyp_60390
  have h_step_hyp_4604 : ConvexMeasureNs62 := h_step_hyp_37654 h_step_hyp_42344 h_step_hyp_34888 h_step_hyp_1876 h_step_hyp_32688 h_step_hyp_4946 h_step_hyp_45934 h_step_hyp_59596
  have h_step_hyp_36666 : CoreArithmeticNs3330 := h_step_hyp_22584 h_step_hyp_46884 h_step_hyp_11292 h_step_hyp_23436 h_step_hyp_4604 h_step_hyp_55424 h_step_hyp_650 h_step_hyp_39502
  have h_step_hyp_20244 : ArtinGaloisDegreeNs := h_step_hyp_378 h_step_hyp_43682 h_step_hyp_46884 h_step_hyp_11292 h_step_hyp_23436 h_step_hyp_38580 h_step_hyp_35192 h_step_hyp_36666
  have h_step_hyp_44448 : Dual := h_step_hyp_15350 h_step_hyp_43682 h_step_hyp_20244
  h_step_hyp_44448

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
