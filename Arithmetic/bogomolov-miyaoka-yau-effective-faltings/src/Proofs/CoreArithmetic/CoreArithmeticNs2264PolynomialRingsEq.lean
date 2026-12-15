import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

theorem polynomial_rings_eq_lem_56 (h_step_hyp_40858 : IsMatrixLinearEqPred1856) (h_step_hyp_26860 : IsMatrixLinearEqPred1632) (h_step_hyp_3800 : IsMatrixLinearEqPred990) (h_step_hyp_57482 : IsMatrixLinearEqPred702)
    (h_step_hyp_1924 : IsMatrixLinearEqPred1730) (h_step_hyp_17772 : SchemesCurvesNs858) (h_step_hyp_32066 : IsMatrixLinearEqPred1892) (h_step_hyp_53938 : IsMatrixLinearEqPred364) (h_step_hyp_26662 : IsMatrixLinearEqPred822)
    (h_step_hyp_19088 : IsMatrixLinearEqPred1336) (h_step_hyp_964 : IsMatrixLinearEqPred650) (h_step_hyp_57686 : IsMatrixLinearEqPred644) (h_step_hyp_20468 : IsMatrixLinearEqPred1324) (h_step_hyp_49976 : IsMatrixLinearEqPred370)
    (h_step_hyp_52734 : IsMatrixLinearEqPred1260) (h_step_hyp_39448 : IsMatrixLinearEqPred748) (h_step_hyp_45822 : IsMatrixLinearEqPred1442) (h_step_hyp_18862 : IsMatrixLinearEqPred1048)
    (h_step_hyp_62030 : IsMatrixLinearEqPred1498) (h_step_hyp_1820 : CardStruct22) (h_step_hyp_4726 : IsMatrixLinearEqPred1848) (h_eq_hyp_6892 : IsMatrixLinearEqPred1144) (h_step_hyp_13640 : IsMatrixLinearEqPred1198)
    (h_step_hyp_46648 : IsCoreArithmeticEqPred1976) (h_step_hyp_27770 : IsMatrixLinearEqPred1104) (h_step_hyp_52724 : IsMatrixLinearEqPred1580) (h_step_hyp_45278 : IsMatrixLinearEqPred306)
    (h_step_hyp_8610 : IsMatrixLinearEqPred518) (h_step_hyp_1424 : IsMatrixLinearEqPred1202) (h_step_hyp_43320 : IsMatrixLinearEqPred1096) (h_step_hyp_47336 : IsMatrixLinearEqPred1182) (h_step_hyp_15182 : IsMatrixLinearEqPred326)
    (h_step_hyp_43622 : IsMatrixLinearEqPred1298) (h_step_hyp_25880 : IsMatrixLinearEqPred150) (h_step_hyp_42090 : IsMatrixLinearEqPred1672) (h_step_hyp_14472 : IsMatrixLinearEqPred1056) (h_step_hyp_17460 : IsMatrixLinearEqPred514)
    (h_eq_hyp_1352 : IsMatrixLinearEqPred446) (h_step_hyp_25336 : IsMatrixLinearEqPred492) (h_step_hyp_52170 : IsMatrixLinearEqPred220) (h_step_hyp_3696 : IsMatrixLinearEqPred804)
    (h_step_hyp_29336 : IsMatrixLinearEqPred842) (h_step_hyp_26746 : IsMatrixLinearEqPred1616) (h_step_hyp_20868 : IsMatrixLinearEqPred1372) (h_eq_hyp_8488 : IsMatrixLinearEqPred78) (h_eq_hyp_184 : IsMatrixLinearEqPred1930)
    (h_step_hyp_24606 : IsMatrixLinearEqPred594) (h_step_hyp_18150 : IsMatrixLinearEqPred1326) (h_step_hyp_42038 : IsMatrixLinearEqPred1888) (h_step_hyp_60060 : IsMatrixLinearEqPred2038) (h_exists_hyp_344 : WittSubspaceNs1170)
    (h_step_hyp_27950 : IsMatrixLinearEqPred1020) (h_step_hyp_46196 : IsMatrixLinearEqPred1868) (h_step_hyp_49984 : ArtinGaloisNs1072) (h_eq_hyp_3940 : IsArtinGaloisEqPred1396) (c : LinearRecurrenceNs64)
    (a : DegStruct10) (m : CoreArithmeticNs3288) (core_arithmetic_le_lem_4728 : IsMvpolyPolyAbsNeZeroPred) (core_arithmetic_le_lem_2850 : IsMatrixLinearExistsPred14) (core_arithmetic_le_lem_3670 : WittSubspaceWeightsNs4) (core_arithmetic_le_lem_3792 : IsLinIndepSubmoduleExistsPred6)
    (core_arithmetic_le_lem_5312 : MatrixLinearStruct8) (core_arithmetic_le_lem_5848 : IsMatrixLinearEqZeroPred38) (core_arithmetic_le_lem_5370 : CoreArithmeticNs3874) (core_arithmetic_le_lem_5186 : IsMatrixLinearEqPred1982) (core_arithmetic_le_lem_2266 : Positivity) (core_arithmetic_le_lem_6098 : WittSubspaceWeightsNs) : Count2 :=
  have h_step_hyp_32076 : FinrankLinIndepSubmoduleStruct2 := h_step_hyp_40858
  have h_step_hyp_39266 : SubmoduleStruct88 := h_step_hyp_26860 h_step_hyp_32076
  have h_step_hyp_60684 : SubmoduleSumStruct := h_step_hyp_3800
  have h_step_hyp_28354 : FinrankSubmoduleZmodStruct := h_step_hyp_57482 h_step_hyp_32076
  have h_step_hyp_4786 : CoreArithmeticNs168 := h_step_hyp_1924 h_step_hyp_32076 h_step_hyp_60684 h_step_hyp_28354
  have h_step_hyp_55416 : ConvexMeasureNs564 := h_step_hyp_17772 h_step_hyp_32076 h_step_hyp_4786
  have h_step_hyp_14638 : CoreArithmeticNs48 := h_step_hyp_32066
  have h_step_hyp_19182 : IsCardSumExistsPred20 := h_step_hyp_53938
  have h_step_hyp_16460 : CombinatoricsGraphNs26 := h_step_hyp_26662 c
  have h_step_hyp_30764 : ConvexMeasureNs1594 := h_step_hyp_19088 c h_step_hyp_16460
  have h_step_hyp_8484 : MatrixLinearStruct6 := h_step_hyp_964 c h_step_hyp_30764
  have h_step_hyp_27562 : SumStruct58 := h_step_hyp_57686 c h_step_hyp_30764
  have h_step_hyp_13112 : ArtinGaloisNs22 := h_step_hyp_20468 h_step_hyp_30764 h_step_hyp_27562
  have h_step_hyp_16112 : IsMvpolyPolyPrimeSpectrumExistsPred2 := h_step_hyp_49976 h_step_hyp_30764 h_step_hyp_27562
  have h_step_hyp_1440 : IsMatrixLinearLePred48 := h_step_hyp_52734 h_step_hyp_30764 h_step_hyp_13112 h_step_hyp_16112
  have h_step_hyp_30216 : IsMatrixLinearExistsPred2 := h_step_hyp_39448 h_step_hyp_30764 h_step_hyp_13112 h_step_hyp_16112
  have h_step_hyp_22316 : FinrankLinIndepSubmoduleStruct := h_step_hyp_45822 c
  have h_step_hyp_11774 : IsFinrankNeZeroPred8 := h_step_hyp_18862 c h_step_hyp_16460 h_step_hyp_30764
  have h_step_hyp_22146 : IsFinrankLePred46 := h_step_hyp_62030 c h_step_hyp_16460 h_step_hyp_30764 h_step_hyp_27562 h_step_hyp_22316 h_step_hyp_11774
  have h_step_hyp_6712 : ConvexMeasureConeNs24 := h_step_hyp_1820 h_step_hyp_32076 h_step_hyp_14638 h_step_hyp_1440 h_step_hyp_11774 h_step_hyp_22146
  have h_step_hyp_58678 : WittSubspaceNs1140 := h_step_hyp_4726 c h_step_hyp_22316 h_step_hyp_11774
  have h_step_hyp_54852 : ConvexMeasureNs280 := h_eq_hyp_6892 c h_step_hyp_32076 h_step_hyp_30764 h_step_hyp_22316 h_step_hyp_11774
  have h_step_hyp_33692 : MatrixLinearNs118 := h_step_hyp_13640 h_step_hyp_19182 h_step_hyp_30764 h_step_hyp_8484 h_step_hyp_30216 h_step_hyp_58678 h_step_hyp_54852
  have h_step_hyp_4328 : SchemeSetting := h_step_hyp_46648 c h_step_hyp_30764
  have h_step_hyp_42008 : MatrixLinearStruct170 := h_step_hyp_27770 c
  have h_step_hyp_33778 : IsMatrixLinearIffPred14 := h_step_hyp_52724 c m.skel h_step_hyp_30764
  have h_step_hyp_61710 : IsMatrixLinearMemPred46 := h_step_hyp_45278 c m.skel h_step_hyp_16460 h_step_hyp_33778
  have val_fld_5782 : CoreArithmeticNs2216 := h_step_hyp_8610 c m.skel h_step_hyp_4328 h_step_hyp_42008
  have h_step_hyp_22548 : CoreArithmeticNs2976 := h_step_hyp_1424 m.skel h_step_hyp_32076 h_step_hyp_39266 h_step_hyp_4786 h_step_hyp_55416 h_step_hyp_11774 h_step_hyp_6712 h_step_hyp_33778 h_step_hyp_61710
    val_fld_5782
  have h_step_hyp_52042 : IsMatrixLinearMemPred86 := h_step_hyp_43320 m.skel h_step_hyp_30764 h_step_hyp_4328 h_step_hyp_33778
  have h_step_hyp_54828 : CoreArithmeticNs1004 := h_step_hyp_47336 m.skel h_step_hyp_30764 h_step_hyp_8484 h_step_hyp_1440 h_step_hyp_33778 h_step_hyp_52042
  have h_step_hyp_43488 : IsMatrixLinearExistsPred198 := h_step_hyp_15182 m.skel h_step_hyp_30764 h_step_hyp_33692 h_step_hyp_33778 h_step_hyp_22548 h_step_hyp_52042 h_step_hyp_54828
  have h_step_hyp_16632 : IsCoreArithmeticExistsPred10 := h_step_hyp_43622 m.skel
  have h_step_hyp_61180 : SumStruct182 := h_step_hyp_25880 m.skel
  have h_step_hyp_29452 : ConvexMeasureNs26 := h_step_hyp_42090 m.skel h_step_hyp_33778 h_step_hyp_22548 h_step_hyp_54828 h_step_hyp_43488 h_step_hyp_16632 h_step_hyp_61180
  have h_step_hyp_53420 : IsMatrixLinearExistsPred578 := h_step_hyp_14472 c m
  have h_step_hyp_40396 : MatrixLinearStruct326 := h_step_hyp_17460 a
  have h_step_hyp_33122 : ArtinGaloisNs86 := h_eq_hyp_1352 c m
  have h_step_hyp_41002 : IsMatrixLinearLtPred62 := h_step_hyp_25336 c m h_step_hyp_30764
  have h_step_hyp_7898 : IsMatrixLinearLePred82 := h_step_hyp_52170 c m core_arithmetic_le_lem_3670
  have val_fld_5680 : IsLinIndepSubmoduleLePred := h_step_hyp_3696 a m core_arithmetic_le_lem_3670 h_step_hyp_7898
  have h_step_hyp_10714 : IsMatrixLinearExistsPred130 := h_step_hyp_29336 m core_arithmetic_le_lem_4728 h_step_hyp_40396 h_step_hyp_41002
  have h_step_hyp_2126 : IsCardSumNeZeroPred4 := h_step_hyp_26746 h_step_hyp_32076 h_step_hyp_40396 h_step_hyp_7898 val_fld_5680
  have h_step_hyp_61918 : IsCardSumNeZeroPred2 := h_step_hyp_20868 a m core_arithmetic_le_lem_2850 core_arithmetic_le_lem_5186 h_step_hyp_61710 h_step_hyp_22548 h_step_hyp_29452 h_step_hyp_53420 h_step_hyp_40396 h_step_hyp_33122 h_step_hyp_10714 h_step_hyp_2126
  have h_step_hyp_28494 : IsMvpolyPolyCoeffIffPred := h_eq_hyp_8488 c a core_arithmetic_le_lem_3792
  have h_step_hyp_48260 : CoreArithmeticNs162 := h_eq_hyp_184 a core_arithmetic_le_lem_3792
  have h_step_hyp_44228 : MatrixLinearStruct32 := h_step_hyp_24606 c a
  have val_fld_1458 : ArtinGaloisNs2458 := h_step_hyp_18150 c
  have h_step_hyp_5780 : MatrixLinearStruct306 := h_step_hyp_42038 c a val_fld_1458
  have h_step_hyp_28518 : CoreArithmeticNs524 := h_step_hyp_60060 a core_arithmetic_le_lem_5312 core_arithmetic_le_lem_5848 core_arithmetic_le_lem_5370 h_step_hyp_5780
  have h_step_hyp_47106 : complexAnalyticDef_28 := h_exists_hyp_344 c core_arithmetic_le_lem_5312 val_fld_1458
  have h_step_hyp_10756 : CoreArithmeticNs3032 := h_step_hyp_27950 a val_fld_1458 h_step_hyp_5780 h_step_hyp_28518 h_step_hyp_47106
  have h_step_hyp_29438 : IsSubmoduleExpLePred := h_step_hyp_46196 a h_step_hyp_61918 h_step_hyp_28494 h_step_hyp_48260 h_step_hyp_5780 h_step_hyp_28518 h_step_hyp_10756
  have h_step_hyp_38792 : IsMvpolyPolySumExistsPred2 := h_step_hyp_49984 a
  h_eq_hyp_3940 a core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5186 core_arithmetic_le_lem_2266 core_arithmetic_le_lem_6098 h_step_hyp_44228 h_step_hyp_28518 h_step_hyp_47106 h_step_hyp_29438 h_step_hyp_38792

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
