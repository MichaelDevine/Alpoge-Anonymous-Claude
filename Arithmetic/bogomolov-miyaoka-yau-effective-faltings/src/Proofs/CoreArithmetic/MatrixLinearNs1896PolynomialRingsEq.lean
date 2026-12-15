import Proofs.ArtinGalois.MatrixLinearNs1896ContainsSpecialLinear

namespace Arithmetic2.Parshin.MatrixLinearNs1896

theorem polynomial_rings_eq_lem_56
    (h_step_hyp_57776 : IsArtinGaloisEqPred652) (h_step_hyp_7940 : IsArtinGaloisEqPred354) (h_step_hyp_6834 : IsMatrixLinearEqPred1650) (h_step_hyp_4474 : IsArtinGaloisEqPred424) (h_step_hyp_33078 : IsArtinGaloisEqPred514) (h_step_hyp_22010 : IsArtinGaloisEqPred232)
    (h_step_hyp_1256 : IsArtinGaloisEqPred1900) (val_fld_1046 : IsArtinGaloisEqPred670) (h_step_hyp_35902 : IsArtinGaloisEqPred1266) (h_step_hyp_29936 : IsArtinGaloisEqPred108) (h_step_hyp_27320 : IsWittSubspaceEqPred1406)
    (h_step_hyp_43032 : CoreArithmeticNs3982) (h_step_hyp_52046 : IsArtinGaloisEqPred1626) (h_step_hyp_12818 : AbelianHeightsNs200) (h_step_hyp_3026 : IsArtinGaloisEqPred798) (h_step_hyp_10756 : IsMatrixLinearEqPred1020)
    (h_step_hyp_14510 : IsArtinGaloisEqPred1972) (h_step_hyp_57430 : IsArtinGaloisEqPred2104) (h_step_hyp_17442 : IsMatrixLinearEqPred1060) (h_step_hyp_58678 : IsMatrixLinearEqPred1848) (val_fld_6228 : IsMonoNeZeroPred)
    (h_step_hyp_62302 : IsPolynomialRingsEqPred1158) (h_step_hyp_55010 : IsArtinGaloisEqPred752) (h_step_hyp_30246 : IsCoreArithmeticEqPred126) (h_step_hyp_12696 : IsArtinGaloisEqPred542) (h_step_hyp_31884 : IsCoreArithmeticEqPred1910) (h_step_hyp_61336 : IsArtinGaloisEqPred1994)
    (h_step_hyp_48042 : IsMatrixLinearEqPred2012) (h_step_hyp_36986 : IsMatrixLinearEqPred302) (h_step_hyp_32324 : IsMatrixLinearEqPred1602) (h_step_hyp_62948 : PolynomialRingsNs1688) (h_step_hyp_2198 : IsArtinGaloisEqPred1976)
    (h_step_hyp_53870 : CoreArithmeticNs2412) (h_step_hyp_17452 : IsArtinGaloisEqPred1252) (h_step_hyp_40780 : IsArtinGaloisEqPred1594) (h_step_hyp_19478 : IsSchemesCurvesEqPred132) (h_step_hyp_52770 : IsArtinGaloisEqPred1054)
    (h_step_hyp_45360 : IsArtinGaloisEqPred578) (h_step_hyp_53640 : IsArtinGaloisEqPred2214) (h_step_hyp_52764 : IsArtinGaloisEqPred1142) (h_step_hyp_38090 : IsArtinGaloisEqPred610) (h_step_hyp_1474 : IsMatrixExistsPred110)
    (h_step_hyp_55054 : ArtinGaloisNs1700) (h_step_hyp_40328 : IsArtinGaloisEqPred1624) (h_step_hyp_14166 : IsWittSubspaceEqPred344) (h_step_hyp_22778 : IsCoreArithmeticEqPred2288) (h_step_hyp_60322 : IsArtinGaloisEqPred1866)
    (h_step_hyp_20036 : IsCoreArithmeticEqPred3038) (h_step_hyp_26146 : IsArtinGaloisEqPred474) (h_step_hyp_48810 : IsArtinGaloisEqPred92) (h_step_hyp_5978 : IsMatrixLinearEqPred1566) (h_step_hyp_38888 : IsArtinGaloisEqPred1924)
    (h_step_hyp_12020 : IsWittSubspaceEqPred878) (h_step_hyp_58686 : IsArtinGaloisEqPred1386) (h_step_hyp_31072 : IsArtinGaloisEqPred1182) (h_step_hyp_11734 : IsArtinGaloisEqPred58)
    (h_step_hyp_30714 : IsCoreArithmeticEqPred184) (h_step_hyp_18646 : PolynomialRingsStruct400) (h_step_hyp_46392 : IsArtinGaloisEqPred2228) (h_step_hyp_42178 : IsArtinGaloisEqPred406) (h_step_hyp_49862 : IsArtinGaloisEqPred1396)
    (h_step_hyp_46374 : IsArtinGaloisEqPred1910) (h_step_hyp_12100 : IsArtinGaloisEqPred2022) (h_step_hyp_47118 : IsArtinGaloisEqPred1020) (h_step_hyp_60130 : IsArtinGaloisEqPred820) (h_step_hyp_10206 : IsArtinGaloisEqPred1500)
    (h_step_hyp_17898 : IsArtinGaloisEqPred286) (h_step_hyp_25578 : IsArtinGaloisEqPred1132) :
    ArtinGaloisNs206 → MatrixLinearStruct324 → IsSubmoduleExistsPred50 ∧ IsSumLePred102 := fun k h_step_hyp_26944 => by
  have h_exists_hyp_322 : Base := ⟨k.polynomial_rings_mem_of_has_deriv_deriv_lem, k.val_fld_1726⟩
  have h_step_hyp_42604 : WittSubspaceSetupNs := h_step_hyp_6834 h_exists_hyp_322
  have h_eq_hyp_7410 : IsSubadditiveTensorNorm := h_step_hyp_57776 h_exists_hyp_322 h_step_hyp_42604
  have h_step_hyp_2216 : CoreArithmeticNs202 := h_step_hyp_7940 h_exists_hyp_322 h_eq_hyp_7410
  have h_step_hyp_8304 : IsFinrankSubmoduleExistsPred10 := h_step_hyp_4474 h_exists_hyp_322
  have h_step_hyp_59868 : IsFinrankSubmoduleSumExistsPred := h_step_hyp_33078 h_exists_hyp_322
  have h_step_hyp_54172 : IsArtinGaloisExistsPred6 := h_step_hyp_22010 h_exists_hyp_322
  have h_step_hyp_41508 : IsArtinGaloisExistsPred350 := h_step_hyp_1256 h_exists_hyp_322
  have h_step_hyp_1566 : MvpolyPolyCoeffStruct46 := val_fld_1046 h_exists_hyp_322
  have h_step_hyp_57860 : IsSubmoduleExistsPred2 := h_step_hyp_35902 h_exists_hyp_322 h_step_hyp_54172 h_step_hyp_41508
  have h_step_hyp_44722 : IsNormSumLePred10 := h_step_hyp_29936
  have h_eq_hyp_244 : MatrixLinearNs30 := h_step_hyp_27320
  have hSub : Sub := h_step_hyp_43032
  have h_step_hyp_10598 : IsSubmoduleExistsPred62 := h_step_hyp_52046 hSub
  have h_step_hyp_24588 : Frames2 := h_step_hyp_12818
  have h_step_hyp_59342 : PolynomialRingsWeightedNs := h_step_hyp_3026 h_step_hyp_24588
  have h_step_hyp_27950 : CoreArithmeticNs3032 := h_step_hyp_10756 h_step_hyp_24588
  have h_step_hyp_48344 : CardSumStruct := h_step_hyp_14510
  have h_step_hyp_4166 : IsArtinGaloisExistsPred64 := h_step_hyp_57430
  have h_step_hyp_7560 : IsSumExistsPred46 := h_step_hyp_17442 h_step_hyp_10598 h_step_hyp_24588
  have h_step_hyp_4726 : WittSubspaceNs1140 := h_step_hyp_58678
  have h_step_hyp_42626 : CombinatoricsGraphNs30 := val_fld_6228 h_exists_hyp_322
  have h_step_hyp_34188 : IsArtinGaloisIffPred50 := h_step_hyp_55010 h_exists_hyp_322
  have h_step_hyp_61088 : PolynomialRingsNs1928 := h_step_hyp_12696 h_exists_hyp_322
  have h_step_hyp_25424 : MatrixLinearNs1578 := h_step_hyp_31884 h_exists_hyp_322
  have formHeight : PolynomialRingsNs232 := h_step_hyp_62302 h_exists_hyp_322 h_step_hyp_42626 h_step_hyp_25424
  have h_step_hyp_26900 : Local2 := h_step_hyp_30246 h_exists_hyp_322 h_step_hyp_41508 h_step_hyp_25424 h_step_hyp_34188
  have h_step_hyp_55074 : CoreArithmeticNs3170 := h_step_hyp_61336 h_exists_hyp_322 h_step_hyp_1566 h_step_hyp_25424
  have h_step_hyp_43898 : ConvexMeasureNs34 := h_step_hyp_48042 h_exists_hyp_322 h_step_hyp_25424 h_step_hyp_34188 h_step_hyp_55074
  have h_step_hyp_5150 : IsMatrixLinearEventuallyPred16 := h_step_hyp_36986 h_exists_hyp_322 h_step_hyp_25424
  have h_step_hyp_11368 : MatrixLinearNs2846 := h_step_hyp_32324 h_exists_hyp_322 h_step_hyp_41508
  have h_step_hyp_21262 : WittSubspaceWeightsNs := h_step_hyp_62948 h_exists_hyp_322 h_step_hyp_42604 h_step_hyp_61088 h_step_hyp_25424 h_step_hyp_26900 h_step_hyp_5150 h_step_hyp_11368
  have h_step_hyp_35384 : IsFinrankExistsPred74 := h_step_hyp_2198 h_exists_hyp_322 h_step_hyp_42604 h_step_hyp_61088 h_step_hyp_25424 h_step_hyp_11368
  have h_eq_hyp_544 : FixedDegree := h_step_hyp_53870 h_exists_hyp_322 h_step_hyp_25424 h_step_hyp_26900 h_step_hyp_43898 h_step_hyp_35384
  have h_step_hyp_10966 : IsFinrankSumExistsPred6 := h_step_hyp_17452 h_exists_hyp_322 h_eq_hyp_7410 h_step_hyp_25424 h_step_hyp_26900 h_step_hyp_11368 h_eq_hyp_544
  have h_step_hyp_56998 : IsMeasurableExistsPred4 := h_step_hyp_40780 h_exists_hyp_322 h_step_hyp_41508 h_step_hyp_59868 h_step_hyp_26900 h_step_hyp_11368
  have h_step_hyp_16018 : SchemesCurvesNs42 := h_step_hyp_19478 formHeight h_step_hyp_8304 h_step_hyp_56998 h_step_hyp_21262
  have h_step_hyp_62294 : IsArtinGaloisEqPred1906 := h_step_hyp_52770 formHeight h_step_hyp_16018
  have h_step_hyp_23962 : IsFinrankSumExistsPred10 := h_step_hyp_45360 h_exists_hyp_322 h_step_hyp_2216 h_step_hyp_25424 h_step_hyp_26900 h_eq_hyp_544 h_step_hyp_62294 h_step_hyp_21262
  have h_step_hyp_11522 : ArtinGaloisStruct614 := h_step_hyp_53640 h_exists_hyp_322 h_step_hyp_25424
  have h_step_hyp_4722 : IsArtinGaloisEqPred522 := h_step_hyp_52764 h_step_hyp_59342
  have h_step_hyp_2492 : IsValIffPred4 := h_step_hyp_38090
  have hTop : Top := h_step_hyp_1474 h_exists_hyp_322 h_eq_hyp_7410 h_step_hyp_4722 h_step_hyp_2492 h_step_hyp_56998 h_step_hyp_10966
  have h_step_hyp_58680 : Lift := h_step_hyp_55054 formHeight h_step_hyp_44722 h_eq_hyp_244 hSub
  have h_step_hyp_35858 : IsArtinGaloisExistsPred548 := h_step_hyp_40328 h_exists_hyp_322 h_step_hyp_42626 h_step_hyp_58680
  have h_step_hyp_37388 : IsWeightedHomogPrimeTotDegExistsPred := h_step_hyp_14166 h_exists_hyp_322 h_step_hyp_57860 h_step_hyp_44722 h_step_hyp_35858 h_step_hyp_11522 h_step_hyp_4722 hTop h_step_hyp_62294
  have val_fld_6234 : CoreArithmeticNs152 := h_step_hyp_22778 h_exists_hyp_322 h_step_hyp_44722 h_step_hyp_25424 h_step_hyp_26900 h_step_hyp_35858 h_step_hyp_11522 h_step_hyp_4722 hTop h_step_hyp_56998 h_step_hyp_23962
  have h_step_hyp_42452 : IsCoreArithmeticExistsPred20 := h_step_hyp_60322 h_step_hyp_27950 h_step_hyp_48344 val_fld_6234
  have val_fld_6034 : ContainsSpecialLinear := h_step_hyp_20036 h_step_hyp_4726 h_step_hyp_37388
  have h_step_hyp_49500 : WittSubspaceLawsNs2 := h_step_hyp_26146 formHeight val_fld_6034
  have h_step_hyp_16136 : IsSubmoduleIffPred2 := h_step_hyp_48810 hSub
  have h_step_hyp_42312 : MatrixLinearNs1654 := h_step_hyp_5978 h_step_hyp_4726 h_step_hyp_16136 h_step_hyp_27950 h_step_hyp_42452
  have h_step_hyp_56310 : IsSubmoduleExistsPred12 := h_step_hyp_38888 h_step_hyp_10598 h_step_hyp_42312
  have h_eq_hyp_1572 : CoreArithmeticNs102 := h_step_hyp_12020 h_step_hyp_16136
  have h_step_hyp_48628 : IsSumIffPred18 := h_step_hyp_58686
  have h_step_hyp_26650 : CoreArithmeticNs32 := h_step_hyp_31072
  have h_step_hyp_32184 : ArtinGaloisNs658 := h_step_hyp_11734 h_exists_hyp_322 h_step_hyp_25424 h_eq_hyp_244
  have h_step_hyp_7240 : ArtinGaloisNs1996 := h_step_hyp_30714 h_exists_hyp_322 h_eq_hyp_7410 h_step_hyp_10598 h_step_hyp_32184
  have h_step_hyp_12804 : ConvexMeasurePermNs := h_step_hyp_18646 h_exists_hyp_322 h_eq_hyp_7410 h_step_hyp_7240
  have h_step_hyp_26466 : IsCardSumExistsPred16 := h_step_hyp_46392 formHeight h_step_hyp_48344 h_step_hyp_37388
  have h_step_hyp_26968 : IsFinrankSubmoduleLePred6 := h_step_hyp_42178 formHeight h_step_hyp_4726 h_step_hyp_10598 h_step_hyp_26650 h_step_hyp_48628 h_step_hyp_12804 h_step_hyp_4166 h_step_hyp_26466
  have h_eq_hyp_3940 : Count2 := h_step_hyp_49862
  have h_step_hyp_29680 : IsArtinGaloisExistsPred422 := h_step_hyp_46374 h_eq_hyp_3940 h_step_hyp_37388
  have h_step_hyp_21246 : IsFinrankSubmoduleSumExistsPred2 := h_step_hyp_12100 h_step_hyp_4726 h_step_hyp_10598 h_step_hyp_26650 h_step_hyp_48628 h_step_hyp_12804 h_step_hyp_7560 h_step_hyp_29680
  have h_step_hyp_49576 : IsFinrankSubmoduleLePred2 := h_step_hyp_47118 h_step_hyp_10598 val_fld_6034
  have h_step_hyp_27278 : IsArtinGaloisLePred104 := h_step_hyp_60130 h_step_hyp_10598
  have h_step_hyp_31500 : IsSubmoduleIffPred54 := h_step_hyp_10206
  have h_step_hyp_2586 : IsSubmoduleExistsPred50 := h_step_hyp_17898 h_step_hyp_4726 h_step_hyp_10598 h_step_hyp_31500
  have h_step_hyp_52070 : IsSumLePred102 := h_step_hyp_25578 h_step_hyp_26944 formHeight h_step_hyp_49500 h_step_hyp_4726 h_step_hyp_10598 h_step_hyp_31500 h_step_hyp_56310 h_eq_hyp_1572 h_step_hyp_48628 h_step_hyp_12804 h_step_hyp_26968 h_step_hyp_21246 h_step_hyp_49576 h_step_hyp_27278
  exact ⟨h_step_hyp_2586, h_step_hyp_52070⟩

end Arithmetic2.Parshin.MatrixLinearNs1896
