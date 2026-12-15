import Proofs.ArtinGalois.MatrixLinearNs110ProdEqPred16
import Proofs.SchemesCurves.SmoothCurveSumEq44

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs

structure CoreArithmeticStruct36 : Prop extends PolynomialRingsStruct232, CoreArithmeticStruct288 where
  IsMvpolyPolyAbsEventuallyPred : LinearRecurrenceNs140
  val_fld_1014 : SchemesCurvesStruct102
  powers : IsArtinGaloisLePred26
  chain : Chain2
  val_fld_2046 : IsSchemesCurvesIffPred6
  val_fld_4942 : CoeffStruct20
  val_fld_248 : SchemesCurvesStruct134
  val_fld_3110 : MilnorWood.MatrixLinearNs110.LogHeightFinrankStruct28

theorem core_arithmetic_eq_lem_1570 (s : CoreArithmeticNs3074) (b : PolynomialRingsStruct232) (h : MilnorWood.MatrixLinearNs110.LogHeightFinrankStruct28) : CoreArithmeticStruct36 :=
  ⟨b, s.top b, s.val_fld_5284 b (s.val_fld_2908 b), s.val_fld_6654 b, s.val_fld_6274 b, s.val_fld_6494 b, s.val_fld_5434 b (s.val_fld_6274 b),
    s.val_fld_5360 b, s.val_fld_1986 b, h⟩

def IsCoreArithmeticEqPred1480 : Prop := CoreArithmeticStruct36 → WittSubspaceStruct26
def IsCoreArithmeticEqPred2422 : Prop := CoreArithmeticStruct36 → IsWittSubspaceExistsPred68
def IsCoreArithmeticEqPred2158 : Prop := CoreArithmeticStruct36 → MatrixLinearNs1180
def IsCoreArithmeticEqPred116 : Prop := CoreArithmeticStruct36 → IsWittSubspaceEqPred1574
def IsCoreArithmeticEqPred1360 : Prop := CoreArithmeticStruct36 → WittSubspaceStruct26 → IsWittSubspaceExistsPred68 → MatrixLinearNs1180 → IsWittSubspaceEqPred1574 → MvpolyPolyStruct12
def IsArtinGaloisEqPred1724 : Prop := CoreArithmeticStruct36 → MatrixLinearNs724
def IsCoreArithmeticEqPred2324 : Prop := CoreArithmeticStruct36 → ConvexMeasureNs60
def IsCoreArithmeticEqPred2788 : Prop := CoreArithmeticStruct36 → Tangent2
def IsCoreArithmeticEqPred720 : Prop := CoreArithmeticStruct36 → IsIdealPrimeExistsPred
def IsCoreArithmeticEqPred960 : Prop := CoreArithmeticStruct36 → WittSubspaceStruct26 → PolynomialRingsNs1664
def IsCoreArithmeticEqPred1332 : Prop := CoreArithmeticStruct36 → SchemesCurvesNs642
def IsCoreArithmeticEqPred2370 : Prop := CoreArithmeticStruct36 → WittSubspaceStruct26 → NodeIdentities
def IsCoreArithmeticEqPred1374 : Prop := CoreArithmeticStruct36 → FinrankStruct156
def IsCoreArithmeticEqPred210 : Prop := CoreArithmeticStruct36 → MatrixLinearNs724 → FinrankStruct156 → IsWittSubspaceExistsPred296
def IsCoreArithmeticEqPred286 : Prop := CoreArithmeticStruct36 → IsIdealPrimeIffPred
def IsCoreArithmeticEqPred1768 : Prop := CoreArithmeticStruct36 → IsWittSubspaceExistsPred50
def IsCoreArithmeticEqPred1940 : Prop := CoreArithmeticStruct36 → PolynomialRingsNs1724
def IsCoreArithmeticEqPred2188 : Prop := CoreArithmeticStruct36 → IsFinrankIffPred
def IsCoreArithmeticEqPred1228 : Prop := CoreArithmeticStruct36 → IsWittSubspaceMemPred2
def IsCoreArithmeticEqPred282 : Prop := CoreArithmeticStruct36 → WittSubspaceStruct38
def IsCoreArithmeticEqPred702 : Prop := CoreArithmeticStruct36 → IsFinrankIffPred → IsWittSubspaceMemPred2 → WittSubspaceStruct38 → IsFinrankLePred14
def IsCoreArithmeticEqPred2622 : Prop := CoreArithmeticStruct36 → ArtinGaloisNs2694
def IsCoreArithmeticEqPred2476 : Prop := CoreArithmeticStruct36 → ArtinGaloisNs24
def IsCoreArithmeticEqPred2160 : Prop := CoreArithmeticStruct36 → PolynomialRingsNs1724 → IsWittSubspaceMemPred2 → IsFinrankLePred14 → ArtinGaloisNs2694 → ArtinGaloisNs24 →
  IsMvpolyPolyExistsPred96
def IsCoreArithmeticEqPred308 : Prop := CoreArithmeticStruct36 → ArtinGaloisNs2066
def IsCoreArithmeticEqPred1498 : Prop := CoreArithmeticStruct36 → WittSubspaceNs378
def IsCoreArithmeticEqPred48 : Prop := CoreArithmeticStruct36 → ArtinGaloisNs2694 → ArtinGaloisNs2066 → WittSubspaceNs378 → ArtinGaloisNs68
def PolynomialRingsNs836 : Prop := CoreArithmeticStruct36 → IsMvpolyPolyLogHeightExistsPred
def IsCoreArithmeticEqPred1640 : Prop := CoreArithmeticStruct36 → CoreArithmeticNs2708
def AbelianHeightsNs174 : Prop := CoreArithmeticStruct36 → CoreArithmeticNs2708 → AbelianHeightsNs158
def IsCoreArithmeticEqPred1512 : Prop := CoreArithmeticStruct36 → IsWittSubspaceExistsPred50 → PolynomialRingsNs1724 → IsMvpolyPolyExistsPred96 → ArtinGaloisNs68 → IsMvpolyPolyLogHeightExistsPred → AbelianHeightsNs158 →
  MvpolyPolyLogHeightStruct22
def IsCoreArithmeticEqPred1162 : Prop := CoreArithmeticStruct36 → FinPlaceNormAbsStruct
def IsCoreArithmeticEqPred2112 : Prop := CoreArithmeticStruct36 → IsWittSubspaceIffPred8
def IsCoreArithmeticEqPred2758 : Prop := CoreArithmeticStruct36 → IsSumExistsPred102
def IsCoreArithmeticEqPred1784 : Prop := CoreArithmeticStruct36 → IsFinrankMeasurableNormNeZeroPred
def IsCoreArithmeticEqPred1320 : Prop := CoreArithmeticStruct36 → IsNormIntegralExistsPred2
def IsCoreArithmeticEqPred918 : Prop := CoreArithmeticStruct36 → IsFinrankMeasurableNormNeZeroPred → IsNormIntegralExistsPred2 → IsMeasurableEventuallyPred
def IsCoreArithmeticEqPred944 : Prop := CoreArithmeticStruct36 → IsAbsIffPred38
def IsCoreArithmeticEqPred2288 : Prop := CoreArithmeticStruct36 → CoreArithmeticNs152
def IsCoreArithmeticEqPred2554 : Prop := CoreArithmeticStruct36 → IsAbsSchemeIffPred
def MatrixLinearNs168 : Prop := CoreArithmeticStruct36 → IsSchemeIffPred4
def IsCoreArithmeticEqPred1970 : Prop := CoreArithmeticStruct36 → IsAbsSchemeIffPred → SchemesCurvesNs258
def IsCoreArithmeticEqPred2240 : Prop := CoreArithmeticStruct36 → IsAbsSchemeIffPred → SchemesCurvesNs258 → IsSchemeIffPred2
def IsCoreArithmeticEqPred2448 : Prop := CoreArithmeticStruct36 → IsAbsSchemeIffPred → SchemesCurvesNs258 → IsSchemeIffPred4 → IsSchemeEventuallyPred
def IsCoreArithmeticEqPred2064 : Prop := CoreArithmeticStruct36 → IsAbsSchemeIffPred → SchemesCurvesNs258 → IsSchemeIffPred4 → ArtinGaloisNs1770
def IsCoreArithmeticEqPred2520 : Prop := CoreArithmeticStruct36 → IsAbsSchemeIffPred → IsWittSubspaceExistsPred50 → IsWittSubspaceIffPred8 → IsSchemeEventuallyPred → ArtinGaloisNs1770 → IsSchemeExistsPred18
def IsArtinGaloisEqPred1996 : Prop := CoreArithmeticStruct36 → IsAbsSchemeIffPred → WittSubspaceNs80
def IsCoreArithmeticEqPred452 : Prop := CoreArithmeticStruct36 → IsAbsSchemeIffPred → SchemesCurvesNs258 → IsSchemeIffPred4 → IsSumExistsPred102 → IsSchemeExistsPred18 → WittSubspaceNs80 → IsSchemesCurvesExistsPred152
def IsWittSubspaceEqPred878 : Prop := CoreArithmeticStruct36 → IsAbsSchemeIffPred → SchemesCurvesNs258 → CoreArithmeticNs102
def IsCoreArithmeticEqPred228 : Prop := CoreArithmeticStruct36 → IsAbsSchemeIffPred → SchemesCurvesNs258 → SchemesCurvesStruct72
def IsCoreArithmeticEqPred2792 : Prop := CoreArithmeticStruct36 → SchemesCurvesStruct110
def IsCoreArithmeticEqPred2152 : Prop := CoreArithmeticStruct36 → SchemesCurvesStruct56
def IsCoreArithmeticEqPred2810 : Prop := CoreArithmeticStruct36 → IsIdealPrimeIffPred → IsSchemeEqPred10
def IsCoreArithmeticEqPred2926 : Prop := CoreArithmeticStruct36 → MvpolyPolyFinrankStruct2
def IsSchemesCurvesEqPred110 : Prop := CoreArithmeticStruct36 → SchemesCurvesStruct72 → CoreArithmeticNs3364
def IsCoreArithmeticEqPred1452 : Prop := CoreArithmeticStruct36 → FinPlaceNormAbsStruct → IsMeasurableEventuallyPred → IsAbsIffPred38 → CoreArithmeticNs152 → SchemesCurvesStruct56 → CoreArithmeticNs3364 → WittSubspaceNs518
def IsCoreArithmeticEqPred556 : Prop := CoreArithmeticStruct36 → SchemesCurvesStruct250
def IsCoreArithmeticEqPred140 : Prop := CoreArithmeticStruct36 → PolynomialRingsNs1664 → IsAbsSchemeIffPred → SchemesCurvesStruct46
def IsCoreArithmeticEqPred2236 : Prop := CoreArithmeticStruct36 → IsAbsSchemeIffPred → CoreArithmeticNs910
def IsCoreArithmeticEqPred1718 : Prop := CoreArithmeticStruct36 → IsAbsSchemeIffPred → CoreArithmeticNs910 → IsPolynomialRingsNeZeroPred34
def IsCoreArithmeticEqPred172 : Prop := CoreArithmeticStruct36 → SchemesCurvesNs642 → IsPolynomialRingsNeZeroPred34 → MatrixLinearNs52
def IsCoreArithmeticEqPred2646 : Prop := CoreArithmeticStruct36 → IsAbsSchemeIffPred → SchemesCurvesNs258 → IsSchemeIffPred4 → CoreArithmeticNs102 → SchemesCurvesStruct72 → IsSchemesCurvesExistsPred8
def IsCoreArithmeticEqPred1392 : Prop := CoreArithmeticStruct36 → ConvexMeasureNs60 → Tangent2 → IsAbsSchemeIffPred → SchemesCurvesNs258 → CoreArithmeticNs102 → SchemesCurvesStruct110 → IsPolynomialRingsNeZeroPred34 →
  IsSchemesCurvesExistsPred8 → IsSchemesCurvesEqPred32
def IsCoreArithmeticEqPred2648 : Prop := CoreArithmeticStruct36 → MatrixLinearNs724 → IsAbsSchemeIffPred → SchemesCurvesNs258 → CoreArithmeticNs102 → CoreArithmeticNs910 → IsPolynomialRingsNeZeroPred34 → IsSchemesCurvesExistsPred8 →
  IsSchemesCurvesEqPred32 → SchemesCurvesNs62
def IsSchemesCurvesEqPred10 : Prop := CoreArithmeticStruct36 → IsAbsSchemeIffPred → SchemesCurvesNs258 → CoreArithmeticNs102 → SchemesCurvesStruct72 → CoreArithmeticNs910 → IsSchemesCurvesExistsPred8 → IsSchemesCurvesEqPred32
  → IsWittPropPred
def IsCoreArithmeticEqPred1116 : Prop := CoreArithmeticStruct36 → IsAbsSchemeIffPred → SchemesCurvesNs258 → CoreArithmeticNs102 → SchemesCurvesStruct72 → SchemesCurvesStruct56 → CoreArithmeticNs910 →
  SchemesCurvesNs62 → IsWittPropPred → IsSchemesCurvesExistsPred56
def IsCoreArithmeticEqPred752 : Prop := CoreArithmeticStruct36 → IsIdealPrimeExistsPred → IsPolynomialRingsNeZeroPred34 → IsSchemesCurvesMemPred6
def IsCoreArithmeticEqPred1678 : Prop := CoreArithmeticStruct36 → IsSchemeEqPred10 → IsPolynomialRingsNeZeroPred34 → IsSchemesCurvesMemPred6 → IsSchemesCurvesExistsPred60
def IsCoreArithmeticEqPred98 : Prop := CoreArithmeticStruct36 → IsSchemeIffPred4 → CoreArithmeticNs102 → SchemesCurvesStruct110 → IsSchemesCurvesExistsPred8 → IsSchemesCurvesEqPred30
def IsCoreArithmeticEqPred386 : Prop := CoreArithmeticStruct36 → IsSchemeIffPred4 → IsSchemesCurvesExistsPred60 → IsSchemesCurvesEqPred30 → IsSchemesCurvesMemPred26
def IsCoreArithmeticEqPred1444 : Prop := CoreArithmeticStruct36 → IsAbsSchemeIffPred → ArtinGaloisNs2364
def IsCoreArithmeticEqPred312 : Prop := CoreArithmeticStruct36 → IsAbsSchemeIffPred → IsSchemesCurvesExistsPred138
def IsCoreArithmeticEqPred1090 : Prop := CoreArithmeticStruct36 → IsAbsSchemeIffPred → SchemesCurvesNs258 → IsSchemesCurvesExistsPred148
def IsCoreArithmeticEqPred342 : Prop := CoreArithmeticStruct36 → IsWittSubspaceExistsPred296 → MvpolyPolyLogHeightStruct22 → IsSumExistsPred102 → SchemesCurvesNs258 → IsSchemeIffPred4 → CoreArithmeticNs910 →
  IsSchemesCurvesExistsPred8 → IsSchemesCurvesEqPred32 → IsSchemesCurvesMemPred26 → SchemesCurvesNs890
def IsCoreArithmeticEqPred1310 : Prop := CoreArithmeticStruct36 → IsAbsSchemeIffPred → SchemesCurvesNs258 → IsSchemesCurvesExistsPred152 → CoreArithmeticNs102 → SchemesCurvesStruct72 → CoreArithmeticNs910 → MatrixLinearNs52 →
  IsSchemesCurvesExistsPred56 → ArtinGaloisNs2364 → IsSchemesCurvesExistsPred138 → IsSchemesCurvesExistsPred148 → SchemesCurvesNs890 → IsMvpolyPolyFinrankExistsPred112
def IsCoreArithmeticEqPred938 : Prop := CoreArithmeticStruct36 → SchemesCurvesStruct250 → SchemesCurvesStruct46 → CoreArithmeticNs910 → ArtinGaloisNs2364 → MvpolyPolyStruct286
def IsCoreArithmeticEqPred1280 : Prop := CoreArithmeticStruct36 → MvpolyPolyFinrankStruct2 → WittSubspaceNs518 → IsMvpolyPolyFinrankExistsPred112 → IsSchemesCurvesExistsPred134

structure WittSubspaceNs1034 : Prop where
  val_fld_2458 : IsCoreArithmeticEqPred1480
  val_fld_6690 : IsCoreArithmeticEqPred2422
  val_fld_274 : IsCoreArithmeticEqPred2158
  val_fld_4414 : IsCoreArithmeticEqPred116
  val_fld_6284 : IsCoreArithmeticEqPred1360
  val_fld_1628 : IsArtinGaloisEqPred1724
  val_fld_5678 : IsCoreArithmeticEqPred2324
  val_fld_4106 : IsCoreArithmeticEqPred2788
  val_fld_2166 : IsCoreArithmeticEqPred720
  val_fld_1268 : IsCoreArithmeticEqPred960
  val_fld_5304 : IsCoreArithmeticEqPred1332
  val_fld_6296 : IsCoreArithmeticEqPred2370
  val_fld_5178 : IsCoreArithmeticEqPred1374
  val_fld_3384 : IsCoreArithmeticEqPred210
  val_fld_6204 : IsCoreArithmeticEqPred286
  val_fld_1498 : IsCoreArithmeticEqPred1768
  val_fld_2212 : IsCoreArithmeticEqPred1940
  val_fld_3180 : IsCoreArithmeticEqPred2188
  val_fld_5922 : IsCoreArithmeticEqPred1228
  val_fld_86 : IsCoreArithmeticEqPred282
  val_fld_5998 : IsCoreArithmeticEqPred702
  val_fld_1972 : IsCoreArithmeticEqPred2622
  val_fld_1378 : IsCoreArithmeticEqPred2476
  val_fld_1502 : IsCoreArithmeticEqPred2160
  val_fld_156 : IsCoreArithmeticEqPred308
  val_fld_5234 : IsCoreArithmeticEqPred1498
  val_fld_5588 : IsCoreArithmeticEqPred48
  clearS : PolynomialRingsNs836
  val_fld_2060 : IsCoreArithmeticEqPred1640
  val_fld_5794 : AbelianHeightsNs174
  val_fld_3082 : IsCoreArithmeticEqPred1512
  val_fld_4110 : IsCoreArithmeticEqPred1162
  val_fld_5586 : IsCoreArithmeticEqPred2112
  val_fld_1832 : IsCoreArithmeticEqPred2758
  val_fld_2970 : IsCoreArithmeticEqPred1784
  val_fld_4030 : IsCoreArithmeticEqPred1320
  val_fld_2974 : IsCoreArithmeticEqPred918
  val_fld_144 : IsCoreArithmeticEqPred944
  val_fld_4364 : IsCoreArithmeticEqPred2288
  val_fld_298 : IsCoreArithmeticEqPred2554
  val_fld_5934 : MatrixLinearNs168
  val_fld_5084 : IsCoreArithmeticEqPred1970
  val_fld_124 : IsCoreArithmeticEqPred2240
  val_fld_5800 : IsCoreArithmeticEqPred2448
  val_fld_4680 : IsCoreArithmeticEqPred2064
  val_fld_2464 : IsCoreArithmeticEqPred2520
  val_fld_998 : IsArtinGaloisEqPred1996
  val_fld_5540 : IsCoreArithmeticEqPred452
  val_fld_4058 : IsWittSubspaceEqPred878
  val_fld_4466 : IsCoreArithmeticEqPred228
  val_fld_1242 : IsCoreArithmeticEqPred2792
  val_fld_3074 : IsCoreArithmeticEqPred2152
  val_fld_3426 : IsCoreArithmeticEqPred2810
  val_fld_4392 : IsCoreArithmeticEqPred2926
  val_fld_4206 : IsSchemesCurvesEqPred110
  val_fld_4740 : IsCoreArithmeticEqPred1452
  val_fld_3608 : IsCoreArithmeticEqPred556
  val_fld_6670 : IsCoreArithmeticEqPred140
  val_fld_4904 : IsCoreArithmeticEqPred2236
  val_fld_2818 : IsCoreArithmeticEqPred1718
  val_fld_3208 : IsCoreArithmeticEqPred172
  val_fld_3078 : IsCoreArithmeticEqPred2646
  val_fld_3664 : IsCoreArithmeticEqPred1392
  val_fld_6480 : IsCoreArithmeticEqPred2648
  val_fld_616 : IsSchemesCurvesEqPred10
  val_fld_4036 : IsCoreArithmeticEqPred1116
  val_fld_6488 : IsCoreArithmeticEqPred752
  val_fld_34 : IsCoreArithmeticEqPred1678
  val_fld_1408 : IsCoreArithmeticEqPred98
  val_fld_268 : IsCoreArithmeticEqPred386
  val_fld_184 : IsCoreArithmeticEqPred1444
  val_fld_662 : IsCoreArithmeticEqPred312
  val_fld_4810 : IsCoreArithmeticEqPred1090
  val_fld_4692 : IsCoreArithmeticEqPred342
  val_fld_4054 : IsCoreArithmeticEqPred1310
  val_fld_1610 : IsCoreArithmeticEqPred938
  val_fld_180 : IsCoreArithmeticEqPred1280

structure CoreArithmeticNs3310 : Prop where
  val_fld_6676 : IsSchemesCurvesExistsPred134
  val_fld_1976 : IsSchemeIffPred2
  val_fld_5958 : MvpolyPolyStruct12
  core_arithmetic_eq_lem_22526 : NodeIdentities
  val_fld_948 : MvpolyPolyStruct286

theorem WittSubspaceNs1034.top (s : WittSubspaceNs1034) (b : CoreArithmeticStruct36) : CoreArithmeticNs3310 :=
  have h_eq_hyp_4500 := s.val_fld_2458 b
  have h_eq_hyp_4372 := s.val_fld_6690 b
  have h_eq_hyp_3956 := s.val_fld_274 b
  have h_eq_hyp_8516 := s.val_fld_4414 b
  have h_eq_hyp_6156 := s.val_fld_6284 b h_eq_hyp_4500 h_eq_hyp_4372 h_eq_hyp_3956 h_eq_hyp_8516
  have h_eq_hyp_7976 := s.val_fld_1628 b
  have rank' := s.val_fld_5678 b
  have prop_fld_1704 := s.val_fld_4106 b
  have h_eq_hyp_6818 := s.val_fld_2166 b
  have h_eq_hyp_754 := s.val_fld_1268 b h_eq_hyp_4500
  have h_eq_hyp_8852 := s.val_fld_5304 b
  have h_eq_hyp_4728 := s.val_fld_6296 b h_eq_hyp_4500
  have h_eq_hyp_964 := s.val_fld_5178 b
  have h_eq_hyp_8064 := s.val_fld_3384 b h_eq_hyp_7976 h_eq_hyp_964
  have h_eq_hyp_4198 := s.val_fld_6204 b
  have h_eq_hyp_5100 := s.val_fld_1498 b
  have h_eq_hyp_8294 := s.val_fld_2212 b
  have h_eq_hyp_8576 := s.val_fld_3180 b
  have h_eq_hyp_3490 := s.val_fld_5922 b
  have h_eq_hyp_3856 := s.val_fld_86 b
  have h_eq_hyp_3960 := s.val_fld_5998 b h_eq_hyp_8576 h_eq_hyp_3490 h_eq_hyp_3856
  have h_eq_hyp_8002 := s.val_fld_1972 b
  have relation' := s.val_fld_1378 b
  have h_eq_hyp_8584 := s.val_fld_1502 b h_eq_hyp_8294 h_eq_hyp_3490 h_eq_hyp_3960 h_eq_hyp_8002 relation'
  have h_eq_hyp_1514 := s.val_fld_156 b
  have embed' := s.val_fld_5234 b
  have h_eq_hyp_5666 := s.val_fld_5588 b h_eq_hyp_8002 h_eq_hyp_1514 embed'
  have h_step_hyp_8824 := s.clearS b
  have h_eq_hyp_4714 := s.val_fld_2060 b
  have h_eq_hyp_1404 := s.val_fld_5794 b h_eq_hyp_4714
  have h_eq_hyp_212 := s.val_fld_3082 b h_eq_hyp_5100 h_eq_hyp_8294 h_eq_hyp_8584 h_eq_hyp_5666 h_step_hyp_8824 h_eq_hyp_1404
  have h_eq_hyp_5028 := s.val_fld_4110 b
  have h_eq_hyp_4426 := s.val_fld_5586 b
  have h_eq_hyp_2382 := s.val_fld_1832 b
  have h_eq_hyp_9180 := s.val_fld_2970 b
  have h_eq_hyp_9222 := s.val_fld_4030 b
  have h_eq_hyp_2258 := s.val_fld_2974 b h_eq_hyp_9180 h_eq_hyp_9222
  have h_eq_hyp_6072 := s.val_fld_144 b
  have compare' := s.val_fld_4364 b
  have h_eq_hyp_576 := s.val_fld_298 b
  have h_eq_hyp_2930 := s.val_fld_5934 b
  have h_eq_hyp_856 := s.val_fld_5084 b h_eq_hyp_576
  have h_eq_hyp_4392 := s.val_fld_124 b h_eq_hyp_576 h_eq_hyp_856
  have h_eq_hyp_1040 := s.val_fld_5800 b h_eq_hyp_576 h_eq_hyp_856 h_eq_hyp_2930
  have h_eq_hyp_4842 := s.val_fld_4680 b h_eq_hyp_576 h_eq_hyp_856 h_eq_hyp_2930
  have h_eq_hyp_8182 := s.val_fld_2464 b h_eq_hyp_576 h_eq_hyp_5100 h_eq_hyp_4426 h_eq_hyp_1040 h_eq_hyp_4842
  have product' := s.val_fld_998 b h_eq_hyp_576
  have h_eq_hyp_3106 := s.val_fld_5540 b h_eq_hyp_576 h_eq_hyp_856 h_eq_hyp_2930 h_eq_hyp_2382 h_eq_hyp_8182 product'
  have restrict' := s.val_fld_4058 b h_eq_hyp_576 h_eq_hyp_856
  have h_eq_hyp_1768 := s.val_fld_4466 b h_eq_hyp_576 h_eq_hyp_856
  have h_eq_hyp_870 := s.val_fld_1242 b
  have h_eq_hyp_9136 := s.val_fld_3074 b
  have h_eq_hyp_1902 := s.val_fld_3426 b h_eq_hyp_4198
  have h_eq_hyp_930 := s.val_fld_4392 b
  have exp_le_lem_188 := s.val_fld_4206 b h_eq_hyp_1768
  have h_eq_hyp_9458 := s.val_fld_4740 b h_eq_hyp_5028 h_eq_hyp_2258 h_eq_hyp_6072 compare' h_eq_hyp_9136 exp_le_lem_188
  have h_eq_hyp_9106 := s.val_fld_3608 b
  have h_eq_hyp_3640 := s.val_fld_6670 b h_eq_hyp_754 h_eq_hyp_576
  have h_eq_hyp_4334 := s.val_fld_4904 b h_eq_hyp_576
  have h_eq_hyp_3530 := s.val_fld_2818 b h_eq_hyp_576 h_eq_hyp_4334
  have atlas' := s.val_fld_3208 b h_eq_hyp_8852 h_eq_hyp_3530
  have h_eq_hyp_1030 := s.val_fld_3078 b h_eq_hyp_576 h_eq_hyp_856 h_eq_hyp_2930 restrict' h_eq_hyp_1768
  have h_eq_hyp_4490 := s.val_fld_3664 b rank' prop_fld_1704 h_eq_hyp_576 h_eq_hyp_856 restrict' h_eq_hyp_870 h_eq_hyp_3530
    h_eq_hyp_1030
  have h_eq_hyp_6214 := s.val_fld_6480 b h_eq_hyp_7976 h_eq_hyp_576 h_eq_hyp_856 restrict' h_eq_hyp_4334 h_eq_hyp_3530 h_eq_hyp_1030
    h_eq_hyp_4490
  have h_eq_hyp_228 := s.val_fld_616 b h_eq_hyp_576 h_eq_hyp_856 restrict' h_eq_hyp_1768 h_eq_hyp_4334 h_eq_hyp_1030 h_eq_hyp_4490
  have h_eq_hyp_790 := s.val_fld_4036 b h_eq_hyp_576 h_eq_hyp_856 restrict' h_eq_hyp_1768 h_eq_hyp_9136 h_eq_hyp_4334
    h_eq_hyp_6214 h_eq_hyp_228
  have h_eq_hyp_3348 := s.val_fld_6488 b h_eq_hyp_6818 h_eq_hyp_3530
  have h_eq_hyp_1318 := s.val_fld_34 b h_eq_hyp_1902 h_eq_hyp_3530 h_eq_hyp_3348
  have h_eq_hyp_7278 := s.val_fld_1408 b h_eq_hyp_2930 restrict' h_eq_hyp_870 h_eq_hyp_1030
  have h_eq_hyp_5060 := s.val_fld_268 b h_eq_hyp_2930 h_eq_hyp_1318 h_eq_hyp_7278
  have h_eq_hyp_6168 := s.val_fld_184 b h_eq_hyp_576
  have h_eq_hyp_7602 := s.val_fld_662 b h_eq_hyp_576
  have h_eq_hyp_2438 := s.val_fld_4810 b h_eq_hyp_576 h_eq_hyp_856
  have h_eq_hyp_3902 := s.val_fld_4692 b h_eq_hyp_8064 h_eq_hyp_212 h_eq_hyp_2382 h_eq_hyp_856 h_eq_hyp_2930 h_eq_hyp_4334 h_eq_hyp_1030
    h_eq_hyp_4490 h_eq_hyp_5060
  have h_eq_hyp_3494 := s.val_fld_4054 b h_eq_hyp_576 h_eq_hyp_856 h_eq_hyp_3106 restrict' h_eq_hyp_1768 h_eq_hyp_4334 atlas'
    h_eq_hyp_790 h_eq_hyp_6168 h_eq_hyp_7602 h_eq_hyp_2438 h_eq_hyp_3902
  have h_eq_hyp_3204 := s.val_fld_1610 b h_eq_hyp_9106 h_eq_hyp_3640 h_eq_hyp_4334 h_eq_hyp_6168
  have h_eq_hyp_7848 := s.val_fld_180 b h_eq_hyp_930 h_eq_hyp_9458 h_eq_hyp_3494
  ⟨h_eq_hyp_7848, h_eq_hyp_4392, h_eq_hyp_6156, h_eq_hyp_4728, h_eq_hyp_3204⟩

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
