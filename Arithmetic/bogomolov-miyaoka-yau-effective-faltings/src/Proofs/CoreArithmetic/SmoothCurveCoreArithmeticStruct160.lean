import Proofs.SchemesCurves.SmoothCurveIdealIffPred6

namespace Arithmetic2.SmoothCurve
open MilnorWood

structure CoreArithmeticStruct160 : Prop extends IsMvpolyPolyDegLtPred4 where
  cells : Genus.PolynomialRingsNs50.ConvexMeasureNs20
  prime_abs_eq_lem : Field.WittSubspaceNs188
  val_fld_2594 : Field.IsArtinGaloisExistsPred142
  card_le_of_prime_lem_16 : Field.IsArtinGaloisExistsPred10
  val_fld_3368 : Field.PolynomialRingsNs18
  expansion : Field.MatrixLinearNs46
  val_fld_4484 : Field.ArtinGaloisNs386.IsMatrixMatrixEqPred

structure CoreArithmeticStruct334 : Prop extends CoreArithmeticStruct160 where
  val_fld_3932 : SchemesCurvesNs322
  val_fld_2674 : ValAbsStruct8
  mvpoly_poly_eq_zero_lem_208 : CoreArithmeticNs2976
  val_fld_1666 : IsFinrankSubmoduleValIffPred
  val_fld_6026 : WittSubspaceNs360
  independent' : PolynomialRingsNs88
  val_fld_414 : IsMatrixMatrixEqPred
  val_fld_1518 : CoreArithmeticNs2216
  generator' : AbelianHeightsNs20
  val_fld_626 : IsFinrankDerivNatDegIffPred
  val_fld_1178 : WittSubspaceNs276
  val_fld_2050 : FinrankStruct116
  val_fld_6500 : IsArtinGaloisEqPred2192
  val_fld_5638 : CoreArithmeticNs184
  val_fld_4960 : IsFinrankEqPred18
  val_fld_4650 : IsArtinGaloisEqPred760
  val_fld_6092 : CoreArithmeticNs1800
  val_fld_1790 : IsInfPlaceFinPlaceMatrixExistsPred2
  val_fld_2538 : CombinatoricsGraphNs20
  val_fld_3464 : IsFinrankSumExistsPred12
  val_fld_6120 : IsFinrankLePred26
  val_fld_996 : ArtinGaloisStruct568
  val_fld_5102 : DegreeLe
  val_fld_3788 : IsMatrixLinearExistsPred6
  val_fld_3982 : SurjValStruct2
  val_fld_4982 : ArtinGaloisNs634
  val_fld_6474 : SchemesCurvesStruct192
  val_fld_210 : IdealStruct20
  val_fld_6616 : PolynomialRingsNs1204
  val_fld_1824 : IdealStruct
  bounded' : Bounded2
  val_fld_2916 : WittSubspaceNs1140
  val_fld_3248 : Generate
  val_fld_4250 : IsSchemesCurvesIffPred22
  val_fld_5308 : MatrixLinearNs2916
  val_fld_5492 : ArtinGaloisNs1996
  val_fld_2628 : IsIdealAbsExistsPred8
  val_fld_2720 : IsSchemesCurvesExistsPred150
  val_fld_3988 : IsSchemesCurvesEqPred78
  val_fld_2164 : MatrixLinearNs122
  match' : ComplexAnalyticAnalysisNs
  val_fld_1966 : CoreArithmeticNs1798
  val_fld_392 : IsSchemesCurvesExistsPred68
  val_fld_3946 : ConvexMeasureNs62
  val_fld_2884 : CombinatoricsGraphNs40
  dimension' : PolynomialRingsNs18
  val_fld_2706 : IsSchemesCurvesEqPred14
  val_fld_2950 : IsFinrankSumMemPred
  val_fld_1742 : IsSchemesCurvesEqPred112
  val_fld_4842 : ArtinGaloisCoreNs2
  val_fld_5376 : SchemesCurvesStruct108
  val_fld_3288 : ArtinGaloisNs3046
  val_fld_800 : IsIrredIffPred
  val_fld_576 : IsSchemesCurvesEqPred28
  derive' : IsDerivSumExistsPred4
  val_fld_4618 : IsSchemesCurvesMemPred12
  val_fld_1608 : IsSchemesCurvesLePred42
  val_fld_5950 : WittSubspacePointsNs4
  val_fld_5500 : PrimeSpectrumFinPlaceValStruct
  val_fld_908 : IsPrimeExistsPred196
  val_fld_5068 : ArtinGaloisRedNs
  mvpoly_poly_eq_zero_lem_70 : CoreArithmeticNs2600
  sections' : IsWeightedHomogPrimeTotDegExistsPred
  val_fld_42 : SchemesCurvesNs632
  val_fld_2750 : PolynomialRingsStruct268
  val_fld_3126 : SchemesCurvesNs184
  val_fld_3560 : IsSchemesCurvesEqPred152
  val_fld_5968 : ArtinGaloisNs418
  val_fld_628 : SchemesCurvesStruct50
  core_arithmetic_eq_lem_24812 : WittSubspaceNs60
  val_fld_4244 : SubmoduleStruct60
  witt_subspace_eq_lem_804 : CoreArithmeticNs144
  val_fld_1814 : Birational
  val_fld_5770 : MvpolyPolyIdealStruct
  val_fld_762 : ArtinGaloisNs760
  val_fld_1158 : SchemesCurvesStruct70
  val_fld_2732 : SchemesCurvesNs276
  val_fld_6742 : SchemesCurvesNs268
  val_fld_4230 : SchemesCurvesNs926
  val_fld_3902 : SchemesCurvesNs670
  val_fld_2612 : WittSubspaceAtPrimeNs
  words' : CMFieldProperties
  val_fld_3682 : CoreArithmeticNs1532
  val_fld_1574 : MatrixLinearNs2770
  val_fld_924 : FinrankStruct50
  val_fld_2180 : FinPlaceStruct8
  val_fld_3312 : WittSubspaceNs524

theorem WittSubspaceNs1034.before (s : WittSubspaceNs1034) (f : CoreArithmeticStruct160) : CoreArithmeticStruct334 :=
  have e := f.toIsMvpolyPolyDegLtPred4
  have val_fld_3932 := s.val_fld_6336 e
  have val_fld_2674 := s.val_fld_2874
  have mvpoly_poly_eq_zero_lem_208 := s.val_fld_4416 val_fld_2674
  have val_fld_1666 := s.val_fld_2156 e val_fld_3932 val_fld_2674
  have val_fld_6026 := s.val_fld_326 val_fld_1666 val_fld_2674
  have independent' := s.val_fld_2742 val_fld_2674 mvpoly_poly_eq_zero_lem_208 val_fld_6026
  have val_fld_414 := s.val_fld_2480 e val_fld_3932 val_fld_1666 val_fld_6026
  have val_fld_1518 := s.val_fld_2258 e val_fld_3932 val_fld_1666
  have generator' := s.val_fld_3184 e val_fld_3932 val_fld_1666 val_fld_2674 mvpoly_poly_eq_zero_lem_208 val_fld_6026
  have val_fld_626 := s.val_fld_548 val_fld_3932 val_fld_6026
  have val_fld_1178 := s.val_fld_694 e val_fld_3932 val_fld_1666 val_fld_2674 generator' val_fld_626
  have val_fld_2050 := s.val_fld_4374 val_fld_3932 val_fld_1666 independent' val_fld_414 val_fld_1518 val_fld_1178
  have val_fld_6500 := s.val_fld_3724 val_fld_3932 val_fld_2674 val_fld_6026
  have val_fld_5638 := s.val_fld_3250 val_fld_3932
  have val_fld_4960 := s.val_fld_4640 val_fld_3932 val_fld_5638
  have val_fld_4650 := s.val_fld_1944 e val_fld_1666 val_fld_2050 val_fld_6500 val_fld_4960
  have val_fld_6092 := s.val_fld_492
  have val_fld_1790 := s.val_fld_1024 val_fld_1666 val_fld_2674 mvpoly_poly_eq_zero_lem_208 val_fld_6026 val_fld_414
  have val_fld_2538 := s.val_fld_4442 val_fld_6026
  have val_fld_3464 := s.val_fld_1676 e val_fld_3932 val_fld_1666 val_fld_6026 val_fld_1790 val_fld_2538
  have val_fld_6120 := s.val_fld_2888 e val_fld_3932 val_fld_1666
  have val_fld_996 := s.val_fld_4790
  have val_fld_5102 := s.val_fld_1138
  have val_fld_3788 := s.val_fld_2952
  have val_fld_3982 := s.val_fld_1180
  have val_fld_4982 := s.val_fld_6648 e val_fld_2050 val_fld_4960 val_fld_4650 val_fld_5102 val_fld_3982
  have val_fld_6474 := s.val_fld_6452
  have val_fld_210 := s.val_fld_208
  have val_fld_6616 := s.val_fld_4184
  have val_fld_1824 := s.val_fld_6590
  have bounded' := s.val_fld_3418
  have val_fld_2916 := s.val_fld_1854 val_fld_1824 bounded'
  have val_fld_3248 := s.val_fld_3642
  have val_fld_4250 := s.val_fld_5238 val_fld_6474 val_fld_210
  have val_fld_5308 := s.val_fld_2954 val_fld_6474 val_fld_210 val_fld_3982
  have val_fld_5492 := s.val_fld_2042 val_fld_6474 val_fld_210 val_fld_3982
  have val_fld_2628 := s.val_fld_4670 val_fld_5492 val_fld_210 val_fld_3982
  have val_fld_2720 := s.val_fld_1296 val_fld_2674 val_fld_6474 val_fld_3982 val_fld_4250 val_fld_5492 val_fld_2628
  have val_fld_3988 := s.val_fld_5002 val_fld_5492
  have val_fld_2164 := s.val_fld_4838 val_fld_1666 val_fld_6026 val_fld_3982 val_fld_5492
  have match' := s.val_fld_4924 val_fld_1666 val_fld_6026 val_fld_2674 mvpoly_poly_eq_zero_lem_208 val_fld_4250
  have val_fld_1966 := s.val_fld_1436 val_fld_1666 val_fld_2674 val_fld_3982 val_fld_3988 val_fld_2164 match'
  have val_fld_392 := s.val_fld_1496 val_fld_3932 val_fld_1666 val_fld_2916 val_fld_3248 match' val_fld_1966
  have val_fld_3946 := s.val_fld_3766 val_fld_3932 val_fld_1666 val_fld_6026 val_fld_5492 val_fld_3982 val_fld_392
  have val_fld_2884 := s.val_fld_4696 val_fld_5638 val_fld_6474 val_fld_1824 bounded' val_fld_5492
  have dimension' := s.val_fld_3444 val_fld_5492 val_fld_3982 val_fld_2884
  have val_fld_2706 := s.val_fld_3366 val_fld_6026 val_fld_5492 val_fld_3982 val_fld_2720 val_fld_2164 val_fld_3946
  have val_fld_2950 := s.val_fld_2802 e val_fld_3932 val_fld_2538 val_fld_6120 val_fld_5492 val_fld_2164 val_fld_3946 dimension'
  have val_fld_1742 := s.val_fld_1044 val_fld_3932 val_fld_3988 val_fld_3946 val_fld_2706 val_fld_2950
  have val_fld_4842 := s.val_fld_4192
  have val_fld_5376 := s.val_fld_4602
  have val_fld_3288 := s.val_fld_946 val_fld_5638 val_fld_4960 val_fld_4842 val_fld_5376
  have val_fld_800 := s.val_fld_906 val_fld_3982 val_fld_4842 val_fld_3288 val_fld_1742
  have val_fld_576 := s.val_fld_262 val_fld_3982 val_fld_5492 val_fld_800
  have derive' := s.val_fld_1234 val_fld_2674 val_fld_6616 val_fld_3982 val_fld_4250 val_fld_5492
  have val_fld_4618 := s.val_fld_5246 val_fld_2720 derive'
  have val_fld_1608 := s.val_fld_3756 val_fld_3932 val_fld_2050 val_fld_4250 dimension' derive' val_fld_4618
  have val_fld_5950 := s.val_fld_4494 val_fld_3932 val_fld_2050 val_fld_3464 val_fld_6120 val_fld_5102 dimension' val_fld_2706
    val_fld_2950 val_fld_576 val_fld_1608
  have val_fld_5500 := s.val_fld_5372
  have val_fld_908 := s.val_fld_4544 val_fld_2050 val_fld_5308 val_fld_5492 val_fld_5950 val_fld_5500
  have val_fld_5068 := s.val_fld_4488 e val_fld_1666 val_fld_2050 val_fld_6500
  have mvpoly_poly_eq_zero_lem_70 := s.val_fld_2730
  have sections' := s.val_fld_1720
  have val_fld_42 := s.val_fld_6040
  have val_fld_2750 := s.val_fld_6146 mvpoly_poly_eq_zero_lem_70 sections' val_fld_42
  have val_fld_3126 := s.val_fld_6088
  have val_fld_3560 := s.val_fld_6350 val_fld_3126
  have val_fld_5968 := s.val_fld_2482 val_fld_2674 val_fld_210 val_fld_6474 mvpoly_poly_eq_zero_lem_70 sections' val_fld_42
  have val_fld_628 := s.val_fld_902
  have core_arithmetic_eq_lem_24812 := s.val_fld_4288 val_fld_5968
  have val_fld_4244 := s.val_fld_868 val_fld_2674 val_fld_6026 sections' val_fld_5968
  have witt_subspace_eq_lem_804 := s.val_fld_2192 val_fld_5968
  have val_fld_1814 := s.val_fld_2948 witt_subspace_eq_lem_804
  have val_fld_5770 := s.val_fld_126
  have val_fld_762 := s.val_fld_440 val_fld_5770
  have val_fld_1158 := s.val_fld_5604
  have val_fld_2732 := s.val_fld_5312 val_fld_5770 val_fld_1158
  have val_fld_6742 := s.val_fld_2338 val_fld_5770
  have val_fld_4230 := s.val_fld_1324 val_fld_5638
  have val_fld_3902 := s.val_fld_6238 e val_fld_3932 val_fld_1666 val_fld_6500 val_fld_2732 val_fld_4230
  have val_fld_2612 := s.val_fld_3500 val_fld_1814
  have words' := s.val_fld_4712 val_fld_2050 val_fld_5968 val_fld_628 core_arithmetic_eq_lem_24812
  have val_fld_3682 := s.val_fld_6728 val_fld_6026 val_fld_996 sections' val_fld_5968 core_arithmetic_eq_lem_24812
  have val_fld_1574 := s.val_fld_1664 val_fld_762 val_fld_3902
  have val_fld_924 := s.val_fld_6572 val_fld_2050 val_fld_4244 val_fld_1814 val_fld_762 val_fld_3902 words'
  have val_fld_2180 := s.val_fld_4154 val_fld_908 val_fld_5068 val_fld_2750 val_fld_3126 val_fld_3560 val_fld_1814 val_fld_762
    val_fld_2732 val_fld_6742 val_fld_3902 words'
  have val_fld_3312 := s.val_fld_6512 val_fld_2050 val_fld_3788 words' val_fld_3682 val_fld_1574 val_fld_2180 val_fld_5500
  ⟨f, val_fld_3932, val_fld_2674, mvpoly_poly_eq_zero_lem_208, val_fld_1666, val_fld_6026, independent', val_fld_414, val_fld_1518, generator', val_fld_626,
    val_fld_1178, val_fld_2050, val_fld_6500, val_fld_5638, val_fld_4960, val_fld_4650, val_fld_6092, val_fld_1790, val_fld_2538,
    val_fld_3464, val_fld_6120, val_fld_996, val_fld_5102, val_fld_3788, val_fld_3982, val_fld_4982, val_fld_6474,
    val_fld_210, val_fld_6616, val_fld_1824, bounded', val_fld_2916, val_fld_3248, val_fld_4250, val_fld_5308, val_fld_5492,
    val_fld_2628, val_fld_2720, val_fld_3988, val_fld_2164, match', val_fld_1966, val_fld_392, val_fld_3946, val_fld_2884, dimension',
    val_fld_2706, val_fld_2950, val_fld_1742, val_fld_4842, val_fld_5376, val_fld_3288, val_fld_800,
    val_fld_576, derive', val_fld_4618, val_fld_1608, val_fld_5950, val_fld_5500, val_fld_908, val_fld_5068, mvpoly_poly_eq_zero_lem_70,
    sections', val_fld_42, val_fld_2750, val_fld_3126, val_fld_3560, val_fld_5968, val_fld_628, core_arithmetic_eq_lem_24812,
    val_fld_4244, witt_subspace_eq_lem_804, val_fld_1814, val_fld_5770, val_fld_762, val_fld_1158, val_fld_2732, val_fld_6742, val_fld_4230,
    val_fld_3902, val_fld_2612, words', val_fld_3682, val_fld_1574, val_fld_924, val_fld_2180, val_fld_3312⟩

def IsCoreArithmeticEqPred410 : Prop := CoreArithmeticStruct334 → IsFinrankIffPred10
def IsCoreArithmeticEqPred666 : Prop := CoreArithmeticStruct334 → IsFinrankIffPred10 → SchemesCurvesStruct136
def IsMatrixLinearEqPred668 : Prop := CoreArithmeticStruct334 → IsFinrankIffPred10 → CoreArithmeticNs3258
def IsCoreArithmeticEqPred356 : Prop := CoreArithmeticStruct334 → IsSchemesCurvesMemPred22
def IsCoreArithmeticEqPred1556 : Prop := CoreArithmeticStruct334 → IsSurjAbsMemPred
def IsCoreArithmeticEqPred2330 : Prop := CoreArithmeticStruct334 → IsFinrankIffPred10 → IsCoeffIffPred2
def IsCoreArithmeticEqPred2328 : Prop := CoreArithmeticStruct334 → IsSchemesCurvesExistsPred86
def IsCoreArithmeticEqPred1266 : Prop := CoreArithmeticStruct334 → IsIdealValExistsPred
def IsCoreArithmeticEqPred84 : Prop := CoreArithmeticStruct334 → IsSchemesCurvesExistsPred86 → IsIdealValExistsPred → IsIdealValIffPred4
def IsCoreArithmeticEqPred2246 : Prop := CoreArithmeticStruct334 → IsSchemesCurvesExistsPred86 → IsIdealValExistsPred → IsIdealValIffPred4 → IsValExistsPred92
def IsCoreArithmeticEqPred2170 : Prop := CoreArithmeticStruct334 → IsIrredExistsPred
def IsCoreArithmeticEqPred1264 : Prop := CoreArithmeticStruct334 → IsSchemesCurvesExistsPred86 → IsIdealValIffPred4 → IsValExistsPred92 → IsIrredExistsPred → IsSchemesCurvesEqPred338
def IsCoreArithmeticEqPred2996 : Prop := CoreArithmeticStruct334 → IsFinrankIffPred10 → CoreArithmeticNs3258 → IsSurjAbsMemPred → IsCoeffIffPred2 → IsSchemesCurvesEqPred338 → IsSchemesCurvesIffPred14
def IsCoreArithmeticEqPred1206 : Prop := CoreArithmeticStruct334 → CoreArithmeticNs3258 → IsSchemesCurvesMemPred22 → IsCoeffIffPred2 → IsIdealValIffPred2
def IsCoreArithmeticEqPred2020 : Prop := CoreArithmeticStruct334 → IsFinrankIffPred10 → IsSubmoduleCoeffIffPred
def IsCoreArithmeticEqPred22 : Prop := CoreArithmeticStruct334 → IsCoeffIffPred2 → IsSubmoduleCoeffIffPred → IsIdealValIffPred
def IsCoreArithmeticEqPred1432 : Prop := CoreArithmeticStruct334 → DiscrStruct
def IsCoreArithmeticEqPred2968 : Prop := CoreArithmeticStruct334 → SchemesCurvesStruct136 → CoreArithmeticNs3258 → IsCoeffIffPred2 → IsSchemesCurvesExistsPred52
def IsCoreArithmeticEqPred2490 : Prop := CoreArithmeticStruct334 → SchemesCurvesStruct136 → DiscrStruct → IsSchemesCurvesExistsPred52 → IsValIffPred8
def IsCoreArithmeticEqPred1216 : Prop := CoreArithmeticStruct334 → CoreArithmeticNs2162
def IsWittSubspaceEqPred110 : Prop := CoreArithmeticStruct334 → WittSubspaceVanishingNs2
def IsCoreArithmeticEqPred1844 : Prop := CoreArithmeticStruct334 → IsSchemesCurvesExistsPred114
def IsCoreArithmeticEqPred2168 : Prop := CoreArithmeticStruct334 → ClosedAbsSchemeStruct
def IsCoreArithmeticEqPred3028 : Prop := CoreArithmeticStruct334 → SchemesCurvesStruct230
def IsCoreArithmeticEqPred1634 : Prop := CoreArithmeticStruct334 → IdealPrimeValStruct2
def IsCoreArithmeticEqPred1132 : Prop := CoreArithmeticStruct334 → IdealClosedPrimeStruct
def IsCoreArithmeticEqPred352 : Prop := CoreArithmeticStruct334 → IsSchemesCurvesIffPred14 → WittSubspaceVanishingNs2 → IsSchemesCurvesExistsPred114 → ClosedAbsSchemeStruct → IsSchemesCurvesEqPred246
def IsCoreArithmeticEqPred1916 : Prop := CoreArithmeticStruct334 → IsFinrankIffPred10 → IsSchemesCurvesMemPred22 → IsCoeffIffPred2 → WittSubspaceVanishingNs2 → SchemesCurvesStruct230 → IdealPrimeValStruct2 →
  IdealClosedPrimeStruct → IsSchemesCurvesEqPred248
def IsCoreArithmeticEqPred724 : Prop := CoreArithmeticStruct334 → IsFinrankIffPred10 → WittSubspaceVanishingNs2 → FinrankStruct58
def IsCoreArithmeticEqPred846 : Prop := CoreArithmeticStruct334 → IsFinrankIffPred10 → WittSubspaceVanishingNs2 → IdealStruct56
def IsCoreArithmeticEqPred1606 : Prop := CoreArithmeticStruct334 → IsFinrankIffPred10 → WittSubspaceVanishingNs2 → CoreArithmeticNs64
def IsCoreArithmeticEqPred2916 : Prop := CoreArithmeticStruct334 → SchemesCurvesStruct136 → WittSubspaceVanishingNs2 → FinrankStruct58 → IdealStruct56 → SeparableNatDegStruct2
def IsCoreArithmeticEqPred328 : Prop := CoreArithmeticStruct334 → IsIdealValIffPred2 → IsIdealValIffPred → SchemesCurvesStruct136 → IsValIffPred8 → WittSubspaceVanishingNs2 → IsSchemesCurvesEqPred246 →
  IsSchemesCurvesEqPred248 → FinPlaceStruct
def IsCoreArithmeticEqPred2444 : Prop := CoreArithmeticStruct334 → CoreArithmeticNs3258 → IsSchemesCurvesEqPred248 → FinPlaceStruct → IsMvpolyPolyFinrankNeZeroPred8

structure CoreArithmeticNs2310 : Prop where
  val_fld_4928 : IsCoreArithmeticEqPred410
  val_fld_2296 : IsCoreArithmeticEqPred666
  val_fld_6714 : IsMatrixLinearEqPred668
  val_fld_4742 : IsCoreArithmeticEqPred356
  val_fld_2104 : IsCoreArithmeticEqPred1556
  val_fld_6498 : IsCoreArithmeticEqPred2330
  val_fld_2148 : IsCoreArithmeticEqPred2328
  val_fld_3100 : IsCoreArithmeticEqPred1266
  val_fld_220 : IsCoreArithmeticEqPred84
  val_fld_4208 : IsCoreArithmeticEqPred2246
  val_fld_2638 : IsCoreArithmeticEqPred2170
  val_fld_3644 : IsCoreArithmeticEqPred1264
  val_fld_6664 : IsCoreArithmeticEqPred2996
  val_fld_4824 : IsCoreArithmeticEqPred1206
  val_fld_6254 : IsCoreArithmeticEqPred2020
  val_fld_482 : IsCoreArithmeticEqPred22
  val_fld_3470 : IsCoreArithmeticEqPred1432
  val_fld_2992 : IsCoreArithmeticEqPred2968
  val_fld_5992 : IsCoreArithmeticEqPred2490
  val_fld_152 : IsCoreArithmeticEqPred1216
  val_fld_354 : IsWittSubspaceEqPred110
  val_fld_4372 : IsCoreArithmeticEqPred1844
  val_fld_5558 : IsCoreArithmeticEqPred2168
  val_fld_6652 : IsCoreArithmeticEqPred3028
  val_fld_3404 : IsCoreArithmeticEqPred1634
  val_fld_240 : IsCoreArithmeticEqPred1132
  val_fld_2796 : IsCoreArithmeticEqPred352
  val_fld_3318 : IsCoreArithmeticEqPred1916
  val_fld_142 : IsCoreArithmeticEqPred724
  val_fld_2432 : IsCoreArithmeticEqPred846
  val_fld_4220 : IsCoreArithmeticEqPred1606
  val_fld_5184 : IsCoreArithmeticEqPred2916
  val_fld_2830 : IsCoreArithmeticEqPred328
  val_fld_6176 : IsCoreArithmeticEqPred2444

structure CoreArithmeticStruct306 : Prop where
  core_arithmetic_eq_lem_8334 : FinrankStruct58
  core_arithmetic_eq_lem_3958 : IdealStruct56
  values : CoreArithmeticNs64
  core_arithmetic_eq_lem_11450 : SeparableNatDegStruct2
  core_arithmetic_eq_lem_1640 : FinPlaceStruct
  schemesCurvesDef_848 : IsMvpolyPolyFinrankNeZeroPred8
  IsCoreArithmeticEqPred2836 : CoreArithmeticNs2162

theorem CoreArithmeticNs2310.top (s : CoreArithmeticNs2310) (b : CoreArithmeticStruct334) : CoreArithmeticStruct306 :=
  have h_eq_hyp_6002 := s.val_fld_4928 b
  have h_eq_hyp_3372 := s.val_fld_2296 b h_eq_hyp_6002
  have h_eq_hyp_4634 := s.val_fld_6714 b h_eq_hyp_6002
  have h_eq_hyp_2140 := s.val_fld_4742 b
  have h_eq_hyp_8342 := s.val_fld_2104 b
  have h_eq_hyp_3452 := s.val_fld_6498 b h_eq_hyp_6002
  have h_eq_hyp_2274 := s.val_fld_2148 b
  have h_eq_hyp_6372 := s.val_fld_3100 b
  have h_eq_hyp_6906 := s.val_fld_220 b h_eq_hyp_2274 h_eq_hyp_6372
  have h_eq_hyp_8060 := s.val_fld_4208 b h_eq_hyp_2274 h_eq_hyp_6372 h_eq_hyp_6906
  have h_eq_hyp_6544 := s.val_fld_2638 b
  have h_eq_hyp_5038 := s.val_fld_3644 b h_eq_hyp_2274 h_eq_hyp_6906 h_eq_hyp_8060 h_eq_hyp_6544
  have h_eq_hyp_612 := s.val_fld_6664 b h_eq_hyp_6002 h_eq_hyp_4634 h_eq_hyp_8342 h_eq_hyp_3452 h_eq_hyp_5038
  have h_eq_hyp_3034 := s.val_fld_4824 b h_eq_hyp_4634 h_eq_hyp_2140 h_eq_hyp_3452
  have h_eq_hyp_9018 := s.val_fld_6254 b h_eq_hyp_6002
  have h_eq_hyp_130 := s.val_fld_482 b h_eq_hyp_3452 h_eq_hyp_9018
  have h_eq_hyp_4520 := s.val_fld_3470 b
  have h_eq_hyp_5454 := s.val_fld_2992 b h_eq_hyp_3372 h_eq_hyp_4634 h_eq_hyp_3452
  have h_eq_hyp_1528 := s.val_fld_5992 b h_eq_hyp_3372 h_eq_hyp_4520 h_eq_hyp_5454
  have h_eq_hyp_9608 := s.val_fld_152 b
  have h_eq_hyp_7988 := s.val_fld_354 b
  have h_eq_hyp_8006 := s.val_fld_4372 b
  have h_eq_hyp_2248 := s.val_fld_5558 b
  have h_eq_hyp_2920 := s.val_fld_6652 b
  have h_eq_hyp_5612 := s.val_fld_3404 b
  have h_eq_hyp_5084 := s.val_fld_240 b
  have h_eq_hyp_7696 := s.val_fld_2796 b h_eq_hyp_612 h_eq_hyp_7988 h_eq_hyp_8006 h_eq_hyp_2248
  have h_eq_hyp_9834 := s.val_fld_3318 b h_eq_hyp_6002 h_eq_hyp_2140 h_eq_hyp_3452 h_eq_hyp_7988 h_eq_hyp_2920 h_eq_hyp_5612 h_eq_hyp_5084
  have h_eq_hyp_3394 := s.val_fld_142 b h_eq_hyp_6002 h_eq_hyp_7988
  have h_eq_hyp_5422 := s.val_fld_2432 b h_eq_hyp_6002 h_eq_hyp_7988
  have values' := s.val_fld_4220 b h_eq_hyp_6002 h_eq_hyp_7988
  have h_eq_hyp_8808 := s.val_fld_5184 b h_eq_hyp_3372 h_eq_hyp_7988 h_eq_hyp_3394 h_eq_hyp_5422
  have h_eq_hyp_1608 := s.val_fld_2830 b h_eq_hyp_3034 h_eq_hyp_130 h_eq_hyp_3372 h_eq_hyp_1528 h_eq_hyp_7988 h_eq_hyp_7696
    h_eq_hyp_9834
  have h_eq_hyp_9020 := s.val_fld_6176 b h_eq_hyp_4634 h_eq_hyp_9834 h_eq_hyp_1608
  ⟨h_eq_hyp_3394, h_eq_hyp_5422, values', h_eq_hyp_8808, h_eq_hyp_1608, h_eq_hyp_9020, h_eq_hyp_9608⟩

end Arithmetic2.SmoothCurve
