import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ComplexAnalyticStruct4
import Proofs.ComplexAnalytic.MatrixLinearNs1428CardNormLe
import Proofs.PolynomialRings.MatrixLinearNs1428PolynomialRingsEq
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure ConvexMeasureNs1754 : Prop where
  val_fld_2556 : IsComplexAnalyticEqPred12
  val_fld_250 : IsComplexAnalyticEqPred68
  val_fld_242 : IsComplexAnalyticEqPred90
  val_fld_3696 : IsComplexAnalyticEqPred228
  val_fld_2698 : IsComplexAnalyticEqPred64
  val_fld_1672 : IsComplexAnalyticEqPred300
  val_fld_1256 : IsComplexAnalyticEqPred198
  val_fld_5230 : IsMatrixLinearEqPred1760
  hHT : IsArtinGaloisEqPred492
  val_fld_976 : IsMatrixLinearEqPred1878
  val_fld_5042 : IsComplexAnalyticEqPred60
  val_fld_6544 : IsConvexMeasureEqPred166
  val_fld_4998 : IsMatrixLinearEqPred1866
  val_fld_5736 : IsMatrixLinearEqPred672
  val_fld_6212 : IsMatrixLinearEqPred1704
  val_fld_5022 : TorsionPoints
  val_fld_2008 : IsMatrixLinearEqPred814
  val_fld_5850 : IsMatrixLinearEqPred1604
  val_fld_3994 : SubmoduleMatrixStruct
  val_fld_1866 : IsMatrixLinearEqPred188
  val_fld_344 : IsMatrixLinearEqPred556
  val_fld_4974 : IsMatrixLinearEqPred886
  val_fld_3286 : IsSubmoduleExistsPred42
  hD0 : IsMatrixLinearEqPred774
  val_fld_1042 : IsMatrixLinearEqPred1934
  val_fld_3716 : IsMatrixLinearEqPred1568
  val_fld_456 : IsMatrixLinearEqPred552
  val_fld_5446 : IsMatrixLinearEqPred1382
  val_fld_2744 : IsMatrixLinearEqPred516
  val_fld_5514 : matrix_linear_eq_lem_7916
  val_fld_844 : IsPolynomialRingsEqPred556
  val_fld_3468 : IsComplexAnalyticEqPred168
  val_fld_5946 : IsComplexAnalyticLePred8
  val_fld_558 : IsComplexAnalyticEqPred84
  val_fld_234 : IsComplexAnalyticEqPred136
  val_fld_3270 : IsComplexAnalyticEqPred114
  val_fld_3926 : IsComplexAnalyticEqPred132
  val_fld_1964 : IsComplexAnalyticEqPred204
  val_fld_5702 : IsComplexAnalyticEqPred256
  val_fld_1406 : IsComplexAnalyticEqPred78
  val_fld_2484 : IsComplexAnalyticEqPred140
  val_fld_2486 : IsComplexAnalyticEqPred246
  val_fld_4666 : IsComplexAnalyticEqPred158
  val_fld_2722 : IsComplexAnalyticEqPred304
  val_fld_2064 : IsWittSubspaceEqPred426
  val_fld_1490 : IsPolyDiffExistsPred
  val_fld_526 : AnalyticConvexAbsStruct
  val_fld_1514 : MvpolyPolyIdealStruct112
  val_fld_5182 : IsComplexAnalyticEqPred86
  val_fld_5000 : IsComplexAnalyticEqPred126
  val_fld_384 : IsComplexAnalyticEqPred314
  val_fld_2634 : IsComplexAnalyticEqPred46
  val_fld_5200 : IsComplexAnalyticEqPred208
  val_fld_136 : IsComplexAnalyticEqPred130
  val_fld_5040 : IsComplexAnalyticEqPred210
  val_fld_3796 : IsComplexAnalyticEqPred150
  val_fld_4080 : IsAnalyticAbsExistsPred4
  val_fld_3392 : DiffOnDiffAnalyticStruct
  val_fld_6186 : IsComplexAnalyticEqPred96
  val_fld_5014 : IsComplexAnalyticEqPred102
  val_fld_1018 : IsMvpolyPolyEqPred36
  val_fld_3572 : IsComplexAnalyticEqPred54
  val_fld_532 : IsMatrixLinearEqPred876
  val_fld_5010 : IsMatrixLinearExistsPred512
  val_fld_6682 : IsMatrixLinearEqPred1496
  val_fld_814 : IsMatrixLinearEqPred450
  val_fld_4314 : IsMatrixLinearEqPred682
  val_fld_4384 : IsMatrixLinearEqPred722
  val_fld_4410 : IsConvexMeasureEqPred192
  val_fld_5874 : IsMatrixLinearEqPred1864
  val_fld_5220 : IsFinrankLinIndepSubmoduleExistsPred
  val_fld_4480 : IsMatrixLinearEqPred540
structure Ext : Prop where
  val_fld_5778 : IsComplexAnalyticEqPred162
  val_fld_3024 : IsMvpolyPolyAnalyticExistsPred2
  val_fld_6038 : MatrixZmodStruct
  val_fld_5548 : CardZmodStruct
  hK2 : CoreArithmeticNs234
  val_fld_6304 : MvpolyPolyAbsStruct10
  val_fld_1542 : IsDiffOnDiffNormLePred8
  hJ1 : ConvexMeasureNs1344
  hJ2 : CoreArithmeticNs820
  val_fld_5744 : CoreArithmeticNs2978
  val_fld_4958 : PolynomialRingsNs994
  val_fld_6672 : IsComplexAnalyticMemPred12
  polynomial_rings_le_lem_644 : PolynomialRingsNs2000
  val_fld_750 : ContStruct10
  val_fld_1100 : MatrixLinearNs2844
  val_fld_318 : IsComplexAnalyticExistsPred48
  val_fld_2034 : IsDiffOnDiffCompactExistsPred2
  val_fld_3732 : IsComplexAnalyticMemPred20
  val_fld_2980 : MatrixLinearNs2372.MatrixLinearNs1428.MatrixLinearNs2338
  val_fld_2940 : IsMvpolyPolyLePred62
  val_fld_388 : IsMatrixLinearIffPred110
  val_fld_346 : IsMatrixLinearIffPred122
  hL2 : ArtinGaloisNs94
  val_fld_1226 : IsMatrixLinearIffPred138
  val_fld_5648 : PolynomialRingsNs2336
  val_fld_5166 : IsDetIffPred6
  val_fld_1450 : IsMatrixLinearMemPred62
  val_fld_4914 : IsMatrixLinearIffPred74
  val_fld_5798 : IsMatrixLinearNeZeroPred52
  val_fld_4420 : ArtinGaloisNs1838
  val_fld_5750 : MatrixLinearNs2856
  val_fld_14 : MatrixLinearNs2372.ArtinGaloisNs674
  val_fld_4070 : MatrixLinearNs996
  val_fld_2330 : MatrixLinearNs992
  val_fld_5668 : coefficientNorm
  val_fld_1560 : OptimalSubvarieties.WittSubspaceNs1172
  val_fld_3830 : IsMatrixLinearIffPred6
  val_fld_5832 : ConvexMeasureNs1604
  val_fld_4704 : CoreArithmeticNs2082
  val_fld_4382 : MatrixLinearNs2372.MatrixLinearNs2
  val_fld_1898 : ComplexAnalyticStruct24
  val_fld_5486 : MvpolyPolyStruct14
  val_fld_6320 : DerivInjStruct
  val_fld_5094 : MatrixLinearNs2372.MatrixLinearNs1428.SchemesCurvesNs34
  val_fld_1424 : PolynomialRingsNs1186
  val_fld_2760 : MatrixLinearNs1124
  val_fld_6084 : PolynomialRingsNs2176
  val_fld_3134 : MvpolyPolyIdealStruct148
  val_fld_2852 : IsMatrixDerivMemPred2
  val_fld_170 : IsComplexAnalyticLtPred
  val_fld_4216 : IsComplexAnalyticExistsPred36
  val_fld_6440 : IsDetDerivNeZeroPred
  val_fld_1272 : MvpolyPolyIdealStruct116
  val_fld_284 : IsAbelianHeightsLtPred4
  val_fld_196 : IsComplexAnalyticEqPred322
  val_fld_1708 : MatrixLinearNs2372.MatrixLinearNs1428.MatrixStruct112
  val_fld_2436 : SchemesCurvesNs650
  val_fld_2610 : MatrixLinearNs2372.MatrixLinearNs1428.PolynomialRingsNs120
  hN1 : WittSubspaceWeightNs10
  val_fld_3076 : MatrixLinearNs1506
  val_fld_1662 : IsComplexAnalyticEqPred148
  val_fld_3380 : IsComplexAnalyticEqPred184
  val_fld_2786 : IsDerivEqZeroPred2
  val_fld_5110 : MatrixLinearNs2746
  val_fld_6118 : MatrixLinearNs2372.MatrixLinearNs1428.WittSubspaceNs1172
  val_fld_1848 : NormStruct38
  val_fld_4436 : SumStruct94
  val_fld_546 : IsMatrixLinearIffPred28
  val_fld_4034 : MatrixLinearNs1284
  val_fld_6692 : NormStruct24
  val_fld_2470 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs100
  val_fld_5996 : ArtinGaloisNs2224
  val_fld_6568 : AnalyticStruct
  val_fld_5256 : IsMvpolyPolyAbsExistsPred4

theorem core_arithmetic_eq_lem_1338 (r : ConvexMeasureNs1754) (e : Ext) : (IsDiffOnDiffMatrixLePred ∧ IsTensorLiouvilleExistsPred50 ∧ IsTensorLiouvilleExistsPred4 ∧ IsMatrixLinearExistsPred96) ∧ IsMvpolyPolyExistsPred42 ∧ IsComplexAnalyticLePred2 ∧ IsArtinGaloisExistsPred578 :=
  have val_fld_3392 : DiffOnDiffAnalyticStruct := r.val_fld_3392
  have val_fld_1514 : MvpolyPolyIdealStruct112 := r.val_fld_1514
  have val_fld_5182 : IsZmodEqPred := r.val_fld_5182 e.val_fld_5744 e.val_fld_1560
  have val_fld_526 : AnalyticConvexAbsStruct := r.val_fld_526
  have val_fld_5000 : IsDerivInjExistsPred8 := r.val_fld_5000 e.hL2 e.val_fld_346 e.val_fld_1226 e.val_fld_5166 e.val_fld_3830 e.val_fld_5778 e.val_fld_5832 e.val_fld_4704 val_fld_526 val_fld_1514 val_fld_5182
  have val_fld_1490 : IsPolyDiffExistsPred := r.val_fld_1490
  have val_fld_2556 : IsMvpolyPolyAnalyticExistsPred6 := r.val_fld_2556 e.val_fld_5778 e.val_fld_3024
  have val_fld_242 : MvpolyPolyAnalyticStruct4 := r.val_fld_242 e.val_fld_6304
  have val_fld_3696 : IsMvpolyPolyMemPred2 := r.val_fld_3696 e.val_fld_5778 e.val_fld_6304 val_fld_2556 val_fld_242
  have val_fld_5200 : IsAnalyticDerivInjMemPred := r.val_fld_5200 e.val_fld_1898 e.val_fld_5486 e.val_fld_6320 e.val_fld_5094 e.val_fld_1424 e.val_fld_2760 e.val_fld_6084 val_fld_1490 val_fld_3696
  have val_fld_4080 : IsAnalyticAbsExistsPred4 := r.val_fld_4080
  have val_fld_5014 : IsDerivInjExistsPred6 := r.val_fld_5014 e.val_fld_1272 e.val_fld_6320 e.val_fld_2760
  have val_fld_6392 : IsDiffOnDiffMatrixLePred := abs_eq_zero_lem_254 e.val_fld_5832 e.val_fld_4070 val_fld_3392 val_fld_1514 val_fld_5182 val_fld_5000 val_fld_5200 val_fld_4080 val_fld_5014
  have val_fld_3468 : IsComplexAnalyticMemPred4 := r.val_fld_3468 e.val_fld_4958 e.polynomial_rings_le_lem_644
  have val_fld_3270 : IsMvpolyPolyAnalyticEventuallyPred := r.val_fld_3270 e.val_fld_5744 e.val_fld_5548 e.val_fld_5166 val_fld_3468
  have val_fld_384 : IsNormExistsPred36 := r.val_fld_384 e.val_fld_4382 e.hJ2 e.val_fld_5778
  have val_fld_1672 : IsAnalyticNormAbsExistsPred2 := r.val_fld_1672 e.hJ1 e.hJ2 e.val_fld_5744 e.val_fld_1542
  have val_fld_2634 : IsDiscrFinrankLogExistsPred22 := r.val_fld_2634 e.val_fld_1226 val_fld_1672
  have val_fld_136 : IsDerivInjAbsExistsPred := r.val_fld_136 e.val_fld_1560 val_fld_526 val_fld_5182 val_fld_384 val_fld_2634 val_fld_5200
  have val_fld_5040 : IsDetExistsPred4 := r.val_fld_5040 e.val_fld_3134 e.val_fld_2852 e.val_fld_170 e.val_fld_4216
  have val_fld_3796 : IsDetExistsPred28 := r.val_fld_3796 e.hL2 e.val_fld_346 e.val_fld_1226 e.val_fld_5778 e.val_fld_6440 e.val_fld_1560 e.val_fld_5832 val_fld_5182 val_fld_5040
  have h_step_hyp_6830 : IsDetDerivInjExistsPred := complex_analytic_eq_lem_186 e.val_fld_5778 e.val_fld_6440 e.val_fld_4070
  have val_fld_6186 : IsAnalyticAbsExistsPred6 := r.val_fld_6186 e.val_fld_4070 val_fld_4080
  have h_eq_hyp_6726 : IsComplexAnalyticExistsPred46 := complex_analytic_eq_lem_362 e.val_fld_284 e.val_fld_1560 e.val_fld_5832 e.val_fld_196 val_fld_5182 val_fld_5000 val_fld_136 val_fld_5040 val_fld_3796 h_step_hyp_6830 val_fld_6186 val_fld_5014
  have val_fld_1018 : IsMvpolyPolyEqPred36 := r.val_fld_1018
  have val_fld_5230 : ArtinGaloisNs3144 := r.val_fld_5230 e.val_fld_4958 e.hJ1 e.val_fld_5744 e.val_fld_6672
  have hHT : ComplexAnalyticNs108 := r.hHT e.val_fld_5744
  have val_fld_5736 : IsMvpolyPolySubmoduleMemPred := r.val_fld_5736 val_fld_5230 hHT e.val_fld_1100
  have val_fld_6212 : IsSubmoduleIffPred6 := r.val_fld_6212 e.val_fld_318 val_fld_5230 hHT e.val_fld_2034 val_fld_5736
  have val_fld_5850 : IsMvpolyPolyMemPred12 := r.val_fld_5850 e.hJ1 e.val_fld_5744 e.val_fld_3732 e.val_fld_2980 e.val_fld_2940
  have val_fld_5946 : IsComplexAnalyticLePred8 := r.val_fld_5946
  have val_fld_558 : IsMvpolyPolyExistsPred188 := r.val_fld_558 e.hL2 e.val_fld_346 e.val_fld_1226 e.val_fld_5778 val_fld_1672 val_fld_3468 val_fld_5946
  have val_fld_976 : IsPolynomialRingsEqPred18 := r.val_fld_976 val_fld_5230 hHT
  have val_fld_5042 : IsMvpolyPolyDerivEventuallyPred2 := r.val_fld_5042 e.val_fld_5548
  have val_fld_6544 : CoreArithmeticNs3092 := r.val_fld_6544 e.val_fld_4958 e.polynomial_rings_le_lem_644 e.val_fld_5744 e.val_fld_750 e.val_fld_1100 val_fld_5042
  have val_fld_4998 : IsMvpolyPolyEqPred84 := r.val_fld_4998 hHT val_fld_976 val_fld_6544
  have val_fld_3994 : SubmoduleMatrixStruct := r.val_fld_3994
  have val_fld_3286 : IsSubmoduleExistsPred42 := r.val_fld_3286
  have val_fld_1866 : IsMatrixLinearExistsPred242 := r.val_fld_1866 e.hJ1 val_fld_1672
  have val_fld_250 : IsMvpolyPolyEventuallyPred14 := r.val_fld_250 e.val_fld_6038 e.val_fld_5548 e.hK2 val_fld_2556
  have val_fld_1256 : PolynomialRingsNs1400 := r.val_fld_1256 e.val_fld_4958
  have val_fld_344 : IsMatrixLinearExistsPred408 := r.val_fld_344 val_fld_5230 hHT val_fld_6544
  have val_fld_4974 : IsMatrixLinearExistsPred496 := r.val_fld_4974 e.val_fld_4958 e.hJ1 e.val_fld_5744 e.val_fld_6672 val_fld_250 val_fld_1256 val_fld_5042 val_fld_344
  have val_fld_5022 : TorsionPoints := r.val_fld_5022
  have hD0 : CoreArithmeticNs646 := r.hD0 val_fld_5022 val_fld_4998 val_fld_3286 val_fld_1866 val_fld_4974
  have val_fld_1042 : IsSubmoduleAbsExistsPred48 := r.val_fld_1042 val_fld_5042 val_fld_6212
  have val_fld_3716 : CoreArithmeticNs1616 := r.val_fld_3716 val_fld_4998 val_fld_3994 val_fld_3286 val_fld_1866 val_fld_4974 hD0 val_fld_1042
  have val_fld_2698 : IsDiffOnDiffAbsExistsPred2 := r.val_fld_2698 e.val_fld_1542
  have val_fld_456 : IsMatrixLinearExistsPred298 := r.val_fld_456 e.hJ1 val_fld_6212 val_fld_344
  have val_fld_5446 : IsDiffOnDiffEqPred4 := r.val_fld_5446 e.val_fld_4958 e.hJ1 e.val_fld_5744 val_fld_1672 val_fld_250 val_fld_2698 val_fld_5042 val_fld_6212 val_fld_456
  have val_fld_2744 : CoreArithmeticNs3740 := r.val_fld_2744 val_fld_4998 val_fld_6212 val_fld_3994 val_fld_1866 val_fld_5446
  have val_fld_2008 : IsSubmoduleSumMemPred := r.val_fld_2008 val_fld_5022
  have val_fld_5514 : IsArtinGaloisExistsPred578 := r.val_fld_5514 val_fld_5022 val_fld_2008
  have val_fld_844 : IsSubmoduleAbsProdEventuallyPred := r.val_fld_844 e.val_fld_388 e.val_fld_346 val_fld_5022 val_fld_5514
  have h_step_hyp_28030 : IsMvpolyPolyExistsPred42 := matrix_linear_eq_lem_4658 e.hL2 e.val_fld_5648 e.val_fld_388 e.val_fld_346 e.val_fld_1226 e.val_fld_5166 e.val_fld_1450 e.val_fld_4914 e.val_fld_5778 e.val_fld_5798 e.val_fld_2940 val_fld_6212 val_fld_5850 val_fld_558 val_fld_3716 val_fld_2744 val_fld_844
  have val_fld_1964 : ArtinGaloisStruct484 := r.val_fld_1964 e.hL2 e.val_fld_5750 e.val_fld_5648 e.val_fld_14 e.val_fld_346 e.val_fld_1226
  have val_fld_5702 : IsMvpolyPolyExistsPred184 := r.val_fld_5702 e.val_fld_4958 e.val_fld_4070 e.val_fld_5548 val_fld_3696
  have val_fld_1406 : IsComplexAnalyticNeZeroPred := r.val_fld_1406 e.val_fld_4420 e.val_fld_2330 e.val_fld_346
  have val_fld_2484 : IsSubmoduleEventuallyPred2 := r.val_fld_2484 e.val_fld_4958 e.polynomial_rings_le_lem_644 e.val_fld_388
  have val_fld_2486 : IsMvpolyPolyExistsPred266 := r.val_fld_2486 e.val_fld_5668 e.val_fld_2330
  have val_fld_4666 : IsComplexAnalyticExistsPred2 := r.val_fld_4666 e.val_fld_4420 e.val_fld_2330
  have val_fld_2722 : IsSubmoduleMemPred16 := r.val_fld_2722 e.val_fld_388 e.val_fld_5166 e.val_fld_4914 val_fld_2486 val_fld_4666
  have val_fld_2064 : IsMatrixLinearEqPred862 := r.val_fld_2064 e.val_fld_388 e.val_fld_346 e.val_fld_5166 e.val_fld_1450 val_fld_2722
  have h_step_hyp_62550 : IsPolynomialRingsEqPred1350 := matrix_linear_eq_lem_714 e.val_fld_4958 e.val_fld_5094 e.val_fld_1708 e.val_fld_2436 e.val_fld_2610 val_fld_1018 val_fld_1490 h_step_hyp_28030 val_fld_1964 val_fld_5702 val_fld_1406 val_fld_2484 val_fld_2064
  have val_fld_2280 : IsTensorLiouvilleExistsPred50 := complex_analytic_eq_lem_846 e.hN1 e.val_fld_3076 e.val_fld_1662 e.val_fld_3380 e.val_fld_2786 e.val_fld_5110 e.val_fld_6118 e.val_fld_1848 e.val_fld_4436 e.val_fld_546 val_fld_3270 h_eq_hyp_6726 h_step_hyp_62550
  have h_step_hyp_47990 : IsMvpolyPolyIdealExistsPred170 := complex_analytic_eq_lem_598 e.val_fld_1898 e.val_fld_5486 e.val_fld_5094 e.val_fld_1708 e.val_fld_5548 e.val_fld_1424 e.val_fld_6084 e.val_fld_4034
  have val_fld_234 : IsComplexAnalyticLePred2 := r.val_fld_234 e.hL2 e.val_fld_4420 e.val_fld_5648 e.val_fld_388 e.val_fld_346 e.val_fld_5166 e.val_fld_1450 e.val_fld_4914
  have val_fld_3236 : IsTensorLiouvilleExistsPred4 := complex_analytic_eq_lem_554 e.val_fld_284 e.val_fld_3830 e.val_fld_5832 e.val_fld_4704 e.val_fld_5778 val_fld_1514 val_fld_5000 val_fld_1490 h_step_hyp_47990 h_step_hyp_28030 val_fld_234
  have val_fld_3926 : IsHasDerivEventuallyPred4 := r.val_fld_3926 e.val_fld_5744 e.val_fld_5166 val_fld_3468
  have val_fld_3572 : IsComplexAnalyticEqPred54 := r.val_fld_3572
  have val_fld_532 : DerivStruct22 := r.val_fld_532 val_fld_3572
  have val_fld_5010 : IsMatrixLinearExistsPred512 := r.val_fld_5010
  have val_fld_6682 : MvpolyPolyContStruct2 := r.val_fld_6682 e.val_fld_6320
  have val_fld_4314 : MatrixStruct110 := r.val_fld_4314 val_fld_532
  have val_fld_4384 : IsWittCoeffIffPred := r.val_fld_4384 val_fld_532
  have val_fld_4410 : AnalyticSubmoduleStruct := r.val_fld_4410 e.val_fld_4958 val_fld_532 val_fld_4384
  have val_fld_5874 : HasSumCoeffSumStruct := r.val_fld_5874 e.val_fld_4958 e.polynomial_rings_le_lem_644 e.val_fld_4070 e.val_fld_6692
  have val_fld_5220 : IsFinrankLinIndepSubmoduleExistsPred := r.val_fld_5220
  have val_fld_814 : IsDerivInjEventuallyPred := r.val_fld_814 e.val_fld_5778 e.val_fld_6320
  have val_fld_4480 : IsMvpolyPolyIdealNeZeroPred8 := r.val_fld_4480 e.val_fld_4958 e.polynomial_rings_le_lem_644 e.val_fld_2470 e.val_fld_5996 e.val_fld_1848 val_fld_3572 val_fld_532 val_fld_814
  have val_fld_422 : IsMatrixLinearExistsPred96 := polynomial_rings_eq_lem_4056 e.hL2 e.val_fld_5648 e.val_fld_346 e.val_fld_3830 e.val_fld_1450 e.val_fld_546 e.val_fld_6568 e.val_fld_5256 e.val_fld_284 e.val_fld_5832 e.val_fld_4070 val_fld_3270 val_fld_3926 val_fld_234 h_eq_hyp_6726 h_step_hyp_62550 val_fld_532 val_fld_5010 val_fld_6682 val_fld_4314 val_fld_4410 val_fld_5874 val_fld_5220 val_fld_4480
  ⟨⟨val_fld_6392, val_fld_2280, val_fld_3236, val_fld_422⟩, h_step_hyp_28030, val_fld_234, val_fld_5514⟩

end OptimalSubvarieties.MatrixLinearNs1428
