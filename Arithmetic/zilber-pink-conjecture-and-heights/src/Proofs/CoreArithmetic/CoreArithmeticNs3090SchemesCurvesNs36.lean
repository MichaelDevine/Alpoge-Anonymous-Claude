import Proofs.PolynomialRings.SchemeSettingLevelPolynomialRingsEq
import Proofs.PolynomialRings.SchemeSettingPolynomialRingsEqPart2
import Proofs.MatrixLinear.MatrixLinearNs44CardNormLe
import Proofs.CombinatoricsGraph.MatrixLinearNs2372NormEq428
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart4
import Proofs.ArtinGalois.DerivSumEq
import Proofs.MatrixLinear.PolynomialRingsNs642MatrixLinear638
import Proofs.PolynomialRings.PolynomialRingsNs642MvpolyPolyDiff
import Proofs.PolynomialRings.PolynomialRingsEqPart7
import Proofs.PolynomialRings.FInj86
import Proofs.MatrixLinear.FIdealIffMvpoly
import Proofs.PolynomialRings.FClosureMvpolyPolyEq
import Proofs.PolynomialRings.FPolynomialRingsIff
import Proofs.CoreArithmetic.FCoreArithmeticSubset
import Proofs.CoreArithmetic.FCoreArithmeticLePart2
import Proofs.MatrixLinear.FRelationsMvpolyPoly630
import Proofs.MatrixLinear.FMvpolyPolyEqPart3
import Proofs.CoreArithmetic.FCoreArithmeticMem
import Proofs.CoreArithmetic.CoreArithmeticEqPart16
import Proofs.ComplexAnalytic.QDiffDetDeriv
import Proofs.MatrixLinear.BMatrixLinearNs2450
import Proofs.MatrixLinear.FinitelyGeneratedOfDegreMatrixLinearNs1992
import Proofs.CoreArithmetic.GNormExists70
import Proofs.MatrixLinear.YCoreArithmeticNs812
import Proofs.CoreArithmetic.PCoreArithmeticEqPart8
import Proofs.CoreArithmetic.YCoreArithmetic1672
import Proofs.ComplexAnalytic.ComplexAnalyticNs80MatrixMem254
import Proofs.MatrixLinear.ComplexAnalyticNs6CoreArithmeticLe
import Proofs.MatrixLinear.ComplexAnalyticNs6MatrixLinearIff
import Proofs.ComplexAnalytic.ComplexAnalyticNs104CoreArithmeticEq
import Proofs.CoreArithmetic.ComplexAnalyticNs6CoreArithmeticEq
import Proofs.PolynomialRings.PureShimuraDiffOnDiff
import Proofs.MatrixLinear.PureShimuraAbsLe2318
import Proofs.MatrixLinear.ArtinGaloisNs2422CoreArithmeticLe
import Proofs.MatrixLinear.PureShimuraMatrixLinearEq
import Proofs.ArtinGalois.ArtinGaloisNs1924MvpolyPolyLe
import Proofs.ArtinGalois.GSumEq2574
import Proofs.ComplexAnalytic.GComplexAnalyticEqPart2
import Proofs.TensorLiouville.GHom
import Proofs.CoreArithmetic.CoreArithmeticNs1140DerivEq8
import Proofs.ComplexAnalytic.AbelianHeightsNs16SchemesCurvesNs588
import Proofs.MatrixLinear.PolynomialRingsNs1122ArtinGaloisIff
import Proofs.ComplexAnalytic.ComplexAnalyticNs6MatrixLinear1522
import Proofs.PolynomialRings.PureShimuraPolynomialRingsExists
import Proofs.CoreArithmetic.CoreArithmeticNs3796CoreArithmeticNs2660
import Proofs.MatrixLinear.LMatrixLinearEqPart2
import Proofs.MatrixLinear.LMatrixLinearExists
import Proofs.MatrixLinear.LSubmoduleIff80
import Proofs.MatrixLinear.LMatrixLinearMemPart3
import Proofs.ComplexAnalytic.LComplexAnalyticExists
import Proofs.CoreArithmetic.LArtinGalois720
import Proofs.CoreArithmetic.LCoreArithmeticEqPart2
import Proofs.ComplexAnalytic.PolynomialRingsNs328TensorRestricts
import Proofs.CoreArithmetic.CoreArithmeticNs1052MvpolyPolyCard
import Proofs.CoreArithmetic.CoreArithmeticNs3758CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs1710MatrixLinearMem
import Proofs.CoreArithmetic.RCoreArithmeticEqPart3

set_option autoImplicit false
namespace CoreArithmeticNs3090

structure SchemesCurvesNs36 : Prop where

theorem core_arithmetic_eq_lem_14176 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.F.WittSubspaceWeightNs10 :=
  MatrixLinearNs2372.F.core_arithmetic_eq_lem_21844
theorem core_arithmetic_eq_lem_10630 (o : SchemesCurvesNs36) : MatrixLinearNs2372.F.AbsStruct64 :=
  MatrixLinearNs2372.F.core_arithmetic_eq_lem_1376 (core_arithmetic_eq_lem_14176 o)
theorem core_arithmetic_eq_lem_16584 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.F.InjStruct50 :=
  MatrixLinearNs2372.F.core_arithmetic_eq_lem_14016
theorem core_arithmetic_eq_lem_18268 (o : SchemesCurvesNs36) : MatrixLinearNs2372.F.CoreArithmeticNs124 :=
  MatrixLinearNs2372.F.artin_galois_eq_lem_4496 (core_arithmetic_eq_lem_16584 o)
theorem core_arithmetic_eq_lem_23308 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.F.CoreArithmeticNs234 :=
  MatrixLinearNs2372.F.artin_galois_eq_lem_3040
theorem core_arithmetic_eq_lem_23154 (o : SchemesCurvesNs36) : MatrixLinearNs2372.F.ArtinGaloisStruct496 :=
  MatrixLinearNs2372.F.polynomial_rings_eq_lem_5948 (core_arithmetic_eq_lem_18268 o) (core_arithmetic_eq_lem_23308 o)
theorem core_arithmetic_eq_lem_18154 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.F.PolynomialRingsNs244 :=
  MatrixLinearNs2372.F.core_arithmetic_eq_lem_10318
theorem core_arithmetic_eq_lem_3994 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448 :=
  MatrixLinearNs2372.F.polynomial_rings_eq_lem_770
theorem core_arithmetic_eq_lem_23882 (o : SchemesCurvesNs36) : MatrixLinearNs2372.F.MvpolyPolyIdealStruct104 :=
  MatrixLinearNs2372.F.polynomial_rings_eq_lem_3976 (core_arithmetic_eq_lem_3994 o)
theorem core_arithmetic_eq_lem_22122 (o : SchemesCurvesNs36) : MatrixLinearNs2372.F.BinaryPolynomial :=
  MatrixLinearNs2372.F.matrix_linear_eq_lem_11892 (core_arithmetic_eq_lem_18268 o) (core_arithmetic_eq_lem_23308 o) (core_arithmetic_eq_lem_23154 o) (core_arithmetic_eq_lem_18154 o) (core_arithmetic_eq_lem_23882 o)
theorem core_arithmetic_eq_lem_7672 (_o : SchemesCurvesNs36) : PureShimura.Lie.IsFinrankClosedConvexExistsPred :=
  PureShimura.L.matrix_linear_eq_lem_10916
theorem core_arithmetic_eq_lem_19040 (_o : SchemesCurvesNs36) : PureShimura.F.CanonicalHeights :=
  PureShimura.L.card_abs_eq_lem_4
theorem core_arithmetic_eq_lem_4958 (_o : SchemesCurvesNs36) : PureShimura.Lie.CoreArithmeticNs1244 :=
  PureShimura.L.submodule_eq_lem_448
theorem core_arithmetic_eq_lem_21966 (_o : SchemesCurvesNs36) : PureShimura.N.PolynomialRingsMapsNs :=
  PureShimura.L.core_arithmetic_eq_lem_4782
theorem core_arithmetic_eq_lem_5786 (o : SchemesCurvesNs36) : PureShimura.F.MatrixLinearNs2856 :=
  PureShimura.L.matrix_linear_le_lem_2076 (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_4958 o) (core_arithmetic_eq_lem_21966 o)
theorem core_arithmetic_eq_lem_23114 (_o : SchemesCurvesNs36) : PureShimura.F.PolynomialRingsNs2336 :=
  PureShimura.L.matrix_linear_eq_lem_10740
theorem core_arithmetic_eq_lem_17130 (_o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsComplexAnalyticEqPred286 :=
  PureShimura.AbelianHeightsNs16.matrix_linear_prop_lem_1014
theorem core_arithmetic_eq_lem_22304 (o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsMatrixLinearExistsPred404 :=
  core_arithmetic_eq_lem_17130 o (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_4958 o)
theorem core_arithmetic_eq_lem_16042 (_o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsMatrixLinearEqPred1564 :=
  PureShimura.AbelianHeightsNs16.norm_exists_lem_134
theorem core_arithmetic_eq_lem_2328 (o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsDiffExistsPred10 :=
  core_arithmetic_eq_lem_16042 o (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_4958 o) (core_arithmetic_eq_lem_22304 o)
theorem core_arithmetic_eq_lem_9100 (_o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsComplexAnalyticEqPred146 :=
  PureShimura.AbelianHeightsNs16.IsArtinGaloisLtPred2
theorem core_arithmetic_eq_lem_11280 (o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsMatrixLinearLtPred70 :=
  core_arithmetic_eq_lem_9100 o (core_arithmetic_eq_lem_19040 o)
theorem core_arithmetic_eq_lem_16264 (_o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsComplexAnalyticEqPred2 :=
  PureShimura.AbelianHeightsNs16.matrix_linear_eq_lem_3836
theorem core_arithmetic_eq_lem_12524 (o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsAnalyticContNormExistsPred :=
  core_arithmetic_eq_lem_16264 o (core_arithmetic_eq_lem_22304 o) (core_arithmetic_eq_lem_2328 o)
theorem core_arithmetic_eq_lem_18698 (_o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsComplexAnalyticEqPred94 :=
  PureShimura.AbelianHeightsNs16.matrix_linear_eq_lem_5780
theorem core_arithmetic_eq_lem_17912 (_o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsComplexAnalyticEqPred106 :=
  PureShimura.AbelianHeightsNs16.abelian_heights_le_lem_14
theorem core_arithmetic_eq_lem_8152 (_o : SchemesCurvesNs36) : PureShimura.N.IsArtinGaloisExistsPred448 :=
  PureShimura.L.core_arithmetic_mem_lem_478
theorem core_arithmetic_eq_lem_2784 (_o : SchemesCurvesNs36) : PureShimura.Lie.MvpolyPolyCoeffStruct60 :=
  PureShimura.L.core_arithmetic_eq_lem_10876
theorem core_arithmetic_eq_lem_13000 (_o : SchemesCurvesNs36) : PureShimura.Lie.MatrixLinearNs2598 :=
  PureShimura.L.core_arithmetic_eq_lem_22986
theorem core_arithmetic_eq_lem_7528 (o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.IsDiffAbsExistsPred :=
  PureShimura.CombinatoricsGraphNs1064.P.convex_measure_eq_zero_lem_482 (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_8152 o) (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_4958 o) (core_arithmetic_eq_lem_2784 o) (core_arithmetic_eq_lem_13000 o)
theorem core_arithmetic_eq_lem_5308 (o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.CoreArithmeticNs938 :=
  core_arithmetic_eq_lem_17912 o (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_7528 o) (core_arithmetic_eq_lem_22304 o)
theorem core_arithmetic_eq_lem_16022 (o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsComplexAnalyticIffPred14 :=
  core_arithmetic_eq_lem_18698 o (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_2328 o) (core_arithmetic_eq_lem_12524 o) (core_arithmetic_eq_lem_5308 o)
theorem core_arithmetic_eq_lem_10524 (_o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsComplexAnalyticEqPred134 :=
  PureShimura.AbelianHeightsNs16.matrixLinearDef_1116
theorem core_arithmetic_eq_lem_18500 (o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.MvpolyPolyCoeffStruct60 :=
  core_arithmetic_eq_lem_10524 o (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_22304 o) (core_arithmetic_eq_lem_12524 o)
theorem core_arithmetic_eq_lem_9654 (_o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsComplexAnalyticEqPred42 :=
  PureShimura.AbelianHeightsNs16.polynomial_rings_eq_lem_4332
theorem core_arithmetic_eq_lem_4008 (o : SchemesCurvesNs36) : PureShimura.F.MatrixLinearNs992 :=
  PureShimura.L.complex_analytic_eq_lem_476 (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_4958 o) (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_8152 o)
theorem core_arithmetic_eq_lem_12066 (_o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsComplexAnalyticEqPred76 :=
  PureShimura.AbelianHeightsNs16.convex_measure_le_lem_46
theorem core_arithmetic_eq_lem_10696 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.IsMatrixLinearEqPred172 :=
  MatrixLinearNs2372.SchemeSetting.polynomial_rings_eq_lem_7436
theorem core_arithmetic_eq_lem_15758 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.IsDiffOnDiffEqPred4 :=
  MatrixLinearNs2372.deriv_eq_zero_lem_16
theorem core_arithmetic_eq_lem_20280 (o : SchemesCurvesNs36) : MatrixLinearNs2372.MvpolyPolyIdealStruct116 :=
  core_arithmetic_eq_lem_10696 o (core_arithmetic_eq_lem_15758 o)
theorem core_arithmetic_eq_lem_17318 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.CoreArithmeticNs2740 :=
  MatrixLinearNs2372.combinatorics_graph_eq_lem_5674
theorem core_arithmetic_eq_lem_4390 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1934 :=
  MatrixLinearNs2372.matrix_linear_eq_lem_1390
theorem core_arithmetic_eq_lem_1330 (o : SchemesCurvesNs36) : PureShimura.IsAbsExistsPred70 :=
  PureShimura.R.matrix_linear_eq_lem_4022 (core_arithmetic_eq_lem_4390 o)
theorem core_arithmetic_eq_lem_15866 (o : SchemesCurvesNs36) : PureShimura.F.IsAbsExistsPred124 :=
  PureShimura.WittSubspaceNs26.find (core_arithmetic_eq_lem_1330 o)
theorem core_arithmetic_eq_lem_4060 (o : SchemesCurvesNs36) : PureShimura.F.IsAbsLtPred10 :=
  PureShimura.WittSubspaceNs26.matrix_linear_eq_lem_4280 (core_arithmetic_eq_lem_17318 o) (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_5786 o) (core_arithmetic_eq_lem_23114 o) (core_arithmetic_eq_lem_15866 o)
theorem core_arithmetic_eq_lem_4384 (o : SchemesCurvesNs36) : PureShimura.F.IsCompactExistsPred :=
  PureShimura.WittSubspaceNs26.compact_subset_lem (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_5786 o) (core_arithmetic_eq_lem_23114 o) (core_arithmetic_eq_lem_2328 o) (core_arithmetic_eq_lem_4060 o)
theorem core_arithmetic_eq_lem_19658 (_o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsComplexAnalyticEqPred200 :=
  PureShimura.AbelianHeightsNs16.card_norm_prod_iff_lem
theorem core_arithmetic_eq_lem_22210 (o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsDiffOnDiffDerivExistsPred4 :=
  core_arithmetic_eq_lem_19658 o (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_4958 o) (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_22304 o) (core_arithmetic_eq_lem_2328 o)
theorem core_arithmetic_eq_lem_14390 (_o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsConvexMeasureEqPred40 :=
  PureShimura.AbelianHeightsNs16.core_arithmetic_eq_lem_236
theorem core_arithmetic_eq_lem_2904 (o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsCompactNormExistsPred :=
  core_arithmetic_eq_lem_14390 o (core_arithmetic_eq_lem_2328 o)
theorem core_arithmetic_eq_lem_4262 (_o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsComplexAnalyticEqPred218 :=
  PureShimura.AbelianHeightsNs16.finrankSubmoduleDef_2
theorem core_arithmetic_eq_lem_14154 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1014 :=
  MatrixLinearNs2372.matrix_linear_mem_lem_2128
theorem core_arithmetic_eq_lem_14158 (_o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.IsComplexAnalyticEqPred216 :=
  PureShimura.CombinatoricsGraphNs1064.Y.matrix_linear_eq_lem_3396
theorem core_arithmetic_eq_lem_5544 (_o : SchemesCurvesNs36) : OptimalSubvarieties.MatrixLinearNs1428.DiffOnDiffAnalyticStruct :=
  OptimalSubvarieties.MatrixLinearNs1428.Q.diff_det_deriv_eq_lem
theorem core_arithmetic_eq_lem_21152 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsDiffExistsPred10 :=
  PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs144.norm_exists_lem_134 (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_4958 o) (core_arithmetic_eq_lem_5544 o)
theorem core_arithmetic_eq_lem_16498 (o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8 :=
  PureShimura.CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_1398 (core_arithmetic_eq_lem_7528 o) (core_arithmetic_eq_lem_21152 o) (core_arithmetic_eq_lem_19040 o)
theorem core_arithmetic_eq_lem_1922 (o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.MatrixLinearNs1270 :=
  PureShimura.CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_13766 (core_arithmetic_eq_lem_7528 o) (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_8152 o) (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_21152 o) (core_arithmetic_eq_lem_19040 o)
theorem core_arithmetic_eq_lem_22580 (_o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.IsComplexAnalyticEqPred160 :=
  PureShimura.CombinatoricsGraphNs1064.Y.matrix_linear_eq_lem_5054
theorem core_arithmetic_eq_lem_9722 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.IsArtinGaloisExistsPred504 :=
  MatrixLinearNs2372.SchemeSetting.polynomial_rings_eq_lem_2180
theorem core_arithmetic_eq_lem_3062 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.ArtinGaloisNs94 :=
  MatrixLinearNs2372.abelian_heights_eq_lem_1568
theorem core_arithmetic_eq_lem_23262 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs2454 :=
  MatrixLinearNs2372.core_arithmetic_eq_lem_17102
theorem core_arithmetic_eq_lem_16222 (o : SchemesCurvesNs36) : PureShimura.IsArtinGaloisExistsPred504 :=
  PureShimura.R.ideal_le_lem_80 (core_arithmetic_eq_lem_9722 o) (core_arithmetic_eq_lem_3062 o) (core_arithmetic_eq_lem_23262 o) (core_arithmetic_eq_lem_4390 o)
theorem core_arithmetic_eq_lem_392 (_o : SchemesCurvesNs36) : PureShimura.N.IsConvexMeasureEqPred46 :=
  PureShimura.N.CoreArithmeticNs2508.abelian_heights_le_lem_94
theorem core_arithmetic_eq_lem_20232 (o : SchemesCurvesNs36) : PureShimura.N.IsAbsExistsPred366 :=
  core_arithmetic_eq_lem_392 o (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_8152 o)
theorem core_arithmetic_eq_lem_20702 (o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.IsSumEventuallyPred :=
  PureShimura.N.MatrixLinearNs1710.matrix_linear_eq_lem_10440 (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_8152 o) (core_arithmetic_eq_lem_20232 o) (core_arithmetic_eq_lem_4008 o)
theorem core_arithmetic_eq_lem_23650 (o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.IsCompactCardNormExistsPred :=
  PureShimura.CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_2154 (core_arithmetic_eq_lem_7528 o) (core_arithmetic_eq_lem_21152 o)
theorem core_arithmetic_eq_lem_21964 (o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.IsAnalyticCompactExpExistsPred :=
  PureShimura.CombinatoricsGraphNs1064.Y.coreArithmeticDef_1672 (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_8152 o) (core_arithmetic_eq_lem_20232 o) (core_arithmetic_eq_lem_7528 o)
theorem core_arithmetic_eq_lem_17150 (_o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.IsTensorLiouvilleEventuallyPred12 :=
  PureShimura.N.CoreArithmeticNs3758.core_arithmetic_eq_lem_9494
theorem core_arithmetic_eq_lem_22952 (o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.IsCardNormExistsPred6 :=
  PureShimura.CombinatoricsGraphNs1064.G.norm_exists_lem_70 (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_4958 o) (core_arithmetic_eq_lem_8152 o) (core_arithmetic_eq_lem_7528 o)
theorem core_arithmetic_eq_lem_5844 (o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.IsTensorLiouvilleExistsPred30 :=
  PureShimura.CombinatoricsGraphNs1064.B.matrix_linear_prop_lem_1800 (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_8152 o) (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_7528 o) (core_arithmetic_eq_lem_16498 o) (core_arithmetic_eq_lem_23650 o) (core_arithmetic_eq_lem_21964 o) (core_arithmetic_eq_lem_17150 o) (core_arithmetic_eq_lem_20702 o) (core_arithmetic_eq_lem_22952 o)
theorem core_arithmetic_eq_lem_12964 (o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.IsComplexAnalyticIffPred6 :=
  core_arithmetic_eq_lem_22580 o (core_arithmetic_eq_lem_16222 o) (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_8152 o) (core_arithmetic_eq_lem_20232 o) (core_arithmetic_eq_lem_20702 o) (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_5786 o) (core_arithmetic_eq_lem_23114 o) (core_arithmetic_eq_lem_4060 o) (core_arithmetic_eq_lem_7528 o) (core_arithmetic_eq_lem_16498 o) (core_arithmetic_eq_lem_5844 o) (core_arithmetic_eq_lem_21964 o)
theorem core_arithmetic_eq_lem_3060 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.ArtinGaloisNs1548 :=
  MatrixLinearNs2372.combinatorics_graph_eq_lem_1618
theorem core_arithmetic_eq_lem_5206 (o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.IsFinrankNormExistsPred4 :=
  PureShimura.CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.matrix_linear_eq_lem_13138 (core_arithmetic_eq_lem_3060 o)
theorem core_arithmetic_eq_lem_25556 (o : SchemesCurvesNs36) : PureShimura.F.IsLinIndepCardExistsPred :=
  core_arithmetic_eq_lem_14158 o (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_16498 o) (core_arithmetic_eq_lem_1922 o) (core_arithmetic_eq_lem_12964 o) (core_arithmetic_eq_lem_5206 o)
theorem core_arithmetic_eq_lem_19340 (o : SchemesCurvesNs36) : PureShimura.F.IsMvpolyPolyExistsPred100 :=
  PureShimura.WittSubspaceNs26.matrix_linear_eq_lem_14130 (core_arithmetic_eq_lem_25556 o)
theorem core_arithmetic_eq_lem_19596 (o : SchemesCurvesNs36) : PureShimura.ArtinGaloisStruct436 :=
  PureShimura.WittSubspaceNs26.mvpoly_poly_exists_of_ideal_prime_lem (core_arithmetic_eq_lem_20280 o) (core_arithmetic_eq_lem_14154 o) (core_arithmetic_eq_lem_18268 o) (core_arithmetic_eq_lem_23308 o) (core_arithmetic_eq_lem_23154 o) (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_5786 o) (core_arithmetic_eq_lem_23114 o) (core_arithmetic_eq_lem_4384 o) (core_arithmetic_eq_lem_2328 o) (core_arithmetic_eq_lem_12524 o) (core_arithmetic_eq_lem_22210 o) (core_arithmetic_eq_lem_2904 o) (core_arithmetic_eq_lem_19340 o)
theorem core_arithmetic_eq_lem_10198 (o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsComplexAnalyticEqPred316 :=
  core_arithmetic_eq_lem_4262 o (core_arithmetic_eq_lem_18268 o) (core_arithmetic_eq_lem_23308 o) (core_arithmetic_eq_lem_23154 o) (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_19596 o)
theorem core_arithmetic_eq_lem_19056 (_o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsComplexAnalyticEqPred62 :=
  PureShimura.AbelianHeightsNs16.int
theorem core_arithmetic_eq_lem_24486 (o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.CoreArithmeticNs1416 :=
  core_arithmetic_eq_lem_19056 o (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_12524 o) (core_arithmetic_eq_lem_5308 o)
theorem core_arithmetic_eq_lem_16200 (_o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.MvpolyPolyIdealStruct72 :=
  PureShimura.AbelianHeightsNs16.abs_eq_lem_458
theorem core_arithmetic_eq_lem_22662 (o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsNcardExistsPred28 :=
  core_arithmetic_eq_lem_12066 o (core_arithmetic_eq_lem_20280 o) (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_5786 o) (core_arithmetic_eq_lem_4384 o) (core_arithmetic_eq_lem_11280 o) (core_arithmetic_eq_lem_2328 o) (core_arithmetic_eq_lem_12524 o) (core_arithmetic_eq_lem_5308 o) (core_arithmetic_eq_lem_22210 o) (core_arithmetic_eq_lem_2904 o) (core_arithmetic_eq_lem_10198 o) (core_arithmetic_eq_lem_24486 o) (core_arithmetic_eq_lem_16200 o)
theorem core_arithmetic_eq_lem_16114 (o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsPolynomialRingsExistsPred454 :=
  core_arithmetic_eq_lem_9654 o (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_5308 o) (core_arithmetic_eq_lem_16022 o) (core_arithmetic_eq_lem_22662 o)
theorem core_arithmetic_eq_lem_12666 (_o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsComplexAnalyticEqPred10 :=
  PureShimura.AbelianHeightsNs16.matrix_linear_le_lem_32
theorem core_arithmetic_eq_lem_5948 (o : SchemesCurvesNs36) : MatrixLinearNs2372.F.ArtinGaloisNs32 :=
  MatrixLinearNs2372.F.core_arithmetic_eq_lem_12804 (core_arithmetic_eq_lem_14176 o)
theorem core_arithmetic_eq_lem_5564 (_o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsMatrixLinearEqPred424 :=
  PureShimura.AbelianHeightsNs16.polynomial_rings_eq_lem_776
theorem core_arithmetic_eq_lem_19462 (o : SchemesCurvesNs36) : PureShimura.MvpolyPolyCoeffStruct26 :=
  core_arithmetic_eq_lem_5564 o (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_16022 o)
theorem core_arithmetic_eq_lem_15506 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.ArtinGaloisStruct8 :=
  PureShimura.ComplexAnalyticNs6.MatrixLinearNs984.computable_eq_lem_4 (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_4958 o) (core_arithmetic_eq_lem_2784 o) (core_arithmetic_eq_lem_5544 o)
theorem core_arithmetic_eq_lem_16704 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMatrixDetDerivEqPred :=
  PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs104.polynomial_rings_eq_lem_2490 (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_4958 o) (core_arithmetic_eq_lem_15506 o)
theorem core_arithmetic_eq_lem_4932 (o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.IsTendstoNormEventuallyPred :=
  PureShimura.CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_6330 (core_arithmetic_eq_lem_7528 o) (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_8152 o) (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_21152 o) (core_arithmetic_eq_lem_19040 o)
theorem core_arithmetic_eq_lem_13964 (o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.IsArtinGaloisEqPred1510 :=
  PureShimura.CombinatoricsGraphNs1064.Y.polynomial_rings_eq_lem_2496 (core_arithmetic_eq_lem_8152 o) (core_arithmetic_eq_lem_7528 o)
theorem core_arithmetic_eq_lem_23214 (o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.Y.IsCoreArithmeticExistsPred194 :=
  PureShimura.CombinatoricsGraphNs1064.Y.core_arithmetic_eq_lem_7916 (core_arithmetic_eq_lem_16222 o) (core_arithmetic_eq_lem_8152 o) (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_23114 o) (core_arithmetic_eq_lem_4060 o) (core_arithmetic_eq_lem_7528 o) (core_arithmetic_eq_lem_16498 o) (core_arithmetic_eq_lem_5844 o)
theorem core_arithmetic_eq_lem_16702 (o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.IsCoreArithmeticExistsPred302 :=
  PureShimura.CombinatoricsGraphNs1064.Y.witt_subspace_prop_lem_592 (core_arithmetic_eq_lem_23214 o)
theorem core_arithmetic_eq_lem_15554 (o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.PolySeparableInjStruct :=
  PureShimura.CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.core_arithmetic_eq_lem_18454 (core_arithmetic_eq_lem_20280 o) (core_arithmetic_eq_lem_16584 o) (core_arithmetic_eq_lem_14154 o) (core_arithmetic_eq_lem_5206 o)
theorem core_arithmetic_eq_lem_10794 (o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.IsMvpolyPolyLinIndepIffPred :=
  PureShimura.CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.matrix_linear_eq_lem_4668 (core_arithmetic_eq_lem_20280 o) (core_arithmetic_eq_lem_5206 o) (core_arithmetic_eq_lem_15554 o)
theorem core_arithmetic_eq_lem_19326 (o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.IsMvpolyPolyLinIndepIffPred2 :=
  PureShimura.CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.matrix_linear_prop_lem_2238 (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_21152 o) (core_arithmetic_eq_lem_15506 o) (core_arithmetic_eq_lem_16704 o) (core_arithmetic_eq_lem_16498 o) (core_arithmetic_eq_lem_4932 o) (core_arithmetic_eq_lem_21964 o) (core_arithmetic_eq_lem_13964 o) (core_arithmetic_eq_lem_12964 o) (core_arithmetic_eq_lem_16702 o) (core_arithmetic_eq_lem_10794 o)
theorem core_arithmetic_eq_lem_21466 (o : SchemesCurvesNs36) : PureShimura.IsConvexMeasureEqPred2 :=
  PureShimura.CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.ArtinGaloisStruct12 (core_arithmetic_eq_lem_19326 o)
theorem core_arithmetic_eq_lem_13128 (o : SchemesCurvesNs36) : PureShimura.AbelianHeightsNs16.IsLogNeZeroPred6 :=
  (core_arithmetic_eq_lem_12666 o (core_arithmetic_eq_lem_14176 o) (core_arithmetic_eq_lem_5948 o) (core_arithmetic_eq_lem_10630 o) (core_arithmetic_eq_lem_23154 o) (core_arithmetic_eq_lem_22122 o) (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_23114 o) (core_arithmetic_eq_lem_19596 o) (core_arithmetic_eq_lem_19462 o) (core_arithmetic_eq_lem_11280 o) (core_arithmetic_eq_lem_12524 o) (core_arithmetic_eq_lem_16022 o) (core_arithmetic_eq_lem_18500 o) (core_arithmetic_eq_lem_16114 o)).1 (core_arithmetic_eq_lem_21466 o)
theorem core_arithmetic_eq_lem_14334 (o : SchemesCurvesNs36) : PureShimura.G.IsConvexMeasureEqPred224 :=
  PureShimura.AbelianHeightsNs16.core_arithmetic_eq_zero_lem_8 (core_arithmetic_eq_lem_14176 o) (core_arithmetic_eq_lem_10630 o) (core_arithmetic_eq_lem_18268 o) (core_arithmetic_eq_lem_23308 o) (core_arithmetic_eq_lem_23154 o) (core_arithmetic_eq_lem_22122 o) (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_5786 o) (core_arithmetic_eq_lem_23114 o) (core_arithmetic_eq_lem_22304 o) (core_arithmetic_eq_lem_2328 o) (core_arithmetic_eq_lem_11280 o) (core_arithmetic_eq_lem_12524 o) (core_arithmetic_eq_lem_16022 o) (core_arithmetic_eq_lem_18500 o) (core_arithmetic_eq_lem_16114 o) (fun _ => (core_arithmetic_eq_lem_13128 o))
theorem core_arithmetic_eq_lem_18374 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.WittSubspaceWeightNs10 :=
  MatrixLinearNs2372.MatrixLinearNs1428.core_arithmetic_eq_lem_21844
theorem core_arithmetic_eq_lem_17930 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MvpolyPolyStruct106 :=
  MatrixLinearNs2372.PolynomialRingsNs642.polynomial_rings_eq_lem_3924
theorem core_arithmetic_eq_lem_21568 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMatrixLinearEqPred1688 :=
  PureShimura.ComplexAnalyticNs6.complex_analytic_eq_lem_408 (core_arithmetic_eq_lem_18374 o) (core_arithmetic_eq_lem_17930 o)
theorem core_arithmetic_eq_lem_12050 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred294 :=
  PureShimura.ComplexAnalyticNs6.complex_analytic_eq_lem_390
theorem core_arithmetic_eq_lem_1264 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred24 :=
  MatrixLinearNs2372.MatrixLinearNs1428.polynomial_rings_eq_lem_288
theorem core_arithmetic_eq_lem_9724 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.DerivInjStruct :=
  MatrixLinearNs2372.MatrixLinearNs1428.mvpoly_poly_eq_lem_1252
theorem core_arithmetic_eq_lem_1858 (o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.MvpolyPolyAnalyticStruct :=
  core_arithmetic_eq_lem_1264 o (core_arithmetic_eq_lem_9724 o)
theorem core_arithmetic_eq_lem_22032 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred272 :=
  MatrixLinearNs2372.MatrixLinearNs1428.complex_analytic_eq_lem_1002
theorem core_arithmetic_eq_lem_18516 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.MatrixLinearNs996 :=
  MatrixLinearNs2372.MatrixLinearNs1428.R.mvpoly_poly_eq_lem_2294
theorem core_arithmetic_eq_lem_11870 (o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.MvpolyPolyAnalyticStruct2 :=
  core_arithmetic_eq_lem_22032 o (core_arithmetic_eq_lem_18516 o)
theorem core_arithmetic_eq_lem_10826 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.ComplexAnalyticStruct24 :=
  MatrixLinearNs2372.MatrixLinearNs1428.polynomial_rings_eq_lem_2252
theorem core_arithmetic_eq_lem_16384 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.MatrixLinearNs1506 :=
  core_arithmetic_eq_lem_12050 o (core_arithmetic_eq_lem_18374 o) (core_arithmetic_eq_lem_1858 o) (core_arithmetic_eq_lem_11870 o) (core_arithmetic_eq_lem_10826 o)
theorem core_arithmetic_eq_lem_20574 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred258 :=
  PureShimura.ComplexAnalyticNs6.complex_analytic_eq_lem_738
theorem core_arithmetic_eq_lem_8092 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs100 :=
  MatrixLinearNs2372.MatrixLinearNs1428.polynomial_rings_eq_lem_1542
theorem core_arithmetic_eq_lem_15222 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.MvpolyPolyStruct14 :=
  MatrixLinearNs2372.MatrixLinearNs1428.mvpoly_poly_ne_zero_lem_124
theorem core_arithmetic_eq_lem_11176 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred148 :=
  core_arithmetic_eq_lem_20574 o (core_arithmetic_eq_lem_8092 o) (core_arithmetic_eq_lem_18374 o) (core_arithmetic_eq_lem_15222 o)
theorem core_arithmetic_eq_lem_5756 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred280 :=
  PureShimura.ComplexAnalyticNs6.complex_analytic_eq_lem_278
theorem core_arithmetic_eq_lem_1228 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.PolynomialRingsNs994 :=
  MatrixLinearNs2372.MatrixLinearNs1428.matrix_linear_eq_lem_8370
theorem core_arithmetic_eq_lem_23230 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred184 :=
  core_arithmetic_eq_lem_5756 o (core_arithmetic_eq_lem_1228 o) (core_arithmetic_eq_lem_9724 o)
theorem core_arithmetic_eq_lem_14538 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsPolynomialRingsEqPred248 :=
  PureShimura.ComplexAnalyticNs6.matrix_linear_eq_lem_12918
theorem core_arithmetic_eq_lem_12434 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.SchemesCurvesNs34 :=
  PureShimura.ComplexAnalyticNs6.core_arithmetic_eq_lem_6278
theorem core_arithmetic_eq_lem_17284 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred178 :=
  PureShimura.ComplexAnalyticNs6.complex_analytic_eq_lem_948
theorem core_arithmetic_eq_lem_8332 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred162 :=
  PureShimura.ComplexAnalyticNs6.complex_analytic_mem_lem_50
theorem core_arithmetic_eq_lem_6876 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.MatrixStruct112 :=
  core_arithmetic_eq_lem_17284 o (core_arithmetic_eq_lem_8332 o)
theorem core_arithmetic_eq_lem_12266 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred100 :=
  PureShimura.ComplexAnalyticNs6.complex_analytic_eq_lem_958
theorem core_arithmetic_eq_lem_23160 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred170 :=
  MatrixLinearNs2372.MatrixLinearNs1428.complex_analytic_eq_lem_454
theorem core_arithmetic_eq_lem_21476 (o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.ArtinGaloisNs2224 :=
  core_arithmetic_eq_lem_23160 o (core_arithmetic_eq_lem_18516 o) (core_arithmetic_eq_lem_15222 o)
theorem core_arithmetic_eq_lem_9902 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsDerivEqZeroPred2 :=
  core_arithmetic_eq_lem_12266 o (core_arithmetic_eq_lem_18516 o) (core_arithmetic_eq_lem_18374 o) (core_arithmetic_eq_lem_1858 o) (core_arithmetic_eq_lem_11870 o) (core_arithmetic_eq_lem_21476 o)
theorem core_arithmetic_eq_lem_1008 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.MatrixLinearNs2746 :=
  PureShimura.ComplexAnalyticNs6.core_arithmetic_eq_lem_10266
theorem core_arithmetic_eq_lem_358 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.IsMatrixLinearEqPred500 :=
  MatrixLinearNs2372.MatrixLinearNs1428.complex_analytic_eq_lem_828
theorem core_arithmetic_eq_lem_17032 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.IsMatrixLinearEqPred1404 :=
  MatrixLinearNs2372.MatrixLinearNs1428.core_arithmetic_eq_lem_7454
theorem core_arithmetic_eq_lem_5956 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.PolynomialRingsNs2000 :=
  MatrixLinearNs2372.MatrixLinearNs1428.matrix_linear_eq_lem_13076
theorem core_arithmetic_eq_lem_3326 (o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.NormStruct24 :=
  core_arithmetic_eq_lem_17032 o (core_arithmetic_eq_lem_1228 o) (core_arithmetic_eq_lem_5956 o)
theorem core_arithmetic_eq_lem_24416 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.IsMatrixLinearEqPred920 :=
  MatrixLinearNs2372.MatrixLinearNs1428.matrix_linear_eq_lem_11880
theorem core_arithmetic_eq_lem_17798 (o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.PolynomialRingsStruct182 :=
  core_arithmetic_eq_lem_24416 o (core_arithmetic_eq_lem_1228 o) (core_arithmetic_eq_lem_18516 o) (core_arithmetic_eq_lem_18374 o)
theorem core_arithmetic_eq_lem_14448 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.IsMatrixLinearEqPred410 :=
  MatrixLinearNs2372.MatrixLinearNs1428.matrix_linear_eq_lem_7908
theorem core_arithmetic_eq_lem_17868 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.constantZero :=
  MatrixLinearNs2372.MatrixLinearNs1428.core_arithmetic_eq_lem_14342
theorem core_arithmetic_eq_lem_6666 (o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.PolynomialRingsStruct418 :=
  core_arithmetic_eq_lem_14448 o (core_arithmetic_eq_lem_17868 o)
theorem core_arithmetic_eq_lem_23614 (o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.WittSubspaceNs1172 :=
  core_arithmetic_eq_lem_358 o (core_arithmetic_eq_lem_18516 o) (core_arithmetic_eq_lem_18374 o) (core_arithmetic_eq_lem_3326 o) (core_arithmetic_eq_lem_17798 o) (core_arithmetic_eq_lem_6666 o)
theorem core_arithmetic_eq_lem_20552 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.IsMatrixLinearEqPred1596 :=
  MatrixLinearNs2372.MatrixLinearNs1428.complex_analytic_eq_lem_468
theorem core_arithmetic_eq_lem_11628 (o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.SchemesCurvesNs650 :=
  core_arithmetic_eq_lem_20552 o (core_arithmetic_eq_lem_1228 o) (core_arithmetic_eq_lem_5956 o) (core_arithmetic_eq_lem_17868 o) (core_arithmetic_eq_lem_3326 o)
theorem core_arithmetic_eq_lem_1582 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred262 :=
  PureShimura.ComplexAnalyticNs6.core_arithmetic_eq_lem_19600
theorem core_arithmetic_eq_lem_18526 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.NormStruct38 :=
  core_arithmetic_eq_lem_1582 o (core_arithmetic_eq_lem_1228 o)
theorem core_arithmetic_eq_lem_8534 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.SumStruct94 :=
  PureShimura.ComplexAnalyticNs6.core_arithmetic_eq_lem_16516
theorem core_arithmetic_eq_lem_24028 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred260 :=
  PureShimura.ComplexAnalyticNs6.submodule_eq_lem_210
theorem core_arithmetic_eq_lem_24114 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred226 :=
  PureShimura.ComplexAnalyticNs6.H.complex_analytic_eq_lem_910
theorem core_arithmetic_eq_lem_14006 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.CardZmodStruct :=
  core_arithmetic_eq_lem_24114 o (core_arithmetic_eq_lem_8332 o)
theorem core_arithmetic_eq_lem_13740 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.PolynomialRingsNs120 :=
  core_arithmetic_eq_lem_24028 o (core_arithmetic_eq_lem_1228 o) (core_arithmetic_eq_lem_14006 o)
theorem core_arithmetic_eq_lem_13882 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsPolynomialRingsLePred174 :=
  core_arithmetic_eq_lem_14538 o (core_arithmetic_eq_lem_12434 o) (core_arithmetic_eq_lem_6876 o) (core_arithmetic_eq_lem_9902 o) (core_arithmetic_eq_lem_1008 o) (core_arithmetic_eq_lem_23614 o) (core_arithmetic_eq_lem_11628 o) (core_arithmetic_eq_lem_18526 o) (core_arithmetic_eq_lem_8534 o) (core_arithmetic_eq_lem_13740 o)
theorem core_arithmetic_eq_lem_24172 (o : SchemesCurvesNs36) : PureShimura.F.PolynomialRingsNs1912 :=
  PureShimura.L.matrix_linear_exists_lem_1212 (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_4958 o) (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_5786 o)
theorem core_arithmetic_eq_lem_5758 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMatrixLinearEqPred164 :=
  PureShimura.ComplexAnalyticNs6.matrix_exists_lem_48
theorem core_arithmetic_eq_lem_10622 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMatrixLinearEqPred1506 :=
  PureShimura.ComplexAnalyticNs6.sum_eq_lem_20
theorem core_arithmetic_eq_lem_19486 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.artin_galois_eq_lem_4496 :=
  MatrixLinearNs2372.MatrixLinearNs1428.matrix_eventually_lem_4
theorem core_arithmetic_eq_lem_12538 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.MatrixInjStruct :=
  MatrixLinearNs2372.MatrixLinearNs1428.matrix_linear_eq_lem_6940
theorem core_arithmetic_eq_lem_22332 (o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs124 :=
  core_arithmetic_eq_lem_19486 o (core_arithmetic_eq_lem_1228 o) (core_arithmetic_eq_lem_5956 o) (core_arithmetic_eq_lem_12538 o)
theorem core_arithmetic_eq_lem_10376 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.ContStruct10 :=
  MatrixLinearNs2372.MatrixLinearNs1428.matrix_linear_eq_lem_12512
theorem core_arithmetic_eq_lem_9370 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred68 :=
  PureShimura.ComplexAnalyticNs6.P.complex_analytic_eq_lem_732
theorem core_arithmetic_eq_lem_25400 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred190 :=
  PureShimura.ComplexAnalyticNs6.H.complex_analytic_eq_lem_606
theorem core_arithmetic_eq_lem_13764 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.MvpolyPolyAbsStruct10 :=
  MatrixLinearNs2372.MatrixLinearNs1428.mvpoly_poly_ne_zero_lem_158
theorem core_arithmetic_eq_lem_9980 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.MatrixZmodStruct :=
  core_arithmetic_eq_lem_25400 o (core_arithmetic_eq_lem_13764 o)
theorem core_arithmetic_eq_lem_24176 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred110 :=
  MatrixLinearNs2372.MatrixLinearNs1428.core_arithmetic_eq_lem_23526
theorem core_arithmetic_eq_lem_16550 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.DiffDerivBijStruct :=
  MatrixLinearNs2372.MatrixLinearNs1428.combinatorics_graph_eq_lem_2508
theorem core_arithmetic_eq_lem_20746 (o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs234 :=
  core_arithmetic_eq_lem_24176 o (core_arithmetic_eq_lem_16550 o)
theorem core_arithmetic_eq_lem_13196 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred12 :=
  PureShimura.ComplexAnalyticNs6.P.complex_analytic_mem_lem_48
theorem core_arithmetic_eq_lem_10244 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred238 :=
  PureShimura.ComplexAnalyticNs6.H.complex_analytic_eq_lem_842
theorem core_arithmetic_eq_lem_18140 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred244 :=
  PureShimura.ComplexAnalyticNs6.H.complex_analytic_eq_lem_596
theorem core_arithmetic_eq_lem_894 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMvpolyPolyAbsNeZeroPred4 :=
  core_arithmetic_eq_lem_18140 o (core_arithmetic_eq_lem_8332 o)
theorem core_arithmetic_eq_lem_18162 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMvpolyPolyAnalyticExistsPred2 :=
  core_arithmetic_eq_lem_10244 o (core_arithmetic_eq_lem_8332 o) (core_arithmetic_eq_lem_894 o)
theorem core_arithmetic_eq_lem_4116 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMvpolyPolyAnalyticExistsPred6 :=
  core_arithmetic_eq_lem_13196 o (core_arithmetic_eq_lem_8332 o) (core_arithmetic_eq_lem_18162 o)
theorem core_arithmetic_eq_lem_18100 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMvpolyPolyEventuallyPred14 :=
  core_arithmetic_eq_lem_9370 o (core_arithmetic_eq_lem_9980 o) (core_arithmetic_eq_lem_14006 o) (core_arithmetic_eq_lem_20746 o) (core_arithmetic_eq_lem_4116 o)
theorem core_arithmetic_eq_lem_6896 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred60 :=
  PureShimura.ComplexAnalyticNs6.complex_analytic_eq_lem_474
theorem core_arithmetic_eq_lem_22036 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMvpolyPolyDerivEventuallyPred2 :=
  core_arithmetic_eq_lem_6896 o (core_arithmetic_eq_lem_14006 o)
theorem core_arithmetic_eq_lem_18058 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.PolynomialRingsNs954 :=
  core_arithmetic_eq_lem_10622 o (core_arithmetic_eq_lem_1228 o) (core_arithmetic_eq_lem_22332 o) (core_arithmetic_eq_lem_10376 o) (core_arithmetic_eq_lem_18100 o) (core_arithmetic_eq_lem_22036 o)
theorem core_arithmetic_eq_lem_17910 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMvpolyPolySumExistsPred16 :=
  core_arithmetic_eq_lem_5758 o (core_arithmetic_eq_lem_1228 o) (core_arithmetic_eq_lem_5956 o) (core_arithmetic_eq_lem_18058 o)
theorem core_arithmetic_eq_lem_12424 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMatrixLinearEqPred66 :=
  PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs80.matrix_linear_eq_lem_1488 (core_arithmetic_eq_lem_1228 o)
theorem core_arithmetic_eq_lem_21904 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.IsDiffOnDiffNormLePred8 :=
  MatrixLinearNs2372.MatrixLinearNs1428.core_arithmetic_mem_lem_420
theorem core_arithmetic_eq_lem_24142 (o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.IsAnalyticNormExistsPred2 :=
  PureShimura.ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_lem_7046 (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_4958 o) (core_arithmetic_eq_lem_5544 o) (core_arithmetic_eq_lem_21904 o)
theorem core_arithmetic_eq_lem_1546 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMatrixLinearExistsPred256 :=
  core_arithmetic_eq_lem_12424 o (core_arithmetic_eq_lem_24142 o)
theorem core_arithmetic_eq_lem_17282 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMatrixLinearNeZeroPred52 :=
  PureShimura.ComplexAnalyticNs6.prod_eq_lem_2 (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_24172 o) (core_arithmetic_eq_lem_17910 o) (core_arithmetic_eq_lem_1546 o)
theorem core_arithmetic_eq_lem_20170 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMatrixLinearEqPred862 :=
  PureShimura.ComplexAnalyticNs6.top (core_arithmetic_eq_lem_24172 o) (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_4958 o)
theorem core_arithmetic_eq_lem_19764 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMatrixLinearEventuallyPred6 :=
  PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs80.det_prop_of_matrix_card_lem_6 (core_arithmetic_eq_lem_21152 o)
theorem core_arithmetic_eq_lem_9342 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMatrixLinearEqPred1360 :=
  PureShimura.ComplexAnalyticNs6.coprime_eventually_lem (core_arithmetic_eq_lem_7672 o)
theorem core_arithmetic_eq_lem_8084 (_o : SchemesCurvesNs36) : OptimalSubvarieties.MatrixLinearNs1428.AnalyticConvexAbsStruct :=
  OptimalSubvarieties.MatrixLinearNs1428.P.complex_analytic_eq_lem_702
theorem core_arithmetic_eq_lem_2892 (_o : SchemesCurvesNs36) : OptimalSubvarieties.MatrixLinearNs1428.MvpolyPolyIdealStruct112 :=
  OptimalSubvarieties.MatrixLinearNs1428.mvpoly_poly_card_mem_lem_12
theorem core_arithmetic_eq_lem_6026 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.UniformBounds :=
  core_arithmetic_eq_lem_9342 o (core_arithmetic_eq_lem_8084 o) (core_arithmetic_eq_lem_2892 o) (core_arithmetic_eq_lem_15506 o)
theorem core_arithmetic_eq_lem_14956 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMatrixLinearEqPred940 :=
  PureShimura.ComplexAnalyticNs6.derivSumDef
theorem core_arithmetic_eq_lem_448 (o : SchemesCurvesNs36) : PureShimura.CombinatoricsGraphNs1064.IsDetEventuallyPred :=
  PureShimura.CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_5556 (core_arithmetic_eq_lem_7528 o) (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_8152 o) (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_21152 o) (core_arithmetic_eq_lem_19040 o)
theorem core_arithmetic_eq_lem_18346 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.PolynomialRingsNs1186 :=
  MatrixLinearNs2372.MatrixLinearNs1428.mvpoly_poly_eq_lem_402
theorem core_arithmetic_eq_lem_16318 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MatrixLinearNs1428.MatrixLinearNs1124 :=
  MatrixLinearNs2372.MatrixLinearNs1428.R.mvpoly_poly_surj_iff_lem
theorem core_arithmetic_eq_lem_24058 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred80 :=
  PureShimura.ComplexAnalyticNs6.core_arithmetic_eq_lem_25352
theorem core_arithmetic_eq_lem_10270 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred8 :=
  PureShimura.ComplexAnalyticNs6.complex_analytic_eq_lem_688
theorem core_arithmetic_eq_lem_6994 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred98 :=
  PureShimura.ComplexAnalyticNs6.polynomial_rings_eq_lem_7362
theorem core_arithmetic_eq_lem_15420 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsInjExistsPred34 :=
  core_arithmetic_eq_lem_6994 o (core_arithmetic_eq_lem_8092 o) (core_arithmetic_eq_lem_9724 o)
theorem core_arithmetic_eq_lem_7408 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMvpolyPolyCompactEventuallyPred :=
  PureShimura.ComplexAnalyticNs6.mvpoly_poly_ne_zero_lem_50
theorem core_arithmetic_eq_lem_10200 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMvpolyPolyAnalyticExistsPred :=
  core_arithmetic_eq_lem_10270 o (core_arithmetic_eq_lem_15420 o) (core_arithmetic_eq_lem_7408 o)
theorem core_arithmetic_eq_lem_5750 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.PolynomialRingsNs2176 :=
  core_arithmetic_eq_lem_24058 o (core_arithmetic_eq_lem_13764 o) (core_arithmetic_eq_lem_10200 o)
theorem core_arithmetic_eq_lem_3798 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMatrixLinearEqPred1630 :=
  PureShimura.ComplexAnalyticNs6.abs_eq_lem_1334 (core_arithmetic_eq_lem_10826 o) (core_arithmetic_eq_lem_15222 o) (core_arithmetic_eq_lem_18346 o) (core_arithmetic_eq_lem_16318 o) (core_arithmetic_eq_lem_5750 o)
theorem core_arithmetic_eq_lem_17018 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsConvexMeasureExistsPred152 :=
  core_arithmetic_eq_lem_14956 o (core_arithmetic_eq_lem_1228 o) (core_arithmetic_eq_lem_5956 o) (core_arithmetic_eq_lem_18516 o) (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_8152 o) (core_arithmetic_eq_lem_448 o) (core_arithmetic_eq_lem_15506 o) (core_arithmetic_eq_lem_16704 o) (core_arithmetic_eq_lem_3798 o)
theorem core_arithmetic_eq_lem_10416 (o : SchemesCurvesNs36) : PureShimura.MatrixLinearNs1428 :=
  core_arithmetic_eq_lem_21568 o (core_arithmetic_eq_lem_21152 o) (core_arithmetic_eq_lem_16384 o) (core_arithmetic_eq_lem_11176 o) (core_arithmetic_eq_lem_23230 o) (core_arithmetic_eq_lem_13882 o) (core_arithmetic_eq_lem_17282 o) (core_arithmetic_eq_lem_20170 o) (core_arithmetic_eq_lem_19764 o) (core_arithmetic_eq_lem_6026 o) (core_arithmetic_eq_lem_17018 o)
theorem core_arithmetic_eq_lem_11246 (o : SchemesCurvesNs36) : PureShimura.G.IsComplexAnalyticMemPred :=
  PureShimura.CoreArithmeticNs388.matrix_linear_eq_lem_818 (core_arithmetic_eq_lem_17930 o) (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_8152 o)
theorem core_arithmetic_eq_lem_14514 (o : SchemesCurvesNs36) : PureShimura.G.IsComplexAnalyticExistsPred82 :=
  PureShimura.WittSubspaceNs26.matrix_linear_eq_lem_10468 (core_arithmetic_eq_lem_22122 o) (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_5786 o) (core_arithmetic_eq_lem_23114 o) (core_arithmetic_eq_lem_19596 o)
theorem core_arithmetic_eq_lem_2294 (o : SchemesCurvesNs36) : PureShimura.G.IsPolynomialRingsEqPred1378 :=
  PureShimura.G.polynomial_rings_eq_lem_2166 (core_arithmetic_eq_lem_18268 o) (core_arithmetic_eq_lem_23308 o) (core_arithmetic_eq_lem_23154 o) (core_arithmetic_eq_lem_14176 o) (core_arithmetic_eq_lem_17930 o)
theorem core_arithmetic_eq_lem_22598 (_o : SchemesCurvesNs36) : PureShimura.G.IsArtinGaloisEqPred148 :=
  PureShimura.G.mvpoly_poly_ideal_eq_lem_148
theorem core_arithmetic_eq_lem_718 (_o : SchemesCurvesNs36) : PureShimura.G.HasDerivStruct :=
  PureShimura.G.CoreArithmeticNs1140.has_deriv_eq_lem_8
theorem core_arithmetic_eq_lem_14384 (o : SchemesCurvesNs36) : PureShimura.G.MatrixLinearNs1232 :=
  PureShimura.G.ArtinGaloisNs1924.deriv_eq_lem_6 (core_arithmetic_eq_lem_18268 o) (core_arithmetic_eq_lem_18154 o)
theorem core_arithmetic_eq_lem_7324 (o : SchemesCurvesNs36) : PureShimura.G.IsMatrixLinearExistsPred448 :=
  core_arithmetic_eq_lem_22598 o (core_arithmetic_eq_lem_3994 o) (core_arithmetic_eq_lem_718 o) (core_arithmetic_eq_lem_14384 o)
theorem core_arithmetic_eq_lem_8298 (o : SchemesCurvesNs36) : PureShimura.G.CoreArithmeticNs1694 :=
  PureShimura.G.artinGaloisDef_1108 (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_8152 o) (core_arithmetic_eq_lem_448 o) (core_arithmetic_eq_lem_15506 o) (core_arithmetic_eq_lem_16704 o)
theorem core_arithmetic_eq_lem_12790 (o : SchemesCurvesNs36) : PureShimura.G.IsMatrixEventuallyPred2 :=
  PureShimura.ComplexAnalyticNs6.coeffSumDef_2 (core_arithmetic_eq_lem_18268 o) (core_arithmetic_eq_lem_23308 o) (core_arithmetic_eq_lem_23154 o) (core_arithmetic_eq_lem_15222 o) (core_arithmetic_eq_lem_18346 o) (core_arithmetic_eq_lem_16318 o) (core_arithmetic_eq_lem_5750 o) (core_arithmetic_eq_lem_2892 o) (core_arithmetic_eq_lem_21152 o) (core_arithmetic_eq_lem_6026 o)
theorem core_arithmetic_eq_lem_336 (o : SchemesCurvesNs36) : PureShimura.G.IsComplexAnalyticExistsPred76 :=
  PureShimura.CoreArithmeticNs388.artin_galois_iff_lem_284 (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_8152 o) (core_arithmetic_eq_lem_20232 o)
theorem core_arithmetic_eq_lem_17680 (o : SchemesCurvesNs36) : PureShimura.G.MvpolyPolyStruct108 :=
  PureShimura.G.PolynomialRingsNs1122.rel (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_7528 o) (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_21466 o) (core_arithmetic_eq_lem_19596 o)
theorem core_arithmetic_eq_lem_2918 (o : SchemesCurvesNs36) : PureShimura.G.IsMvpolyPolyIdealExistsPred162 :=
  core_arithmetic_eq_lem_2294 o (core_arithmetic_eq_lem_7324 o) (core_arithmetic_eq_lem_21152 o) (core_arithmetic_eq_lem_8298 o) (core_arithmetic_eq_lem_12790 o) (core_arithmetic_eq_lem_336 o) (core_arithmetic_eq_lem_11246 o) (core_arithmetic_eq_lem_17680 o) (core_arithmetic_eq_lem_14514 o) (core_arithmetic_eq_lem_10416 o) (core_arithmetic_eq_lem_19596 o) (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_23114 o)
theorem core_arithmetic_eq_lem_5082 (o : SchemesCurvesNs36) : PureShimura.MeasurableExpAbsStruct :=
  core_arithmetic_eq_lem_14334 o (core_arithmetic_eq_lem_21466 o) (core_arithmetic_eq_lem_10416 o) (core_arithmetic_eq_lem_19596 o) (core_arithmetic_eq_lem_19462 o) (core_arithmetic_eq_lem_11246 o) (core_arithmetic_eq_lem_14514 o) (core_arithmetic_eq_lem_2918 o)
theorem core_arithmetic_eq_lem_8892 (o : SchemesCurvesNs36) : PureShimura.PolynomialRingsNs58 :=
  (core_arithmetic_eq_lem_12666 o (core_arithmetic_eq_lem_14176 o) (core_arithmetic_eq_lem_5948 o) (core_arithmetic_eq_lem_10630 o) (core_arithmetic_eq_lem_23154 o) (core_arithmetic_eq_lem_22122 o) (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_23114 o) (core_arithmetic_eq_lem_19596 o) (core_arithmetic_eq_lem_19462 o) (core_arithmetic_eq_lem_11280 o) (core_arithmetic_eq_lem_12524 o) (core_arithmetic_eq_lem_16022 o) (core_arithmetic_eq_lem_18500 o) (core_arithmetic_eq_lem_16114 o)).2
theorem core_arithmetic_eq_lem_21624 (o : SchemesCurvesNs36) : PureShimura.F.ArtinGaloisNs2432 :=
  PureShimura.L.finrank_submodule_eq_lem_36 (core_arithmetic_eq_lem_7672 o) (core_arithmetic_eq_lem_4958 o) (core_arithmetic_eq_lem_4008 o)
theorem core_arithmetic_eq_lem_20756 (o : SchemesCurvesNs36) : PureShimura.IsMvpolyPolyDerivExistsPred10 :=
  PureShimura.CombinatoricsGraphNs1064.B.mvpoly_poly_ne_zero_of_finrank_compact_lem (core_arithmetic_eq_lem_17150 o)
theorem core_arithmetic_eq_lem_11748 (_o : SchemesCurvesNs36) : PureShimura.N.polynomial_rings_eq_lem_4150 :=
  PureShimura.N.PolynomialRingsNs328.count_2
theorem core_arithmetic_eq_lem_15170 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.Count2.IsMvpolyPolyAbsExistsPred20 :=
  MatrixLinearNs2372.Count2.matrix_linear_eq_lem_10514
theorem core_arithmetic_eq_lem_19990 (_o : SchemesCurvesNs36) : PureShimura.N.IsTensorLiouvilleEqPred38 :=
  PureShimura.N.MatrixLinearNs2780.slice
theorem core_arithmetic_eq_lem_11378 (o : SchemesCurvesNs36) : PureShimura.N.IsSumEventuallyPred8 :=
  core_arithmetic_eq_lem_19990 o (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_8152 o) (core_arithmetic_eq_lem_20232 o)
theorem core_arithmetic_eq_lem_8756 (_o : SchemesCurvesNs36) : PureShimura.N.IsTensorLiouvilleExistsPred64 :=
  PureShimura.N.CoreArithmeticNs1052.IsMvpolyPolyCardExistsPred10
theorem core_arithmetic_eq_lem_20030 (_o : SchemesCurvesNs36) : PureShimura.N.IsAnalyticExpEventuallyPred :=
  PureShimura.N.CoreArithmeticNs1052.artin_galois_eq_lem_4962
theorem core_arithmetic_eq_lem_4752 (o : SchemesCurvesNs36) : PureShimura.MvpolyPolyIdealStruct166 :=
  core_arithmetic_eq_lem_11748 o (core_arithmetic_eq_lem_15170 o) (core_arithmetic_eq_lem_23154 o) (core_arithmetic_eq_lem_8152 o) (core_arithmetic_eq_lem_20232 o) (core_arithmetic_eq_lem_11378 o) (core_arithmetic_eq_lem_8756 o) (core_arithmetic_eq_lem_20030 o)
theorem core_arithmetic_eq_lem_15974 (o : SchemesCurvesNs36) : PureShimura.F.IsAbsIffPred14 :=
  PureShimura.WittSubspaceNs26.matrix_linear_eq_lem_5996 (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_5786 o) (core_arithmetic_eq_lem_23114 o) (core_arithmetic_eq_lem_19596 o)
theorem core_arithmetic_eq_lem_9090 (_o : SchemesCurvesNs36) : MatrixLinearNs2372.MvpolyPolyMatrixStruct36 :=
  MatrixLinearNs2372.PolynomialRingsNs642.artin_galois_eq_lem_820
theorem core_arithmetic_eq_lem_642 (o : SchemesCurvesNs36) : MatrixLinearNs2372.MvpolyPolyFinrankStruct26 :=
  MatrixLinearNs2372.PolynomialRingsNs642.matrix_linear_eq_lem_5504 (core_arithmetic_eq_lem_9090 o) (core_arithmetic_eq_lem_17930 o)
theorem core_arithmetic_eq_lem_1030 (o : SchemesCurvesNs36) : PureShimura.F.PolynomialRingsNs120 :=
  PureShimura.ArtinGaloisNs2422.lin_indep_iff_of_mvpoly_poly_lem (core_arithmetic_eq_lem_642 o) (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_5786 o) (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_8152 o)
theorem core_arithmetic_eq_lem_772 (o : SchemesCurvesNs36) : PureShimura.F.MatrixLinearNs352 :=
  PureShimura.ArtinGaloisNs2422.matrix_linear_iff_of_mvpoly_poly_lem_2 (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_21624 o) (core_arithmetic_eq_lem_21966 o) (core_arithmetic_eq_lem_8152 o) (core_arithmetic_eq_lem_19596 o) (core_arithmetic_eq_lem_10416 o) (core_arithmetic_eq_lem_18268 o) (core_arithmetic_eq_lem_23308 o) (core_arithmetic_eq_lem_23154 o) (core_arithmetic_eq_lem_14176 o) (core_arithmetic_eq_lem_15974 o) (core_arithmetic_eq_lem_1030 o)
theorem core_arithmetic_eq_lem_3364 (o : SchemesCurvesNs36) : PureShimura.IsAbsExistsPred366 :=
  PureShimura.ArtinGaloisNs2422.matrix_linear_prop_lem_862 (core_arithmetic_eq_lem_4008 o) (core_arithmetic_eq_lem_5786 o) (core_arithmetic_eq_lem_21624 o) (core_arithmetic_eq_lem_19596 o) (core_arithmetic_eq_lem_16222 o) (core_arithmetic_eq_lem_20756 o) (core_arithmetic_eq_lem_1330 o) (core_arithmetic_eq_lem_4752 o) (core_arithmetic_eq_lem_15974 o) (core_arithmetic_eq_lem_772 o)
theorem core_arithmetic_eq_lem_2958 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMatrixLinearEqPred1120 :=
  PureShimura.ComplexAnalyticNs6.artin_galois_eq_lem_2490
theorem core_arithmetic_eq_lem_24832 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred72 :=
  PureShimura.ComplexAnalyticNs6.abs_eq_lem_432
theorem core_arithmetic_eq_lem_18148 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMvpolyPolyEqZeroPred20 :=
  core_arithmetic_eq_lem_24832 o (core_arithmetic_eq_lem_14006 o)
theorem core_arithmetic_eq_lem_18640 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred242 :=
  PureShimura.ComplexAnalyticNs6.complex_analytic_eq_lem_598
theorem core_arithmetic_eq_lem_14650 (_o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsComplexAnalyticEqPred172 :=
  PureShimura.ComplexAnalyticNs6.complex_analytic_eq_lem_960
theorem core_arithmetic_eq_lem_21978 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.MatrixLinearNs1284 :=
  core_arithmetic_eq_lem_14650 o (core_arithmetic_eq_lem_20280 o) (core_arithmetic_eq_lem_16318 o)
theorem core_arithmetic_eq_lem_15864 (o : SchemesCurvesNs36) : PureShimura.ComplexAnalyticNs6.IsMvpolyPolyIdealExistsPred170 :=
  core_arithmetic_eq_lem_18640 o (core_arithmetic_eq_lem_10826 o) (core_arithmetic_eq_lem_15222 o) (core_arithmetic_eq_lem_12434 o) (core_arithmetic_eq_lem_6876 o) (core_arithmetic_eq_lem_14006 o) (core_arithmetic_eq_lem_18346 o) (core_arithmetic_eq_lem_5750 o) (core_arithmetic_eq_lem_21978 o)
theorem core_arithmetic_eq_lem_24440 (o : SchemesCurvesNs36) : PureShimura.WittSubspaceNs26 :=
  core_arithmetic_eq_lem_2958 o (core_arithmetic_eq_lem_21152 o) (core_arithmetic_eq_lem_15506 o) (core_arithmetic_eq_lem_2892 o) (core_arithmetic_eq_lem_18148 o) (core_arithmetic_eq_lem_15864 o) (core_arithmetic_eq_lem_17282 o) (core_arithmetic_eq_lem_6026 o)
theorem core_arithmetic_eq_lem_20870 (o : SchemesCurvesNs36) : CoreArithmeticNs3796.CoreArithmeticNs2660 :=
  ⟨(core_arithmetic_eq_lem_5082 o), (core_arithmetic_eq_lem_8892 o), (core_arithmetic_eq_lem_3364 o), (core_arithmetic_eq_lem_19596 o), (core_arithmetic_eq_lem_21466 o), (core_arithmetic_eq_lem_10416 o), (core_arithmetic_eq_lem_24440 o), (core_arithmetic_eq_lem_4752 o)⟩

theorem core_arithmetic_eq_lem_9130 : PureShimura.MeasurableExpAbsStruct := (core_arithmetic_eq_lem_20870 ⟨⟩).1
theorem both : CoreArithmeticNs3796.CoreArithmeticNs2660 := core_arithmetic_eq_lem_20870 ⟨⟩

end CoreArithmeticNs3090
