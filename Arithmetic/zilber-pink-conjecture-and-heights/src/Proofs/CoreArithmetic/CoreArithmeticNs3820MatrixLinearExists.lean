import Proofs.CoreArithmetic.MatrixLinearNs1428CoreArithmeticEqPart5
import Proofs.CoreArithmetic.AMatrixLinearEq
import Proofs.ArtinGalois.ArtinGaloisNs1916FinrankExists6
import Proofs.ArtinGalois.ArtinGaloisNs1916MatrixLinearExists
import Proofs.ArtinGalois.ArtinGaloisNs1916ConvexMeasureEq
import Proofs.MatrixLinear.CArtinGaloisNs1316
import Proofs.MatrixLinear.DMatrixLinearExists
import Proofs.ComplexAnalytic.GAbsLe1194
import Proofs.ArtinGalois.MixedShimuraDerivExistsMvpoly
import Proofs.TensorLiouville.MixedShimuraArtinGaloisEq
import Proofs.CoreArithmetic.MixedShimuraPolynomialRingsEq
import Proofs.MatrixLinear.MixedShimuraMatrixLinearExists
import Proofs.MatrixLinear.MixedShimuraAbsExists138
import Proofs.MatrixLinear.MixedShimuraNormIntegralEq
import Proofs.CoreArithmetic.MixedShimuraAbs2
import Proofs.PolynomialRings.JPolynomialRingsEqPart2
import Proofs.PolynomialRings.JConvexMeasureEq
import Proofs.MatrixLinear.LMatrixLinearEq
import Proofs.CoreArithmetic.ConvexMeasureNs386AbsExists60
import Proofs.MatrixLinear.ConvexMeasureNs386MatrixLinearNs100
import Proofs.PolynomialRings.MPolynomialRingsIff
import Proofs.PolynomialRings.MMvpolyPolyMem
import Proofs.PolynomialRings.MatrixLinearNs812ProdExists32
import Proofs.PolynomialRings.MatrixLinearNs1010PolynomialRingsEqPart2
import Proofs.MatrixLinear.MatrixLinearNs1010MatrixLinear1200
import Proofs.TensorLiouville.CoreArithmeticNs3696TensorLiouvilleLe
import Proofs.ArtinGalois.CoreArithmeticNs3696MvpolyPolyIff
import Proofs.MatrixLinear.CoreArithmeticNs3696MatrixLinearExists
import Proofs.CoreArithmetic.CoreArithmeticNs3696SubmoduleEq418
import Proofs.MatrixLinear.NMatrixLinearExists
import Proofs.PolynomialRings.MatrixLinearNs746MatrixLinearLe
import Proofs.ArtinGalois.CCombinatoricsGraphLe
import Proofs.MatrixLinear.MatrixLinearNs494ExpLtPrime
import Proofs.PolynomialRings.PolynomialRingsNs1790MatrixLinearLe
import Proofs.PolynomialRings.EPolynomialRingsLt
import Proofs.ArtinGalois.CoreArithmeticCalculusNsPolynomialRingsEventually
import Proofs.ArtinGalois.ArtinGaloisNs1126CoreArithmetic1202
import Proofs.PolynomialRings.ArtinGaloisNs1126PolynomialRings22
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs800FinrankLe162
import Proofs.MatrixLinear.MatrixLinearNs2530MvpolyPolyMvpoly
import Proofs.CoreArithmetic.SPolynomialRingsNs1260
import Proofs.MatrixLinear.SchemesCurvesNs948DerivMem10
import Proofs.MatrixLinear.SMatrixLinearEqPart3
import Proofs.MatrixLinear.PolynomialRingsNs8MatrixLinearNs1060
import Proofs.MatrixLinear.MatrixLinearNs2142MatrixLinearExists
import Proofs.CoreArithmetic.ConvexMeasureNs386Surj24
import Proofs.CoreArithmetic.MatrixLinearNs2150Den
import Proofs.MatrixLinear.ScProdNeZero
import Proofs.MatrixLinear.ProjectiveVarietiesSchemesCurvesNs32
import Proofs.MatrixLinear.AbelianHeightsNs16CoreArithmeticEq
import Proofs.MatrixLinear.TMatrixLinearEqPart3
import Proofs.MatrixLinear.TMatrixLinearEqPart5
import Proofs.PolynomialRings.MatrixLinearNs2614PolynomialRingsEq

set_option autoImplicit false
set_option linter.unusedVariables false
namespace MixedShimura.CoreArithmeticNs3820
open PureShimura
structure IsMatrixLinearExistsPred618 : Prop where
theorem core_arithmetic_eq_lem_2266 (n : IsMatrixLinearExistsPred618) : IsComplexAnalyticEqPred10 :=
  MixedShimura.AbelianHeightsNs16.polynomial_rings_exists_of_prime_lem_12 core_arithmetic_eq_lem_3384
theorem core_arithmetic_eq_lem_18998 (n : IsMatrixLinearExistsPred618) : IsAbsIffPred12 :=
  MixedShimura.D.convex_measure_eq_lem_2560 core_arithmetic_eq_lem_3384
theorem core_arithmetic_eq_lem_20220 (n : IsMatrixLinearExistsPred618) : IsComplexAnalyticExistsPred34 :=
  MixedShimura.D.poly_exists_lem_24 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 core_arithmetic_eq_lem_14936 (core_arithmetic_eq_lem_18998 n)
theorem core_arithmetic_eq_lem_5860 (n : IsMatrixLinearExistsPred618) : IsFinrankIffPred4 :=
  MixedShimura.L.matrix_linear_eq_lem_12872 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_18998 n)
theorem core_arithmetic_eq_lem_5258 (n : IsMatrixLinearExistsPred618) : IsArtinGaloisIffPred40 :=
  MixedShimura.M.polynomial_rings_eq_lem_1796 core_arithmetic_eq_lem_3384
theorem core_arithmetic_eq_lem_10562 (n : IsMatrixLinearExistsPred618) : matrix_linear_eq_lem_1086 :=
  MixedShimura.MatrixLinearNs1010.artin_galois_mem_lem_454 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_5258 n)
theorem core_arithmetic_eq_lem_5408 (n : IsMatrixLinearExistsPred618) : IsAnalyticConvexDetIffPred :=
  MixedShimura.ConvexMeasureNs386.matrix_linear_eq_lem_11318 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_18998 n)
theorem core_arithmetic_eq_lem_4648 (n : IsMatrixLinearExistsPred618) : IsWittSubspaceIffPred12 :=
  MixedShimura.M.polynomial_rings_eq_lem_5372 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802
theorem core_arithmetic_eq_lem_5666 (n : IsMatrixLinearExistsPred618) : IsCompactClosedAbsExistsPred :=
  MixedShimura.ConvexMeasureNs386.core_arithmetic_eq_lem_11252 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_20220 n)
theorem core_arithmetic_eq_lem_22610 (n : IsMatrixLinearExistsPred618) : IsAbsMemPred24 :=
  MixedShimura.MatrixLinearNs228.schemes_curves_prop_of_mvpoly_poly_lem_68 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 core_arithmetic_eq_lem_14936 (CoreArithmeticNs1846.core_arithmetic_eq_lem_12026 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_4004 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_16212 ⟨⟩) (MatrixLinearNs642.MatrixLinearNs1470.matrixLinearDef_1116 CoreArithmeticNs2352.matrix_linear_nonempty_lem_12 CoreArithmeticNs2352.combinatorics_graph_eq_lem_462)
theorem core_arithmetic_eq_lem_8406 (n : IsMatrixLinearExistsPred618) : IsWittSubspaceEqPred1074 :=
  OptimalSubvarieties.MatrixLinearNs2614.polynomial_rings_eq_lem_1206 core_arithmetic_eq_lem_3384
theorem core_arithmetic_eq_lem_1720 (n : IsMatrixLinearExistsPred618) : IsWittSubspaceExistsPred286 :=
  MixedShimura.MatrixLinearNs1010.polynomial_rings_eq_lem_7078 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_18998 n) (core_arithmetic_eq_lem_5860 n) (core_arithmetic_eq_lem_5408 n) (core_arithmetic_eq_lem_4648 n) (core_arithmetic_eq_lem_22610 n) (core_arithmetic_eq_lem_8406 n)
theorem core_arithmetic_eq_lem_10764 (n : IsMatrixLinearExistsPred618) : IsMatrixLinearEqPred1630 :=
  (core_arithmetic_eq_lem_10562 n) (core_arithmetic_eq_lem_20220 n) (core_arithmetic_eq_lem_5860 n) (core_arithmetic_eq_lem_5408 n) (core_arithmetic_eq_lem_4648 n) (core_arithmetic_eq_lem_5666 n) (core_arithmetic_eq_lem_1720 n)
theorem core_arithmetic_eq_lem_19540 (n : IsMatrixLinearExistsPred618) : IsMvpolyPolyMatrixExistsPred34 :=
  MixedShimura.MatrixLinearNs1010.polynomial_rings_eq_lem_5488 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_20220 n) (core_arithmetic_eq_lem_5860 n) (core_arithmetic_eq_lem_5258 n) (core_arithmetic_eq_lem_10764 n)
theorem core_arithmetic_eq_lem_8658 (n : IsMatrixLinearExistsPred618) : IsComplexAnalyticExistsPred32 :=
  MixedShimura.S.matrix_linear_eq_lem_4154 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_14936
theorem core_arithmetic_eq_lem_19612 (n : IsMatrixLinearExistsPred618) : MatrixLinearNs1186 :=
  MixedShimura.MatrixLinearNs2142.norm_exists_of_val_lem core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_5860 n)
theorem core_arithmetic_eq_lem_10918 (n : IsMatrixLinearExistsPred618) : IsArtinGaloisExistsPred448 :=
  MixedShimura.S.polynomial_rings_eq_lem_90 
theorem core_arithmetic_eq_lem_14128 (n : IsMatrixLinearExistsPred618) : IsSubmoduleExistsPred64 :=
  MixedShimura.S.SchemesCurvesNs948.matrix_linear_mem_lem_714 
theorem core_arithmetic_eq_lem_5534 (n : IsMatrixLinearExistsPred618) : IsComplexAnalyticIffPred12 :=
  MixedShimura.PolynomialRingsNs8.matrix_linear_eq_lem_7258 (CoreArithmeticNs432.core_arithmetic_eq_lem_7528 ⟨⟩) (core_arithmetic_eq_lem_14128 n) (core_arithmetic_eq_lem_10918 n)
theorem core_arithmetic_eq_lem_910 (n : IsMatrixLinearExistsPred618) : IsMatrixLinearExistsPred648 :=
  MixedShimura.ProjectiveVarieties.combinatorics_graph_eq_lem_20 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802
theorem core_arithmetic_eq_lem_698 (n : IsMatrixLinearExistsPred618) : IsMatrixExistsPred140 :=
  MixedShimura.MatrixLinearNs746.core_arithmetic_eq_lem_3772 (core_arithmetic_eq_lem_10918 n) core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802
theorem core_arithmetic_eq_lem_17000 (n : IsMatrixLinearExistsPred618) : MvpolyPolyStruct118 :=
  MixedShimura.MatrixLinearNs2150.den core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_10918 n)
theorem core_arithmetic_eq_lem_9232 (n : IsMatrixLinearExistsPred618) : ArtinGaloisStruct624 :=
  MixedShimura.MatrixLinearNs2150.polynomial_rings_eq_lem_3638 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_10918 n)
theorem core_arithmetic_eq_lem_24802 (n : IsMatrixLinearExistsPred618) : IsNormAbsSumExistsPred2 :=
  MixedShimura.MatrixLinearNs2150.matrix_linear_mem_lem_2748 core_arithmetic_eq_lem_3384 (core_arithmetic_eq_lem_10918 n)
theorem core_arithmetic_eq_lem_21736 (n : IsMatrixLinearExistsPred618) : IsWittSubspaceEqPred1246 :=
  MixedShimura.ConvexMeasureNs386.core_arithmetic_eq_lem_23098 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_18998 n) (core_arithmetic_eq_lem_20220 n) (core_arithmetic_eq_lem_5666 n) (core_arithmetic_eq_lem_5258 n) (core_arithmetic_eq_lem_4648 n) (core_arithmetic_eq_lem_10764 n) (core_arithmetic_eq_lem_19612 n) (core_arithmetic_eq_lem_10918 n) (core_arithmetic_eq_lem_5534 n) (core_arithmetic_eq_lem_17000 n) (core_arithmetic_eq_lem_9232 n) (core_arithmetic_eq_lem_24802 n)
theorem core_arithmetic_eq_lem_14722 (n : IsMatrixLinearExistsPred618) : IsComplexAnalyticEqPred336 :=
  MixedShimura.Sc.matrix_linear_eq_lem_11734 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (ConvexMeasureNs386.surjDef_24 core_arithmetic_eq_lem_3384) (core_arithmetic_eq_lem_18998 n) (core_arithmetic_eq_lem_20220 n) (core_arithmetic_eq_lem_5666 n) (core_arithmetic_eq_lem_4648 n) (core_arithmetic_eq_lem_10764 n) (core_arithmetic_eq_lem_10918 n) (core_arithmetic_eq_lem_910 n) (core_arithmetic_eq_lem_17000 n) (core_arithmetic_eq_lem_9232 n) (core_arithmetic_eq_lem_24802 n) (core_arithmetic_eq_lem_5534 n) (core_arithmetic_eq_lem_8658 n) (core_arithmetic_eq_lem_19612 n)
theorem core_arithmetic_eq_lem_11016 (n : IsMatrixLinearExistsPred618) : IsMatrixLinearEqPred2018 :=
  MixedShimura.CoreArithmeticNs3696.core_arithmetic_eq_lem_15400 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802
theorem core_arithmetic_eq_lem_19792 (n : IsMatrixLinearExistsPred618) : IsComplexAnalyticExistsPred22 :=
  MixedShimura.D.coreArithmeticDef_1350 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 core_arithmetic_eq_lem_14936
theorem core_arithmetic_eq_lem_4066 (n : IsMatrixLinearExistsPred618) : IsAnalyticEventuallyPred :=
  MixedShimura.ConvexMeasureNs386.matrix_linear_eq_lem_12704 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_18998 n)
theorem core_arithmetic_eq_lem_19066 (n : IsMatrixLinearExistsPred618) : IsComplexAnalyticExistsPred72 :=
  MixedShimura.L.matrix_linear_eq_lem_5652 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802
theorem core_arithmetic_eq_lem_16426 (n : IsMatrixLinearExistsPred618) : IsAbsMemPred50 :=
  MixedShimura.MatrixLinearNs1010.matrix_linear_eq_lem_4922 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_18998 n)
theorem core_arithmetic_eq_lem_2702 (n : IsMatrixLinearExistsPred618) : IsComplexAnalyticLtPred4 :=
  MixedShimura.CoreArithmeticNs3696.matrix_linear_eq_lem_9136 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 core_arithmetic_eq_lem_14936
theorem core_arithmetic_eq_lem_23560 (n : IsMatrixLinearExistsPred618) : ∀ S, IsWittSubspaceExistsPred40 S :=
  fun S => MixedShimura.CoreArithmeticNs3696.matrix_linear_eq_lem_6474 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_14936 S
theorem core_arithmetic_eq_lem_8466 (n : IsMatrixLinearExistsPred618) : ∀ S, IsArtinGaloisExistsPred122 S :=
  fun S => (core_arithmetic_eq_lem_11016 n) core_arithmetic_eq_lem_14936.conj (core_arithmetic_eq_lem_20220 n) (core_arithmetic_eq_lem_19792 n) (core_arithmetic_eq_lem_5860 n) (core_arithmetic_eq_lem_5408 n) (core_arithmetic_eq_lem_4066 n) (core_arithmetic_eq_lem_19066 n) (core_arithmetic_eq_lem_5258 n) (core_arithmetic_eq_lem_4648 n) (core_arithmetic_eq_lem_10764 n) (core_arithmetic_eq_lem_16426 n) (core_arithmetic_eq_lem_2702 n) S ((core_arithmetic_eq_lem_23560 n) S)
theorem core_arithmetic_eq_lem_14770 (n : IsMatrixLinearExistsPred618) : IsArtinGaloisExistsPred162 :=
  (core_arithmetic_eq_lem_2266 n) core_arithmetic_eq_lem_4802.base (core_arithmetic_eq_lem_20220 n) (core_arithmetic_eq_lem_5860 n) (core_arithmetic_eq_lem_19540 n) (core_arithmetic_eq_lem_8658 n) (core_arithmetic_eq_lem_19612 n) (core_arithmetic_eq_lem_10918 n) (core_arithmetic_eq_lem_5534 n) (core_arithmetic_eq_lem_910 n) (core_arithmetic_eq_lem_698 n) (core_arithmetic_eq_lem_21736 n) (core_arithmetic_eq_lem_14722 n) (core_arithmetic_eq_lem_8466 n)
theorem core_arithmetic_eq_lem_7690 (n : IsMatrixLinearExistsPred618) : IsComplexAnalyticEqPred196 :=
  MixedShimura.polynomial_rings_eq_of_mvpoly_poly_lem_692 
theorem core_arithmetic_eq_lem_17108 (n : IsMatrixLinearExistsPred618) : IsPolynomialRingsLePred174 :=
  MixedShimura.matrix_linear_prop_of_matrix_lem core_arithmetic_eq_lem_3384.G core_arithmetic_eq_lem_3384.k
theorem core_arithmetic_eq_lem_1188 (n : IsMatrixLinearExistsPred618) : IsMatrixLinearEqPred322 :=
  MixedShimura.artin_galois_ne_zero_lem_226 core_arithmetic_eq_lem_3384.G core_arithmetic_eq_lem_3384.k
theorem core_arithmetic_eq_lem_19470 (n : IsMatrixLinearExistsPred618) : IsComplexAnalyticEqPred164 :=
  MixedShimura.core_arithmetic_eq_lem_3566 core_arithmetic_eq_lem_3384 (CoreArithmeticNs432.core_arithmetic_eq_lem_19040 ⟨⟩)
theorem core_arithmetic_eq_lem_16782 (n : IsMatrixLinearExistsPred618) : IsFinrankLePred80 :=
  MixedShimura.L.matrix_linear_eq_lem_476 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_18998 n)
theorem core_arithmetic_eq_lem_10898 (n : IsMatrixLinearExistsPred618) : IsPolynomialRingsEqPred1378 :=
  MixedShimura.core_arithmetic_prop_lem_1042 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_18998 n) (core_arithmetic_eq_lem_5408 n) (core_arithmetic_eq_lem_5258 n)
theorem core_arithmetic_eq_lem_10436 (n : IsMatrixLinearExistsPred618) : MeasurableExpNormStruct :=
  MixedShimura.T.IsCoreArithmeticEqPred2 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 core_arithmetic_eq_lem_14936 (core_arithmetic_eq_lem_5860 n)
theorem core_arithmetic_eq_lem_16728 (n : IsMatrixLinearExistsPred618) : IsWittSubspaceDvdPred6 :=
  MixedShimura.T.matrix_linear_eq_lem_9158 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 core_arithmetic_eq_lem_14936 (core_arithmetic_eq_lem_5860 n) (core_arithmetic_eq_lem_4648 n) (core_arithmetic_eq_lem_10764 n) (core_arithmetic_eq_lem_16426 n) (core_arithmetic_eq_lem_10436 n)
theorem core_arithmetic_eq_lem_4162 (n : IsMatrixLinearExistsPred618) : IsComplexAnalyticIffPred4 :=
  MixedShimura.L.matrix_linear_iff_lem_1096 core_arithmetic_eq_lem_3384 (core_arithmetic_eq_lem_18998 n)
theorem core_arithmetic_eq_lem_21982 (n : IsMatrixLinearExistsPred618) : IsArtinGaloisExistsPred542 :=
  MixedShimura.A.core_arithmetic_eq_lem_4748 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 o.atlas o.en (core_arithmetic_eq_lem_5860 n) (core_arithmetic_eq_lem_4066 n) (core_arithmetic_eq_lem_4162 n)
theorem core_arithmetic_eq_lem_10902 (n : IsMatrixLinearExistsPred618) : IsAbsExistsPred346 :=
  MixedShimura.G.core_arithmetic_eq_lem_21458 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 core_arithmetic_eq_lem_14936 (A.matrix_linear_eq_lem_8048 core_arithmetic_eq_lem_4802) (core_arithmetic_eq_lem_18998 n) o.atlas o.mvpoly_poly_ideal_eq_lem_148 (core_arithmetic_eq_lem_20220 n) (core_arithmetic_eq_lem_5860 n) (core_arithmetic_eq_lem_5408 n) (core_arithmetic_eq_lem_4066 n) (core_arithmetic_eq_lem_4648 n) (core_arithmetic_eq_lem_10764 n) (core_arithmetic_eq_lem_19540 n) (core_arithmetic_eq_lem_16728 n) (core_arithmetic_eq_lem_21982 n)
theorem core_arithmetic_eq_lem_5588 (n : IsMatrixLinearExistsPred618) : IsAbsExistsPred78 :=
  (core_arithmetic_eq_lem_10898 n) (core_arithmetic_eq_lem_20220 n) (core_arithmetic_eq_lem_5860 n) (core_arithmetic_eq_lem_4066 n) (core_arithmetic_eq_lem_4648 n) (core_arithmetic_eq_lem_10764 n) (core_arithmetic_eq_lem_19540 n) (core_arithmetic_eq_lem_10902 n)
theorem core_arithmetic_eq_lem_6248 (n : IsMatrixLinearExistsPred618) : IsLogNcardNormLePred :=
  MixedShimura.M.artin_galois_exists_lem_240 
theorem core_arithmetic_eq_lem_5628 (n : IsMatrixLinearExistsPred618) : IsWittSubspaceExistsPred98 :=
  MixedShimura.matrix_linear_prop_lem_2552 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 core_arithmetic_eq_lem_14936 (core_arithmetic_eq_lem_18998 n) (core_arithmetic_eq_lem_20220 n) (core_arithmetic_eq_lem_5860 n) (core_arithmetic_eq_lem_16782 n) (core_arithmetic_eq_lem_6248 n) (core_arithmetic_eq_lem_5258 n) (core_arithmetic_eq_lem_2702 n) (core_arithmetic_eq_lem_16728 n) (core_arithmetic_eq_lem_19540 n) (core_arithmetic_eq_lem_10764 n)
theorem core_arithmetic_eq_lem_10766 (n : IsMatrixLinearExistsPred618) : IsComplexAnalyticEqPred122 :=
  (core_arithmetic_eq_lem_19470 n) (core_arithmetic_eq_lem_20220 n) (core_arithmetic_eq_lem_5860 n) (core_arithmetic_eq_lem_16782 n) (core_arithmetic_eq_lem_10764 n) (core_arithmetic_eq_lem_19540 n) (core_arithmetic_eq_lem_5588 n) (core_arithmetic_eq_lem_5628 n)
theorem core_arithmetic_eq_lem_16842 (n : IsMatrixLinearExistsPred618) : IsComplexAnalyticEqPred284 :=
  MixedShimura.artin_galois_eq_of_card_lem_6 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (CoreArithmeticNs432.core_arithmetic_eq_lem_12626 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_24598 ⟨⟩)
theorem core_arithmetic_eq_lem_22568 (n : IsMatrixLinearExistsPred618) : IsComplexAnalyticEqPred270 :=
  (core_arithmetic_eq_lem_16842 n) core_arithmetic_eq_lem_14936.conj (core_arithmetic_eq_lem_20220 n) (core_arithmetic_eq_lem_19792 n) (core_arithmetic_eq_lem_5860 n) (core_arithmetic_eq_lem_19066 n) (core_arithmetic_eq_lem_16782 n) (core_arithmetic_eq_lem_10764 n) (core_arithmetic_eq_lem_23560 n) (core_arithmetic_eq_lem_5628 n)
theorem core_arithmetic_eq_lem_13708 (n : IsMatrixLinearExistsPred618) : IsComplexAnalyticEqPred202 :=
  MixedShimura.CoreArithmeticNs3696.tensor_liouville_eq_lem_842 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 core_arithmetic_eq_lem_14936
theorem core_arithmetic_eq_lem_16798 (n : IsMatrixLinearExistsPred618) : IsComplexAnalyticEqPred240 :=
  (core_arithmetic_eq_lem_13708 n) (core_arithmetic_eq_lem_5860 n) (core_arithmetic_eq_lem_6248 n) (core_arithmetic_eq_lem_4648 n) (core_arithmetic_eq_lem_10764 n)
theorem core_arithmetic_eq_lem_20104 (n : IsMatrixLinearExistsPred618) : IsArtinGaloisEqPred1064 :=
  (core_arithmetic_eq_lem_7690 n) (core_arithmetic_eq_lem_17108 n) (core_arithmetic_eq_lem_1188 n) (core_arithmetic_eq_lem_10766 n) (core_arithmetic_eq_lem_22568 n) (core_arithmetic_eq_lem_16798 n)
theorem core_arithmetic_eq_lem_16602 (n : IsMatrixLinearExistsPred618) : IsCoreArithmeticExistsPred430 :=
  MixedShimura.D.matrix_linear_eq_lem_1456 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 core_arithmetic_eq_lem_14936
theorem core_arithmetic_eq_lem_17234 (n : IsMatrixLinearExistsPred618) : IsCoreArithmeticExistsPred226 :=
  MixedShimura.D.matrix_linear_eq_lem_976 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_14936
theorem core_arithmetic_eq_lem_3416 (n : IsMatrixLinearExistsPred618) : IsPolynomialRingsEqPred1028 :=
  MixedShimura.J.matrix_linear_eq_lem_4774 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 core_arithmetic_eq_lem_14936 (core_arithmetic_eq_lem_5408 n) (core_arithmetic_eq_lem_16602 n) (core_arithmetic_eq_lem_17234 n)
theorem core_arithmetic_eq_lem_11936 (n : IsMatrixLinearExistsPred618) : IsSubmoduleAbsExistsPred50 :=
  MixedShimura.D.matrix_linear_exists_of_lin_indep_matrix_lem core_arithmetic_eq_lem_14936
theorem core_arithmetic_eq_lem_17348 (n : IsMatrixLinearExistsPred618) : IsWittSubspaceMemPred10 :=
  MixedShimura.J.polynomial_rings_eq_lem_4232 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_20220 n) (core_arithmetic_eq_lem_5860 n) (core_arithmetic_eq_lem_5408 n) (core_arithmetic_eq_lem_4066 n) (core_arithmetic_eq_lem_5258 n) (core_arithmetic_eq_lem_21982 n) (core_arithmetic_eq_lem_10764 n)
theorem core_arithmetic_eq_lem_10956 (n : IsMatrixLinearExistsPred618) : IsMvpolyPolyCardExistsPred24 :=
  MixedShimura.N.matrix_linear_eq_lem_2930 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_5860 n) (core_arithmetic_eq_lem_5408 n)
theorem core_arithmetic_eq_lem_1300 (n : IsMatrixLinearExistsPred618) : IsArtinGaloisEqPred130 :=
  ((core_arithmetic_eq_lem_3416 n) (core_arithmetic_eq_lem_11936 n) (core_arithmetic_eq_lem_20220 n) (core_arithmetic_eq_lem_19792 n) (core_arithmetic_eq_lem_5860 n) (core_arithmetic_eq_lem_4066 n) (core_arithmetic_eq_lem_5258 n) (core_arithmetic_eq_lem_4648 n) (core_arithmetic_eq_lem_10764 n) (core_arithmetic_eq_lem_10436 n) (core_arithmetic_eq_lem_17348 n) (core_arithmetic_eq_lem_10956 n)).2
theorem abs_eq_lem_1102 (n : IsMatrixLinearExistsPred618) : IsMvpolyPolyWeightedHomogExistsPred42 :=
  MixedShimura.ArtinGaloisNs1916.abelian_heights_eq_lem_1782 core_arithmetic_eq_lem_3384 (CoreArithmeticNs1846.core_arithmetic_eq_lem_11074 ⟨⟩) (by first | with_reducible exact CoreArithmeticNs432.core_arithmetic_eq_lem_1228 ⟨⟩ | with_reducible exact CoreArithmeticNs1846.core_arithmetic_eq_lem_12190 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_4450 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_11956 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_23922 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_17990 ⟨⟩) (by first | with_reducible exact CoreArithmeticNs432.core_arithmetic_eq_lem_16720 ⟨⟩ | with_reducible exact CoreArithmeticNs1846.core_arithmetic_eq_lem_14200 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_19228 ⟨⟩) (CoreArithmeticNs1846.core_arithmetic_eq_lem_10944 ⟨⟩)
theorem core_arithmetic_eq_lem_11352 (n : IsMatrixLinearExistsPred618) : IsValExistsPred26 :=
  MixedShimura.ArtinGaloisNs1916.polynomial_rings_le_lem_124 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 o.core_arithmetic_eq_of_matrix_lem_476 o.deriv_eq_of_has_deriv_lem
theorem core_arithmetic_eq_lem_1814 (n : IsMatrixLinearExistsPred618) : IsAbsMemPred60 :=
  MixedShimura.matrix_linear_eq_lem_4748 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 (core_arithmetic_eq_lem_18998 n) (core_arithmetic_eq_lem_20220 n) (core_arithmetic_eq_lem_5860 n) (core_arithmetic_eq_lem_4162 n) (core_arithmetic_eq_lem_4648 n) (core_arithmetic_eq_lem_5258 n) (core_arithmetic_eq_lem_10764 n)
theorem core_arithmetic_eq_lem_17516 (n : IsMatrixLinearExistsPred618) : IsCardExistsPred104 :=
  ((core_arithmetic_eq_lem_3416 n) (core_arithmetic_eq_lem_11936 n) (core_arithmetic_eq_lem_20220 n) (core_arithmetic_eq_lem_19792 n) (core_arithmetic_eq_lem_5860 n) (core_arithmetic_eq_lem_4066 n) (core_arithmetic_eq_lem_5258 n) (core_arithmetic_eq_lem_4648 n) (core_arithmetic_eq_lem_10764 n) (core_arithmetic_eq_lem_10436 n) (core_arithmetic_eq_lem_17348 n) (core_arithmetic_eq_lem_10956 n)).1
theorem core_arithmetic_eq_lem_15408 (n : IsMatrixLinearExistsPred618) : R.IsArtinGaloisEqPred1830 :=
  MixedShimura.R.C.abelian_heights_eq_lem_2776 
theorem core_arithmetic_eq_lem_17402 (n : IsMatrixLinearExistsPred618) : R.IsArtinGaloisEqPred2000 :=
  MixedShimura.R.C.artin_galois_eq_lem_8196 (CoreArithmeticNs432.core_arithmetic_eq_lem_19738 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_6392 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_24112 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_14266 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_8718 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_18344 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_16266 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_11998 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_4008 ⟨⟩)
theorem core_arithmetic_eq_lem_7770 (n : IsMatrixLinearExistsPred618) : IsWittSubspaceEqPred1356 :=
  MixedShimura.MatrixLinearNs2530.matrix_linear_eq_lem_9284 (CoreArithmeticNs432.core_arithmetic_eq_lem_23730 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_2696 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_16478 ⟨⟩)
theorem abs_eq_lem_214 (n : IsMatrixLinearExistsPred618) : R.IsArtinGaloisEqPred1822 :=
  MixedShimura.R.polynomial_rings_lt_lem_186 (CoreArithmeticNs432.core_arithmetic_eq_lem_19522 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_24800 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_11998 ⟨⟩) (by first | with_reducible exact CoreArithmeticNs432.core_arithmetic_eq_lem_16114 ⟨⟩ | with_reducible exact CoreArithmeticNs432.core_arithmetic_eq_lem_5894 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_21680 ⟨⟩) (by first | with_reducible exact CoreArithmeticNs432.core_arithmetic_eq_lem_23118 ⟨⟩ | with_reducible exact CoreArithmeticNs432.core_arithmetic_eq_lem_10984 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_25004 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_14264 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_21390 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_16338 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_3078 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_15640 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_9980 ⟨⟩)
theorem abs_eq_lem_1524 (n : IsMatrixLinearExistsPred618) : R.IsPolynomialRingsEqPred1378 :=
  MixedShimura.R.core_arithmetic_prop_lem_1042 (CoreArithmeticNs432.core_arithmetic_eq_lem_19040 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_5786 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_24172 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_13906 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_9980 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_13416 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_9996 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_22022 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_4064 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_11060 ⟨⟩) (by first | with_reducible exact CoreArithmeticNs432.core_arithmetic_eq_lem_9038 ⟨⟩ | with_reducible exact CoreArithmeticNs1846.core_arithmetic_eq_lem_13676 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_18950 ⟨⟩) (by first | with_reducible exact CoreArithmeticNs432.core_arithmetic_eq_lem_21456 ⟨⟩ | with_reducible exact CoreArithmeticNs1846.core_arithmetic_eq_lem_4762 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_12152 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_7832 ⟨⟩) (by first | with_reducible exact CoreArithmeticNs432.core_arithmetic_eq_lem_19398 ⟨⟩ | with_reducible exact CoreArithmeticNs1846.core_arithmetic_eq_lem_15552 ⟨⟩) (by first | with_reducible exact CoreArithmeticNs432.core_arithmetic_eq_lem_21966 ⟨⟩ | with_reducible exact CoreArithmeticNs432.core_arithmetic_eq_lem_966 ⟨⟩ | with_reducible exact CoreArithmeticNs1846.core_arithmetic_eq_lem_19646 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_12558 ⟨⟩)
theorem core_arithmetic_eq_lem_14576 (n : IsMatrixLinearExistsPred618) : IsPrimeIffPred24 :=
  MixedShimura.MatrixLinearNs2530.matrix_linear_eq_lem_398 (CoreArithmeticNs432.core_arithmetic_eq_lem_4008 ⟨⟩)
theorem core_arithmetic_eq_lem_10544 (n : IsMatrixLinearExistsPred618) : R.IsMvpolyPolyIdealExistsPred162 :=
  (abs_eq_lem_1524 n) (core_arithmetic_eq_lem_14576 n)
theorem core_arithmetic_eq_lem_20092 (n : IsMatrixLinearExistsPred618) : R.CanonicalHeights :=
  (abs_eq_lem_214 n) (core_arithmetic_eq_lem_10544 n)
theorem core_arithmetic_eq_lem_15110 (n : IsMatrixLinearExistsPred618) : R.IsFinrankPrimeValExistsPred :=
  (core_arithmetic_eq_lem_17402 n) core_arithmetic_eq_lem_3384.wt o.core_arithmetic_eq_lem_4800 (core_arithmetic_eq_lem_7770 n) (core_arithmetic_eq_lem_20092 n)
theorem core_arithmetic_eq_lem_5176 (n : IsMatrixLinearExistsPred618) : R.MatrixLinearNs812 true :=
  MixedShimura.R.matrix_linear_eq_lem_1168 (CoreArithmeticNs1846.core_arithmetic_eq_lem_15580 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_22150 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_21572 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_20276 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_25798 ⟨⟩)
theorem core_arithmetic_eq_lem_17278 (n : IsMatrixLinearExistsPred618) : R.IsMatrixLinearEqPred1704 :=
  MixedShimura.R.matrix_linear_le_lem_1930 (CoreArithmeticNs432.core_arithmetic_eq_lem_11096 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_17686 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_7178 ⟨⟩)
theorem core_arithmetic_eq_lem_20196 (n : IsMatrixLinearExistsPred618) : R.TensorLiouvilleNs18 :=
  MixedShimura.R.matrix_linear_prop_of_matrix_det_lem_96 (CoreArithmeticNs432.core_arithmetic_eq_lem_21572 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_18402 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_20276 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_10224 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_21276 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_10554 ⟨⟩)
theorem core_arithmetic_eq_lem_15838 (n : IsMatrixLinearExistsPred618) : R.MatrixLinearNs812 false :=
  (core_arithmetic_eq_lem_17278 n) core_arithmetic_eq_lem_3384.wt core_arithmetic_eq_lem_3384.h0 (core_arithmetic_eq_lem_20196 n)
theorem core_arithmetic_eq_lem_21088 (n : IsMatrixLinearExistsPred618) : ∀ S, IsPolynomialRingsEqPred S → IsArtinGaloisExistsPred198 S :=
  fun S e => (core_arithmetic_eq_lem_15408 n) core_arithmetic_eq_lem_3384.wt (core_arithmetic_eq_lem_15110 n) (core_arithmetic_eq_lem_5176 n) (core_arithmetic_eq_lem_15838 n) S (o.matrix_linear_le_lem_378 S) (o.artin_galois_eq_lem_8278 S) e
theorem core_arithmetic_eq_lem_16080 (n : IsMatrixLinearExistsPred618) : IsWittSubspaceEqPred624 :=
  MixedShimura.R.CombinatoricsGraphNs800.combinatorics_graph_eq_lem_5898 core_arithmetic_eq_lem_3384 (CoreArithmeticNs432.core_arithmetic_eq_lem_17924 ⟨⟩) (CoreArithmeticNs432.core_arithmetic_eq_lem_24960 ⟨⟩) o.matrix_linear_eq_lem_918
theorem core_arithmetic_eq_lem_6344 (n : IsMatrixLinearExistsPred618) : IsFinrankSumExistsPred14 :=
  MixedShimura.CoreArithmeticCalculusNs.artin_galois_eq_lem core_arithmetic_eq_lem_3384
theorem core_arithmetic_eq_lem_13720 (n : IsMatrixLinearExistsPred618) : ∀ S, IsFinrankExistsPred202 S :=
  fun S => (core_arithmetic_eq_lem_16080 n) o.complex_analytic_prop_of_mvpoly_poly_lem_14 o.plus o.core_arithmetic_eq_of_matrix_lem_476 o.galois_mem_lem_4 o.deriv_eq_of_has_deriv_lem (core_arithmetic_eq_lem_6344 n) S
theorem core_arithmetic_eq_lem_3380 (n : IsMatrixLinearExistsPred618) : IsArtinGaloisEqPred2168 :=
  MixedShimura.CoreArithmeticCalculusNs.artin_galois_eq_lem_2710 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 core_arithmetic_eq_lem_14936 (CoreArithmeticNs432.core_arithmetic_eq_lem_24960 ⟨⟩)
theorem core_arithmetic_eq_lem_24558 (n : IsMatrixLinearExistsPred618) : ∀ S, IsPolynomialRingsEqPred S → IsFinrankExistsPred94 S :=
  fun S e => (core_arithmetic_eq_lem_3380 n) core_arithmetic_eq_lem_4802.red core_arithmetic_eq_lem_4802.abs_exists_lem_68 core_arithmetic_eq_lem_14936.conj core_arithmetic_eq_lem_14936.m0 core_arithmetic_eq_lem_14936.k core_arithmetic_eq_lem_14936.polynomial_rings_eq_lem_3212 core_arithmetic_eq_lem_14936.t1 o.t2 o.matrix_linear_le_lem_2088 o.matrix_linear_lt_lem_352 o.matrix_linear_eq_lem_12402 core_arithmetic_eq_lem_14936.matrix_linear_le_lem_2338 core_arithmetic_eq_lem_14936.matrix_linear_eq_lem_11420 (core_arithmetic_eq_lem_6344 n) S ((core_arithmetic_eq_lem_21088 n) S e) ((core_arithmetic_eq_lem_13720 n) S)
theorem core_arithmetic_eq_lem_8428 (n : IsMatrixLinearExistsPred618) : ∀ S, IsPolynomialRingsEqPred S → IsArtinGaloisExistsPred366 S :=
  fun S e => MixedShimura.ArtinGaloisNs1916.artin_galois_prop_lem_2474 core_arithmetic_eq_lem_3384 core_arithmetic_eq_lem_4802 o.abelian_heights_eq_lem_264 o.core_arithmetic_eq_lem_2542 (abs_eq_lem_1102 n) (core_arithmetic_eq_lem_11352 n) (core_arithmetic_eq_lem_5258 n) (core_arithmetic_eq_lem_1814 n) (core_arithmetic_eq_lem_17516 n) S ((core_arithmetic_eq_lem_23560 n) S) ((core_arithmetic_eq_lem_8466 n) S) ((core_arithmetic_eq_lem_21088 n) S e) ((core_arithmetic_eq_lem_13720 n) S) ((core_arithmetic_eq_lem_24558 n) S e) (o.artinGaloisDef_132 S e)
theorem core_arithmetic_eq_lem_25750 (n : IsMatrixLinearExistsPred618) : ∀ S, IsPolynomialRingsEqPred S → IsArtinGaloisEqPred502 S :=
  fun S e => (core_arithmetic_eq_lem_20104 n) (core_arithmetic_eq_lem_5258 n) (core_arithmetic_eq_lem_10764 n) (core_arithmetic_eq_lem_5588 n) (core_arithmetic_eq_lem_1300 n) S ((core_arithmetic_eq_lem_8466 n) S) ((core_arithmetic_eq_lem_8428 n) S e)
theorem core_arithmetic_eq_lem_11798 (n : IsMatrixLinearExistsPred618) : IsArtinGaloisExistsPred120 :=
  fun h => h.elim fun S e => (core_arithmetic_eq_lem_14770 n) (core_arithmetic_eq_lem_5258 n) (core_arithmetic_eq_lem_10764 n) ⟨S, (core_arithmetic_eq_lem_25750 n) S e⟩
theorem core_arithmetic_eq_lem_3482 (n : IsMatrixLinearExistsPred618) : IsCoreArithmeticEqPred1584 :=
  MixedShimura.C.matrix_linear_eq_lem_10662 
theorem core_arithmetic_eq_lem_9524 : IsArtinGaloisExistsPred120 := core_arithmetic_eq_lem_11798 ⟨⟩
theorem core_arithmetic_eq_lem_11114 (h : ∀ S, IsPolynomialRingsEqPred S) : ZilberPink := (CoreArithmeticNs432.core_arithmetic_eq_lem_7308 ⟨⟩).elim fun S => core_arithmetic_eq_lem_9524 ⟨S, h S⟩
end MixedShimura.CoreArithmeticNs3820
