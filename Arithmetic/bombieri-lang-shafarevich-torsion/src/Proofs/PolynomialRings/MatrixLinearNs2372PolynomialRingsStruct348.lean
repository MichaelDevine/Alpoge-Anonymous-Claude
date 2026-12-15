import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

structure PolynomialRingsStruct348 : Prop where
  val_fld_6556 : MatrixLinearNs2372.coefficientNorm
  val_fld_82 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs94
  val_fld_6028 : MatrixLinearNs2372.ArtinGaloisNs1838
  val_fld_3242 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.ConvexMeasureNs386
  val_fld_3268 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.MatrixLinearNs992
  val_fld_2216 : MatrixLinearNs2372.PolynomialRingsNs2206
  val_fld_5408 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.MatrixLinearNs992 → MatrixLinearNs2372.PolynomialRingsNs2206 → MatrixLinearNs2372.CoreArithmeticNs1968
  val_fld_3534 : MatrixLinearNs2372.PolyMatrixStruct
  val_fld_3538 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.MatrixLinearNs992 → MatrixLinearNs2372.PolynomialRingsNs2206 → MatrixLinearNs2372.CoreArithmeticNs1968 → MatrixLinearNs2372.PolyMatrixStruct → MatrixLinearNs2372.MatrixLinearNs368
  val_fld_3676 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.MatrixLinearNs992 → MatrixLinearNs2372.PolynomialRingsNs2206 → MatrixLinearNs2372.CoreArithmeticNs1968 → MatrixLinearNs2372.MatrixLinearNs368 → MatrixLinearNs2372.MatrixLinearNs2856
  val_fld_580 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.ConvexMeasureNs386 → MatrixLinearNs2372.MatrixLinearNs992 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.PolynomialRingsNs1912
  val_fld_780 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.ConvexMeasureNs386 → MatrixLinearNs2372.MatrixLinearNs992 → MatrixLinearNs2372.CoreArithmeticNs1968 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.ArtinGaloisNs2432
  val_fld_5516 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.ConvexMeasureNs386 → MatrixLinearNs2372.PolynomialRingsNs2336
  val_fld_5646 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.MatrixLinearNs992 → MatrixLinearNs2372.ArtinGaloisNs2432 → MatrixLinearNs2372.IsMatrixLinearIffPred70
  val_fld_1240 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.PolynomialRingsNs2206 → MatrixLinearNs2372.CoreArithmeticNs1968 → MatrixLinearNs2372.MatrixLinearNs368 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.ArtinGaloisNs1378
  val_fld_80 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.ConvexMeasureNs386 → MatrixLinearNs2372.MatrixLinearNs992 → MatrixLinearNs2372.PolynomialRingsNs2206 → MatrixLinearNs2372.CoreArithmeticNs1968 → MatrixLinearNs2372.MatrixLinearNs368 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.ArtinGaloisNs2432 → MatrixLinearNs2372.IsAbsMemPred16
  val_fld_2654 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.ConvexMeasureNs386 → MatrixLinearNs2372.CoreArithmeticNs1968 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.ArtinGaloisNs2432 → MatrixLinearNs2372.IsAbsEqZeroPred16
  val_fld_2412 : MatrixLinearNs2372.ArtinGaloisNs46
  val_fld_2754 : MatrixLinearNs2372.ArtinGaloisNs46 → MatrixLinearNs2372.CoreArithmeticNs2740
  val_fld_6018 : MatrixLinearNs2372.MatrixLinearNs2454
  val_fld_1244 : MatrixLinearNs2372.ArtinGaloisNs46 → MatrixLinearNs2372.PolynomialRingsNs136
  val_fld_6386 : MatrixLinearNs2372.ArtinGaloisNs46 → MatrixLinearNs2372.CoreArithmeticNs2740 → MatrixLinearNs2372.MatrixLinearNs2454 → MatrixLinearNs2372.MatrixLinearNs1934
  val_fld_6258 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.MatrixLinearNs992 → MatrixLinearNs2372.ArtinGaloisNs46 → MatrixLinearNs2372.MatrixLinearNs2454 → MatrixLinearNs2372.PolynomialRingsNs136 → MatrixLinearNs2372.MatrixLinearNs1934 → MatrixLinearNs2372.IsAbsExistsPred70
  val_fld_6562 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2454 → MatrixLinearNs2372.PolynomialRingsNs136 → MatrixLinearNs2372.MatrixLinearNs1934 → MatrixLinearNs2372.ArtinGaloisNs2390
  val_fld_1078 : MatrixLinearNs2372.PolynomialRingsNs1328
  val_fld_1266 : MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.MatrixLinearNs992 → MatrixLinearNs2372.IsAbsExistsPred70 → MatrixLinearNs2372.IsAbsExistsPred124
  val_fld_3702 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.ArtinGaloisNs3142
  val_fld_4470 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.ConvexMeasureNs386 → MatrixLinearNs2372.MatrixLinearNs992 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.PolynomialRingsNs2336 → MatrixLinearNs2372.PolynomialRingsNs136 → MatrixLinearNs2372.MatrixLinearNs1934 → MatrixLinearNs2372.ArtinGaloisNs3142 → MatrixLinearNs2372.IsAbsExistsPred124 → MatrixLinearNs2372.IsAbsLtPred10
  val_fld_1222 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.PolynomialRingsNs2336 → MatrixLinearNs2372.PolynomialRingsNs1328 → MatrixLinearNs2372.IsAbsLtPred10 → MatrixLinearNs2372.IsCompactExistsPred
  val_fld_2076 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.PolynomialRingsNs2336 → MatrixLinearNs2372.PolynomialRingsNs1328 → MatrixLinearNs2372.IsCompactExistsPred → MatrixLinearNs2372.IsLinearRecurrenceExistsPred8
  val_fld_534 : MatrixLinearNs2372.IsDiffOnDiffEqPred4
  val_fld_2942 : MatrixLinearNs2372.IsDiffOnDiffEqPred4 → MatrixLinearNs2372.MvpolyPolyIdealStruct116
  val_fld_1426 : MatrixLinearNs2372.PolynomialRingsNs136 → MatrixLinearNs2372.CombinatoricsGraphNs6
  val_fld_6380 : MatrixLinearNs2372.IsConvexMeasureEqPred2 → MatrixLinearNs2372.IsArtinGaloisExistsPred504 → MatrixLinearNs2372.CombinatoricsGraphNs6 → MatrixLinearNs2372.IsMatrixLinearExistsPred50
  val_fld_5758 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2
  val_fld_6158 : MatrixLinearNs2372.PolynomialRingsNs2206 → MatrixLinearNs2372.CoreArithmeticNs1968 → MatrixLinearNs2372.MatrixLinearNs368 → MatrixLinearNs2372.MatrixLinearNs2338
  val_fld_5978 : MatrixLinearNs2372.MatrixLinearNs224
  val_fld_2614 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.PolynomialRingsNs2336 → MatrixLinearNs2372.ArtinGaloisNs1378 → MatrixLinearNs2372.PolynomialRingsNs1328 → MatrixLinearNs2372.IsAbsLtPred10 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.PolynomialRingsNs1828
  val_fld_2058 : MatrixLinearNs2372.IsDiffOnDiffNormLePred2
  val_fld_6724 : MatrixLinearNs2372.IsDiffOnDiffNormLePred2 → MatrixLinearNs2372.ArtinGaloisNs1548
  val_fld_3516 : MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.MatrixLinearNs2604
  val_fld_1204 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.MatrixLinearNs2338 → MatrixLinearNs2372.MatrixLinearNs224 → MatrixLinearNs2372.PolynomialRingsNs1828 → MatrixLinearNs2372.ArtinGaloisNs1548 → MatrixLinearNs2372.MatrixLinearNs2604 → MatrixLinearNs2372.IsCardExistsPred108
  val_fld_5988 : MatrixLinearNs2372.MatrixLinearNs2338 → MatrixLinearNs2372.MatrixLinearNs224 → MatrixLinearNs2372.MatrixLinearNs2604 → MatrixLinearNs2372.IsCardExistsPred108 → MatrixLinearNs2372.PolynomialRingsNs2220
  val_fld_1460 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.PolynomialRingsNs1328 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.IsCompactNormExistsPred
  val_fld_1704 : MatrixLinearNs2372.MvpolyPolyIdealStruct116 → MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.IsCompactExistsPred → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.MatrixLinearNs2338 → MatrixLinearNs2372.PolynomialRingsNs2220 → MatrixLinearNs2372.MatrixLinearNs2604 → MatrixLinearNs2372.IsCompactNormExistsPred → MatrixLinearNs2372.IsDiffAbsExistsPred
  val_fld_2218 : MatrixLinearNs2372.IsDiffOnDiffEqPred4 → MatrixLinearNs2372.MatrixLinearNs1014
  val_fld_1492 : MatrixLinearNs2372.F.InjStruct50
  val_fld_1800 : MatrixLinearNs2372.F.InjStruct50 → MatrixLinearNs2372.F.CoreArithmeticNs124
  val_fld_370 : MatrixLinearNs2372.F.PolynomialRingsNs244
  val_fld_2128 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448
  val_fld_64 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448 → MatrixLinearNs2372.F.IsAbsExistsPred170
  val_fld_3156 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448 → MatrixLinearNs2372.F.MvpolyPolyIdealStruct104
  val_fld_1086 : MatrixLinearNs2372.F.InjStruct50 → MatrixLinearNs2372.F.IsMvpolyPolyCoeffExistsPred8
  val_fld_6548 : MatrixLinearNs2372.F.WittSubspaceWeightNs10
  val_fld_2360 : MatrixLinearNs2372.F.WittSubspaceWeightNs10 → MatrixLinearNs2372.F.ArtinGaloisNs32
  val_fld_2404 : MatrixLinearNs2372.F.ArtinGaloisNs3102
  val_fld_5080 : MatrixLinearNs2372.F.WittSubspaceWeightNs10 → MatrixLinearNs2372.F.AbsStruct64
  val_fld_4878 : MatrixLinearNs2372.F.CoreArithmeticNs234
  val_fld_5636 : MatrixLinearNs2372.F.CoreArithmeticNs124 → MatrixLinearNs2372.F.CoreArithmeticNs234 → MatrixLinearNs2372.F.ArtinGaloisStruct496
  val_fld_540 : MatrixLinearNs2372.F.PolynomialRingsNs1298
  val_fld_1468 : MatrixLinearNs2372.F.CoreArithmeticNs124 → MatrixLinearNs2372.F.CoreArithmeticNs234 → MatrixLinearNs2372.F.ArtinGaloisStruct496 → MatrixLinearNs2372.F.PolynomialRingsNs244 → MatrixLinearNs2372.F.MvpolyPolyIdealStruct104 → MatrixLinearNs2372.F.BinaryPolynomial
  val_fld_1532 : MatrixLinearNs2372.F.WittSubspaceWeightNs10 → MatrixLinearNs2372.F.ArtinGaloisNs3102 → MatrixLinearNs2372.F.ArtinGaloisStruct496 → MatrixLinearNs2372.F.PolynomialRingsNs1298 → MatrixLinearNs2372.F.BinaryPolynomial → MatrixLinearNs2372.F.MatrixLinearNs1854
  val_fld_6526 : MatrixLinearNs2372.F.IsMvpolyPolyCoeffExistsPred8 → MatrixLinearNs2372.F.CoreArithmeticNs234 → MatrixLinearNs2372.F.PolynomialRingsNs1298 → MatrixLinearNs2372.F.PolynomialRingsNs244 → MatrixLinearNs2372.F.BinaryPolynomial → MatrixLinearNs2372.F.MatrixLinearNs1854 → MatrixLinearNs2372.F.CoreArithmeticNs1156
  val_fld_5300 : MatrixLinearNs2372.F.IsAbsExistsPred170 → MatrixLinearNs2372.F.MatrixLinearNs1854 → MatrixLinearNs2372.F.PolynomialRingsNs612
  val_fld_1922 : MatrixLinearNs2372.F.WittSubspaceWeightNs10 → MatrixLinearNs2372.F.CoreArithmeticNs124 → MatrixLinearNs2372.F.CoreArithmeticNs234 → MatrixLinearNs2372.F.ArtinGaloisStruct496 → MatrixLinearNs2372.F.BinaryPolynomial → MatrixLinearNs2372.F.MatrixLinearNs1854 → MatrixLinearNs2372.F.ArtinGaloisNs2836
  val_fld_5616 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448 → MatrixLinearNs2372.F.IsAbsExistsPred170 → MatrixLinearNs2372.F.WittSubspaceWeightNs10 → MatrixLinearNs2372.F.CoreArithmeticNs124 → MatrixLinearNs2372.F.CoreArithmeticNs234 → MatrixLinearNs2372.F.ArtinGaloisStruct496 → MatrixLinearNs2372.F.PolynomialRingsNs1298 → MatrixLinearNs2372.F.BinaryPolynomial → MatrixLinearNs2372.F.MatrixLinearNs1854 → MatrixLinearNs2372.F.CoreArithmeticNs1156 → MatrixLinearNs2372.F.PolynomialRingsNs612 → MatrixLinearNs2372.F.ArtinGaloisNs2836 → MatrixLinearNs2372.F.ArtinGaloisStruct82
  polynomial_rings_eq_lem_170 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.IsSumLePred106
  val_fld_4160 : MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.ArtinGaloisStruct8
  val_fld_410 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.MatrixLinearNs2338 → MatrixLinearNs2372.MatrixLinearNs224 → MatrixLinearNs2372.PolynomialRingsNs2220 → MatrixLinearNs2372.MatrixLinearNs2604 → MatrixLinearNs2372.MatrixLinearNs1014 → MatrixLinearNs2372.IsDiffAbsExistsPred → MatrixLinearNs2372.ArtinGaloisStruct8 → MatrixLinearNs2372.F.CoreArithmeticNs124 → MatrixLinearNs2372.F.CoreArithmeticNs234 → MatrixLinearNs2372.F.ArtinGaloisStruct496 → MatrixLinearNs2372.IsMatrixLinearEqZeroPred42
  polynomial_rings_eq_lem_4586 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.IsArtinGaloisExistsPred196 → MatrixLinearNs2372.IsArtinGaloisExistsPred34 → MatrixLinearNs2372.CoreArithmeticNs100
  polynomial_rings_eq_lem_664 : MatrixLinearNs2372.IsSumLePred106 → MatrixLinearNs2372.IsMatrixLinearExistsPred92 → MatrixLinearNs2372.CoreArithmeticNs100 → MatrixLinearNs2372.SchemesCurvesNs34
  val_fld_6162 : MatrixLinearNs2372.MatrixStruct112
  val_fld_4304 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.PolynomialRingsNs1912 → MatrixLinearNs2372.PolynomialRingsNs2336 → MatrixLinearNs2372.ArtinGaloisNs3142 → MatrixLinearNs2372.MatrixStruct112 → MatrixLinearNs2372.ArtinGaloisNs674
  polynomial_rings_eq_lem_3394 : MatrixLinearNs2372.MatrixStruct26
  polynomial_rings_eq_lem_4434 : MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.MatrixStruct26 → MatrixLinearNs2372.MatrixLinearNs1582
  polynomial_rings_eq_lem_3982 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.PolynomialRingsNs2336 → MatrixLinearNs2372.IsCompactExistsPred → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.IsArtinGaloisMemPred24 → MatrixLinearNs2372.IsSumLePred106 → MatrixLinearNs2372.IsMatrixLinearEqZeroPred42 → MatrixLinearNs2372.SchemesCurvesNs34 → MatrixLinearNs2372.F.ArtinGaloisNs3102 → MatrixLinearNs2372.PolynomialRingsNs1868
  polynomial_rings_eq_lem_6378 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.ConvexMeasureNs386 → MatrixLinearNs2372.MatrixLinearNs992 → MatrixLinearNs2372.PolynomialRingsNs1912 → MatrixLinearNs2372.CoreArithmeticNs100 → MatrixLinearNs2372.ArtinGaloisNs674 → MatrixLinearNs2372.MatrixStruct26 → MatrixLinearNs2372.MatrixLinearNs1582 → MatrixLinearNs2372.PolynomialRingsNs2338
  polynomial_rings_eq_lem_758 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.PolynomialRingsNs1912 → MatrixLinearNs2372.IsLinearRecurrenceExistsPred8 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.IsArtinGaloisMemPred24 → MatrixLinearNs2372.ArtinGaloisStruct8 → MatrixLinearNs2372.IsMatrixLinearEqZeroPred42 → MatrixLinearNs2372.SchemesCurvesNs34 → MatrixLinearNs2372.PolynomialRingsNs1868 → MatrixLinearNs2372.PolynomialRingsNs2338 → MatrixLinearNs2372.F.ArtinGaloisNs3102 → MatrixLinearNs2372.PolynomialRingsNs2174
  polynomial_rings_eq_lem_2370 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.PolynomialRingsNs1912 → MatrixLinearNs2372.PolynomialRingsNs2336 → MatrixLinearNs2372.IsCompactExistsPred → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.IsMatrixLinearEqZeroPred42 → MatrixLinearNs2372.CoreArithmeticNs100 → MatrixLinearNs2372.SchemesCurvesNs34 → MatrixLinearNs2372.MatrixLinearNs1582 → MatrixLinearNs2372.PolynomialRingsNs1868 → MatrixLinearNs2372.PolynomialRingsNs2174 → MatrixLinearNs2372.F.ArtinGaloisNs3102 → MatrixLinearNs2372.ArtinGaloisNs1898
  polynomial_rings_eq_lem_4986 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.PolynomialRingsNs1912 → MatrixLinearNs2372.PolynomialRingsNs2336 → MatrixLinearNs2372.IsCompactExistsPred → MatrixLinearNs2372.CoreArithmeticNs100 → MatrixLinearNs2372.ArtinGaloisNs674 → MatrixLinearNs2372.MatrixLinearNs1582 → MatrixLinearNs2372.PolynomialRingsNs2174 → MatrixLinearNs2372.ArtinGaloisNs714
  polynomial_rings_eq_lem_1424 : MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.ConvexMeasureNs386 → MatrixLinearNs2372.IsArtinGaloisExistsPred34 → MatrixLinearNs2372.CoreArithmeticNs100 → MatrixLinearNs2372.MatrixStruct26 → MatrixLinearNs2372.CoreArithmeticNs2540
  polynomial_rings_eq_lem_4030 : MatrixLinearNs2372.IsMatrixLinearExistsPred50 → MatrixLinearNs2372.WittSubspaceNs26 → MatrixLinearNs2372.ConvexMeasureNs386 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.PolynomialRingsNs1912 → MatrixLinearNs2372.ArtinGaloisNs2432 → MatrixLinearNs2372.IsAbsMemPred16 → MatrixLinearNs2372.IsAbsEqZeroPred16 → MatrixLinearNs2372.CoreArithmeticNs100 → MatrixLinearNs2372.MatrixLinearNs1582 → MatrixLinearNs2372.ArtinGaloisNs1898 → MatrixLinearNs2372.ArtinGaloisNs714 → MatrixLinearNs2372.CoreArithmeticNs2540 → MatrixLinearNs2372.IsFinrankExistsPred106
  val_fld_5164 : MatrixLinearNs2372.IsAbsEqZeroPred16 → MatrixLinearNs2372.IsSumLePred106 → MatrixLinearNs2372.CoreArithmeticNs2540 → MatrixLinearNs2372.F.IsAbsExistsPred170 → MatrixLinearNs2372.MatrixLinearNs2180
  val_fld_6378 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.ConvexMeasureNs386 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.ArtinGaloisNs2432 → MatrixLinearNs2372.PolynomialRingsNs2336 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.IsMatrixLinearEqZeroPred42 → MatrixLinearNs2372.IsAbsIffPred14
  val_fld_2964 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.ArtinGaloisNs2432 → MatrixLinearNs2372.PolynomialRingsNs2336 → MatrixLinearNs2372.IsAbsMemPred16 → MatrixLinearNs2372.IsAbsExistsPred124 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.IsMatrixLinearEqZeroPred42 → MatrixLinearNs2372.F.PolynomialRingsNs1298 → MatrixLinearNs2372.IsFinrankExistsPred106 → MatrixLinearNs2372.MatrixLinearNs2180 → MatrixLinearNs2372.IsAbsIffPred14 → MatrixLinearNs2372.IsMatrixLinearEqPred1230
  val_fld_1844 : MatrixLinearNs2372.MvpolyPolyMatrixStruct36
  val_fld_5232 : MatrixLinearNs2372.MvpolyPolyStruct106
  val_fld_3452 : MatrixLinearNs2372.MvpolyPolyMatrixStruct36 → MatrixLinearNs2372.MvpolyPolyStruct106 → MatrixLinearNs2372.MvpolyPolyFinrankStruct26
  val_fld_3022 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs1838 → MatrixLinearNs2372.MatrixLinearNs992 → MatrixLinearNs2372.PolynomialRingsNs2206 → MatrixLinearNs2372.CoreArithmeticNs1968 → MatrixLinearNs2372.ArtinGaloisNs2432 → MatrixLinearNs2372.IsMatrixLinearEqZeroPred34
  val_fld_5872 : MatrixLinearNs2372.PolynomialRingsNs2206 → MatrixLinearNs2372.CoreArithmeticNs1968 → MatrixLinearNs2372.MatrixLinearNs368 → MatrixLinearNs2372.MvpolyPolyFinrankStruct26 → MatrixLinearNs2372.MvpolyPolyStruct106 → MatrixLinearNs2372.IsMatrixLinearEqZeroPred34 → MatrixLinearNs2372.PolynomialRingsNs120
  val_fld_1724 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.ArtinGaloisNs2432 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.ArtinGaloisStruct8 → MatrixLinearNs2372.IsMatrixLinearEqZeroPred42 → MatrixLinearNs2372.F.CoreArithmeticNs124 → MatrixLinearNs2372.F.CoreArithmeticNs234 → MatrixLinearNs2372.F.ArtinGaloisStruct496 → MatrixLinearNs2372.F.WittSubspaceWeightNs10 → MatrixLinearNs2372.IsAbsIffPred14 → MatrixLinearNs2372.PolynomialRingsNs120 → MatrixLinearNs2372.MatrixLinearNs352
  val_fld_3524 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.PolynomialRingsNs2336 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.F.ArtinGaloisNs3102 → MatrixLinearNs2372.IsAbsIffPred14 → MatrixLinearNs2372.PolynomialRingsNs1402
  val_fld_1734 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.ArtinGaloisNs2432 → MatrixLinearNs2372.PolynomialRingsNs2336 → MatrixLinearNs2372.IsMatrixLinearIffPred70 → MatrixLinearNs2372.IsAbsExistsPred70 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.IsAbsIffPred14 → MatrixLinearNs2372.MatrixLinearNs352 → MatrixLinearNs2372.PolynomialRingsNs1402 → MatrixLinearNs2372.PolynomialRingsNs736
  val_fld_2666 : MatrixLinearNs2372.IsMatrixNormExistsPred10
  val_fld_1054 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.PolynomialRingsNs1328 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.IsMatrixNormExistsPred10 → MatrixLinearNs2372.IsMvpolyPolyExistsPred148
  val_fld_1948 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs2432 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.IsDiffAbsExistsPred → MatrixLinearNs2372.IsAbsEqZeroPred34
  val_fld_6534 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.IsMatrixLinearIffPred134
  val_fld_1040 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.F.PolynomialRingsNs1298 → MatrixLinearNs2372.IsMvpolyPolyExistsPred148 → MatrixLinearNs2372.IsAbsEqZeroPred34 → MatrixLinearNs2372.IsMatrixLinearIffPred134 → MatrixLinearNs2372.IsMatrixLinearIffPred44
  val_fld_6382 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.ArtinGaloisNs2432 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.ArtinGaloisStruct8 → MatrixLinearNs2372.IsMatrixLinearEqZeroPred42 → MatrixLinearNs2372.F.ArtinGaloisStruct496 → MatrixLinearNs2372.F.WittSubspaceWeightNs10 → MatrixLinearNs2372.F.ArtinGaloisNs32 → MatrixLinearNs2372.F.AbsStruct64 → MatrixLinearNs2372.IsAbsIffPred14 → MatrixLinearNs2372.IsMatrixLinearIffPred44 → MatrixLinearNs2372.IsMatrixLinearEqPred1946

structure PolynomialRingsNs2240 : Prop where
  val_fld_574 : MatrixLinearNs2372.coefficientNorm
  val_fld_4024 : MatrixLinearNs2372.ArtinGaloisNs94
  val_fld_5222 : MatrixLinearNs2372.ArtinGaloisNs1838
  val_fld_4196 : MatrixLinearNs2372.ConvexMeasureNs386
  val_fld_1194 : MatrixLinearNs2372.MatrixLinearNs992
  val_fld_4180 : MatrixLinearNs2372.PolynomialRingsNs2206
  val_fld_544 : MatrixLinearNs2372.CoreArithmeticNs1968
  val_fld_4188 : MatrixLinearNs2372.PolyMatrixStruct
  val_fld_3780 : MatrixLinearNs2372.MatrixLinearNs368
  val_fld_1554 : MatrixLinearNs2372.MatrixLinearNs2856
  val_fld_2752 : MatrixLinearNs2372.PolynomialRingsNs1912
  val_fld_6634 : MatrixLinearNs2372.ArtinGaloisNs2432
  val_fld_6048 : MatrixLinearNs2372.PolynomialRingsNs2336
  val_fld_4386 : MatrixLinearNs2372.IsMatrixLinearIffPred70
  val_fld_4806 : MatrixLinearNs2372.ArtinGaloisNs1378
  val_fld_824 : MatrixLinearNs2372.IsAbsMemPred16
  val_fld_3580 : MatrixLinearNs2372.IsAbsEqZeroPred16
  val_fld_5620 : MatrixLinearNs2372.ArtinGaloisNs46
  val_fld_5270 : MatrixLinearNs2372.CoreArithmeticNs2740
  val_fld_214 : MatrixLinearNs2372.MatrixLinearNs2454
  val_fld_4280 : MatrixLinearNs2372.PolynomialRingsNs136
  val_fld_4828 : MatrixLinearNs2372.MatrixLinearNs1934
  val_fld_4848 : MatrixLinearNs2372.IsAbsExistsPred70
  val_fld_6014 : MatrixLinearNs2372.ArtinGaloisNs2390
  val_fld_578 : MatrixLinearNs2372.PolynomialRingsNs1328
  val_fld_5868 : MatrixLinearNs2372.IsAbsExistsPred124
  val_fld_1114 : MatrixLinearNs2372.ArtinGaloisNs3142
  val_fld_4752 : MatrixLinearNs2372.IsAbsLtPred10
  val_fld_5688 : MatrixLinearNs2372.IsCompactExistsPred
  val_fld_2344 : MatrixLinearNs2372.IsLinearRecurrenceExistsPred8
  val_fld_338 : MatrixLinearNs2372.IsDiffOnDiffEqPred4
  val_fld_3952 : MatrixLinearNs2372.MvpolyPolyIdealStruct116
  val_fld_6182 : MatrixLinearNs2372.CombinatoricsGraphNs6
  val_fld_4652 : MatrixLinearNs2372.IsMatrixLinearExistsPred50
  val_fld_3636 : MatrixLinearNs2372.MatrixLinearNs2
  val_fld_4108 : MatrixLinearNs2372.MatrixLinearNs2338
  val_fld_3004 : MatrixLinearNs2372.MatrixLinearNs224
  val_fld_150 : MatrixLinearNs2372.PolynomialRingsNs1828
  val_fld_2022 : MatrixLinearNs2372.IsDiffOnDiffNormLePred2
  val_fld_6216 : MatrixLinearNs2372.ArtinGaloisNs1548
  val_fld_932 : MatrixLinearNs2372.MatrixLinearNs2604
  val_fld_5258 : MatrixLinearNs2372.IsCardExistsPred108
  val_fld_472 : MatrixLinearNs2372.PolynomialRingsNs2220
  val_fld_5364 : MatrixLinearNs2372.IsCompactNormExistsPred
  val_fld_4832 : MatrixLinearNs2372.IsDiffAbsExistsPred
  val_fld_4236 : MatrixLinearNs2372.MatrixLinearNs1014
  val_fld_460 : MatrixLinearNs2372.F.InjStruct50
  val_fld_2068 : MatrixLinearNs2372.F.CoreArithmeticNs124
  val_fld_530 : MatrixLinearNs2372.F.PolynomialRingsNs244
  val_fld_3218 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448
  val_fld_6430 : MatrixLinearNs2372.F.IsAbsExistsPred170
  val_fld_3554 : MatrixLinearNs2372.F.MvpolyPolyIdealStruct104
  val_fld_5842 : MatrixLinearNs2372.F.IsMvpolyPolyCoeffExistsPred8
  val_fld_2810 : MatrixLinearNs2372.F.WittSubspaceWeightNs10
  val_fld_1030 : MatrixLinearNs2372.F.ArtinGaloisNs32
  val_fld_874 : MatrixLinearNs2372.F.ArtinGaloisNs3102
  val_fld_5568 : MatrixLinearNs2372.F.AbsStruct64
  val_fld_1576 : MatrixLinearNs2372.F.CoreArithmeticNs234
  val_fld_4112 : MatrixLinearNs2372.F.ArtinGaloisStruct496
  val_fld_1230 : MatrixLinearNs2372.F.PolynomialRingsNs1298
  val_fld_3504 : MatrixLinearNs2372.F.BinaryPolynomial
  val_fld_6206 : MatrixLinearNs2372.F.MatrixLinearNs1854
  val_fld_6260 : MatrixLinearNs2372.F.CoreArithmeticNs1156
  val_fld_3176 : MatrixLinearNs2372.F.PolynomialRingsNs612
  val_fld_4468 : MatrixLinearNs2372.F.ArtinGaloisNs2836
  val_fld_4820 : MatrixLinearNs2372.F.ArtinGaloisStruct82
  val_fld_2902 : MatrixLinearNs2372.IsSumLePred106
  val_fld_3482 : MatrixLinearNs2372.ArtinGaloisStruct8
  val_fld_5726 : MatrixLinearNs2372.IsMatrixLinearEqZeroPred42
  val_fld_3718 : MatrixLinearNs2372.CoreArithmeticNs100
  val_fld_1038 : MatrixLinearNs2372.SchemesCurvesNs34
  val_fld_3264 : MatrixLinearNs2372.MatrixStruct112
  val_fld_5038 : MatrixLinearNs2372.ArtinGaloisNs674
  val_fld_1968 : MatrixLinearNs2372.MatrixStruct26
  val_fld_1118 : MatrixLinearNs2372.MatrixLinearNs1582
  val_fld_5694 : MatrixLinearNs2372.PolynomialRingsNs1868
  val_fld_3650 : MatrixLinearNs2372.PolynomialRingsNs2338
  val_fld_4600 : MatrixLinearNs2372.PolynomialRingsNs2174
  val_fld_4902 : MatrixLinearNs2372.ArtinGaloisNs1898
  val_fld_2114 : MatrixLinearNs2372.ArtinGaloisNs714
  val_fld_1278 : MatrixLinearNs2372.CoreArithmeticNs2540
  val_fld_5190 : MatrixLinearNs2372.MatrixLinearNs2180
  val_fld_5342 : MatrixLinearNs2372.IsAbsIffPred14
  val_fld_4796 : MatrixLinearNs2372.MvpolyPolyMatrixStruct36
  val_fld_4174 : MatrixLinearNs2372.MvpolyPolyStruct106
  val_fld_2238 : MatrixLinearNs2372.MvpolyPolyFinrankStruct26
  val_fld_4812 : MatrixLinearNs2372.IsMatrixLinearEqZeroPred34
  val_fld_2932 : MatrixLinearNs2372.PolynomialRingsNs120
  val_fld_3252 : MatrixLinearNs2372.MatrixLinearNs352
  val_fld_1930 : MatrixLinearNs2372.PolynomialRingsNs1402
  val_fld_5410 : MatrixLinearNs2372.PolynomialRingsNs736
  val_fld_3590 : MatrixLinearNs2372.IsMatrixNormExistsPred10
  val_fld_528 : MatrixLinearNs2372.IsMvpolyPolyExistsPred148
  val_fld_6708 : MatrixLinearNs2372.IsAbsEqZeroPred34
  val_fld_1932 : MatrixLinearNs2372.IsMatrixLinearIffPred134
  val_fld_5100 : MatrixLinearNs2372.IsMatrixLinearIffPred44
  val_fld_722 : MatrixLinearNs2372.IsMatrixLinearEqPred1946

theorem polynomial_rings_prop_lem_1976 (o : PolynomialRingsStruct348) (val_fld_4032 : IsConvexMeasureEqPred2) (val_fld_3052 : IsArtinGaloisExistsPred504) (h_step_hyp_20734 : IsArtinGaloisExistsPred196) (val_fld_5600 : IsArtinGaloisExistsPred34) (val_fld_3190 : IsArtinGaloisMemPred24) (h_step_hyp_56204 : IsMatrixLinearExistsPred92) :
    PolynomialRingsNs2240 :=
  have val_fld_5668 : MatrixLinearNs2372.coefficientNorm := o.val_fld_6556
  have hL2 : MatrixLinearNs2372.ArtinGaloisNs94 := o.val_fld_82 val_fld_5668
  have val_fld_4420 : MatrixLinearNs2372.ArtinGaloisNs1838 := o.val_fld_6028
  have val_fld_1586 : MatrixLinearNs2372.ConvexMeasureNs386 := o.val_fld_3242 val_fld_5668 val_fld_4420
  have val_fld_2330 : MatrixLinearNs2372.MatrixLinearNs992 := o.val_fld_3268 val_fld_5668 val_fld_4420
  have val_fld_2546 : MatrixLinearNs2372.PolynomialRingsNs2206 := o.val_fld_2216
  have val_fld_3896 : MatrixLinearNs2372.CoreArithmeticNs1968 := o.val_fld_5408 val_fld_5668 val_fld_4420 val_fld_2330 val_fld_2546
  have h_step_hyp_2358 : MatrixLinearNs2372.PolyMatrixStruct := o.val_fld_3534
  have val_fld_4714 : MatrixLinearNs2372.MatrixLinearNs368 := o.val_fld_3538 val_fld_5668 val_fld_4420 val_fld_2330 val_fld_2546 val_fld_3896 h_step_hyp_2358
  have val_fld_5750 : MatrixLinearNs2372.MatrixLinearNs2856 := o.val_fld_3676 val_fld_5668 val_fld_4420 val_fld_2330 val_fld_2546 val_fld_3896 val_fld_4714
  have val_fld_4048 : MatrixLinearNs2372.PolynomialRingsNs1912 := o.val_fld_580 val_fld_5668 val_fld_4420 val_fld_1586 val_fld_2330 val_fld_5750
  have val_fld_4274 : MatrixLinearNs2372.ArtinGaloisNs2432 := o.val_fld_780 val_fld_5668 val_fld_4420 val_fld_1586 val_fld_2330 val_fld_3896 val_fld_5750
  have val_fld_5648 : MatrixLinearNs2372.PolynomialRingsNs2336 := o.val_fld_5516 val_fld_5668 hL2 val_fld_4420 val_fld_1586
  have h_step_hyp_24254 : MatrixLinearNs2372.IsMatrixLinearIffPred70 := o.val_fld_5646 val_fld_5668 val_fld_4420 val_fld_2330 val_fld_4274
  have h_step_hyp_33856 : MatrixLinearNs2372.ArtinGaloisNs1378 := o.val_fld_1240 val_fld_5668 hL2 val_fld_4420 val_fld_2546 val_fld_3896 val_fld_4714 val_fld_5750
  have h_step_hyp_62950 : MatrixLinearNs2372.IsAbsMemPred16 := o.val_fld_80 val_fld_5668 val_fld_4420 val_fld_1586 val_fld_2330 val_fld_2546 val_fld_3896 val_fld_4714 val_fld_5750 val_fld_4274
  have h_step_hyp_48648 : MatrixLinearNs2372.IsAbsEqZeroPred16 := o.val_fld_2654 val_fld_5668 val_fld_4420 val_fld_1586 val_fld_3896 val_fld_5750 val_fld_4274
  have hS1 : MatrixLinearNs2372.ArtinGaloisNs46 := o.val_fld_2412
  have hS2 : MatrixLinearNs2372.CoreArithmeticNs2740 := o.val_fld_2754 hS1
  have val_fld_3972 : MatrixLinearNs2372.MatrixLinearNs2454 := o.val_fld_6018
  have val_fld_1558 : MatrixLinearNs2372.PolynomialRingsNs136 := o.val_fld_1244 hS1
  have val_fld_2704 : MatrixLinearNs2372.MatrixLinearNs1934 := o.val_fld_6386 hS1 hS2 val_fld_3972
  have val_fld_3632 : MatrixLinearNs2372.IsAbsExistsPred70 := o.val_fld_6258 val_fld_5668 val_fld_4420 val_fld_2330 hS1 val_fld_3972 val_fld_1558 val_fld_2704
  have h_norm_le_hyp_38 : MatrixLinearNs2372.ArtinGaloisNs2390 := o.val_fld_6562 val_fld_5668 hL2 val_fld_3972 val_fld_1558 val_fld_2704
  have h_step_hyp_7288 : MatrixLinearNs2372.PolynomialRingsNs1328 := o.val_fld_1078
  have h_step_hyp_7628 : MatrixLinearNs2372.IsAbsExistsPred124 := o.val_fld_1266 val_fld_4420 val_fld_2330 val_fld_3632
  have val_fld_3424 : MatrixLinearNs2372.ArtinGaloisNs3142 := o.val_fld_3702 val_fld_5668 val_fld_4420
  have h_step_hyp_7384 : MatrixLinearNs2372.IsAbsLtPred10 := o.val_fld_4470 val_fld_5668 hL2 val_fld_4420 val_fld_1586 val_fld_2330 val_fld_5750 val_fld_5648 val_fld_1558 val_fld_2704 val_fld_3424 h_step_hyp_7628
  have h_step_hyp_3976 : MatrixLinearNs2372.IsCompactExistsPred := o.val_fld_1222 hL2 val_fld_5750 val_fld_5648 h_step_hyp_7288 h_step_hyp_7384
  have h_step_hyp_18710 : MatrixLinearNs2372.IsLinearRecurrenceExistsPred8 := o.val_fld_2076 hL2 val_fld_5750 val_fld_5648 h_step_hyp_7288 h_step_hyp_3976
  have val_fld_5446 : MatrixLinearNs2372.IsDiffOnDiffEqPred4 := o.val_fld_534
  have val_fld_1272 : MatrixLinearNs2372.MvpolyPolyIdealStruct116 := o.val_fld_2942 val_fld_5446
  have hA1 : MatrixLinearNs2372.CombinatoricsGraphNs6 := o.val_fld_1426 val_fld_1558
  have h_step_hyp_26330 : MatrixLinearNs2372.IsMatrixLinearExistsPred50 := o.val_fld_6380 val_fld_4032 val_fld_3052 hA1
  have hA2 : MatrixLinearNs2372.MatrixLinearNs2 := o.val_fld_5758 hL2
  have val_fld_2980 : MatrixLinearNs2372.MatrixLinearNs2338 := o.val_fld_6158 val_fld_2546 val_fld_3896 val_fld_4714
  have val_fld_5760 : MatrixLinearNs2372.MatrixLinearNs224 := o.val_fld_5978
  have val_fld_918 : MatrixLinearNs2372.PolynomialRingsNs1828 := o.val_fld_2614 hL2 val_fld_5750 val_fld_5648 h_step_hyp_33856 h_step_hyp_7288 h_step_hyp_7384 hA2
  have h_step_hyp_62508 : MatrixLinearNs2372.IsDiffOnDiffNormLePred2 := o.val_fld_2058
  have h_le_hyp_15290 : MatrixLinearNs2372.ArtinGaloisNs1548 := o.val_fld_6724 h_step_hyp_62508
  have h_step_hyp_51472 : MatrixLinearNs2372.MatrixLinearNs2604 := o.val_fld_3516 hA2
  have h_step_hyp_52882 : MatrixLinearNs2372.IsCardExistsPred108 := o.val_fld_1204 hL2 val_fld_5750 hA2 val_fld_2980 val_fld_5760 val_fld_918 h_le_hyp_15290 h_step_hyp_51472
  have h_step_hyp_17852 : MatrixLinearNs2372.PolynomialRingsNs2220 := o.val_fld_5988 val_fld_2980 val_fld_5760 h_step_hyp_51472 h_step_hyp_52882
  have h_step_hyp_34814 : MatrixLinearNs2372.IsCompactNormExistsPred := o.val_fld_1460 hL2 h_step_hyp_7288 hA2
  have h_step_hyp_46340 : MatrixLinearNs2372.IsDiffAbsExistsPred := o.val_fld_1704 val_fld_1272 hL2 val_fld_5750 h_step_hyp_3976 hA2 val_fld_2980 h_step_hyp_17852 h_step_hyp_51472 h_step_hyp_34814
  have h_step_hyp_36170 : MatrixLinearNs2372.MatrixLinearNs1014 := o.val_fld_2218 val_fld_5446
  have h_step_hyp_23274 : MatrixLinearNs2372.F.InjStruct50 := o.val_fld_1492
  have hK1 : MatrixLinearNs2372.F.CoreArithmeticNs124 := o.val_fld_1800 h_step_hyp_23274
  have hP1 : MatrixLinearNs2372.F.PolynomialRingsNs244 := o.val_fld_370
  have h_step_hyp_9818 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448 := o.val_fld_2128
  have h_step_hyp_326 : MatrixLinearNs2372.F.IsAbsExistsPred170 := o.val_fld_64 h_step_hyp_9818
  have h_step_hyp_44338 : MatrixLinearNs2372.F.MvpolyPolyIdealStruct104 := o.val_fld_3156 h_step_hyp_9818
  have h_step_hyp_54540 : MatrixLinearNs2372.F.IsMvpolyPolyCoeffExistsPred8 := o.val_fld_1086 h_step_hyp_23274
  have hN1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10 := o.val_fld_6548
  have hN2 : MatrixLinearNs2372.F.ArtinGaloisNs32 := o.val_fld_2360 hN1
  have hTR : MatrixLinearNs2372.F.ArtinGaloisNs3102 := o.val_fld_2404
  have h_step_hyp_17534 : MatrixLinearNs2372.F.AbsStruct64 := o.val_fld_5080 hN1
  have hK2 : MatrixLinearNs2372.F.CoreArithmeticNs234 := o.val_fld_4878
  have h_le_hyp_3118 : MatrixLinearNs2372.F.ArtinGaloisStruct496 := o.val_fld_5636 hK1 hK2
  have h_mvpoly_poly_eq_hyp_2 : MatrixLinearNs2372.F.PolynomialRingsNs1298 := o.val_fld_540
  have hP2 : MatrixLinearNs2372.F.BinaryPolynomial := o.val_fld_1468 hK1 hK2 h_le_hyp_3118 hP1 h_step_hyp_44338
  have h_eq_hyp_1636 : MatrixLinearNs2372.F.MatrixLinearNs1854 := o.val_fld_1532 hN1 hTR h_le_hyp_3118 h_mvpoly_poly_eq_hyp_2 hP2
  have h_step_hyp_23492 : MatrixLinearNs2372.F.CoreArithmeticNs1156 := o.val_fld_6526 h_step_hyp_54540 hK2 h_mvpoly_poly_eq_hyp_2 hP1 hP2 h_eq_hyp_1636
  have h_step_hyp_29356 : MatrixLinearNs2372.F.PolynomialRingsNs612 := o.val_fld_5300 h_step_hyp_326 h_eq_hyp_1636
  have h_eq_hyp_2686 : MatrixLinearNs2372.F.ArtinGaloisNs2836 := o.val_fld_1922 hN1 hK1 hK2 h_le_hyp_3118 hP2 h_eq_hyp_1636
  have h_step_hyp_44652 : MatrixLinearNs2372.F.ArtinGaloisStruct82 := o.val_fld_5616 h_step_hyp_9818 h_step_hyp_326 hN1 hK1 hK2 h_le_hyp_3118 h_mvpoly_poly_eq_hyp_2 hP2 h_eq_hyp_1636 h_step_hyp_23492 h_step_hyp_29356 h_eq_hyp_2686
  have h_step_hyp_18688 : MatrixLinearNs2372.IsSumLePred106 := o.polynomial_rings_eq_lem_170 hL2
  have val_fld_2890 : MatrixLinearNs2372.ArtinGaloisStruct8 := o.val_fld_4160 hA2
  have h_step_hyp_61570 : MatrixLinearNs2372.IsMatrixLinearEqZeroPred42 := o.val_fld_410 hL2 val_fld_5750 hA2 val_fld_2980 val_fld_5760 h_step_hyp_17852 h_step_hyp_51472 h_step_hyp_36170 h_step_hyp_46340 val_fld_2890 hK1 hK2 h_le_hyp_3118
  have val_fld_5594 : MatrixLinearNs2372.CoreArithmeticNs100 := o.polynomial_rings_eq_lem_4586 hL2 h_step_hyp_20734 val_fld_5600
  have val_fld_5610 : MatrixLinearNs2372.SchemesCurvesNs34 := o.polynomial_rings_eq_lem_664 h_step_hyp_18688 h_step_hyp_56204 val_fld_5594
  have val_fld_4204 : MatrixLinearNs2372.MatrixStruct112 := o.val_fld_6162
  have val_fld_1540 : MatrixLinearNs2372.ArtinGaloisNs674 := o.val_fld_4304 val_fld_5668 hL2 val_fld_4420 val_fld_5750 val_fld_4048 val_fld_5648 val_fld_3424 val_fld_4204
  have h_step_hyp_62110 : MatrixLinearNs2372.MatrixStruct26 := o.polynomial_rings_eq_lem_3394
  have val_fld_1626 : MatrixLinearNs2372.MatrixLinearNs1582 := o.polynomial_rings_eq_lem_4434 val_fld_4420 h_step_hyp_62110
  have val_fld_4990 : MatrixLinearNs2372.PolynomialRingsNs1868 := o.polynomial_rings_eq_lem_3982 hL2 val_fld_5648 h_step_hyp_3976 hA2 val_fld_3190 h_step_hyp_18688 h_step_hyp_61570 val_fld_5610 hTR
  have val_fld_3622 : MatrixLinearNs2372.PolynomialRingsNs2338 := o.polynomial_rings_eq_lem_6378 hL2 val_fld_4420 val_fld_1586 val_fld_2330 val_fld_4048 val_fld_5594 val_fld_1540 h_step_hyp_62110 val_fld_1626
  have h_le_hyp_4848 : MatrixLinearNs2372.PolynomialRingsNs2174 := o.polynomial_rings_eq_lem_758 hL2 val_fld_5750 val_fld_4048 h_step_hyp_18710 hA2 val_fld_3190 val_fld_2890 h_step_hyp_61570 val_fld_5610 val_fld_4990 val_fld_3622 hTR
  have h_eq_hyp_8464 : MatrixLinearNs2372.ArtinGaloisNs1898 := o.polynomial_rings_eq_lem_2370 hL2 val_fld_5750 val_fld_4048 val_fld_5648 h_step_hyp_3976 hA2 h_step_hyp_61570 val_fld_5594 val_fld_5610 val_fld_1626 val_fld_4990 h_le_hyp_4848 hTR
  have h_step_hyp_4288 : MatrixLinearNs2372.ArtinGaloisNs714 := o.polynomial_rings_eq_lem_4986 hL2 val_fld_5750 val_fld_4048 val_fld_5648 h_step_hyp_3976 val_fld_5594 val_fld_1540 val_fld_1626 h_le_hyp_4848
  have h_step_hyp_12142 : MatrixLinearNs2372.CoreArithmeticNs2540 := o.polynomial_rings_eq_lem_1424 val_fld_4420 val_fld_1586 val_fld_5600 val_fld_5594 h_step_hyp_62110
  have val_fld_2864 : MatrixLinearNs2372.MatrixLinearNs2180 := o.val_fld_5164 h_step_hyp_48648 h_step_hyp_18688 h_step_hyp_12142 h_step_hyp_326
  have h_eq_hyp_1492 : MatrixLinearNs2372.IsAbsIffPred14 := o.val_fld_6378 hL2 val_fld_1586 val_fld_5750 val_fld_4274 val_fld_5648 hA2 h_step_hyp_61570
  have h_step_hyp_58452 : MatrixLinearNs2372.MvpolyPolyMatrixStruct36 := o.val_fld_1844
  have h_step_hyp_41748 : MatrixLinearNs2372.MvpolyPolyStruct106 := o.val_fld_5232
  have h_step_hyp_55404 : MatrixLinearNs2372.MvpolyPolyFinrankStruct26 := o.val_fld_3452 h_step_hyp_58452 h_step_hyp_41748
  have h_step_hyp_4462 : MatrixLinearNs2372.IsMatrixLinearEqZeroPred34 := o.val_fld_3022 val_fld_5668 val_fld_4420 val_fld_2330 val_fld_2546 val_fld_3896 val_fld_4274
  have val_fld_5822 : MatrixLinearNs2372.PolynomialRingsNs120 := o.val_fld_5872 val_fld_2546 val_fld_3896 val_fld_4714 h_step_hyp_55404 h_step_hyp_41748 h_step_hyp_4462
  have val_fld_6406 : MatrixLinearNs2372.MatrixLinearNs352 := o.val_fld_1724 hL2 val_fld_5750 val_fld_4274 hA2 val_fld_2890 h_step_hyp_61570 hK1 hK2 h_le_hyp_3118 hN1 h_eq_hyp_1492 val_fld_5822
  have val_fld_5644 : MatrixLinearNs2372.PolynomialRingsNs1402 := o.val_fld_3524 hL2 val_fld_5648 hA2 hTR h_eq_hyp_1492
  have val_fld_1524 : MatrixLinearNs2372.PolynomialRingsNs736 := o.val_fld_1734 hL2 val_fld_5750 val_fld_4274 val_fld_5648 h_step_hyp_24254 val_fld_3632 hA2 h_eq_hyp_1492 val_fld_6406 val_fld_5644
  have h_step_hyp_21602 : MatrixLinearNs2372.IsMatrixNormExistsPred10 := o.val_fld_2666
  have h_step_hyp_20454 : MatrixLinearNs2372.IsMvpolyPolyExistsPred148 := o.val_fld_1054 hL2 h_step_hyp_7288 hA2 h_step_hyp_21602
  have h_step_hyp_18676 : MatrixLinearNs2372.IsAbsEqZeroPred34 := o.val_fld_1948 val_fld_5668 val_fld_4274 hA2 h_step_hyp_46340
  have h_step_hyp_8534 : MatrixLinearNs2372.IsMatrixLinearIffPred134 := o.val_fld_6534 hL2
  have h_step_hyp_14450 : MatrixLinearNs2372.IsMatrixLinearIffPred44 := o.val_fld_1040 hL2 hA2 h_mvpoly_poly_eq_hyp_2 h_step_hyp_20454 h_step_hyp_18676 h_step_hyp_8534
  have h_step_hyp_43210 : MatrixLinearNs2372.IsMatrixLinearEqPred1946 := o.val_fld_6382 val_fld_5668 hL2 val_fld_4274 hA2 val_fld_2890 h_step_hyp_61570 h_le_hyp_3118 hN1 hN2 h_step_hyp_17534 h_eq_hyp_1492 h_step_hyp_14450
  ⟨val_fld_5668, hL2, val_fld_4420, val_fld_1586, val_fld_2330, val_fld_2546, val_fld_3896, h_step_hyp_2358, val_fld_4714, val_fld_5750, val_fld_4048, val_fld_4274,
   val_fld_5648, h_step_hyp_24254, h_step_hyp_33856, h_step_hyp_62950, h_step_hyp_48648, hS1, hS2, val_fld_3972, val_fld_1558, val_fld_2704, val_fld_3632, h_norm_le_hyp_38,
   h_step_hyp_7288, h_step_hyp_7628, val_fld_3424, h_step_hyp_7384, h_step_hyp_3976, h_step_hyp_18710, val_fld_5446, val_fld_1272, hA1, h_step_hyp_26330, hA2, val_fld_2980,
   val_fld_5760, val_fld_918, h_step_hyp_62508, h_le_hyp_15290, h_step_hyp_51472, h_step_hyp_52882, h_step_hyp_17852, h_step_hyp_34814, h_step_hyp_46340, h_step_hyp_36170, h_step_hyp_23274, hK1,
   hP1, h_step_hyp_9818, h_step_hyp_326, h_step_hyp_44338, h_step_hyp_54540, hN1, hN2, hTR, h_step_hyp_17534, hK2, h_le_hyp_3118, h_mvpoly_poly_eq_hyp_2,
   hP2, h_eq_hyp_1636, h_step_hyp_23492, h_step_hyp_29356, h_eq_hyp_2686, h_step_hyp_44652, h_step_hyp_18688, val_fld_2890, h_step_hyp_61570, val_fld_5594, val_fld_5610, val_fld_4204,
   val_fld_1540, h_step_hyp_62110, val_fld_1626, val_fld_4990, val_fld_3622, h_le_hyp_4848, h_eq_hyp_8464, h_step_hyp_4288, h_step_hyp_12142, val_fld_2864, h_eq_hyp_1492, h_step_hyp_58452,
   h_step_hyp_41748, h_step_hyp_55404, h_step_hyp_4462, val_fld_5822, val_fld_6406, val_fld_5644, val_fld_1524, h_step_hyp_21602, h_step_hyp_20454, h_step_hyp_18676, h_step_hyp_8534, h_step_hyp_14450,
   h_step_hyp_43210⟩

theorem PolynomialRingsNs2240.mvpoly_poly_exists_of_ideal_prime_lem (f : PolynomialRingsNs2240) : ArtinGaloisStruct436 := matrix_linear_eq_lem_1086 f.val_fld_4652 f.val_fld_5726
theorem PolynomialRingsNs2240.conj (f : PolynomialRingsNs2240) (o : PolynomialRingsStruct348) (h_step_hyp_12104 : WittSubspaceNs26) : IsFinrankExistsPred106 :=
  o.polynomial_rings_eq_lem_4030 f.val_fld_4652 h_step_hyp_12104 f.val_fld_4196 f.val_fld_1554 f.val_fld_2752 f.val_fld_6634 f.val_fld_824 f.val_fld_3580 f.val_fld_3718 f.val_fld_1118 f.val_fld_4902 f.val_fld_2114 f.val_fld_1278

theorem matrixDef_10 (o : PolynomialRingsStruct348) (val_fld_4032 : IsConvexMeasureEqPred2) (val_fld_3052 : IsArtinGaloisExistsPred504) (h1 : IsArtinGaloisExistsPred268) (h2 : IsArtinGaloisExistsPred196) (h3 : IsArtinGaloisExistsPred34) (h4 : IsArtinGaloisMemPred24)
    (h5 : IsMatrixLinearExistsPred92) (h_step_hyp_12104 : PolynomialRingsNs2240 → WittSubspaceNs26) (h_step_hyp_146 : PolynomialRingsNs2240 → MatrixLinearNs1428) (hC : PolynomialRingsNs2240 → IsMatrixLinearLtPred54) (hX : PolynomialRingsNs2240 → IsFinrankExistsPred106 → IsArtinGaloisEqPred1432) :
    ZilberPink :=
  have f := polynomial_rings_prop_lem_1976 o val_fld_4032 val_fld_3052 h2 h3 h4 h5
  have hc := f.conj o (h_step_hyp_12104 f)
  matrix_linear_prop_lem_2282 val_fld_3052 f.val_fld_4652 h1 (h_step_hyp_146 f) (hC f) (hX f hc) f.val_fld_3482 f.val_fld_5342
    (o.val_fld_2964 f.val_fld_574 f.val_fld_4024 f.val_fld_1554 f.val_fld_6634 f.val_fld_6048 f.val_fld_824 f.val_fld_5868 f.val_fld_3636 f.val_fld_5726 f.val_fld_1230 hc f.val_fld_5190 f.val_fld_5342)
    f.val_fld_5410 f.val_fld_6206 f.val_fld_4820 f.val_fld_722

end MatrixLinearNs2372
