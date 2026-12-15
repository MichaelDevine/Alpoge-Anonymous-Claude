module
public import Proofs.PolynomialRings.RationalValuesSumMem2
public import Proofs.CombinatoricsGraph.RationalValuesWittSubspaceEq
public import Proofs.CombinatoricsGraph.RationalValuesSumProd12
public import Proofs.LinearRecurrence.RationalValuesArtinGaloisEq
public import Proofs.ArtinGalois.RationalValuesPolynomialRings10
public import Proofs.ArtinGalois.RationalValuesCasesPolyDerivNe
public import Proofs.MatrixLinear.RationalValuesMvpolyPolyEq
public import Proofs.SchemesCurves.RationalValuesConstructionPolyDerivSupp
public import Proofs.ArtinGalois.RationalValuesMvpolyPolyEq
public import Proofs.ArtinGalois.RationalValuesDerivEq262Part2
public import Proofs.MatrixLinear.RationalValuesInjMatrixDet
public import Proofs.CombinatoricsGraph.RationalValuesSumMem10
public import Proofs.MatrixLinear.RationalValuesMvpolyPolyCoeff
public import Proofs.ArtinGalois.RationalValuesMatrixMonoMatrix
public import Proofs.MatrixLinear.RationalValuesAttributeMatrixLinearStruct168
public import Proofs.CoreArithmetic.RationalValuesPolyDerivSupp
public import Proofs.ArtinGalois.RationalValuesArtinGalois400
public import Proofs.PolynomialRings.RationalValuesAbelianHeights2
public import Proofs.SchemesCurves.RationalValuesSchemesCurves2
public import Proofs.ArtinGalois.RationalValuesArtinGaloisEqPart4
public import Proofs.ArtinGalois.RationalValuesGaussMatrixLinearMem
public import Proofs.CombinatoricsGraph.RationalValuesValArtinGaloisEq
public import Proofs.ArtinGalois.RationalValuesValuationEqPrimeSpectrum
public import Proofs.ArtinGalois.RationalValuesMvpolyPolyIff
public import Proofs.PolynomialRings.RationalValuesPolynomialRings232
public import Proofs.PolynomialRings.RationalValuesCoeffNatDeg
public import Proofs.ArtinGalois.RationalValuesArtinGaloisEq
public import Proofs.PolynomialRings.RationalValuesPolynomialRingsEq
public import Proofs.ArtinGalois.RationalValuesDerivEq262
public import Proofs.PolynomialRings.RationalValuesConvexMeasure696

@[expose] public section

namespace Arithmetic2.Deduction.RationalValues

theorem core_arithmetic_prop_lem_2590 : WittSubspaceNs1034 where
  wittSubspaceDef_454 := wittSubspaceDef_454
  witt_subspace_eq_lem_2160 := witt_subspace_eq_lem_2160
  contNormDef := contNormDef
  linear_recurrence_eq_lem_776 := linear_recurrence_eq_lem_776
  artin_galois_eq_lem_1938 := artin_galois_eq_lem_1938
  witt_subspace_eq_lem_192 := witt_subspace_eq_lem_192
  matrix_linear_eq_lem_8932 := matrix_linear_eq_lem_8932
  combinatoricsGraphDef_480 := combinatoricsGraphDef_480
  matrix_eq_lem_1484 := matrix_eq_lem_1484
  artin_galois_eq_lem_9512 := artin_galois_eq_lem_9512
  matrix_linear_eq_lem_12008 := matrix_linear_eq_lem_12008
  taylor := deriv_sum_eq_of_mvpoly_poly_lem_4
  matrix_linear_eq_lem_10254 := matrix_linear_eq_lem_10254
  artin_galois_eq_lem_8106 := artin_galois_eq_lem_8106
  matrix_linear_eq_lem_10988 := matrix_linear_eq_lem_10988
  simple := poly_deriv_ne_zero_lem
  specialise := specialise
  polynomial_rings_eq_lem_5794 := polynomial_rings_eq_lem_5794
  lift := lift
  artin_galois_eq_lem_5300 := artin_galois_eq_lem_5300
  finPlaceAbsDef := finPlaceAbsDef
  core_arithmetic_eq_lem_10720 := core_arithmetic_eq_lem_10720
  artin_galois_eq_lem_4046 := artin_galois_eq_lem_4046
  artin_galois_eq_lem_214 := artin_galois_eq_lem_214
  cover := SchemesCurvesNs32
  independent := artin_galois_prop_lem_8
  matrix_linear_eq_lem_4504 := matrix_linear_eq_lem_4504
  contDef_14 := contDef_14
  artin_galois_eq_lem_7262 := artin_galois_eq_lem_7262
  derivDef_126 := derivDef_126

theorem core_arithmetic_eq_lem_2658 : MvpolyPolyAbsStruct44 → PolynomialRingsStruct156 → IsMatrixMatrixEqPred → NoRatPairing :=
  core_arithmetic_prop_lem_2590.top

end Arithmetic2.Deduction.RationalValues
