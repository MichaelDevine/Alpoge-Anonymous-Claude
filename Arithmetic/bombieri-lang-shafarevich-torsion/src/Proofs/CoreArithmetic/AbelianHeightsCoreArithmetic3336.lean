module
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart5
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart13
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart58
public import Proofs.PolynomialRings.AbelianHeightsModelPolynomialRings446
public import Proofs.CoreArithmetic.AbelianHeightsFinrankCardEq
public import Proofs.CoreArithmetic.AbelianHeightsSumMem724
public import Proofs.ArtinGalois.AbelianHeightsBaseChangeArtinGalois1002
public import Proofs.ArtinGalois.AbelianHeightsPrimeSpectrumIdealPart2
public import Proofs.SchemesCurves.AbelianHeightsFinrankEq318
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart11
public import Proofs.CoreArithmetic.AbelianHeightsContDerivDiff
public import Proofs.SchemesCurves.AbelianHeightsMvpolyPoly444Part2
public import Proofs.SchemesCurves.AbelianHeightsMatrix692
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesLe
public import Proofs.SchemesCurves.AbelianHeightsMvpolyPoly444
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisEqPart6
public import Proofs.SchemesCurves.AbelianHeightsCombinationSchemesCurvesEq
public import Proofs.AbelianHeights.IdealMemPrime
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEq
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesLePart2
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart12
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart9
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesExists

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_prop_lem_3336 (hθ : IsMvpolyPolyFinrankExistsPred100) (h₁ : IsPrimeSpectrumFinrankMatrixExistsPred2) (hb : IsMatrixLtPred26)
    (hgen : IsMatrixLtPred40) (hD : MatrixDetStruct26) (hT : IsGaloisIdealDiscrExistsPred)
    (hL : IsDiffMatrixEqPred2) (hP : IsMatrixPrimeEqPred2) (hN : IsMatrixLtPred6)
    (hH : IsMatrixLtPred24) : IsPrimeSpectrumIdealNormIdealExistsPred6 :=
  core_arithmetic_prop_lem_1952 hθ h₁ hb hgen hD hT hL hP hN hH schemes_curves_eq_lem_1900
    schemes_curves_eq_lem_3030 schemes_curves_eq_lem_234 schemes_curves_eq_lem_3504
    schemes_curves_eq_lem_2792 core_arithmetic_eq_lem_6956 schemes_curves_eq_lem_2742
    schemes_curves_eq_lem_2088 schemes_curves_eq_lem_1642 schemes_curves_eq_lem_166
    schemes_curves_eq_lem_1214 artin_galois_eq_lem_6478 polynomial_rings_eq_lem_5558
    core_arithmetic_eq_lem_19936 coeff_eq_lem_376 prime_spectrum_eq_lem_8
    coeff_eq_lem_854 abelian_heights_eq_lem_1464 schemes_curves_eq_lem_956
    ideal_eq_lem_8

theorem core_arithmetic_prop_lem_3374 (hθ : IsMvpolyPolyFinrankExistsPred100) (h₁ : IsPrimeSpectrumFinrankMatrixExistsPred2) (hb : IsMatrixLtPred26)
    (hgen : IsMatrixLtPred40) (hD : MatrixDetStruct26) : IsPrimeSpectrumIdealNormIdealExistsPred6 :=
  core_arithmetic_prop_lem_3336 hθ h₁ hb hgen hD core_arithmetic_eq_lem_14038 matrix_linear_eq_lem_8244
    polynomial_rings_eq_lem_810 mvpoly_poly_matrix_exists_lem_16 polynomial_rings_eq_lem_3892

end Arithmetic2.AbelianHeights
