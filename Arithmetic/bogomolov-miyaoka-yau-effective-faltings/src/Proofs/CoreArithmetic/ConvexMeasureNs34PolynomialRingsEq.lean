import Proofs.SchemesCurves.ParshinSchemeExistsPred4

namespace Arithmetic2.Parshin.ConvexMeasureNs34

open SmoothCurve

theorem polynomial_rings_eq_lem_56 (h1 : IsSchemesCurvesEqPred214) (h2 : IsSchemesCurvesEqPred330) (h3 : IsWittSubspaceEqPred508) (h4 : IsSchemesCurvesEqPred312) (h5 : IsSchemesCurvesEqPred196)
    (core_arithmetic_eq_lem_23628 : PolynomialRingsNs416) (h7 : IsSchemesCurvesEqPred186) (h_dvd_hyp_98 : IsSchemesCurvesEqPred284) : CoreArithmeticStruct334 → AbelianHeightsStateNs.WittSubspaceStruct26 → AbelianHeightsStateNs.ConvexMeasureNs60 →
    AbelianHeightsStateNs.MatrixLinearNs724 → AbelianHeightsStateNs.IsIdealPrimeExistsPred → IsSchemeExistsPred4 := fun b j r c s =>
  h_dvd_hyp_98 b (h2 j h1) (h3 b) h4 (h7 b (h5 r c s) (core_arithmetic_eq_lem_23628 c))

end Arithmetic2.Parshin.ConvexMeasureNs34
