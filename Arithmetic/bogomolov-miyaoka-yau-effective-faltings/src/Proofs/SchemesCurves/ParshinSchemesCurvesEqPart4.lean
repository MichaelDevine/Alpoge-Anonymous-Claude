import Proofs.ArtinGalois.ArtinGaloisNs2700ZmodExists60
import Proofs.SchemesCurves.FewOptimalMatrixLinear
import Proofs.SchemesCurves.WittSubspaceNs958SchemesCurvesLe
import Proofs.SchemesCurves.ParshinSchemesCurvesEq

namespace Arithmetic2.Parshin

open WittSubspaceNs958

theorem schemes_curves_eq_lem_3826 : IsPrimeSpectrumFinrankLogExistsPred := (matrix_linear_prop_lem_2180 scheme_eq_lem_210 change scheme_eq_lem_200 MatrixLinearNs1334.core_arithmetic_eq_lem_25480 schemes_curves_le_lem_2).1

theorem schemes_curves_eq_lem_426 : IsPrimeSpectrumIdealNormIdealExistsPred4 := (matrix_linear_prop_lem_2180 scheme_eq_lem_210 change scheme_eq_lem_200 MatrixLinearNs1334.core_arithmetic_eq_lem_25480 schemes_curves_le_lem_2).2

theorem schemes_curves_eq_lem_2030 : AbelianHeightsStruct180 := matrix_linear_ne_zero_lem_578 scheme_eq_lem_210 change

theorem schemes_curves_eq_lem_264 : IsSchemeExistsPred4 := ConvexMeasureNs34.done convexMeasureDef_638.1 convexMeasureDef_638.2.1 convexMeasureDef_638.2.2.1 convexMeasureDef_638.2.2.2.1 convexMeasureDef_638.2.2.2.2

theorem scheme_eq_lem_222 : IsPrimeSpectrumValExistsPred6 :=
  ArtinGaloisNs2700.done (core_arithmetic_eq_lem_136 scheme_eq_lem_210 change) matrix_linear_eq_lem_7804.val_fld_4818 convexMeasureDef_638.1 convexMeasureDef_638.2.1 convexMeasureDef_638.2.2.1 convexMeasureDef_638.2.2.2.1 convexMeasureDef_638.2.2.2.2

theorem scheme_eq_lem_232 : Scheme.SchemesCurvesStruct48 := (Scheme.core_arithmetic_eq_lem_304 scheme_eq_lem_210 matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem).scheme_eq_lem_232

theorem scheme_eq_lem_356 : ValAbsStruct2 := FewOptimal.scheme_eq_lem_356 convexMeasureDef_638.1 Scheme.SchemesCurvesNs104 scheme_eq_lem_232

theorem exact : PolynomialRingsNs34 := FewOptimal.exact scheme_eq_lem_356 schemes_curves_eq_lem_426

theorem core_arithmetic_eq_lem_936 : PolynomialRingsNs368 := core_arithmetic_prop_lem_2122 MatrixLinearNs1334.core_arithmetic_eq_lem_25480

end Arithmetic2.Parshin
