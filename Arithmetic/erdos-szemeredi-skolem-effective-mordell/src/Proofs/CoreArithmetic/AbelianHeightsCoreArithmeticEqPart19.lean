import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart12
import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsDvd
import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEq
import Proofs.ComplexAnalytic.AbelianHeightsComplexAnalytic104
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic3336
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart77
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart58
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesExistsPart4
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesFrequently
import Proofs.ArtinGalois.CoreArithmeticNs2522IdealEq302
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart19

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_eq_lem_5536 : IsMatrixLtPred40 :=
  CoreArithmeticNs2522.schemes_curves_exists_lem_24

theorem core_arithmetic_eq_lem_16492 (hP : IsPolynomialRingsExistsPred408) : IsMvpolyPolyFinrankExistsPred66 :=
  polynomial_rings_prop_lem_634 hP complex_analytic_eq_lem_588

theorem core_arithmetic_prop_lem_2424 (hC : Arithmetic2.WittSubspaceWeightNs10.Core.IsCardExistsPred32) (hP : IsPolynomialRingsExistsPred408) :
    IsMvpolyPolyFinrankExistsPred100 :=
  abelian_heights_eq_lem_1482 (core_arithmetic_eq_lem_7486 hC) (core_arithmetic_eq_lem_16492 hP)

theorem core_arithmetic_prop_lem_1146 (hC : Arithmetic2.WittSubspaceWeightNs10.Core.IsCardExistsPred32)
    (hP : IsPolynomialRingsExistsPred408) : IsMvpolyPolyFinrankExistsPred70 :=
  polynomial_rings_prop_lem_1566 (core_arithmetic_prop_lem_2424 hC hP)

theorem core_arithmetic_prop_lem_2302 (hC : Arithmetic2.WittSubspaceWeightNs10.Core.IsCardExistsPred32) (hP : IsPolynomialRingsExistsPred408) :
    IsPrimeSpectrumIdealNormIdealExistsPred6 :=
  core_arithmetic_prop_lem_3374 (core_arithmetic_prop_lem_2424 hC hP) CoreArithmeticNs2522.artin_galois_ne_zero_lem_266
    CoreArithmeticNs2522.schemes_curves_exists_lem_4 core_arithmetic_eq_lem_5536
    CoreArithmeticNs2522.schemes_curves_ne_zero_lem_36

theorem core_arithmetic_eq_lem_12468 (hC : Arithmetic2.WittSubspaceWeightNs10.Core.IsCardExistsPred32) : IsPrimeSpectrumFinrankExistsPred2 :=
  core_arithmetic_prop_lem_2102 (core_arithmetic_eq_lem_7486 hC) CoreArithmeticNs2522.core_arithmetic_eq_lem_25330
    core_arithmetic_eq_lem_14038

end Arithmetic2.AbelianHeights
