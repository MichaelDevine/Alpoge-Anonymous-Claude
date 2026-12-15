import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs342TendstoNormExists
import Proofs.CoreArithmetic.SearchHeightsCoreArithmeticEqPart2
import Proofs.AbelianHeights.SearchHeightsDiscrLogAbs
import Proofs.SchemesCurves.SchemeSettingMvpolyPoly370
import Proofs.MatrixLinear.SchemeSettingSchemesCurvesEqPart2
import Proofs.MatrixLinear.SchemeSettingIdealPrimeEq
import Proofs.ArtinGalois.SchemeSettingCoreArithmetic300
import Proofs.PolynomialRings.SchemeSettingPolynomialRingsEqPart4

namespace Arithmetic2.SearchHeights

open V.SchemeSetting

theorem schemesCurvesDef_520 : CoreArithmeticNs3118 PolynomialRingsNs264.coreArithmeticDef_2072 := fun g P T m f a b c d e i j k l F _ _ y s =>
  (CoreArithmeticNs342.tendsto_norm_exists_lem.2.2.2.1 g P T m f ⟨⟨a, b, c, d⟩, e, i⟩ ⟨j, k⟩ l F y s).imp_right fun h => by simpa using h

theorem coreArithmeticDef_52 : ArtinGaloisNs50 := core_arithmetic_prop_lem_160 (schemesCurvesDef_520.mono CoreArithmeticNs342.core_arithmetic_le_lem_458) matrix_linear_eq_lem_11838
  schemes_curves_eq_lem_2386 matrix_linear_eq_lem_9578 artin_galois_eq_lem_2834

theorem core_arithmetic_eq_lem_7734 : PolynomialRingsStruct32 :=
  matrix_linear_eq_lem_8870 polynomial_rings_eq_lem_482 schemes_curves_eq_lem_2386 matrix_linear_eq_lem_9578

theorem core_arithmetic_eq_lem_1114 : IsMvpolyPolyNeZeroPred56 := polynomial_rings_exists_lem_698 Hyperbolic.core_arithmetic_eq_lem_15680 core_arithmetic_eq_lem_7734

theorem core_arithmetic_eq_lem_5592 : IsPolyFinrankIrredExistsPred2 :=
  abelian_heights_eq_lem_536 polynomial_rings_eq_lem_4126 linear_recurrence_prop_lem_14 core_arithmetic_eq_lem_15592 schemes_curves_eq_lem_1492 coreArithmeticDef_52 core_arithmetic_eq_lem_7734 core_arithmetic_eq_lem_1114

end Arithmetic2.SearchHeights
