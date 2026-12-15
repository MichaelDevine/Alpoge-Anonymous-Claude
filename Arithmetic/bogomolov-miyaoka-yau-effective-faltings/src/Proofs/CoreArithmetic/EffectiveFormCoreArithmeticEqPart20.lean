import Proofs.PolynomialRings.EffectiveFormPolynomialRingsEqPart11
import Proofs.PolynomialRings.EffectiveFormConvexMeasureNs1988
namespace Arithmetic2.EffectiveForm

theorem core_arithmetic_eq_lem_22108 : IsMatrixLinearEqPred1754 := fun hD hT h_eq_hyp_4996 _ hP hR =>
  { el := fun hC coreArithmeticDef_2268 hy => PolynomialRingsNs332.polynomial_rings_eq_lem_2736 hD hT hP hR hC coreArithmeticDef_2268 hy
    eq := fun hC hφ hψ => PolynomialRingsNs332.polynomial_rings_eq_lem_5132 hD hT hP hR hC hφ hψ
    const := fun hC ha => PolynomialRingsNs332.polynomial_rings_eq_lem_570 hD hT hP hR hC ha
    gen := fun j hC => PolynomialRingsNs332.polynomial_rings_eq_lem_1546 hD hT hP hR hC j
    add := fun hC hφ hψ => PolynomialRingsNs332.polynomial_rings_eq_lem_3168 hD hT h_eq_hyp_4996 hP hR hC hφ hψ
    mul := fun hC hφ hψ => PolynomialRingsNs332.polynomial_rings_eq_lem_2094 hD hT h_eq_hyp_4996 hP hR hC hφ hψ
    inv := fun hC hφ => PolynomialRingsNs332.polynomial_rings_eq_lem_3092 hD hT h_eq_hyp_4996 hP hR hC hφ
    graph := fun hC core_arithmetic_eq_lem_17194 he h => PolynomialRingsNs332.polynomial_rings_prop_lem_1508 hD hT hP hR hC core_arithmetic_eq_lem_17194 he h
    ex := fun e hC core_arithmetic_eq_lem_17194 hb h => PolynomialRingsNs332.polynomial_rings_exists_lem_270 hD hT hP hR hC e core_arithmetic_eq_lem_17194 hb h }

end Arithmetic2.EffectiveForm

