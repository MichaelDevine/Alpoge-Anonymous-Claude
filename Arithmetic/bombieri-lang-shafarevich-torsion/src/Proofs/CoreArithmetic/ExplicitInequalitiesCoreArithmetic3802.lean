module
public import Proofs.MatrixLinear.ExplicitInequalitiesAwayWittSubspaceMvpoly
public import Proofs.PolynomialRings.ExplicitInequalitiesPolynomialRingsEq
public import Proofs.PolynomialRings.ExplicitInequalitiesMvpolyPolyEq
public import Proofs.PolynomialRings.ExplicitInequalitiesPolynomialRingsEqPart4
public import Proofs.PolynomialRings.ExplicitInequalitiesPolynomialRingsMvpoly
public import Proofs.PolynomialRings.ExplicitInequalitiesPolynomialRingsEqPart5
public import Proofs.PolynomialRings.ExplicitInequalitiesMvpolyPolyCoeff
public import Proofs.MatrixLinear.ExplicitInequalitiesMvpolyPolyLe
public import Proofs.PolynomialRings.ExplicitInequalitiesPolynomialRingsNs1566

@[expose] public section

namespace Arithmetic2.AbelianHeights.ExplicitInequalities

open Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256

theorem core_arithmetic_prop_lem_3802 {G G' : ℕ → ℕ} (h_step_hyp_46212 : CoreArithmeticNs78 1 G G')
    (h_step_hyp_24396 : IsMvpolyPolyIdealExistsPred10 G) (hR : CoreArithmeticNs58 G) : IsMatrixLinearNeZeroPred44 G' :=
  matrix_linear_prop_lem_486
    (polynomial_rings_eq_lem_4308 mvpoly_poly_abs_eq_lem_40 mvpoly_poly_ideal_eq_lem_128)
    (ideal_eq_lem_246 mvpoly_poly_abs_eq_lem_40) polynomial_rings_eq_lem_4546
    (matrix_linear_eq_lem_1188 mvpoly_poly_abs_lt_lem_6) polynomial_rings_eq_lem_1888
    h_step_hyp_46212 h_step_hyp_24396 hR

theorem core_arithmetic_prop_lem_1108 (G G' : ℕ → ℕ) (h_step_hyp_46212 : CoreArithmeticNs78 1 G G')
    (h : ConvexMeasureNs2232 G ∧ PolynomialRingsNs100 G ∧ SchemesCurvesNs112 G) : IsMatrixLinearNeZeroPred44 G' :=
  core_arithmetic_prop_lem_3802 h_step_hyp_46212 h.2.1.2.2.2.2.2.1 h.2.2.1

end Arithmetic2.AbelianHeights.ExplicitInequalities
