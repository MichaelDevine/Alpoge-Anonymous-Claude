import Proofs.PolynomialRings.PolynomialRingsNs768DetNormLe
import Proofs.CombinatoricsGraph.PolynomialRingsNs856PolyCardExists
import Proofs.PolynomialRings.UPolynomialRingsNe
import Proofs.PolynomialRings.PolynomialRingsNs296PolynomialRingsLe
import Proofs.ArtinGalois.UExists188
import Proofs.PolynomialRings.PolynomialRingsNs1764CoreArithmeticEq
import Proofs.PolynomialRings.CoreArithmeticNs16AbsLePred36
import Proofs.LinearRecurrence.CoreArithmeticNs16NormLeCoeff

set_option autoImplicit false
namespace PureShimuraBounds.PolynomialRingsNs768
open PureShimura PureShimura.H

theorem ncard_supp_eq_zero_of_lin_indep_lem (q : IsMvpolyPolyExistsPred210) (h : IsMvpolyPolyExistsPred98) : ConvexMeasureStruct12 := PolynomialRingsNs296.polynomial_rings_eq_lem_3702 matrix_linear_eq_lem_13958 norm_integral_eq_of_measurable_lem abelian_heights_eq_lem_3072 CoreArithmeticNs16.polynomial_rings_eq_lem_1340 q h
theorem core_arithmetic_eq_lem_236 (s : IsPolynomialRingsExistsPred170) (h : IsMvpolyPolyExistsPred98) (t : IsIdealExistsPred12) (p : IsMvpolyPolyCoeffEqZeroPred8) : IsCompactNormExistsPred := PolynomialRingsNs1790.PolynomialRingsNs1764.core_arithmetic_eq_lem_236 norm_integral_eq_of_measurable_lem s h t p PolynomialRingsNs856.polynomial_rings_prop_of_mvpoly_poly_lem_814
theorem artin_galois_eq_lem_5126 (q : IsMvpolyPolyExistsPred210) (h : IsMvpolyPolyExistsPred98) (s : IsPolynomialRingsExistsPred170) (c : MatrixLinearNs2372.ComplexAnalyticNs108.IsArtinGaloisExistsPred68) (g : MatrixLinearNs2372.ComplexAnalyticNs108.FinrankCardStruct) : MatrixLinearNs812 true := U.artin_galois_eq_lem_8962 matrix_linear_eq_lem_13958 CoreArithmeticNs16.linear_recurrence_eq_lem_668 (ncard_supp_eq_zero_of_lin_indep_lem q h) s c g
theorem finrank_ne_lem (q : IsMvpolyPolyExistsPred210) (h : IsMvpolyPolyExistsPred98) (s : IsPolynomialRingsExistsPred170) (t : IsIdealExistsPred12) (p : IsMvpolyPolyCoeffEqZeroPred8) (b : MatrixLinearNs2372.ComplexAnalyticNs108.IsFinrankExistsPred134) (g : MatrixLinearNs2372.ComplexAnalyticNs108.FinrankCardStruct) : MatrixLinearNs812 false :=
  matrix_linear_le_lem_1930 matrix_linear_eq_lem_13958 polynomial_rings_le_lem_176 norm_integral_eq_of_measurable_lem abelian_heights_eq_lem_3072 mono CoreArithmeticNs16.linear_recurrence_eq_lem_668 (ncard_supp_eq_zero_of_lin_indep_lem q h) (core_arithmetic_eq_lem_236 s h t p) b g

end PureShimuraBounds.PolynomialRingsNs768
