import Proofs.MatrixLinear.ArtinGaloisNs188PolyTotDeg
import Proofs.CoreArithmetic.ArtinGaloisNs188ArtinGaloisNs1088
import Proofs.CoreArithmetic.PolynomialRingsNs882CoreArithmeticLe
import Proofs.PolynomialRings.PolynomialRingsNs882MatrixLinearMvpoly
import Proofs.CoreArithmetic.MatrixLinearNs434CoreArithmeticEq

set_option autoImplicit false
namespace PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs188
open PureShimura
theorem core_arithmetic_prop_lem_452 (lv : F.CanonicalHeights) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (it : AbelianHeightsNs16.CoreArithmeticNs1416) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (hc : Lie.IsFinrankClosedConvexExistsPred) (tensorKronecker : CoreArithmeticNs3740.ArtinGaloisStruct496) (tr : CoreArithmeticNs3740.ArtinGaloisNs3102) (gp : CoreArithmeticNs3740.IsPolynomialRingsIffPred) (matrix_linear_le_of_matrix_lem_2 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2)
    (deriv_norm_integral_le_lem_2 : PolynomialRingsNs1568.MvpolyPolyIdealStruct6) (f1 : MatrixLinearNs1676.IsMatrixNormExistsPred) (artin_galois_eq_lem_4524 : IsMvpolyPolyLinIndepExistsPred) (artin_galois_eq_lem_1990 : CoreArithmeticNs1860 (A 20)) {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) : IsMatrixDetCardExistsPred F :=
  artin_galois_eq_lem_2130 matrix_linear_le_of_matrix_lem_2 gp PolynomialRingsNs882.prime_spectrum_ideal_norm_ideal_le_lem_2 (PolynomialRingsNs882.matrix_eq_lem_1402 lv poly_prop_of_coeff_lem_4 it ho) (val_iff_lem_392 poly_prop_of_coeff_lem_4 deriv_norm_integral_le_lem_2 matrix_linear_le_of_matrix_lem_2 f1) (polynomial_rings_eq_lem_4330 matrix_linear_le_of_matrix_lem_2 artin_galois_eq_lem_4524) (MatrixLinearNs434.core_arithmetic_eq_lem_13556 tensorKronecker tr)
    (matrix_linear_eq_lem_3232 matrix_linear_le_of_matrix_lem_2 gp (val_iff_lem_392 poly_prop_of_coeff_lem_4 deriv_norm_integral_le_lem_2 matrix_linear_le_of_matrix_lem_2 f1) (MatrixLinearNs434.core_arithmetic_eq_lem_15584 hc)) artin_galois_eq_lem_1990 F g
end PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs188
