import Proofs.CoreArithmetic.CoreArithmeticNs186MatrixLinearNs1762
import Proofs.PolynomialRings.PolynomialRingsNs1318PolynomialRingsNs2228
import Proofs.MatrixLinear.MatrixLinearNs416MatrixLinearEq

set_option autoImplicit false
namespace PureShimuraBounds.PolynomialRingsNs1402.CoreArithmeticNs186
variable (H : MatrixLinearNs1762) {F : ℕ → ℕ} (g : PolynomialRingsNs712 F)
include H g
theorem polynomial_rings_eq_lem_2490 : IsMatrixDetDerivEqPred F :=
  PolynomialRingsNs1318.polynomial_rings_eq_lem_2490 ⟨H.lv, H.core_arithmetic_le_lem_6338, H.complex_analytic_eq_lem_634, H.abs_subset_lem, H.poly_prop_of_coeff_lem_4, H.it, H.ho, H.matrix_linear_le_of_matrix_lem_2, H.ja, H.pr, H.id, norm_le_lem_672 H, CoreArithmeticNs16.matrix_linear_eq_lem_13488 (polynomial_rings_prop_lem_16 H) H.h2⟩ (artin_galois_eq_lem_1990 H) g
theorem polynomial_rings_eq_lem_2768 : IsPolynomialRingsEqPred1620 F := MatrixLinearNs416.polynomial_rings_eq_lem_2768 H.poly_prop_of_coeff_lem_4 H.matrix_linear_le_of_matrix_lem_2 H.pr (complex_analytic_prop_lem_56 H) g (polynomial_rings_eq_lem_2490 H g)
theorem all : IsPolynomialRingsExistsPred186 F → IsPolynomialRingsEqPred606 F → IsArtinGaloisEqPred2226 F → CoreArithmeticNs1074 F → CoreArithmeticNs3728 F → IsArtinGaloisExistsPred504 F → CardNcardAbsStruct2 (IsCombinatoricsGraphLePred60^[9] F) := core_arithmetic_prop_lem_3786 H (fun _ => polynomial_rings_eq_lem_2768 H) g
theorem convexMeasureDef_26 : IsPolynomialRingsExistsPred186 F → IsPolynomialRingsEqPred606 F → IsArtinGaloisEqPred2226 F → CoreArithmeticNs1074 F → CoreArithmeticNs3728 F → IsArtinGaloisExistsPred504 F → IsMatrixLinearExistsPred516 (IsCombinatoricsGraphLePred60^[9] (IsCombinatoricsGraphLePred60^[9] F)) := PolynomialRingsStruct250 H (fun _ => polynomial_rings_eq_lem_2768 H) g
end PureShimuraBounds.PolynomialRingsNs1402.CoreArithmeticNs186
