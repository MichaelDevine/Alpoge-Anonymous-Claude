import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearProducts

set_option autoImplicit false
namespace PureShimura.MatrixLinearNs1676
open W (IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4)
def IsDetAbsExistsPred4 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : PolynomialRingsNs280) p (N : ℕ), D.n ≤ n → IsPolynomialRingsNeZeroPred D → IsPolynomialRingsNeZeroPred D' → IsMatrixPrimeNormExistsPred4 D' D p N N → |(matrix_linear_mem_lem_2370 D'.L ℤ).det| ≤ N →
  ∃ q, 0 < q ∧ q ≤ (N + 2) ^ c ∧ ∀ M, ∀ γ' ∈ D'.core_arithmetic_eq_of_matrix_lem_476 (M * q), ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (3 * M), CoreArithmeticNs3740.matrixMatrixDef_106 γ * p = p * CoreArithmeticNs3740.matrixMatrixDef_106 γ'
end PureShimura.MatrixLinearNs1676
