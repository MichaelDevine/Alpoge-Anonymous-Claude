import Proofs.CoreArithmetic.MatrixLinearNs1676DetAbsExists
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
namespace PureShimura.MatrixLinearNs1676
open W (IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4)
def CoreArithmeticNs2320 : Prop := ∀ n, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 16) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (D D' : PolynomialRingsNs280) p (N : ℕ), D.n ≤ n → IsPolynomialRingsNeZeroPred D → IsPolynomialRingsNeZeroPred D' → IsMatrixPrimeNormExistsPred4 D' D p N N → |(matrix_linear_mem_lem_2370 D'.L ℤ).det| ≤ N →
  ∃ q, 0 < q ∧ q ≤ (N + 2) ^ c ∧ ∀ M, ∀ γ' ∈ D'.core_arithmetic_eq_of_matrix_lem_476 (M * q), ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (3 * M), CoreArithmeticNs3740.matrixMatrixDef_106 γ * p = p * CoreArithmeticNs3740.matrixMatrixDef_106 γ'
theorem CoreArithmeticNs2320.core_arithmetic_eq_lem_15082 : CoreArithmeticNs2320  → IsDetAbsExistsPred4  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance CoreArithmeticNs2320.coe : Coe (CoreArithmeticNs2320 ) (IsDetAbsExistsPred4 ) := ⟨CoreArithmeticNs2320.core_arithmetic_eq_lem_15082⟩
end PureShimura.MatrixLinearNs1676
