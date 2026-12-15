import Proofs.MatrixLinear.KMatrixLinearNs1282

namespace CoreArithmeticNs1168.K

open Complex ComplexConjugate
open MvPolynomial
variable {κ N : ℕ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem polynomial_rings_eq_lem_2928 (t : ℂ) (n : ℕ) : ex (n * t) = ex t ^ n := by
  rw [ex, ex, ← exp_nat_mul, mul_left_comm]

end CoreArithmeticNs1168.K
