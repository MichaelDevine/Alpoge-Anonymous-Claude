import Proofs.CoreArithmetic.CoreArithmeticUnitPart41
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticStep
import Proofs.CoreArithmetic.SchemesCurvesNs286CoreArithmeticPred12

namespace CoreArithmeticNs3620

open ArtinGaloisNs790 SchemesCurvesNs286 PolynomialRingsNs410 CoreArithmeticNs1168.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def PolynomialRingsChainNs4 (Ω : Matrix n n ℂ) (φ : PolynomialRingsStruct384 n → PolynomialRingsStruct384 n) : Prop :=
  ∃ N : Matrix n n ℂ, ∀ a, convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem (φ a)) = N *ᵥ convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a)

end CoreArithmeticNs3620
