import Proofs.CoreArithmetic.CoreArithmeticNs3352CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs16DetMatrix16

set_option autoImplicit false
set_option exponentiation.threshold 999
namespace PureShimuraBounds.CoreArithmeticNs3352
open PureShimura PureShimuraBounds.Y
theorem core_arithmetic_eq_lem_20162 [MvpolyPolyStruct20] {n : ℕ} {P Q : CoreArithmeticNs1920 n ℂ} (i : P * Q = 1) : ArtinGaloisNs1958 ((CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 P)) (CoreArithmeticNs3798 Q) (convex_measure_le_lem_54 1) :=
  haveI := artin_galois_exists_lem_294 (S := (CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 P)) (T := (CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 P)) (U := CoreArithmeticNs3798 Q) 9 fun R b h =>
    Matrix.inv_eq_right_inv i ▸ (CoreArithmeticNs16.core_arithmetic_eq_lem_18996 R n P b h.1 h.2).2
  inferInstance
end PureShimuraBounds.CoreArithmeticNs3352
