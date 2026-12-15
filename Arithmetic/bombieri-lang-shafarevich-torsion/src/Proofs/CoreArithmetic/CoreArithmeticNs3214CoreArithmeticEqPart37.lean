import Proofs.MatrixLinear.CoreArithmeticNs3214CoreArithmeticExists
import Proofs.TensorLiouville.TensorLiouvilleNs110MatrixDetEq

namespace ProjectiveVarieties.CoreArithmeticNs3214
open SmoothHypersurfaces.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_10476 : LinIndepSubmoduleMatrixStruct2 → IsFinrankSubmoduleMatrixEqZeroPred2 := fun gp N n r x T A l S u s hT hs => by
  obtain ⟨w, μ, a, b, κ, c, d⟩ := TensorLiouvilleNs110.ideal_exists_of_prime_lem gp finProdFinEquiv x T A l S hT
  have e := pow_le_pow_left₀ (norm_nonneg _) (hs w a) 2
  rw [norm_mul] at e
  rw [norm_mul, b, d]
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (mul_le_mul c e (sq_nonneg _) (by positivity)) (sq_nonneg μ))

end ProjectiveVarieties.CoreArithmeticNs3214
