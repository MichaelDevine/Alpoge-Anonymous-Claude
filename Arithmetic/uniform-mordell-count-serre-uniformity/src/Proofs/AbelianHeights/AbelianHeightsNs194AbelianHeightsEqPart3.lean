import Proofs.CoreArithmetic.AbelianHeightsNs194CoreArithmeticEqPart2
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart38

namespace Arithmetic2.CoreArithmeticNs202.AbelianHeightsNs194

open Corollaries Arithmetic2.Variants.MatrixLinearNs12

theorem abelian_heights_eq_lem_2672 : AbelianHeightsStruct114 := core_arithmetic_eq_lem_10988

theorem prime_ne_zero_lem_18 : IsPrimeEqPred138 := core_arithmetic_eq_lem_3358 abelian_heights_eq_lem_1932

theorem abelian_heights_prop_of_prime_lem_44 (W : WeierstrassCurve ℚ) (p : ℕ) (hΔ : W.Δ ≠ 0)
    (hj : ¬ IsIntegral ℤ (jInv W)) (hp : p.Prime) (hB : bound 1 1 < p) : IsMatrixZmodExistsPred2 W p :=
  core_arithmetic_eq_lem_7478 W p hΔ (abelian_heights_eq_lem_2672.1 ℚ W hΔ hj) hp hB

end Arithmetic2.CoreArithmeticNs202.AbelianHeightsNs194
