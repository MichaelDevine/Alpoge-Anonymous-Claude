import Proofs.CoreArithmetic.CoreArithmeticNs2556CoreArithmetic760
import Proofs.MatrixLinear.CoreArithmeticNs2556PDMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.LT.CoreArithmeticNs2556
open Matrix Complex MatrixLinearNs2372

variable {g₁ r₁ g r : ℕ}

theorem core_arithmetic_eq_lem_20520 (h4 : IsDetIffPred6) (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)) (hX : zmodDef_96 s T ∈ absDef_574 (g₁ + g) (r₁ + r)) :
    matrixLinearDef_1292 (zmodDef_96 s T) = matrixLinearDef_806 (matrixLinearDef_1292 s) (matrixLinearDef_1292 T) :=
  core_arithmetic_eq_lem_19562 h4 ((matrix_linear_iff_lem_672 s T).1 hX).1 ((matrix_linear_iff_lem_672 s T).1 hX).2 hX

end OptimalSubvarieties.LT.CoreArithmeticNs2556
