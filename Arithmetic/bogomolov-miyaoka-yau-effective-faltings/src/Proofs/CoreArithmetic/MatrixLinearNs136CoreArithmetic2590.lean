import Proofs.CoreArithmetic.MatrixLinearNs136CoreArithmeticEqPart2
import Proofs.WittSubspace.MatrixLinearNs136CoreArithmeticExists
import Proofs.MatrixLinear.MatrixLinearNs136MatrixLinearIff
import Proofs.PolynomialRings.MatrixLinearNs136PolynomialRingsPrime
import Proofs.WittSubspace.MatrixLinearNs136PadicNormPrime
import Proofs.PolynomialRings.MatrixLinearNs136PolynomialRingsEqPart2
import Proofs.WittSubspace.MatrixLinearNs136IdealExistsPrime
import Proofs.PolynomialRings.MatrixLinearNs136PolynomialRings1812
import Proofs.WittSubspace.MatrixLinearNs136LogCardSum
import Proofs.CoreArithmetic.MatrixLinearNs136CoreArithmeticEq
import Proofs.PolynomialRings.MatrixLinearNs136PolynomialRingsEq
import Proofs.CoreArithmetic.MatrixLinearNs136CoreArithmeticNe
import Proofs.PolynomialRings.MatrixLinearNs136WittSubspaceMvpoly
import Proofs.WittSubspace.MatrixLinearNs136WittSubspaceEq
import Proofs.WittSubspace.MatrixLinearNs136PadicNormLe
import Proofs.WittSubspace.MatrixLinearNs136PolynomialRingsNs1098

namespace Arithmetic2.MatrixLinearNs136

open Arithmetic2.V.EffectiveForm

theorem core_arithmetic_prop_lem_2590 : WittSubspaceNs1034 :=
  ⟨matrix_linear_eq_lem_12998, core_arithmetic_eq_lem_14544, witt_subspace_eq_lem_610, witt_subspace_eq_lem_1538, PolynomialRingsNs1098, core_arithmetic_eq_lem_12894,
    polynomial_rings_eq_lem_1474, deriv_eq_lem_428, polynomial_rings_eq_lem_4970, polynomial_rings_eq_lem_6362, polynomial_rings_eq_lem_3102, witt_subspace_eq_lem_708,
    witt_subspace_exists_lem_164, ConvexMeasureNs410⟩

theorem schemes_curves_prop_lem_20 : ExplicitInequalities := core_arithmetic_le_lem_3634 core_arithmetic_prop_lem_2590

theorem core_arithmetic_eq_lem_78 : IsFinPlaceLogHeightDiscrNeZeroPred (jump const) :=
  have lift : ∀ G, CoreArithmeticNs3170 G → Lift G (jump G) := fun _ h => ⟨h, h.core_arithmetic_le_lem_926 (i := 1) (by norm_num)⟩
  core_arithmetic_eq_lem_19960 _ _ (lift _ (Variants.PolynomialRingsNs966.CoreArithmeticNs1848.core_arithmetic_eq_lem_10502.1.abs_le_lem_2052 4)) schemes_curves_prop_lem_20.2.2.1

end Arithmetic2.MatrixLinearNs136
