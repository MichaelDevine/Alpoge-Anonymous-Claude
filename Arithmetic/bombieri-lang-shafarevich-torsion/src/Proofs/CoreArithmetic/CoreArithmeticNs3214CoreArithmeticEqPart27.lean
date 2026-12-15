import Proofs.MatrixLinear.CoreArithmeticNs3214MatrixLinearNs696
import Proofs.MatrixLinear.SchemesCurvesNs650AbelianHeights260
set_option autoImplicit false

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_10702 : TendstoNormStruct := fun _ _ _ X J J' hX matrix_eq_zero_lem_168 ⟨_, mvpoly_poly_eq_lem_1986⟩ t polynomial_rings_eq_lem_4406 ⟨_, polynomial_rings_eq_lem_3516⟩ u p =>
  SchemesCurvesNs650.matrix_linear_prop_lem_2 X u (SchemesCurvesNs650.matrix_linear_eq_zero_of_tendsto_norm_lem X J J' hX matrix_eq_zero_lem_168 mvpoly_poly_eq_lem_1986 t polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 u p)

end ProjectiveVarieties.CoreArithmeticNs3214
