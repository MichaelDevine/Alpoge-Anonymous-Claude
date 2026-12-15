import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.MatrixLinear.MatrixLinearNs1832LogCardSum

set_option autoImplicit false

namespace ProjectiveVarieties

theorem core_arithmetic_eq_lem_24414 : CoreArithmeticNs14 → IsPolynomialRingsExistsPred162 := fun o _ _ E _ _ _ _ _ z hn hz => by
  obtain ⟨d, q, G, hG, hS⟩ := MatrixLinearNs1832.forms (E := E) z 0 (hz 0).1
  exact ⟨d, q, G, MatrixLinearNs1832.lin_indep_exists_lem o.sat o.gen o.schemes_curves_ne_zero_lem_170 o.val_fld_4424 o.derive z hn hz G hG hS,
    fun h => (hz 0).1 (congrFun h 0), hS⟩

end ProjectiveVarieties
