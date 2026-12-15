import Proofs.ArtinGalois.SmoothHypersurfacesDefsPolynomialRingsNs10
import Proofs.WittSubspace.MatrixLinearNs2358MatrixLinear4
set_option autoImplicit false

namespace SmoothHypersurfaces

theorem SchemesCurvesNs476 : ArtinGaloisNs760 := by
  refine fun n r => ⟨(2 ^ r) ^ n + n, fun K _ _ h S g hg => ?_⟩
  obtain ⟨γ, b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, hb⟩ := MatrixLinearNs2358.core_arithmetic_exists_of_log_surj_lem (MatrixLinearNs2358.core_arithmetic_exists_lem_600 K) S g hg
  rw [h] at mvpoly_poly_eq_lem_1986
  exact ⟨γ, b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986.trans (MatrixLinearNs2358.bound n r (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K))), hb⟩

end SmoothHypersurfaces
