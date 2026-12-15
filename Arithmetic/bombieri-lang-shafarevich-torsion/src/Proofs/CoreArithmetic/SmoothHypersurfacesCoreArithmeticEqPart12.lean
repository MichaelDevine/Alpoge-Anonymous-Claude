import Proofs.PolynomialRings.SmoothHypersurfacesSuppAbsLe
import Proofs.CoreArithmetic.CoreArithmeticNs922MvpolyPolyEq

namespace SmoothHypersurfaces

theorem core_arithmetic_eq_lem_23818 : IsDerivNormExistsPred := by
  intro k A ι _ _ _ _ _ y D t
  obtain ⟨c, B, constantZero, d⟩ := CoreArithmeticNs922.all D t
  refine ⟨c, 2 * B * (c + 1), by positivity, fun φ R r l => CoreArithmeticNs922.cont_has_deriv_mem_of_compact_lem (by positivity) φ fun a => ?_⟩
  obtain ⟨e, b, h⟩ := CoreArithmeticNs922.ex t a
  exact h.core_arithmetic_prop_lem_8 constantZero d φ r l

end SmoothHypersurfaces
