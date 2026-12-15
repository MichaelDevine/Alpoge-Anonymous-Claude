import Proofs.MatrixLinear.WCoreArithmeticNs134
import Proofs.PolynomialRings.PolynomialRingsNs2008MatrixLinearExists

set_option autoImplicit false

theorem ProjectiveVarieties.W.MatrixLinearNs828 : ProjectiveVarieties.CoreArithmeticNs14 → SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14 → ProjectiveVarieties.W.Order := fun o _ _ _ _ _ _ _ _ _ O _ _ m s => PolynomialRingsNs2008.matrix_linear_prop_of_matrix_lem o.sat O m rfl (s.integral _ _)
