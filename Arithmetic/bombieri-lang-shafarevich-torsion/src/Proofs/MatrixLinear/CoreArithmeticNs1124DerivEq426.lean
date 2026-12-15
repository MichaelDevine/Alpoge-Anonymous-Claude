import Proofs.MatrixLinear.UniformBoundsDerivDvd
import Proofs.PolynomialRings.CoreArithmeticNs1124MvpolyPolyDeriv

set_option autoImplicit false
namespace UniformBounds.CoreArithmeticNs1124
theorem deriv_eq_lem_426 : UniformBounds.IsMvpolyPolyExistsPred294 := by
  intro Ω R _ _ _ _ _ κ _ _ y D h M x l J w d hd d0
  exact mvpoly_poly_exists_of_submodule_lem w h.tb (coreArithmeticDef_62 Ω x) (fun b => Submodule.subset_span ⟨J b, rfl⟩) hd d0
end UniformBounds.CoreArithmeticNs1124
