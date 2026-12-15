import Proofs.ArtinGalois.SmoothHypersurfacesDefsPolynomialRingsNs10
import Proofs.ArtinGalois.MatrixLinearNs1292ComputableAbsExists
set_option autoImplicit false

namespace SmoothHypersurfaces
theorem ArtinGaloisNs2110 : PrimeSpectrumIdealValStruct2 → WittSubspaceNs276 := fun _ _ _ _ _ h => ⟨MatrixLinearNs1292.mvpoly_poly_eq_lem h, fun N _ k => MatrixLinearNs1292.IsCoreArithmeticEqPred2 h N k⟩
end SmoothHypersurfaces
