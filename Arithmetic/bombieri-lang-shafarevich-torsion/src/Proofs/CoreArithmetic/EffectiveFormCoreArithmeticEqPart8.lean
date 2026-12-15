import Proofs.ArtinGalois.EffectiveFormDerivCoeffAbs
import Proofs.MatrixLinear.MatrixLinearNs96InjLe38

set_option autoImplicit false
namespace SmoothHypersurfaces.EffectiveForm

theorem core_arithmetic_eq_lem_16486 : IsMvpolyPolyIdealExistsPred150 := fun n e L _ P he hP h i => by
  simpa only [Fintype.card_fin] using MatrixLinearNs96.ncard_eq_lem_16 he P hP h i

end SmoothHypersurfaces.EffectiveForm
