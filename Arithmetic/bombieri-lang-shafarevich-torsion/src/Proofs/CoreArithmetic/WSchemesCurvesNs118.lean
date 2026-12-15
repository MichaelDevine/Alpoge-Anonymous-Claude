import Proofs.MatrixLinear.WCoreArithmeticNs134
import Proofs.MatrixLinear.CoreArithmeticNs416CoreArithmeticEq

set_option autoImplicit false

namespace ProjectiveVarieties.W
open SmoothHypersurfaces.EffectiveForm

theorem SchemesCurvesNs118 : CoreArithmeticNs14 → IsComputableEqPred14 → IsIdealPrimeIffPred := fun o _ _ _ _ _ _ _ _ _ φ G _ _ h n =>
  have m := CoreArithmeticNs416.ideal_exists_of_prime_lem o.gen o.field o.val_fld_4348 φ G h n
  ⟨_, m.1, m.2, fun _ => Iff.rfl⟩

end ProjectiveVarieties.W
