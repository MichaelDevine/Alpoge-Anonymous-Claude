import Proofs.MatrixLinear.WCoreArithmeticNs134
import Proofs.MatrixLinear.CoreArithmeticNs2152MatrixLinearExists
import Proofs.MatrixLinear.CoreArithmeticNs3146AttributePrimeEventually

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties.W

theorem MatrixLinearNs684 : CoreArithmeticNs14 → SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14 → CoreArithmeticNs134 → IsIdealPrimeIffPred → CutOutInWeight := by
  intro o _ _ ld N n d a b K _ _ O I hO hM _ q G hG hr hz
  have := (CoreArithmeticNs3146.prime_eventually_lem hM).1
  obtain ⟨L, _, ψ, ξ, hξ⟩ := CoreArithmeticNs2152.generic I
  exact CoreArithmeticNs3146.ideal_exists_of_prime_lem o.sat o.gen o.schemes_curves_ne_zero_lem_170 hM ψ ξ hξ G hG hr hz fun k _ φ ι κ x hx h0 =>
    ld N _ O k φ (G ∘ ι) κ x (fun j => hx.2 _ (Ideal.subset_span ⟨ι j, rfl⟩)) h0

end ProjectiveVarieties.W
