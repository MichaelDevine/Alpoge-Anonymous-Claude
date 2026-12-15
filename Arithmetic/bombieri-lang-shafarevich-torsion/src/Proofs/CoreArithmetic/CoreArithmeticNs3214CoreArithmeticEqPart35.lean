import Proofs.MatrixLinear.CoreArithmeticNs3214CoreArithmeticEqPart5
import Proofs.MatrixLinear.CoefficientNormArtinGaloisEq

set_option autoImplicit false

noncomputable section

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_23446 : PolynomialRingsNs260 → IsDetDerivExistsPred := by
  intro h n V _ _ _ G
  exact ⟨coefficientNorm.bound G h.MatrixLinearNs1222 h.G2 h.ArtinGaloisNs678 h.CoreArithmeticNs2394, fun τ W w W' φ u y hτ hφ hu h0 =>
    coefficientNorm.deriv_eq_zero_lem_114 G h.PolynomialRingsNs498 h.ArtinGaloisNs2546 h.CoreArithmeticNs3744 h.E2 hτ h.G2 hφ hu h0⟩

end ProjectiveVarieties.CoreArithmeticNs3214
