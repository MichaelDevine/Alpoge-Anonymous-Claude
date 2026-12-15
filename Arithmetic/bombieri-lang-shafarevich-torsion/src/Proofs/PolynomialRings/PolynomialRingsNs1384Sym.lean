import Proofs.PolynomialRings.UniformPoints2MvpolyPolySupp
import Proofs.ArtinGalois.PolynomialRingsNs1384LinearRecurrenceLe
set_option autoImplicit false

namespace UniformPoints2.PolynomialRingsNs1384
theorem sym : UniformPoints2.IsMvpolyPolyAbsExistsPred12 := by
  intro k E _ _ _ _ _ _ ψ hψ ν _ α α0
  obtain ⟨P, h⟩ := ideal_exists_of_prime_lem hψ α0
  refine ⟨(MvPolynomial.optionEquivLeft k ν).symm P, fun c => ?_⟩
  obtain ⟨v, t, a, b⟩ := h c
  exact ⟨v, t, (opt c P).trans a, b⟩
end UniformPoints2.PolynomialRingsNs1384
