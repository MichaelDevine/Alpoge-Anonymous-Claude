import Proofs.ArtinGalois.LLogHeightFinrank
import Proofs.ArtinGalois.CIdealExistsPrime
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm ProjectiveVarieties.E ProjectiveVarieties.B ProjectiveVarieties.C ProjectiveVarieties.K.GeneralPosition

namespace ProjectiveVarieties.L

theorem polynomial_rings_eq_lem_5578 : PolynomialRingsStruct340 → IsIdealCardLePred2 := by
  intro o
  obtain ⟨G, mvpoly_poly_eq_lem_222, h⟩ := o.maps
  refine ⟨fun σ => G (σ + 1), mvpoly_poly_eq_lem_222.comp Computable.succ, ?_⟩
  intro σ N n d K _ _ S hσ I R _ _ x g f
  obtain ⟨gt, T, ξ, a, b, c⟩ := C.ArtinGaloisNs122.ideal_exists_of_prime_lem o g f
  exact C.ArtinGaloisNs122.mvpolyPolySuppDef_10.trans (h _ R (σ + 1) N _ ξ (by omega) ⟨T, fun A u => (a A u).trans (by omega), rfl⟩ b c R gt)

end ProjectiveVarieties.L
