import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.ArtinGalois.CoreArithmeticNs1124CoreArithmeticEq

set_option autoImplicit false
namespace UniformPoints2.CoreArithmeticNs1124
theorem grw (wd : SmoothHypersurfaces.EffectiveForm.MvpolyPolyCardStruct76) (sz : SmoothHypersurfaces.EffectiveForm.Sized2) : UniformPoints2.IsPolynomialRingsEventuallyPred18 := by
  intro L _ _ ι _ y t
  exact ⟨fun _ _ _ s _ _ l e => ⟨val wd s.injective l e, mvpoly_poly_ne_zero_lem_320 wd s.injective l e, mvpoly_poly_exists_of_ideal_prime_lem wd s.injective l e, matrix_linear_exists_of_poly_lem wd s.injective l e⟩, artin_galois_eventually_lem_102 wd sz⟩
end UniformPoints2.CoreArithmeticNs1124
