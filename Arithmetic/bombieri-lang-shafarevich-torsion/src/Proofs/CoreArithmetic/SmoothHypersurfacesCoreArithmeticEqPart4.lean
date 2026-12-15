import Proofs.PolynomialRings.SmoothHypersurfacesMvpolyPolyIdeal
import Proofs.ArtinGalois.ArtinGaloisNs372ArtinGaloisLt

set_option autoImplicit false
namespace SmoothHypersurfaces

theorem core_arithmetic_eq_lem_16792 : PolynomialRingsNs246 := fun k E J _ _ _ _ _ _ p A _ τ κ _ a b hA h => by
  obtain ⟨q, z, M, X, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := ArtinGaloisNs372.ideal_exists_of_prime_lem k E J (Fin (p + 1)) A (mvpoly_poly_eq_lem τ) κ a b hA h
  have ne : ∀ i, (X i : E) ≠ 0 := fun i => by simpa using h1 i
  exact ⟨q, z, ⟨M, fun i => (X i : E) / X 0, div_self (ne 0), fun i => div_ne_zero (ne i) (ne 0), h2⟩, X, h3, h4, fun _ => rfl, fun W _ => h5 W, core_arithmetic_eq_lem_23628⟩

end SmoothHypersurfaces
