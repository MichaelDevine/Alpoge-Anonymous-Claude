import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.ArtinGalois.ArtinGaloisNs990DerivExistsMvpoly

namespace ProjectiveVarieties.B

theorem mvpoly_poly_eq_lem_1626 : PolynomialRingsStruct298 → ArtinGaloisNs490 :=
  fun _ _ _ _ _ _ _ _ _ τ _ ⟨_, _, _, top, h⟩ => ArtinGaloisNs990.ideal_exists_of_prime_lem _ (fun i => ⟨.X i, MvPolynomial.aeval_X τ i⟩) top h

end ProjectiveVarieties.B
