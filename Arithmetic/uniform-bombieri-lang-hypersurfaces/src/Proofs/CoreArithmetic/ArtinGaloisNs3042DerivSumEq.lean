import Proofs.ArtinGalois.PolynomialRingsNsMatrixLinearNs232
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042

def deriv_sum_eq_of_coeff_lem {R K ι : Type} [CommRing R] [CommRing K] [Algebra R K] (D : ι → Derivation R K K) (l : List ι) (g : K) : K :=
  l.foldr (fun i x => D i x) g

end ArtinGaloisNs3042
