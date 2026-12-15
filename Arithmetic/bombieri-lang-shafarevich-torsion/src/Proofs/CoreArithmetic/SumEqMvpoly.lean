import Proofs.MatrixLinear.CanonicalHeightsArtinGaloisNs220
import Proofs.MatrixLinear.CoreArithmeticNs1754MatrixLinearIff
set_option autoImplicit false

theorem CanonicalHeights.P.sum_eq_of_mvpoly_poly_lem : CanonicalHeights.ClosedSubmoduleStruct := fun _ _ _ _ Λ S _ h1 h2 h3 => CanonicalHeights.P.CoreArithmeticNs1754.ideal_exists_of_prime_lem Λ S h1 h2 h3
