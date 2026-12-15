import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.ArtinGalois.ArtinGaloisNs32MatrixLinearEq

set_option autoImplicit false
noncomputable section

namespace ProjectiveVarieties.E

theorem core_arithmetic_eq_lem_14820 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisEqZeroPred18 := by
  intro _ _ N c k L _ _ _ _ ξ κ G σ ht hG hi h2 hw
  exact ArtinGaloisNs32.ideal_exists_of_prime_lem ξ κ G σ _ ht hG hi (Set.image_eq_range ξ _) h2 hw

end ProjectiveVarieties.E
