import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs460ArtinGaloisIff
import Proofs.MatrixLinear.MatrixLinearNs460ZmodPrime22

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.F

theorem mvpoly_poly_surj_iff_lem : MatrixLinearNs1124 := by
  intro F _ _ lam L _ _ _ ι
  exact ⟨MatrixLinearNs460.prime_spectrum_ideal_norm_exists_of_galois_lem_2 F lam L ι, MatrixLinearNs460.discr_finrank_log_le_lem_4 F lam⟩

end AbelianHeightsNs446.F
