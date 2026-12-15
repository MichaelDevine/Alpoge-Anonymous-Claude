import Proofs.MatrixLinear.CanonicalHeightsSubmodule172
import Proofs.MatrixLinear.MatrixLinearNs384MvpolyPolyMvpoly
set_option autoImplicit false

open CanonicalHeights.P.MatrixLinearNs384 in
theorem CanonicalHeights.P.mvpoly_poly_log_height_le_lem_8 : CanonicalHeights.FinrankSubmoduleDetStruct := by
  unfold CanonicalHeights.FinrankSubmoduleDetStruct
  intro Z J _ f A B h
  exact ideal_exists_of_prime_lem f A B h
