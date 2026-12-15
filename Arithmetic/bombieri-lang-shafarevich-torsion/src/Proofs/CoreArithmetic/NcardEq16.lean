import Proofs.MatrixLinear.CanonicalHeightsSubmodule172
import Proofs.MatrixLinear.MatrixLinearNs874Top
set_option autoImplicit false

theorem CanonicalHeights.P.ncard_eq_lem_16 : CanonicalHeights.NcardStruct4 := by
  intro ι Z _ x β e K ne inj cut cl f
  lift K to Finset Z using f
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le.2 (CanonicalHeights.P.MatrixLinearNs874.ideal_exists_of_prime_lem x β e K inj cut (fun _ h => cl h) ne)
