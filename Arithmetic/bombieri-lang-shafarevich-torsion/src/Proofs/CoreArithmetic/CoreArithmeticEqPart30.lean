import Proofs.MatrixLinear.CanonicalHeightsWittSubspaceNs1120
import Proofs.MatrixLinear.MatrixLinearNs1196SumEq32
set_option autoImplicit false

theorem CanonicalHeights.P.core_arithmetic_eq_lem_3584 : CanonicalHeights.IsMatrixDetExistsPred54 := fun _ _ _ k h i => by
  obtain ⟨e, f, n, T, a, b, c, t, p⟩ := CanonicalHeights.P.MatrixLinearNs1196.ideal_exists_of_prime_lem k h i
  exact ⟨_, _, n, b, a, c, by simpa only [t] using p⟩
