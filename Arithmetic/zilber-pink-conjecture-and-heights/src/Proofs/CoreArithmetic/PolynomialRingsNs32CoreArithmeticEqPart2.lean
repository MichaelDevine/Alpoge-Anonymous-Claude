import Proofs.CoreArithmetic.PolynomialRingsNs1992CoreArithmetic22
import Proofs.WittSubspace.WittSubspaceNs722WittEqMvpoly
import Proofs.WittSubspace.WittSubspaceNs722WittMvpoly6
import Proofs.WittSubspace.WittSubspaceNs722WittMvpoly6Part2
import Proofs.PolynomialRings.PolynomialRingsNs32PolynomialRingsPrime

namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32

theorem core_arithmetic_eq_lem_16012 : WittSubspaceNs738 := polynomial_rings_prop_of_prime_lem_2 WittSubspaceNs722.witt_eq_lem_180 WittSubspaceNs722.witt_subspace_lt_lem_130 WittSubspaceNs722.witt_subspace_lt_lem_128
  fun d n M p _ hp => ConstantTuple.prime_eq_zero_lem_36 d n M p hp _

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 in
theorem abs_eq_lem_1520 : IsMvpolyPolyPrimeLePred12 fun d n M => min (PolynomialRingsNs1992.abelianHeightsDef_770 d n M) (ConstantTuple.mvpolyPolyDef_666 d n M) := by
  refine polynomial_rings_prop_of_prime_lem_2 WittSubspaceNs722.witt_eq_lem_180 WittSubspaceNs722.witt_subspace_lt_lem_130 WittSubspaceNs722.witt_subspace_lt_lem_128 fun d n M p _ => ?_
  rcases le_total (PolynomialRingsNs1992.abelianHeightsDef_770 d n M) (ConstantTuple.mvpolyPolyDef_666 d n M) with h | h
  · rw [min_eq_left h]
    exact fun hp N θ Q hθ hN hQ => PolynomialRingsNs1992.core_arithmetic_eq_lem_21602 d n M p hp _ θ Q hθ
      (supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans hN)
  · rw [min_eq_right h]
    exact fun hp => ConstantTuple.prime_eq_zero_lem_36 d n M p hp _

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32
