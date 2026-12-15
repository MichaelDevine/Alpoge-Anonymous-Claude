import Proofs.PolynomialRings.WittSubspaceNs908MvpolyPolyPrime

namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open PlacedTensorLiouville

theorem witt_prime_coeff_eq_lem_2 : IsPrimeCoprimeEqPred := by
  intro p _ q hq
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  rw [CharP.cast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p] at h
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hq.symm h

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
