import Proofs.MvPolynomial.MvpolyPrimeCoprime

namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249

theorem aux_lem_23086 : primeCoprimeDef_4 := by
  intro p _ q hq
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  rw [CharP.cast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p] at h
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hq.symm h

end aux_sym_5167.aux_sym_10058.AuxNs5223
