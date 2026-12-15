module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

public section

namespace Corollaries

open AbcStatement

theorem prod_mem_lem_174 : IsPolynomialRingsLePred86 := by
  rintro k n ⟨hn, h_step_hyp_31388⟩
  calc naturalRadical n ^ k = ∏ p ∈ n.primeFactors, p ^ k := (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      refine Finset.prod_le_prod fun p hp => ?_
      have hp' := Nat.prime_of_mem_primeFactors hp
      exact Nat.pow_le_pow_right hp'.pos <|
        (hp'.pow_dvd_iff_le_factorization hn.ne').1 (h_step_hyp_31388 p hp' (Nat.dvd_of_mem_primeFactors hp))
    _ = n := Nat.prod_factorization_pow_eq_self hn.ne'

end Corollaries
