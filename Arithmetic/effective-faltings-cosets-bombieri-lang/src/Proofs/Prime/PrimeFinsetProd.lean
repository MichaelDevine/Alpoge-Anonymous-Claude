module
public import Proofs.Polynomial.PolyZmodPrime3
public import Mathlib.NumberTheory.Primorial

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

theorem aux_lem_24204 : primeDef_30 := by
  intro m y _ hy
  calc aux_sym_9553 m = ∏ p ∈ m.primeFactors, p := rfl
    _ ≤ ∏ p ∈ Finset.range (y + 1) with p.Prime, p := by
        refine Finset.prod_le_prod_of_subset_of_one_le (fun p hp => ?_) fun p hp _ => ?_
        · have hp' := Nat.prime_of_mem_primeFactors hp
          exact Finset.mem_filter.2 ⟨Finset.mem_range_succ_iff.2
            (hy p hp' (Nat.dvd_of_mem_primeFactors hp)), hp'⟩
        · exact (Finset.mem_filter.1 hp).2.one_le
    _ ≤ 4 ^ y := primorial_le_four_pow y

end AuxNs3019
