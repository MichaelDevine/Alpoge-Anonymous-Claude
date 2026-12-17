module
public import Proofs.General.Log15

@[expose] public section

namespace aux_sym_5167.AuxNs3164

open aux_sym_4157 AuxNs3019

theorem aux_lem_24161 : auxDef_2357 := by
  intro m
  have hsub : m.primeFactors ⊆ (Finset.range (aux_sym_4087 m + 1)).filter Nat.Prime := by
    intro p hp
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ?_), Nat.prime_of_mem_primeFactors hp⟩
    exact Finset.le_sup (f := id) hp
  calc aux_sym_9553 m = ∏ p ∈ m.primeFactors, p := rfl
    _ ≤ ∏ p ∈ (Finset.range (aux_sym_4087 m + 1)).filter Nat.Prime, p :=
      Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => (Finset.mem_filter.1 hp).2.one_le
    _ = primorial (aux_sym_4087 m) := rfl
    _ ≤ 4 ^ aux_sym_4087 m := primorial_le_four_pow _

end aux_sym_5167.AuxNs3164
