module

public import Proofs.WittVector.WittNumberFieldPlace9

@[expose] public section

namespace aux_sym_5167.aux_sym_3096.AuxNs150

theorem aux_lem_19193 : primeDef_184 := by
  intro p hp R _ a b
  have hsum : ∑ m ∈ Finset.Ioo 0 p, ((p.choose m / p : ℕ) : R) * a ^ m * b ^ (p - m) =
      ∑ m ∈ Finset.Ioo 0 p, a ^ m * b ^ (p - m) * ((p.choose m / p : ℕ) : R) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [aux_decl_454, hsum, add_pow_prime_eq' hp]
  ring

end aux_sym_5167.aux_sym_3096.AuxNs150
