module
public import Proofs.Prime.PrimeFinsetSum

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157

def finsetProdDef_30 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j n : ℕ, 1 ≤ n →
    (n : ℝ) ^ ((k : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
      (c k j : ℝ) * (aux_sym_9553 (∏ m ∈ Finset.Ioc n (n + k), m) : ℝ)

end aux_sym_5167.AuxNs3164.AuxNs3439
