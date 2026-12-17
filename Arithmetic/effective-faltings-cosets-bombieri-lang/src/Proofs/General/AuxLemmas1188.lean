module
public import Proofs.Prime.PrimeFinsetSum
public import Proofs.MvPolynomial.MvpolyFinsetEval

@[expose] public section

namespace aux_sym_5167.AuxNs3164

open aux_sym_4157 AuxNs3019

def auxDef_9377 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a b a' b' : ℕ, a ≤ b → a' ≤ b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N → a = a' ∧ b = b'

def auxDef_11169 : Prop := finsetSumDef_152 → auxDef_9377

end aux_sym_5167.AuxNs3164
