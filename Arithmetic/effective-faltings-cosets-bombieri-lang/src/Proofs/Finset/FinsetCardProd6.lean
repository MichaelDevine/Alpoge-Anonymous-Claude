module
public import Proofs.Prime.PrimeFinsetSum

@[expose] public section

namespace aux_sym_5167.AuxNs3164

open aux_sym_4157 AuxNs3019

def finsetCardProdDef_5 : Prop :=
  ∀ m : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ s : Finset ℕ, 2 ≤ s.card →
    ∏ a ∈ s, a = Nat.factorial n → ∃ a ∈ s, ∃ b ∈ s, a + m < b

def auxDef_12478 : Prop := polyEvalDef_4 → finsetCardProdDef_5

end aux_sym_5167.AuxNs3164
