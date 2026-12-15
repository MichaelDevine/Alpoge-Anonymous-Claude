module
public import Proofs.CombinatoricsGraph.CountingFieldsSubfields

@[expose] public section

namespace CountingFields
open NumberField Module

def ArtinGaloisNs2514 : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ m M : ℕ, 0 < m → m ≤ M →
  AtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs ≤ M ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C * (M : ℝ) ^ ε)

end CountingFields
