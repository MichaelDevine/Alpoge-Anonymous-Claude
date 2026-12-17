module
public import Proofs.General.AuxLemmas160

@[expose] public section

namespace aux_sym_4157

def AbcInequalityInternal : Prop := ∀ n : ℕ, NaturalInequalityAtInternal (1 / (n + 1)) (aux_sym_8097 3 (12 * n + 90) : ℕ)

def coprimeLogDef_7 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  78 < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) →
  Real.log c - Real.log (aux_sym_9553 (a * b * c)) ≤ 12 * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - 78)

def auxDef_7679 : Prop := ∀ d t : ℕ, aux_sym_6738 d (1 / (t + 1)) (aux_sym_8097 2 (2500 * 2 ^ d * (t + 2)) : ℕ)

end aux_sym_4157
