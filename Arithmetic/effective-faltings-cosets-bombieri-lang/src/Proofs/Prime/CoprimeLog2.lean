module
public import Proofs.General.AuxLemmas160

@[expose] public section

namespace aux_sym_4157

def auxDef_3913 : Prop := ∀ n : ℕ, NaturalInequalityAtInternal (1 / (n + 1)) (aux_sym_8097 3 (36 * n + 180) : ℕ)

def coprimeLogDef_6 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  144 < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) →
  Real.log c - Real.log (aux_sym_9553 (a * b * c)) ≤ 36 * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - 144)

end aux_sym_4157
