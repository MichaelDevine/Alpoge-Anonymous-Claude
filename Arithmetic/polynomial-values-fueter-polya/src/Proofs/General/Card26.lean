module
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785

def auxDef_2057 (n : ℕ) : ℕ := (4 * n + 5) ^ 2 ^ (2 * n + 2)

def AuxNs6130 : Prop := ∀ n s : ℕ, 1 ≤ s →
  (s.divisors.card : ℝ) ≤ auxDef_2057 n * (s : ℝ) ^ (1 / (2 * n + 2) : ℝ)

end aux_sym_5167.AuxNs6785
