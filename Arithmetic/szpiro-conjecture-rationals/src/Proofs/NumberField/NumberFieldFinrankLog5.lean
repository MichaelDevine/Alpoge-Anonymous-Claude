module
public import Proofs.NumberField.NumberFieldFinrankIdeal6

@[expose] public section

namespace aux_sym_4157

open NumberField Real Module

def SharpInequalityAtInternal (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * (finrankIdealLogDef_6 x + log |(discr F : ℝ)| / d) + C

def auxDef_2601 : Prop := ∀ ε > 0, ∀ d, ∃ C, SharpInequalityAtInternal d ε C

def computableDef_48 : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ d n : ℕ, SharpInequalityAtInternal d (1 / (n + 1)) (C d n)

end aux_sym_4157
