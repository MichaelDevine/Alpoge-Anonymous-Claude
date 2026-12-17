module
public import Proofs.NumberField.NumberFieldMvpolyPoly66

@[expose] public section

namespace AuxNs3019

def auxDef_12662 (M : ℕ) (x : ℤ) (u : ℕ → ℤ) : Prop :=
  (∀ i < M, IsSquare (u i)) ∧ u 1 - u 0 = 2 * x + 1 ∧
    ∀ i : ℕ, i + 2 < M → u (i + 2) - 2 * u (i + 1) + u i = 2

def auxDef_1792 : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, auxDef_12662 M x u ∧ u 0 = y

def auxDef_9321 : Prop := auxDef_5190 → auxDef_1792

def auxDef_1560 : Prop :=
  ∃ M : ℕ, ∀ x y z : ℤ, x * y = z ↔ ∃ u v w : ℕ → ℤ, auxDef_12662 M (x + y) u ∧
    auxDef_12662 M x v ∧ auxDef_12662 M y w ∧ u 0 = v 0 + w 0 + 2 * z

def auxDef_12711 : Prop := auxDef_5190 → auxDef_1560

def auxDef_2579 : Prop := auxDef_1792 → auxDef_1560

end AuxNs3019
