import Mathlib

namespace AuxNs4254

open Matrix

variable {R : Type} [Ring R] [StarRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

structure AuxNs3619 (τ : R →+ ℤ) : Prop where
  comm : ∀ x y, τ (x * y) = τ (y * x)
  pos : ∀ x ≠ 0, 0 < τ (star x * x)
  mul_le : ∀ x y, τ (star (x * y) * (x * y)) ≤ τ (star x * x) * τ (star y * y)

def matrixDef_307 (h : Matrix ι ι R) : Prop := IsUnit h ∧ hᴴ = h ∧ ∃ (d : ℕ) (γ : Matrix ι ι R), d ≠ 0 ∧ d • h = γᴴ * γ

variable (R ι) in
def AuxNs4185 (N : ℕ) : Prop := ∀ h : Fin (N + 1) → Matrix ι ι R, (∀ k, matrixDef_307 (h k)) →
  ∃ a b, a ≠ b ∧ ∃ U : Matrix ι ι R, Uᴴ * h a * U = h b

def AuxNs2939 (β : Matrix ι ι R) (d d' : ℕ) (u : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : Prop :=
  uᴴ * u = (d * d') • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) ∧ ∃ (k k' : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) (w : Matrix ι (ι ⊕ ι) R),
    k' * k = 1 ∧ (k.map (Int.cast : ℤ → R) * u).toRows₂ = β * (k.map (Int.cast : ℤ → R) * u).toRows₁ + d • w

def auxDef_6014 (N : ℕ) : ℕ := ((2 ^ 2 ^ (N + 1) + 1) ^ 2 * (N + 1)) ^ 2 ^ N ^ 2

end AuxNs4254
