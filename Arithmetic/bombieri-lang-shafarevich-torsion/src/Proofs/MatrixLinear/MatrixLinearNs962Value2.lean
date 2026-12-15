import Mathlib

namespace MatrixLinearNs962

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ]

def value_2 (P : Matrix κ κ ℝ) (x : κ → ℝ) : ℝ := x ⬝ᵥ P *ᵥ x

def Below (c : ℝ) (P Q : Matrix κ κ ℝ) : Prop := ∀ x, value_2 P x ≤ c * value_2 Q x

structure MatrixLinearNs106 (A : σ → Matrix κ κ ℤ) (adj : σ → σ) (t : ℕ) (P : Matrix κ κ ℝ) : Prop where
  posDef : P.PosDef
  separated : ∀ m : κ → ℤ, m ≠ 0 → 1 ≤ value_2 P ((↑) ∘ m)
  adjoint : ∀ a, ((A a).map (↑))ᵀ * P = P * (A (adj a)).map (↑)
  bounded : ∀ a x, value_2 P ((A a).map (↑) *ᵥ x) ≤ t ^ 2 * value_2 P x

def MatrixLinearReductionNs (ρ : ℕ) (P : Matrix κ κ ℝ) : Prop := ∃ x : Matrix κ κ ℤ, x.det ≠ 0 ∧ ∀ i, value_2 P ((↑) ∘ x i) ≤ ρ

def matrixLinearDef_566 (t : ℕ) : ℕ := (t + 2) ^ (2 * t)

def matrixLinearDef_430 (t ρ : ℕ) : ℕ := (t * (ρ + 1) * (2 * (2 * t * (ρ + 1) + 1) ^ t)) ^ 2

end MatrixLinearNs962
