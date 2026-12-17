import Mathlib

namespace AuxNs2441

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ]

def aux_sym_42 (P : Matrix κ κ ℝ) (x : κ → ℝ) : ℝ := x ⬝ᵥ P *ᵥ x

def AuxNs1162 (c : ℝ) (P Q : Matrix κ κ ℝ) : Prop := ∀ x, aux_sym_42 P x ≤ c * aux_sym_42 Q x

structure AuxNs331 (A : σ → Matrix κ κ ℤ) (adj : σ → σ) (t : ℕ) (P : Matrix κ κ ℝ) : Prop where
  posDef : P.PosDef
  separated : ∀ m : κ → ℤ, m ≠ 0 → 1 ≤ aux_sym_42 P ((↑) ∘ m)
  adjoint : ∀ a, ((A a).map (↑))ᵀ * P = P * (A (adj a)).map (↑)
  bounded : ∀ a x, aux_sym_42 P ((A a).map (↑) *ᵥ x) ≤ t ^ 2 * aux_sym_42 P x

def AuxNs5263 (ρ : ℕ) (P : Matrix κ κ ℝ) : Prop := ∃ x : Matrix κ κ ℤ, x.det ≠ 0 ∧ ∀ i, aux_sym_42 P ((↑) ∘ x i) ≤ ρ

def auxDef_4996 (t : ℕ) : ℕ := (t + 2) ^ (2 * t)

def auxDef_3798 (t ρ : ℕ) : ℕ := (t * (ρ + 1) * (2 * (2 * t * (ρ + 1) + 1) ^ t)) ^ 2

end AuxNs2441
